import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128291__k12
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18422818335611355050
def w6 : Nat := 18446687779573189836
def w7 : Nat := 3689292520605548544
def w8 : Nat := 1085099281151364108
def w9 : Nat := 4919131752989213764
def w10 : Nat := 868082074056920076
def w11 : Nat := 3684563667122271010
def w12 : Nat := 17361588498421825728
def w13 : Nat := 18229723555195321596
def w14 : Nat := 5787213827046133840
def w15 : Nat := 1083695196212432650
def w16 : Nat := 14738254668489084040
def w17 : Nat := 9838263505978427528
def w18 : Nat := 6124988953138320640
def w19 : Nat := 13889313184910721216
def w20 : Nat := 10127624197330734220
def w21 : Nat := 11574427654092267680
def w22 : Nat := 18085043209519168250
def w23 : Nat := 5497853135693827148
def w24 : Nat := 8608424273594762308
def w25 : Nat := 18446475848706886668
def w26 : Nat := 3472328296227680304
def w27 : Nat := 12659529142856822446
def w28 : Nat := 723401728380766730
def w29 : Nat := 6148895926524396612
def w30 : Nat := 17362995890485575876
def w31 : Nat := 18432388630850633676
def w32 : Nat := 17651002172490708212
def w33 : Nat := 12587190073825341102
def w34 : Nat := 3674993371882992384
def w35 : Nat := 8102099357864587376
def w36 : Nat := 4557374594662468620
def w37 : Nat := 18442521884633399280
def w38 : Nat := 12658140442490748842
def w39 : Nat := 4551519824092217130
def w40 : Nat := 12731870419501494448
def w41 : Nat := 13890439101997695172
def w42 : Nat := 281105609588650
def w43 : Nat := 17723288258805613764
def w44 : Nat := 18228597638108347640
def w45 : Nat := 17216961135462248174
def w46 : Nat := 57421771435671756
def w47 : Nat := 18446537661876225092
def w48 : Nat := 14178673876263027908
def w49 : Nat := 13527556026583976072
def w50 : Nat := 225176545447116
def w51 : Nat := 12658122850304700330
def w52 : Nat := 4340410370284600380
def w53 : Nat := 15914838024376868060
def w54 : Nat := 1083748110209531690
def w55 : Nat := 17578380520380888050
def w56 : Nat := 4556251984700313354
def w57 : Nat := 18446479138651836170
def w58 : Nat := 18446742978492890880
def w59 : Nat := 2459565876494606882
def w60 : Nat := 17578605705516269760
def w61 : Nat := 18377781652132396810
def w62 : Nat := 13811061947366031274
def w63 : Nat := 14738310889611001770
def w64 : Nat := 14974134298210127822
def w65 : Nat := 18446687487515413640
def w66 : Nat := 18441958926089912302
def w67 : Nat := 18429010879589711808
def w68 : Nat := 17365019232399323388
def w69 : Nat := 6076574518398440532
def w70 : Nat := 13522827173100698538
def w71 : Nat := 10126498280243760264
def w72 : Nat := 8584554829632927522
def w73 : Nat := 17362783942439403520
def w74 : Nat := 71776995251257548
def w75 : Nat := 47851476196393130
def w76 : Nat := 361699760383788036
def w77 : Nat := 12659491613432581260
def w78 : Nat := 17339123139398922400
def w79 : Nat := 18229952047455521996
def w80 : Nat := 18446727516610621680
def w81 : Nat := 3708432819026329600
def w82 : Nat := 18446617135951088780
def w83 : Nat := 14954993707731570570
def w84 : Nat := 11719107999768421026
def w85 : Nat := 17555862178641408930
def w86 : Nat := 18206079296368868520
def w87 : Nat := 3689295827730367234
def w88 : Nat := 18445336677350834170
def w89 : Nat := 18446743708637331370
def w90 : Nat := 19140590478557252
def w91 : Nat := 18446463479201071308
def w92 : Nat := 11574429861705458338
def w93 : Nat := 67555025218437360
def w94 : Nat := 6870909023258566490
def w95 : Nat := 1085090450698601476
def w96 : Nat := 18442521678474969024
def w97 : Nat := 12944105790396085154
def w98 : Nat := 289360691352306692
def w99 : Nat := 14703351238792891404
def w100 : Nat := 1012762419733073422
def w101 : Nat := 18384537154654240546
def w102 : Nat := 18446546492328987724
def w103 : Nat := 3689348595698578176
def w104 : Nat := 12316969972951591662
def w105 : Nat := 17578393774649966592
def w106 : Nat := 4539697694678990592
def w107 : Nat := 18446674533894045888
def w108 : Nat := 8318838397107073906
def w109 : Nat := 5714592174936313678
def w110 : Nat := 4268016110923352586
def w111 : Nat := 17723341241522189556
def w112 : Nat := 6848390681519087370
def w113 : Nat := 1084258154755919628
def w114 : Nat := 18413248040372076424
def w115 : Nat := 18446650250148948650
def w116 : Nat := 17940362863843014904
def w117 : Nat := 17307597460963651632
def w118 : Nat := 10344641404425178252
def w119 : Nat := 5788603558204358724
def w120 : Nat := 17362767398225375476
def w121 : Nat := 6872295447291972684
def w122 : Nat := 1080933180053143296
def w123 : Nat := 15402545749803718080
def w124 : Nat := 18420003542893920160
def w125 : Nat := 16927600444109941482
def w126 : Nat := 17361658016762494970
def w127 : Nat := 6655295901103053916
def w128 : Nat := 14468034567615334600
def w129 : Nat := 1085102528146640640
def w130 : Nat := 3490342969619263600
def w131 : Nat := 14770906264011328764
def w132 : Nat := 506377898446750724
def w133 : Nat := 13816916717936282764
def w134 : Nat := 13893816853258617040
def w135 : Nat := 2531642162246988578
def w136 : Nat := 8391460049216894068
def w137 : Nat := 4629771061636907072
def w138 : Nat := 5714870342788271180
def w139 : Nat := 5787196166140608576
def w140 : Nat := 6147507294877799760
def w141 : Nat := 17361376567555522560
def w142 : Nat := 3708433111084105796
def w143 : Nat := 18446678949120427204
def w144 : Nat := 13455272147882261178
def w145 : Nat := 14739380585576057996
def w146 : Nat := 264913582878960
def w147 : Nat := 14754017507706719424
def w148 : Nat := 17506321826814554866
def w149 : Nat := 70932776479359228
def w150 : Nat := 12153149036796881064
def w151 : Nat := 18014673391583296000
def w152 : Nat := 14699973487531969536
def w153 : Nat := 10343237319486246794
def w154 : Nat := 1084821113299406606
def w155 : Nat := 17361447211177623616
def w156 : Nat := 3689348741727466274
def w157 : Nat := 14757451480089559022
def w158 : Nat := 14757448241684217084
def w159 : Nat := 14757183328101338124
def w160 : Nat := 6148914326164296960
def w161 : Nat := 6144129543616877892
def w162 : Nat := 12320347724212513530
def w163 : Nat := 14761898927315537116
def w164 : Nat := 14719114078010526788
def w165 : Nat := 6148825282902295556
def w166 : Nat := 723399520767576072
def w167 : Nat := 18378344610675883788
def w168 : Nat := 16204198715729174752
def w169 : Nat := 14902075604643794638
def w170 : Nat := 1080880403494997760
def w171 : Nat := 867012378091863850
def w172 : Nat := 11574392332281217152
def w173 : Nat := 18446462895085518916
def w174 : Nat := 17650949189774132420
def w175 : Nat := 12948693356635160576
def w176 : Nat := 18084988019189401800
def w177 : Nat := 8296320055367594786
def w178 : Nat := 8318992938620354560
def w179 : Nat := 7378697629483820646
def w180 : Nat := 1081443362038484738
def w181 : Nat := 3491468886706237556
def w182 : Nat := 18085025548613642986
def w183 : Nat := 723437050191817258
def w184 : Nat := 11574445314997792944
def w185 : Nat := 4557361348983324672
def w186 : Nat := 187647121205930
def w187 : Nat := 18374967589559402410
def w188 : Nat := 578721382704613384
def w189 : Nat := 3377751260921868
def w190 : Nat := 18374403900871474942
def w191 : Nat := 3617008641903833650
def w192 : Nat := 8603695420111484774
def w193 : Nat := 17868019379585152244
def w194 : Nat := 18157327088220883144
def w195 : Nat := 1085086035472220160
def w196 : Nat := 3689067335470166834
def w197 : Nat := 9278682713752371396
def w198 : Nat := 12727366751153598624
def w199 : Nat := 4552645741179191086
def w200 : Nat := 1085102571096313610
def w201 : Nat := 4919326022949991668
def w202 : Nat := 12442509728149187756
def w203 : Nat := 3675556330426479362
def w204 : Nat := 866956156969946120
def w205 : Nat := 18227471721021373684
def w206 : Nat := 6143003626529903936
def w207 : Nat := 17723060866057041396
def w208 : Nat := 66992066674950382
def w209 : Nat := 13527405908887011328
def w210 : Nat := 18394107449893519172
def w211 : Nat := 14757394382794312704
def w212 : Nat := 17361654726817545468
def w213 : Nat := 22518341739479120
def w214 : Nat := 14757382013288497344
def w215 : Nat := 3689345503322124336
def w216 : Nat := 17364456273855836410
def w217 : Nat := 1085097073538173450
def w218 : Nat := 17348130476094714048
def w219 : Nat := 17709549861013353924
def w220 : Nat := 17149969068787297792
def w221 : Nat := 18158790778715962368
def w222 : Nat := 1224997790627664128
def w223 : Nat := 360293467831665920
def w224 : Nat := 216176080698999552
def w225 : Nat := 17577817561837401072
def w226 : Nat := 9838319727100345258
def w227 : Nat := 18427603410216550314
def w228 : Nat := 5714861512335508548
def w229 : Nat := 8607317116924941648
def w230 : Nat := 4552870995034049548
def w231 : Nat := 6872351668413890414
def w232 : Nat := 8319063582242455616
def w233 : Nat := 8320189499329429572
def w234 : Nat := 8103225274951561332
def w235 : Nat := 10344644685780193160
def w236 : Nat := 8607073171372406642
def w237 : Nat := 9182416802816098158
def w238 : Nat := 12948890856411345824
def w239 : Nat := 6867531271997644622
def w240 : Nat := 17361517854799724672
def w241 : Nat := 6872313108197497948
def w242 : Nat := 4557377893197352716
def w243 : Nat := 13815829429785178026
def w244 : Nat := 13744632839234567870
def w245 : Nat := 13816954247360523950
def w246 : Nat := 867224034080260010
def w247 : Nat := 868349951167233966
def w248 : Nat := 2531904945526088226
def w249 : Nat := 4630896978723881028
def w250 : Nat := 11936129622089246374
def w251 : Nat := 3978653211957855236
def w252 : Nat := 13527600178847789232
def w253 : Nat := 5478712545215269896
def w254 : Nat := 6510615555426900570
def w255 : Nat := 6866968313454157644
def w256 : Nat := 11595820078744772844
def w257 : Nat := 18431262713763659720
def w258 : Nat := 4268005072857399296
def w259 : Nat := 14757170374479970372
def w260 : Nat := 18446690794640232330
def w261 : Nat := 3491697086908661760
def w262 : Nat := 9839389423065401484
def w263 : Nat := 9838263798036203724
def w264 : Nat := 18440833009002938346
def w265 : Nat := 5787249148857184368
def w266 : Nat := 9838267921204808844
def w267 : Nat := 17721899558439540160
def w268 : Nat := 12321473641299487486
def w269 : Nat := 17867754466002273284
def w270 : Nat := 11574990612635754658
def w271 : Nat := 18446479147241770764
def w272 : Nat := 724527645467740686
def w273 : Nat := 6147507226158323008
def w274 : Nat := 1083132237668945672
def w275 : Nat := 18446612720724707464
def w276 : Nat := 15046755950319947984
def w277 : Nat := 17072280789786094828
def w278 : Nat := 70369817935872250
def w279 : Nat := 14756269341880667336
def w280 : Nat := 14702225321705917448
def w281 : Nat := 18446473641093696010
def w282 : Nat := 18397485201154441040
def w283 : Nat := 3688504376926679856
def w284 : Nat := 886096747448503372
def w285 : Nat := 12297791853048793224
def w286 : Nat := 6148909172203540560
def w287 : Nat := 17316604797659443280
def w288 : Nat := 71776849222369450
def w289 : Nat := 17361553176610775200
def w290 : Nat := 14757432788391882478
def w291 : Nat := 14757245141270676548
def w292 : Nat := 17361652519204354810
def w293 : Nat := 17361464872083148880
def w294 : Nat := 17361640450346250240
def w295 : Nat := 18388477864458649392
def w296 : Nat := 18389041707765399552
def w297 : Nat := 4254277713131092746
def w298 : Nat := 144680345676153346
def w299 : Nat := 17654379923751630080
def w300 : Nat := 18370463191067066096
def w301 : Nat := 15875430926332779600
def w302 : Nat := 2531624570060940066
def w303 : Nat := 15982393049595305420
def w304 : Nat := 17721934948970067440
def w305 : Nat := 14973571339666640844
def w306 : Nat := 8320245720451347302
def w307 : Nat := 10126554501365677994
def w308 : Nat := 8103453767211761732
def w309 : Nat := 9187148963424194382
def w310 : Nat := 15891194865062043016
def w311 : Nat := 13815790800849308808
def w312 : Nat := 18446620425896038282
def w313 : Nat := 10344363236573220750
def w314 : Nat := 9185794554077020026
def w315 : Nat := 9164402129424514862
def w316 : Nat := 8584498608511009792
def w317 : Nat := 8102107063035918194
def w318 : Nat := 4554000150526365442
def w319 : Nat := 12948609458743980978
def w320 : Nat := 1083889397453733802
def w321 : Nat := 1083959766197927850
def w322 : Nat := 17339139675023015850
def w323 : Nat := 18446549799453806414
def w324 : Nat := 12731957624517492736
def w325 : Nat := 12948890865001280418
def w326 : Nat := 5497874035004694350
def w327 : Nat := 10127662826266603438
def w328 : Nat := 18391573925994430218
def w329 : Nat := 4557377901787287310
def w330 : Nat := 17866859171479279040
def w331 : Nat := 17573876852032992226
def w332 : Nat := 17795682518166861558
def w333 : Nat := 17866615294646220786
def w334 : Nat := 504973813507819266
def w335 : Nat := 8608480202658903842
def w336 : Nat := 8608353629972661252
def w337 : Nat := 8608349506804056132
def w338 : Nat := 4557376802275659278
def w339 : Nat := 3761688987579986996
def w340 : Nat := 4557365764209705988
def w341 : Nat := 18157380070937458936
def w342 : Nat := 795738589799057416
def w343 : Nat := 16127073395271458766
def w344 : Nat := 1369678136303817474
def w345 : Nat := 11593568244570824932
def w346 : Nat := 6872316054545063690
def w347 : Nat := 17723076327939310596
def w348 : Nat := 17723072754526519492
def w349 : Nat := 18374910784321932288
def w350 : Nat := 17654326047681856512
def w351 : Nat := 18443929070538719172
def w352 : Nat := 68962211123757252
def w353 : Nat := 720640811733105408
def w354 : Nat := 4268069986993126154
def w355 : Nat := 18446532052648935210
def w356 : Nat := 69449621192490
def w357 : Nat := 4557430798604517162
def w358 : Nat := 13889382634531913706
def w359 : Nat := 3703704257600828262
def w360 : Nat := 14760773010228563160
def w361 : Nat := 3707307262716608592
def w362 : Nat := 3684788920977129472
def w363 : Nat := 3707306919119224832
def w364 : Nat := 3689292589325025296
def w365 : Nat := 1446803456761533460
def w366 : Nat := 18391855615719571260
def w367 : Nat := 16888756304609340
def w368 : Nat := 3475706047488602172
def w369 : Nat := 4557361400522932236
def w370 : Nat := 1519124864887489540
def w371 : Nat := 18392699834491469580
def w372 : Nat := 17732975076507660
def w373 : Nat := 15408456724316018112
def w374 : Nat := 12008468691120727718
def w375 : Nat := 18157115157354579976
def w376 : Nat := 3692670271866470412
def w377 : Nat := 18443366103405297600
def w378 : Nat := 6727635726048779532
def w379 : Nat := 3327647950551526958
def w380 : Nat := 18438018216285503456
def w381 : Nat := 18446478056320077326
def w382 : Nat := 17433715636587003904
def w383 : Nat := 18392981532806545216
def w384 : Nat := 269328809260276
def w385 : Nat := 3689294728218739202
def w386 : Nat := 778571665642490574
def w387 : Nat := 216739039242486530
def w388 : Nat := 18225219886847425772
def w389 : Nat := 18446462946625126480
def w390 : Nat := 14757394966909865096
def w391 : Nat := 868645032600407054
def w392 : Nat := 904111420840086668
def w393 : Nat := 17578572591318409890
def w394 : Nat := 17578660895846036210
def w395 : Nat := 18389322229259435810
def w396 : Nat := 868152717679021132
def w397 : Nat := 18442521541036015520
def w398 : Nat := 13889317600137102532
def w399 : Nat := 868084281670110734
def w400 : Nat := 868073243604157444
def w401 : Nat := 868223361301122188
def w402 : Nat := 868260890725363374
def w403 : Nat := 18422255377067868072
def w404 : Nat := 18377218693588909832
def w405 : Nat := 18446471433480505352
def w406 : Nat := 18446467018254124036
def w407 : Nat := 18420566501437407138
def w408 : Nat := 18446462654567350284
def w409 : Nat := 17362220992485851136
def w410 : Nat := 11576679488266215592
def w411 : Nat := 18085041001905977592
def w412 : Nat := 18422818189582466952
def w413 : Nat := 723406143607148046
def w414 : Nat := 18446686954939468812
def w415 : Nat := 3743335716146577408
def w416 : Nat := 17723342323853948400
def w417 : Nat := 13527612247705893802
def w418 : Nat := 17578661986767729648
def w419 : Nat := 868082898690641100
def w420 : Nat := 13889313236450328780
def w421 : Nat := 1157442765409226768
def w422 : Nat := 14766965554206919918
def w423 : Nat := 14757320200119158920
def w424 : Nat := 3689330050029789730
def w425 : Nat := 54044020174749888
def w426 : Nat := 18445899635894321148
def w427 : Nat := 13245679143948
def w428 : Nat := 13511005043687472
def w429 : Nat := 12297904441321516782
def w430 : Nat := 17361429550272098352
def w431 : Nat := 18374967735588290508
def w432 : Nat := 71777149870080240
def w433 : Nat := 12297917687000660730
def w434 : Nat := 18374967890207113200
def w435 : Nat := 18446744069414584320

def s0_T : Nat := 7668058320836127338
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,32,64]
def s0_QM : List Nat := [1,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w19,w0],[w2,w19],[w10,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2170205185142300190
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16]
def s1_QM : List Nat := [1,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w45,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w45,w1],[w45,w1],[w59,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 11140386617063807642
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16,128]
def s2_QM : List Nat := [1,4,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_1 : List (List Nat) := [[w26,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w19,w1],[w2,w0,w13],[w26,w2,w0],[w26,w2,w1],[w26,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 5 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 5) (nx := s2_x_2) (decHints s2_P 5 [274960]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w2,w40],[w125,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w2,w45,w1],[w9,w2,w1],[w2,w19,w1],[w26,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3]]
def s4_d_1 : List (List Nat) := [[w0,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w45,w1],[w28,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w84,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w21,w2,w0],[w28,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w168],[w53,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w45,w1],[w59,w0,w1],[w21,w0,w1],[w14,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 170576438676554334
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,64,512]
def s8_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,0,4,2,5,6]]
def s8_d_3 : List (List Nat) := [[w28,w2,w13,w3],[w149,w2,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w2,w0,w1,w22,w3],[w28,w2,w0,w1,w3],[w2,w1,w13,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 9 [22586327843]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 15 [5622181313975099872,481]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9774649190564399014
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,2,1],false),(3689348814741910323,3,[0,3,2],false),(18374966859414961920,4,[2,0,1],true),(12297829382473034410,4,[3,1,2],true),(1085102592571150095,4,[3,0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[(2,1,2)]),(2,[(0,1,2)]),(2,[]),(0,[]),(3,[]),(0,[(3,1,2)]),(4,[]),(3,[(1,0,1)]),(4,[(1,0,2)]),(3,[(2,0,1)]),(4,[(2,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,5,7,8,9,10,15],[0,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,32,128,256,512,1024,32768]
def s9_QM : List Nat := [1,8,16,64,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 13 13 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,5,4,6,8,0,2,3,7,14,17,13,15,18,19,9],[11,16,20,21,22,26,27,29,30,31,33,10,12,23,24,25],[28,32]]
def s9_d_3 : List (List Nat) := [[w2,w0,w1,w219],[w297,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w2,w0,w1,w116,w3],[w17,w2,w1,w13,w3],[w17,w2,w1,w31],[w2,w0,w1,w148,w3],[w298,w2,w0,w1,w3],[w59,w2,w1,w13,w3],[w10,w59,w2,w1,w3],[w59,w2,w0,w1,w31],[w59,w2,w1,w31],[w59,w34,w2,w0,w1],[w2,w0,w169,w1,w3],[w28,w2,w0,w1,w61],[w28,w2,w0,w1,w299],[w28,w2,w0,w1,w31],[w28,w34,w2,w0,w1],[w150,w2,w0,w1,w3],[w2,w0,w1,w13,w31],[w34,w2,w0,w1,w13],[w34,w2,w1,w13],[w84,w2,w0,w1,w3],[w10,w34,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 39 [1224985906753504773,16502623945175933670,33556713701921]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 21 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w17,w2,w0,w1,w3],[w59,w2,w0,w1,w3],[w28,w2,w0,w1,w3],[w2,w0,w1,w13,w3],[w10,w2,w0,w1,w3],[w2,w0,w1,w31],[w34,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 21) (nx := s9_x_4) (decHints s9_P 166 [1162526924098253616,482688141296433,3688468029008200499,13849865628111551275,4689586564292096162,4873840564111061811,1175076508404040708,2450310334883496226,13258601977038770434,12736333107861063759,1228370748924803764,11194543365274287649,12748523987872887232,463]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 7 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 7) (nx := s9_x_5) (decHints s9_P 26 [12984494765193270027,90709370571199654]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 9942410836523518458
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[2,0,1],true),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[2,1,3],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[(1,0,1)]),(3,[]),(1,[(1,0,1)]),(2,[]),(0,[]),(0,[(0,1,2)]),(2,[(3,0,1)]),(3,[(3,1,2)]),(1,[(2,0,1)]),(1,[(1,0,2)]),(3,[(1,0,1)]),(3,[(0,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,8,11,15],[0,2,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,256,2048,32768]
def s10_QM : List Nat := [1,4,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 14 14 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[3,5,1,6,2,0,4,9,8,14,18,19,20,15,16,17],[7,21,22,23,10,24,26,27,28,25,11,45,29,30,31,32],[35,36,37,40,41,43,13,33,34,38,39,12,42,44,46,47],[48,49,50,51,52,53]]
def s10_d_3 : List (List Nat) := [[w34,w2,w220,w1],[w2,w0,w300,w3],[w34,w18,w1,w22],[w69,w0,w22,w3],[w34,w2,w1,w151],[w51,w0,w22,w3],[w34,w18,w0,w22],[w34,w18,w22],[w18,w0,w151,w22],[w70,w0,w22,w3],[w34,w70,w22,w3],[w34,w2,w151,w22],[w2,w301,w3],[w34,w18,w70,w1],[w34,w2,w1,w221],[w302,w2,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 12 [92793913492053]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 16 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w34,w2,w45,w1,w3],[w2,w0,w1,w190,w3],[w100,w2,w0,w1,w3],[w2,w0,w220,w1,w3],[w222,w2,w0,w1,w3],[w18,w0,w1,w22,w3],[w2,w0,w22,w13,w3],[w191,w2,w0,w1,w3],[w2,w152,w1,w22,w3],[w34,w2,w1,w22,w3],[w170,w2,w0,w22,w3],[w2,w0,w1,w151,w3],[w223,w2,w0,w1,w3],[w18,w0,w22,w3],[w2,w0,w22,w190,w3],[w191,w2,w0,w22,w3],[w2,w152,w22,w3],[w34,w2,w0,w22,w3],[w34,w2,w22,w3],[w2,w0,w151,w22,w3],[w223,w2,w0,w22,w3],[w14,w2,w152,w3],[w34,w14,w2,w0,w3],[w34,w14,w2,w3],[w2,w0,w303,w1,w3],[w2,w0,w1,w304,w3],[w34,w18,w2,w0,w1],[w34,w18,w2,w1],[w69,w2,w0,w1,w3],[w34,w2,w1,w13,w3],[w2,w0,w1,w221,w3],[w224,w2,w0,w1,w3],[w2,w70,w0,w1,w3],[w2,w0,w1,w225,w3],[w34,w2,w70,w1,w3],[w222,w34,w2,w1,w3],[w34,w2,w1,w225,w3],[w224,w34,w2,w1,w3],[w2,w51,w0,w1,w3],[w2,w0,w305,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 16) (nx := s10_x_3) (decHints s10_P 146 [5405510543831800064,2308985848233046064,13165740685568197642,5072663158577214567,4934454370936337988,8876716596571563419,9839160513072073707,548202574810273947,12949912860136378801,15785921515854247798,1547288612936231089,120540085682]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 40 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w0,w45,w1,w3],[w2,w0,w1,w22,w3],[w2,w0,w22,w3],[w14,w2,w0,w3],[w18,w2,w0,w1,w3],[w2,w0,w1,w13,w3],[w2,w152,w1,w3],[w34,w2,w0,w1,w3],[w34,w2,w1,w3],[w170,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 40) (nx := s10_x_4) (decHints s10_P 224 [4263564221172682752,217072046270719155,13237962953266934539,16193575280725864456,2039484991012012098,992600360235590340,7820982100081238787,269085893074158204,10097633451970333440,1283573186139331010,2509625470695445265,6610207263021732034,737749085222724188,4330089069758698258,1234286815353553516,1249986208417044261,3009216524705368945,1210009298194669093,899615858307890]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 10 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 10) (nx := s10_x_5) (decHints s10_P 28 [145437916446855312,4014590876112194330,35634]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 4389950722111454444
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(0,[]),(1,[(0,0,2)]),(2,[]),(1,[(2,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s11_QM : List Nat := [1,2,16,256,512,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s11_d_2 : List (List Nat) := [[w0,w117,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [4]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w0,w117,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 1 [3]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w2,w152,w0,w1,w3],[w2,w0,w1,w3,w31],[w46,w2,w0,w1,w3],[w34,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [2624495559938]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 20 [2166231558243877376,65116275]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3237011625050123500
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s13_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9852337469565601978
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,2048,32768]
def s14_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 287671815721845758
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s15_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2272]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9477741468577149862
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71776119077928960,4,[2,0,1],true) := mkSlice (w := 16) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (16557098929935,4,[0,3,1],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1095216660735,4,[0,2,1],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (93823560602965,4,[3,2,1],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (225176545447116,4,[3,0,2],true) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (47851476196393130,4,[4,1,2],true) := mkSlice (w := 1) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (6148914691236517205,6,[3,4,1,2],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (14757170082422194176,4,[3,0,2],true) := mkSlice (w := 18) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (281470681808895,7,[0,2,3,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,3,4,2],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (12249977906276641280,4,[4,1,2],true) := mkSlice (w := 9) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (18374966859414961920,5,[4,1,2,0],true) := mkSlice (w := 8) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (1085102592571150095,5,[4,0,3,1],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(71776119077928960,4,[2,0,1],true),(16557098929935,4,[0,3,1],false),(1095216660735,4,[0,2,1],false),(93823560602965,4,[3,2,1],false),(225176545447116,4,[3,0,2],true),(18374686483949813760,4,[1,2,0],true),(47851476196393130,4,[4,1,2],true),(361700864190383365,4,[4,1,3],false),(1229782938247303441,3,[3,4,2],false),(6148914691236517205,6,[3,4,1,2],false),(14757170082422194176,4,[3,0,2],true),(71777214294589695,7,[0,1,2,4],false),(17294086455919964160,3,[4,1,0],true),(4222189076152335,4,[4,0,1],false),(281470681808895,7,[0,2,3,1],false),(14355442858917939,3,[0,4,2],false),(18446462603027742720,6,[3,2,1,0],true),(3689348814741910323,4,[0,3,4,2],false),(12249977906276641280,4,[4,1,2],true),(18374966859414961920,5,[4,1,2,0],true),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,5,[4,0,3,1],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[(1,0,1)]),(5,[(0,0,2)]),(5,[(2,1,2)]),(5,[(0,1,2)]),(6,[(1,0,1),(0,3,2)]),(0,[]),(7,[(1,0,1)]),(4,[(2,0,2),(1,3,1)]),(8,[]),(6,[(1,0,1)]),(5,[(2,1,2),(3,3,0)]),(7,[]),(1,[]),(9,[(1,1,2),(2,4,3)]),(10,[(1,0,1)]),(7,[(2,0,1)]),(5,[(2,0,2)]),(6,[(0,0,2)]),(4,[(2,0,1)]),(6,[(3,0,2),(1,3,1)]),(9,[(2,0,2),(1,1,2)]),(11,[]),(12,[]),(1,[(3,0,1)]),(6,[(2,0,1)]),(5,[]),(13,[(2,0,2)]),(14,[]),(9,[]),(6,[]),(15,[]),(16,[(2,1,3),(3,4,2)]),(17,[]),(16,[]),(18,[]),(13,[(1,0,2)]),(4,[]),(18,[(1,0,1)]),(13,[]),(11,[(0,0,1),(1,1,3)]),(3,[(3,1,2)]),(9,[(1,1,2)]),(6,[(3,0,2)]),(10,[(2,0,1)]),(7,[(1,0,2)]),(10,[]),(14,[(3,1,3),(3,0,3)]),(18,[(2,0,1)]),(3,[(0,1,2)]),(14,[(3,0,3),(1,0,2)]),(9,[(2,0,2)]),(11,[(2,0,2),(1,1,3)]),(9,[(1,0,2)]),(11,[(0,0,1),(1,1,2)]),(11,[(2,1,2),(3,1,3)]),(11,[(0,0,1),(1,4,2)]),(11,[(2,0,2),(3,1,3)]),(11,[(2,0,2),(1,4,3)]),(11,[(2,0,2),(3,4,3)]),(18,[(1,0,1),(0,3,2)]),(4,[(2,0,2)]),(19,[]),(14,[(3,1,3),(2,4,0)]),(16,[(3,1,3)]),(13,[(2,0,2),(1,3,1)]),(14,[(1,0,2),(2,4,1)]),(11,[(2,0,1),(1,1,3)]),(11,[(2,0,1),(3,1,3)]),(14,[(3,2,3),(2,4,0)]),(14,[(3,1,3),(1,0,2)]),(2,[(1,1,2)]),(14,[(1,0,2),(3,4,3)]),(10,[(2,0,2),(1,3,1)]),(4,[(2,0,1),(1,3,2)]),(14,[(3,0,2),(3,1,3)]),(11,[(2,1,2),(2,0,1)]),(20,[]),(2,[(3,1,2)]),(16,[(0,1,3)]),(4,[(1,0,2)]),(21,[]),(14,[(3,0,3),(1,4,1)]),(14,[(1,0,1)]),(11,[(2,0,1)]),(14,[(3,2,3),(1,4,1)]),(14,[(3,0,3)]),(14,[(1,0,1),(0,4,3)]),(11,[(2,0,2)]),(14,[(3,0,3),(1,4,2)]),(11,[(1,1,3)]),(11,[(3,1,3)]),(11,[(1,1,2)]),(11,[(2,1,2)]),(11,[(0,0,1)]),(11,[(2,1,2),(3,4,0)]),(16,[(2,1,3)]),(11,[(1,1,2),(1,1,3)]),(14,[(3,1,3)]),(16,[(1,1,3)]),(14,[(3,1,3),(1,0,1)]),(14,[(1,1,2),(1,4,0)]),(11,[(3,1,3),(1,1,2)]),(11,[(2,0,2),(1,4,1)]),(11,[(1,1,2),(0,4,0)]),(14,[(1,0,2),(3,2,3)]),(14,[(1,0,2),(0,4,3)]),(11,[(2,0,1),(1,4,2)]),(14,[(1,0,2),(1,1,2)]),(14,[(0,1,3),(1,0,2)]),(14,[(1,0,2)]),(14,[(1,0,2),(1,4,1)]),(3,[(1,0,1)]),(14,[(3,0,2)]),(14,[(3,0,2),(0,1,3)]),(7,[(2,0,2)]),(10,[(2,0,2)]),(14,[(3,1,3),(1,4,0)]),(14,[(3,1,3),(1,4,2)]),(14,[(1,1,2),(3,4,3)]),(18,[(3,0,2)]),(18,[(0,0,2)]),(14,[(1,1,2),(2,4,0)]),(14,[(1,1,2),(0,4,3)]),(14,[(3,2,3)]),(14,[(1,1,2)]),(14,[(3,1,3),(2,4,2)]),(14,[(3,2,3),(1,4,0)]),(14,[(0,1,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,5,7,8,9,12,13,15,16,17,18,23,24,25,31],[0,3,4,6,10,11,14,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,32,128,256,512,4096,8192,32768,65536,131072,262144,8388608,16777216,33554432,2147483648]
def s16_QM : List Nat := [1,8,16,64,1024,2048,16384,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 132 132 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[15,40,33,3,65,29,32,84,12,37,16,9,25,38,10,31],[36,42,49,26,4,2,34,1,13,45,80,19,5,28,7,6],[18,22,17,101,96,113,44,20,41,39,8,51,67,86,99,93],[14,95,89,53,82,94,69,11,0,132,102,54,85,116,78,30],[97,73,137,27,133,109,127,134,66,105,91,136,43,83,87,120],[140,35,50,60,100,24,128,135,150,154,176,205,64,143,155,170],[173,175,177,201,202,349,350,400,139,141,148,153,163,165,166,171],[172,174,179,186,189,47,138,144,147,151,156,157,158,159,168,169],[196,70,423,854,145,146,149,161,162,178,181,192,193,194,195,203],[204,46,213,236,239,251,266,286,296,303,317,322,323,352,407,419],[424,88,838,142,152,160,167,182,191,197,199,208,56,59,247,257],[269,279,283,285,300,302,330,346,357,362,402,403,408,420,456,464],[917,164,180,184,185,187,188,198,200,206,55,215,246,254,256,258],[262,268,280,281,282,287,289,292,293,297,305,308,311,319,321,335],[338,345,347,375,376,383,393,399,401,404,405,417,440,461,467,476],[480,183,190,207,210,212,214,57,219,221,235,243,245,248,249,255],[264,265,274,276,277,288,294,299,304,310,318]]
def s16_d_2 : List (List Nat) := [[w11,w35,w30],[w171,w8,w17],[w11,w108,w30],[w11,w94,w79],[w306,w1,w30],[w54,w8,w71],[w8,w307,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 4 [3722300381]) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 7 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w308,w0,w1,w5],[w35,w85,w5,w6],[w10,w118,w5,w6],[w35,w55,w5,w6],[w15,w11,w35,w6],[w35,w0,w30,w5],[w72,w1,w86,w6],[w24,w1,w86,w5],[w24,w1,w85,w5],[w8,w17,w60,w5],[w171,w17,w1,w6],[w10,w8,w24,w5],[w132,w10,w24,w5],[w24,w1,w44,w5],[w24,w226,w16,w1],[w24,w1,w55,w5],[w11,w17,w1,w30],[w309,w0,w1,w5],[w8,w133,w0,w5],[w36,w9,w63,w1],[w10,w24,w1,w227],[w10,w24,w63,w1],[w24,w16,w63,w1],[w42,w228,w16,w1],[w8,w9,w63,w1],[w8,w9,w63],[w70,w0,w1,w30],[w54,w8,w9,w0],[w56,w70,w0,w1],[w87,w109,w1,w5],[w87,w23,w1,w5],[w11,w21,w1,w30],[w20,w1,w30,w5],[w15,w11,w108,w6],[w11,w14,w0,w30],[w11,w14,w1,w30],[w15,w11,w14,w30],[w11,w14,w30],[w11,w94,w64,w4],[w11,w94,w0,w73],[w11,w14,w41,w73],[w15,w11,w14,w79],[w94,w0,w79,w5],[w14,w41,w79,w5],[w38,w0,w1,w30],[w229,w63,w0,w1],[w33,w63,w1,w6],[w171,w8,w2,w0],[w11,w70,w1,w30],[w11,w2,w30,w55],[w15,w11,w230,w2],[w11,w2,w134,w30],[w11,w51,w1,w30],[w11,w172,w1,w30],[w11,w119,w1,w30],[w8,w27,w63,w0],[w54,w231,w0,w1],[w54,w119,w0,w1],[w54,w231,w0,w12],[w54,w119,w0,w12],[w71,w1,w30,w5],[w54,w71,w1,w6],[w54,w8,w38,w0],[w54,w8,w27,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 7) (nx := s16_x_2) (decHints s16_P 47 [13454802729720212939,12915402013831565564,1097964566627602668,2291009231350190028,13902551644396188876,13190985362144621764,3895536]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w38,w0,w12,w30],[w54,w71,w12,w6],[w8,w232,w27,w5],[w8,w27,w310,w6],[w71,w1,w79,w5],[w11,w36,w62,w1],[w8,w36,w62,w0],[w8,w71,w38,w12],[w135,w119,w12,w1],[w8,w135,w38,w12],[w233,w38,w0,w12],[w233,w71,w38,w12],[w135,w119,w12],[w38,w311,w0,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 7) (nx := s16_x_2) (decHints s16_P 15 [1151808784678981597,13681334084194590167,12]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := (s16_d_3_0 ++ s16_d_3_1)
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append s16_l_3_0 s16_l_3_1)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 78 = s16_d_3.length := by decide +kernel
def s16_d_4_0 : List (List Nat) := [[w20,w1,w5,w6],[w153,w0,w1,w5,w312],[w153,w0,w1,w5,w6],[w35,w0,w85,w5,w4],[w10,w11,w35,w5,w4],[w10,w35,w5,w6],[w35,w0,w1,w5,w65],[w35,w16,w1,w5,w6],[w313,w0,w1,w5,w4],[w15,w35,w0,w66,w4],[w154,w35,w0,w5,w4],[w234,w0,w1,w5,w4],[w35,w0,w120,w5,w4],[w35,w0,w1,w5,w173],[w35,w0,w55,w5,w4],[w11,w35,w1,w5,w6],[w15,w11,w35,w0,w4],[w118,w0,w1,w5,w6],[w15,w35,w0,w5,w6],[w8,w35,w0,w5,w6],[w15,w314,w0,w5,w4],[w15,w35,w0,w5,w57],[w10,w118,w2,w3,w6],[w24,w1,w13,w3,w5],[w235,w0,w1,w5,w4],[w72,w16,w1,w13,w4],[w72,w1,w13,w5,w6],[w72,w0,w1,w86,w4],[w315,w0,w1,w5,w4],[w10,w72,w1,w5,w6],[w72,w16,w1,w6],[w136,w16,w1,w5,w4],[w24,w1,w13,w5],[w17,w1,w86,w5,w6],[w17,w1,w85,w5,w6],[w10,w24,w1,w5,w4],[w17,w1,w60,w5,w6],[w10,w24,w1,w5,w6],[w10,w24,w1,w5],[w10,w8,w17,w5,w6],[w17,w1,w44,w5,w6],[w24,w16,w1,w5],[w15,w192,w0,w1,w4],[w17,w1,w55,w5,w6],[w11,w24,w1,w5],[w15,w11,w17,w1,w6],[w8,w118,w0,w5,w4],[w24,w0,w12,w5],[w8,w24,w0,w1,w5],[w8,w24,w0,w5],[w24,w0,w1,w193,w5],[w132,w24,w0,w1,w5],[w316,w24,w0,w1,w5],[w24,w226,w0,w1,w5],[w15,w24,w0,w1,w5],[w17,w0,w1,w30,w5],[w8,w118,w0,w5,w6],[w15,w49,w0,w1,w5],[w7,w236,w0,w1,w5],[w56,w17,w0,w1,w5],[w153,w0,w1,w5,w57],[w15,w17,w1,w79,w5],[w317,w0,w1,w5,w4],[w8,w17,w2,w60,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 78) (nx := s16_x_3) (decHints s16_P 136 [18221239037334359480,1097694723726096528,2291701080928493196,17802592695756005120,17562929881261922305,17906560371218137011,18282661561120037842,13290090600519544913,2270861531966321596,3441029594701099957,14450168449244680066,9843694495199904241,1016752740501499853,17561718781678158651,11888446583630240546,3404394830372985679,17056199669609906431,60929264432]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w132,w10,w24,w2,w3],[w8,w24,w27,w0,w3],[w318,w2,w0,w1,w101],[w133,w0,w1,w5,w6],[w133,w0,w1,w5],[w8,w137,w0,w5,w6],[w8,w2,w133,w0,w3],[w49,w0,w1,w32,w5],[w24,w0,w1,w32,w5],[w8,w2,w0,w174,w3],[w8,w2,w0,w194,w3],[w95,w40,w0,w5,w4],[w95,w40,w0,w5,w47],[w40,w0,w44,w5,w4],[w40,w0,w1,w5,w65],[w40,w16,w1,w5,w6],[w319,w0,w1,w5,w4],[w40,w0,w55,w5,w4],[w11,w40,w1,w5,w6],[w138,w0,w1,w5,w6],[w8,w40,w0,w5,w6],[w320,w9,w0,w1,w47],[w39,w237,w0,w1,w4],[w9,w24,w1,w13,w5],[w7,w9,w1,w86,w5],[w7,w9,w1,w85,w5],[w10,w9,w63,w1,w4],[w7,w36,w9,w1,w5],[w10,w7,w24,w1,w5],[w10,w7,w9,w1,w227],[w10,w7,w9,w63,w1],[w7,w9,w1,w44,w5],[w9,w16,w63,w1,w4],[w7,w24,w16,w1,w5],[w7,w9,w16,w63,w1],[w81,w9,w1,w44,w5],[w42,w81,w9,w16,w1],[w81,w24,w16,w1,w5],[w81,w9,w16,w63,w1],[w321,w9,w16,w1,w4],[w228,w16,w1,w5,w4],[w9,w16,w322,w1,w4],[w42,w195,w9,w16,w1],[w7,w9,w1,w55,w5],[w8,w7,w9,w1,w5],[w8,w138,w0,w5,w4],[w8,w7,w9,w5],[w9,w49,w0,w12,w5],[w8,w9,w49,w0,w5],[w49,w0,w12,w5],[w8,w49,w0,w1,w5],[w8,w49,w0,w5],[w109,w0,w1,w5,w6],[w9,w0,w1,w30,w5],[w54,w9,w0,w1,w6],[w8,w9,w0,w12,w5],[w54,w9,w0,w12,w6],[w8,w138,w0,w5,w6],[w56,w9,w0,w1,w5],[w7,w109,w0,w1,w5],[w109,w0,w1,w5,w57],[w109,w0,w1,w73,w5],[w109,w0,w1,w5,w323],[w109,w324,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 78) (nx := s16_x_3) (decHints s16_P 105 [13317693566709632063,4291120980214986205,6644251816264709043,10878923854235802523,17574164745759539263,2297383116723952387,16284487508217363662,15272602786516381532,1052571398138754035,13171262753751453644,12951542443811063497,1509613782949087664,5695968257827294988,18045813433532920754,52877915060]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w15,w87,w9,w1,w5],[w87,w9,w1,w5],[w8,w7,w9,w27,w3],[w8,w27,w49,w0,w3],[w2,w0,w174,w96,w6],[w9,w38,w0,w12,w6],[w8,w23,w0,w5,w4],[w97,w0,w1,w5,w102],[w11,w23,w1,w5,w102],[w23,w0,w155,w5,w102],[w8,w23,w0,w5,w102],[w97,w175,w0,w1,w5],[w11,w23,w175,w1,w5],[w103,w23,w1,w5,w4],[w7,w23,w1,w5,w66],[w7,w23,w97,w1,w5],[w97,w0,w1,w5,w6],[w7,w97,w0,w1,w5],[w97,w0,w1,w88,w4],[w15,w97,w0,w1,w4],[w23,w16,w1,w4,w89],[w42,w23,w16,w1,w4],[w11,w23,w1,w5,w6],[w11,w7,w23,w1,w5],[w11,w237,w1,w5,w4],[w23,w0,w12,w5,w6],[w8,w23,w0,w5,w6],[w196,w23,w1,w5,w4],[w23,w64,w1,w5,w4],[w23,w0,w1,w5,w57],[w325,w0,w1,w5,w4],[w156,w23,w1,w5,w4],[w23,w157,w1,w5,w4],[w23,w0,w126,w5,w4],[w238,w0,w1,w5,w4],[w11,w197,w1,w5,w4],[w127,w0,w1,w5,w6],[w42,w21,w0,w44,w4],[w7,w239,w0,w1,w5],[w11,w97,w1,w5,w6],[w15,w11,w21,w1,w6],[w11,w94,w0,w1,w4],[w139,w121,w0,w5,w6],[w121,w0,w12,w5],[w21,w0,w1,w30,w5],[w87,w21,w0,w1,w5],[w326,w0,w1,w5,w4],[w8,w7,w2,w128,w3],[w8,w27,w0,w176,w3],[w56,w2,w0,w1,w61],[w110,w69,w0,w1,w3],[w27,w0,w1,w43,w3],[w8,w27,w0,w43,w3],[w70,w0,w1,w43,w3],[w51,w0,w1,w43,w3],[w110,w70,w0,w1,w3],[w110,w51,w0,w1,w3],[w20,w53,w1,w5,w6],[w77,w53,w1,w5,w6],[w8,w14,w53,w5,w6],[w20,w77,w1,w5,w6],[w8,w14,w20,w5,w6],[w20,w1,w13,w5,w6],[w8,w20,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 78) (nx := s16_x_3) (decHints s16_P 59 [13191288621817003087,11669894314207529401,12736401981554000776,15817709737187687612,14108853784159301951,13888343773009916851,14644401741349206912,23820]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w177,w0,w1,w5,w82],[w11,w20,w1,w5,w82],[w20,w0,w240,w5,w82],[w8,w20,w0,w5,w82],[w177,w178,w0,w1,w5],[w11,w178,w20,w1,w5],[w8,w20,w2,w5,w6],[w177,w20,w1,w5,w6],[w20,w1,w5,w65],[w42,w20,w16,w1,w4],[w11,w20,w1,w5,w6],[w11,w7,w20,w1,w5],[w15,w11,w20,w1,w4],[w20,w0,w12,w5,w6],[w8,w20,w0,w5,w6],[w15,w20,w1,w5,w6],[w20,w12,w5,w6],[w8,w20,w1,w5,w6],[w8,w20,w5,w6],[w20,w64,w1,w5,w4],[w20,w0,w1,w5,w57],[w8,w18,w20,w2,w6],[w11,w14,w16,w1,w6],[w11,w108,w1,w5,w6],[w15,w11,w108,w0,w4],[w108,w0,w1,w5,w6],[w108,w1,w5,w6],[w7,w108,w0,w1,w5],[w15,w11,w14,w0,w6],[w15,w11,w14,w1,w6],[w15,w11,w14,w6],[w15,w11,w7,w14,w0],[w15,w11,w94,w0,w4],[w15,w11,w14,w64,w4],[w15,w11,w14,w41,w4],[w15,w11,w14,w0,w57],[w15,w11,w14,w0,w73],[w77,w0,w12,w5],[w14,w0,w1,w30,w5],[w15,w14,w0,w30,w5],[w14,w0,w30,w5],[w14,w241,w0,w5,w6],[w15,w56,w14,w0,w5],[w15,w7,w94,w0,w5],[w87,w14,w0,w1,w5],[w94,w0,w64,w5,w4],[w94,w0,w73,w5],[w14,w41,w0,w73,w5],[w15,w87,w14,w0,w5],[w15,w14,w0,w79,w5],[w327,w0,w1,w5,w4],[w2,w83,w1,w79,w3],[w56,w2,w0,w1,w31],[w242,w2,w0,w1,w5],[w7,w104,w63,w0,w1],[w51,w0,w1,w30,w3],[w18,w2,w0,w1,w30],[w34,w2,w0,w1,w30],[w122,w2,w0,w1,w30],[w7,w229,w0,w1,w5],[w7,w140,w63,w0,w1],[w56,w18,w0,w1,w5],[w56,w51,w0,w1,w3],[w56,w243,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 78) (nx := s16_x_3) (decHints s16_P 123 [15409216534188232120,7563193800944835461,18184706520364375517,1066048940811209724,4549752918719278685,13102608410396384130,14181188487985509373,15842295646415238388,14136584017896528716,6049530341856400372,13899151632336401711,18229503613383698676,4968810965526920268,10073254928550185931,7202732873428026431,1510356642946139695,374458220319]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w56,w2,w0,w1,w328],[w56,w18,w2,w0,w1],[w34,w56,w2,w0,w1],[w87,w2,w41,w1,w3],[w2,w41,w1,w79,w3],[w11,w39,w2,w1,w6],[w39,w2,w0,w126,w4],[w39,w62,w0,w1,w6],[w39,w29,w0,w1,w4],[w8,w39,w2,w0,w4],[w39,w29,w0,w1,w6],[w8,w39,w2,w0,w6],[w52,w244,w0,w5,w4],[w11,w36,w2,w1,w5],[w36,w29,w0,w1,w5],[w36,w245,w0,w1,w5],[w33,w0,w141,w5,w25],[w246,w33,w0,w1,w4],[w246,w33,w0,w1,w105],[w7,w33,w1,w5,w6],[w33,w0,w12,w5,w6],[w8,w33,w0,w5,w6],[w33,w63,w0,w1,w4],[w7,w33,w63,w0,w1],[w247,w2,w16,w1,w4],[w10,w7,w29,w1,w5],[w29,w0,w1,w60,w5],[w8,w2,w0,w60,w5],[w171,w2,w0,w1,w6],[w10,w29,w0,w12,w5],[w2,w83,w1,w79,w5],[w11,w2,w1,w44,w6],[w11,w142,w2,w1],[w142,w2,w16,w63,w1],[w56,w2,w0,w1,w66],[w329,w2,w0,w1,w5],[w11,w7,w2,w1,w120],[w198,w0,w55,w5,w4],[w15,w70,w0,w55,w4],[w11,w198,w1,w5,w6],[w15,w11,w70,w1,w6],[w15,w11,w2,w55,w6],[w11,w230,w2,w1,w5],[w15,w11,w2,w134,w6],[w11,w2,w0,w1,w30],[w15,w11,w51,w1,w6],[w15,w11,w2,w1,w30],[w11,w2,w1,w30],[w11,w56,w2,w0,w1],[w11,w51,w41,w1,w4],[w11,w2,w41,w1,w73],[w15,w11,w2,w1,w79],[w8,w7,w27,w0,w5],[w29,w0,w12,w111,w5],[w54,w29,w0,w1],[w29,w0,w12,w43,w5],[w54,w29,w0,w12],[w51,w0,w1,w30,w5],[w15,w71,w1,w5,w6],[w172,w0,w1,w30,w5],[w119,w0,w1,w30,w5],[w54,w2,w0,w1,w30],[w54,w38,w0,w1,w6],[w54,w8,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 78) (nx := s16_x_3) (decHints s16_P 128 [809463808526236271,17712872556593394635,4603506443236093156,6354794266032011959,3194139744068733365,15849571953458010924,3392613976669682799,4578187990342054911,13831960934919393105,10323652704244339702,13066056094220387321,18126930951718001884,6185403542182516115,6907827988237122619,4607733000851485888,17344932263843066040,2735182919154884593,40621325901627]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w8,w27,w0,w12,w5],[w27,w0,w12,w5],[w54,w38,w0,w12,w6],[w54,w2,w0,w12,w30],[w8,w20,w27,w5,w6],[w8,w248,w27,w5,w6],[w56,w51,w0,w1,w5],[w56,w243,w0,w1,w5],[w71,w64,w1,w5,w4],[w71,w0,w1,w5,w57],[w87,w51,w0,w1,w5],[w71,w0,w1,w73,w5],[w51,w0,w1,w79,w5],[w87,w2,w41,w1,w5],[w2,w41,w1,w79,w5],[w156,w2,w41,w1,w4],[w8,w2,w0,w123,w4],[w8,w2,w0,w123,w6],[w2,w0,w1,w330,w6],[w8,w18,w2,w0,w60],[w8,w36,w2,w0,w67],[w199,w62,w0,w1,w4],[w62,w0,w1,w331,w4],[w11,w62,w19,w1,w6],[w52,w62,w0,w4],[w36,w62,w0,w1,w6],[w36,w62,w0,w1],[w8,w62,w19,w0,w6],[w8,w106,w36,w2,w0],[w10,w38,w0,w12,w6],[w71,w38,w0,w12,w4],[w249,w38,w0,w12,w4],[w29,w38,w0,w12],[w71,w38,w12,w1,w6],[w135,w38,w12,w1,w6],[w15,w38,w0,w12,w6],[w119,w38,w0,w12,w1],[w8,w38,w0,w12],[w71,w2,w38,w12,w6],[w135,w2,w38,w12,w6],[w71,w38,w0,w12,w6],[w71,w38,w12,w6],[w135,w38,w12,w6],[w249,w38,w0,w12,w6],[w119,w38,w0,w12],[w250,w0,w1,w3,w6],[w8,w250,w0,w3,w6],[w8,w232,w2,w27,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 78) (nx := s16_x_3) (decHints s16_P 159 [16407955739038146363,6905986832739120320,18215076655221003506,8146446430316228445,3402206596919000463,840915851526864054,4299754206856690635,13344034010191333679,15914789456415724284,14100964771116400093,1584622067016512432,17343414211362185181,14501403835091635028,3406393334846174415,15995903225427784624,15986895625699392715,17140259680758267100,18215896994080489409,9209294975757175757,13817554791666877168,5500302248997011632,10364740700054818556,12]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ (s16_d_4_3 ++ (s16_d_4_4 ++ s16_d_4_5)))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append s16_l_4_3 (LevelN_append s16_l_4_4 s16_l_4_5)))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 368 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w2,w0,w1,w32,w3,w6],[w9,w0,w1,w5,w6],[w8,w2,w0,w116,w3,w6],[w132,w2,w0,w1,w3,w6],[w20,w0,w1,w5,w4],[w20,w2,w1,w3,w6],[w153,w0,w1,w5,w4],[w10,w35,w0,w5,w4],[w35,w16,w0,w1,w5,w4],[w35,w0,w1,w5,w66,w4],[w90,w35,w0,w1,w5,w4],[w11,w35,w0,w1,w5,w4],[w35,w0,w1,w5,w6],[w15,w35,w0,w5,w4],[w10,w35,w2,w3,w6],[w118,w2,w0,w1,w3,w6],[w8,w35,w2,w0,w3,w6],[w179,w0,w1,w332,w3,w4],[w136,w0,w1,w3,w5,w4],[w17,w1,w13,w3,w5,w6],[w17,w0,w1,w68,w5,w4],[w17,w0,w1,w5,w91],[w24,w0,w1,w3,w5],[w49,w0,w1,w3,w5],[w7,w17,w0,w1,w5,w37],[w129,w17,w0,w1,w5,w4],[w72,w0,w1,w333,w5,w4],[w334,w72,w0,w1,w5,w4],[w72,w0,w1,w13,w5,w4],[w10,w72,w0,w1,w5,w4],[w72,w16,w0,w1,w5,w4],[w72,w16,w0,w1,w4],[w90,w72,w0,w1,w4],[w72,w0,w1,w5,w6],[w7,w72,w0,w1,w5],[w15,w72,w0,w1,w5,w4],[w136,w0,w1,w5,w4],[w17,w16,w1,w13,w5,w4],[w17,w1,w13,w5,w6],[w17,w0,w1,w86,w5,w4],[w17,w0,w1,w85,w5,w4],[w17,w0,w1,w5,w25],[w10,w11,w17,w1,w5,w4],[w10,w17,w1,w5,w4,w6],[w10,w17,w1,w5,w6],[w17,w0,w1,w44,w5,w4],[w17,w0,w1,w5,w65],[w17,w16,w1,w5,w6],[w192,w0,w1,w5,w4],[w15,w17,w0,w1,w66,w4],[w154,w17,w0,w1,w5,w4],[w17,w0,w1,w120,w5,w4],[w17,w0,w1,w5,w173],[w17,w0,w1,w55,w5,w4],[w11,w17,w1,w5,w6],[w11,w17,w0,w1,w88,w4],[w15,w11,w17,w0,w1,w4],[w8,w17,w0,w1,w5,w4],[w8,w17,w0,w5,w4],[w24,w0,w1,w5,w6],[w24,w0,w1,w5],[w15,w17,w0,w1,w5,w6],[w17,w0,w12,w5,w6],[w8,w17,w0,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 612 [4159130540260440115,16689741663156659,10294305304439431782,2477536736041470632,13906232589968932966,13976921481323151563,9831635853787005064,14831189456236585499,17303665874173907440,14780995328326037699,15581112821987143711,4290610188059390782,4265986356426109880,38290973003070751,15131865924724633663,18138495928369876683,2281884630705145968,2519406869038907302,3110729688289913643,12911558152022702899,14677724985434880907,1277768543260881345,4680326552507702459,2787731588136464191,2029556775230173263,2027237493203292035,17422316237557498470,13670819777843726548,17422935143075590602,3682973966203113236,14608185367639301660,16573301331180335296,4543739584131282609,5709327438049969393,4583322502842397617,13975302021674383794,9836363219172802342,14628238880673641244,9840040282730986675,17561936508015081531,17560712820302346352,14462176092824713283,3425131794711387265,6049793474118491277,13836788836401159304,7201989299253305958,17517987836060381133,9894269989692391302,13127753928704927874,11669733223565300217,14924679172000763199,17495642060644709105,17563120147122040818,2048183163294632932,16941447350543227676,17992779682943316792,14357225177666559044,9358989439339655617,10320961702991704860,17899831290219315656,17436169864132180802,11206012470271155259,4283759148572249884,13204303672672926619,12948343437295469491,16426813136300990915,254543509391]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w8,w17,w0,w5,w6],[w49,w0,w1,w5],[w7,w17,w0,w1,w5,w88],[w15,w7,w17,w0,w1,w5],[w236,w0,w1,w5,w4],[w15,w153,w0,w1,w5,w4],[w15,w17,w0,w1,w5,w57],[w17,w0,w1,w5,w57],[w15,w17,w0,w1,w73,w5],[w15,w17,w0,w1,w4,w89],[w42,w15,w17,w0,w1,w4],[w335,w0,w1,w5,w4],[w200,w17,w0,w1,w5,w4],[w17,w0,w1,w126,w5,w4],[w24,w2,w1,w13,w3],[w336,w2,w0,w1,w3],[w17,w2,w1,w60,w3,w6],[w10,w24,w2,w1,w3,w6],[w10,w24,w2,w1,w3],[w10,w8,w17,w2,w3,w6],[w234,w2,w0,w1,w3,w4],[w337,w2,w0,w1,w3],[w8,w118,w2,w0,w3,w4],[w8,w17,w27,w0,w3,w4],[w2,w0,w1,w193,w3,w6],[w24,w2,w0,w12,w3],[w8,w24,w2,w0,w1,w3],[w8,w24,w2,w0,w3],[w24,w2,w0,w1,w193,w3],[w132,w24,w2,w0,w1,w3],[w74,w17,w2,w0,w12,w3],[w17,w27,w0,w1,w3,w6],[w8,w118,w2,w0,w3,w6],[w132,w8,w2,w0,w3,w6],[w8,w17,w27,w0,w3,w6],[w235,w2,w0,w1,w3,w4],[w338,w2,w0,w1,w3],[w180,w7,w2,w0,w1,w3],[w180,w7,w2,w0,w1,w101],[w179,w0,w1,w32,w3,w4],[w137,w0,w1,w5,w6],[w2,w133,w0,w1,w3,w6],[w2,w133,w0,w1,w3],[w8,w137,w2,w0,w3,w6],[w2,w0,w155,w32,w3,w47],[w95,w2,w0,w32,w3,w47],[w9,w0,w1,w32,w5,w6],[w7,w9,w0,w1,w32,w5],[w2,w49,w0,w1,w32,w3],[w24,w2,w0,w1,w32,w3],[w2,w0,w1,w32,w5,w6],[w7,w2,w0,w1,w32,w5],[w18,w2,w0,w1,w32,w6],[w7,w18,w2,w0,w1,w32],[w339,w2,w0,w32,w3,w4],[w2,w0,w1,w32,w3,w143],[w2,w0,w12,w32,w3,w6],[w8,w2,w0,w32,w3,w6],[w2,w0,w1,w174,w3,w6],[w2,w0,w1,w194,w3,w6],[w2,w0,w1,w194,w3],[w98,w2,w0,w12,w3,w6],[w98,w8,w2,w0,w3,w6],[w251,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 349 [8943088498097245071,13965467953259113627,903456327267895729,13348401955498330552,14669336465510464509,6847196000172500514,7345440522130885808,1004797266278206300,1584336623420251139,7349912850548962251,14637292744748679619,17559836623149773254,8897729350358961970,3887538708228361035,12281865601508055739,13512293373982104411,2297384875926783023,9562469908410745847,11032008438566941080,4547525370594016059,6571529272175079879,9000156317741054202,17370825315992016671,2150400443222359153,15351457173568932975,17560428695749965085,13241622737432214241,1846264268122801075,4363771111678220417,831102403537830669,13598860475897411595,9885305849632490227,17955751335446810555,13342943243297404257,17553765557801972659,11185168215899987781,10714115809829653724,885884802071170828,3236101090118480095,142914744]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w40,w0,w1,w5,w4,w47],[w95,w2,w40,w0,w3,w4],[w40,w0,w1,w5,w47],[w95,w2,w40,w0,w3,w47],[w9,w40,w0,w1,w5,w6],[w7,w9,w40,w0,w1,w5],[w10,w40,w0,w5,w4],[w40,w16,w0,w1,w5,w4],[w11,w40,w0,w1,w5,w4],[w40,w0,w1,w5,w6],[w138,w2,w0,w1,w3,w6],[w8,w2,w40,w0,w3,w6],[w7,w2,w0,w1,w120,w3],[w181,w2,w0,w1,w3,w4],[w142,w2,w0,w1,w3],[w95,w9,w0,w1,w5,w4],[w9,w0,w155,w1,w5,w47],[w95,w9,w0,w1,w5,w47],[w340,w2,w0,w1,w3],[w7,w9,w2,w1,w13,w5],[w8,w9,w2,w0,w5,w4],[w9,w2,w0,w12,w5,w6],[w8,w9,w2,w0,w5,w6],[w7,w9,w1,w13,w3,w5],[w39,w9,w0,w1,w5,w4],[w39,w9,w0,w1,w4],[w9,w0,w1,w5,w107],[w11,w9,w19,w1,w5,w4],[w9,w16,w1,w13,w5,w4],[w7,w9,w1,w13,w5],[w9,w0,w1,w86,w5,w4],[w9,w0,w1,w85,w5,w4],[w9,w0,w1,w5,w25],[w10,w26,w9,w5,w4],[w10,w11,w9,w1,w5,w4],[w10,w7,w9,w1,w5,w4],[w10,w7,w9,w1,w5],[w9,w136,w0,w1,w5,w4],[w9,w0,w83,w1,w5,w4],[w26,w9,w16,w1,w5,w4],[w9,w0,w1,w44,w5,w4],[w9,w0,w1,w5,w65],[w11,w9,w16,w1,w4],[w9,w16,w1,w5,w6],[w7,w9,w16,w1,w5,w4],[w7,w9,w16,w1,w5],[w9,w16,w1,w44,w5,w4],[w130,w9,w16,w1,w5,w4],[w9,w16,w1,w5,w65],[w81,w9,w16,w1,w5,w4],[w81,w9,w16,w1,w5],[w9,w16,w141,w1,w5,w4],[w195,w9,w16,w1,w5,w4],[w42,w9,w16,w1,w4],[w9,w0,w1,w55,w5,w4],[w11,w9,w1,w5,w6],[w11,w7,w9,w1,w5],[w15,w11,w9,w0,w1,w4],[w11,w192,w1,w5,w4],[w11,w9,w1,w55,w5,w4],[w11,w9,w134,w1,w5,w4],[w9,w0,w12,w5,w4],[w8,w9,w0,w1,w5,w4],[w8,w9,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 451 [15212640815501013043,572997431398115464,9816079738576863359,2093602656718299136,774404791048313840,13296933682579179359,17568787921747835123,15050813607972113595,10221637395442343832,241884155901949109,11316967572998622194,12915066213377766029,14972696008084670896,2413669980806301643,2198284979947931314,6666273271286510048,13383782866625343544,17429145966481497081,124338070018890560,2310095701381067419,9475767901929139192,9223519138239187036,4158441003895425032,9924173058192142172,13801765406698885343,16112642803779898878,16105092754690666976,2789612424808221232,17303340899865156763,836535419847701031,6645208345127127051,9448132183990608539,9304175114305998328,2061411742315559116,9646955654598757874,9454991716840686895,17861521981250080248,14251021756799025683,16203719240296821281,14469089592774364664,9791071365979049458,2909133004871772600,1004917210220465650,6669283447353285454,17481755427828850911,13546187434946665621,13357443804657589211,2349643094066575497,16184631507375236671,65791244097730225,1007887915144666142,14534748437030607631,16842558488917881291,397740543474]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w9,w49,w0,w1,w5,w6],[w9,w49,w0,w1,w5],[w49,w0,w1,w5,w6],[w9,w0,w78,w1,w5,w6],[w15,w9,w0,w1,w5,w6],[w9,w0,w12,w1,w5,w6],[w9,w0,w12,w5,w6],[w8,w9,w0,w1,w5,w6],[w8,w9,w0,w5,w6],[w9,w24,w0,w1,w5],[w7,w9,w0,w78,w1,w5],[w15,w7,w9,w0,w1,w5],[w15,w109,w0,w1,w5,w4],[w109,w0,w1,w5,w4],[w15,w9,w0,w1,w5,w57],[w9,w0,w1,w5,w57],[w15,w9,w0,w1,w73,w5],[w42,w15,w9,w0,w1,w4],[w9,w252,w0,w1,w5,w4],[w9,w201,w0,w1,w5,w4],[w9,w158,w1,w5,w4],[w9,w159,w1,w5,w4],[w9,w0,w1,w126,w5,w4],[w75,w7,w9,w1,w13,w3],[w7,w9,w18,w2,w1,w13],[w8,w9,w18,w2,w0,w4],[w9,w18,w2,w0,w12,w6],[w8,w9,w18,w2,w0,w6],[w9,w24,w2,w1,w13,w3],[w8,w138,w2,w0,w3,w4],[w8,w9,w27,w0,w3,w4],[w8,w9,w92,w0,w3,w4],[w9,w2,w49,w0,w12,w3],[w8,w9,w2,w49,w0,w3],[w2,w0,w1,w341,w3,w6],[w2,w49,w0,w12,w3],[w8,w2,w49,w0,w1,w3],[w8,w2,w49,w0,w3],[w8,w9,w2,w0,w12,w3],[w2,w0,w12,w174,w3,w6],[w9,w0,w12,w182,w3,w6],[w183,w9,w0,w12,w3,w6],[w9,w2,w0,w12,w96,w6],[w122,w9,w2,w0,w12,w6],[w8,w138,w2,w0,w3,w6],[w342,w8,w2,w0,w3,w6],[w8,w9,w27,w0,w3,w6],[w8,w9,w92,w0,w3,w6],[w23,w0,w1,w13,w5,w4],[w23,w0,w1,w5,w4,w102],[w8,w23,w2,w0,w3,w4],[w23,w0,w1,w5,w102],[w23,w2,w0,w155,w3,w102],[w8,w23,w2,w0,w3,w102],[w23,w175,w0,w1,w5],[w11,w23,w1,w3,w5,w4],[w7,w23,w1,w3,w5],[w23,w0,w1,w5,w4,w58],[w253,w0,w1,w5,w4],[w23,w0,w1,w5,w66,w4],[w23,w97,w0,w1,w5,w4],[w97,w0,w1,w5,w4],[w23,w16,w1,w5,w4],[w11,w23,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 467 [5696473876461630259,13302367522024600376,4267216987108554813,12737087654109164339,4033450237956398329,14919365274881465292,12936941743073368962,13429645088467764147,11172569417319166403,14919859046033703375,9437304000475675231,11957321851672776927,14396242603248840927,14087148923276800177,16400926970469214652,16946062194880372609,912888411933373240,4583406909858117787,459446273664254456,17496240667414011678,15208079135904571980,849996277519483359,13381819351093435403,5840593119411566025,6641883395531005788,14743479421555835488,7710275379507760795,12883561619929991275,14535016751201237433,13770822093946597579,14755374688688271773,16109924583281203483,14703703362922681584,1004514688853131727,15784004276163269955,10591277759552659363,11226562924790947354,6890560189467708361,2071868724753685754,18216146568182022604,1936281734889802860,8078879371408109749,3732076766887134623,9456070416916218723,11494233206117234747,9214397777838291078,901621021962793381,17873804934809394680,13514097684284375325,16105904931076885435,1117369588573045009,9834999635633970816,17870554832561701343,14955594441331978525,9231964060937952761,17843036908680085512,131914006626185]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w11,w23,w1,w5,w4],[w23,w0,w1,w5,w4,w6],[w23,w0,w1,w5,w6],[w7,w23,w0,w1,w5],[w7,w23,w1,w5],[w23,w0,w1,w5,w88,w4],[w15,w23,w0,w1,w5,w4],[w23,w0,w1,w5,w4,w89],[w42,w23,w0,w1,w5,w4],[w23,w2,w0,w12,w3,w6],[w8,w23,w2,w0,w3,w6],[w103,w23,w2,w1,w3,w4],[w14,w0,w1,w5,w6],[w2,w0,w1,w13,w124,w6],[w254,w0,w1,w3,w6],[w21,w0,w22,w13,w3,w6],[w255,w0,w1,w5,w4],[w7,w21,w0,w1,w5,w31],[w256,w0,w1,w5,w4],[w21,w0,w1,w5,w91],[w103,w21,w0,w1,w5,w4],[w253,w112,w0,w1,w5,w4],[w112,w0,w343,w1,w5,w4],[w344,w112,w0,w1,w5,w4],[w112,w197,w0,w1,w5,w4],[w197,w0,w1,w5,w4],[w112,w16,w0,w1,w5,w4],[w11,w112,w0,w1,w5,w4],[w112,w0,w1,w5,w6],[w7,w112,w0,w1,w5],[w127,w0,w1,w5,w4],[w21,w0,w1,w13,w5,w6],[w202,w0,w1,w5,w4],[w21,w0,w1,w5,w25],[w21,w0,w44,w5,w4],[w21,w0,w1,w5,w65],[w21,w16,w1,w5,w6],[w21,w16,w0,w1,w4,w89],[w42,w21,w16,w0,w1,w4],[w239,w0,w1,w5,w4],[w7,w21,w0,w1,w5,w66],[w345,w0,w1,w5,w4],[w21,w0,w1,w5,w173],[w11,w97,w0,w1,w5,w4],[w11,w21,w0,w1,w5,w6],[w11,w21,w1,w5,w6],[w11,w7,w21,w0,w1,w5],[w11,w21,w0,w1,w88,w4],[w15,w11,w21,w0,w1,w4],[w121,w0,w1,w5,w4],[w8,w21,w0,w5,w4],[w121,w0,w1,w5,w6],[w15,w21,w0,w1,w5,w6],[w21,w0,w12,w5,w6],[w8,w21,w0,w1,w5,w6],[w8,w21,w0,w5,w6],[w94,w0,w1,w5,w4],[w196,w21,w0,w1,w5,w4],[w21,w0,w64,w1,w5,w4],[w21,w0,w1,w5,w57],[w346,w0,w1,w5,w4],[w156,w21,w0,w1,w5,w4],[w21,w0,w157,w1,w5,w4],[w21,w0,w126,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 535 [11471662209826558431,9456256309939740150,11094683116718848059,4052879284120318771,9279890824949188638,13294132089495455695,878516355399683212,12391761155931704523,13400650847373401984,4007959705506506739,11460992053042879992,17957730091069340216,12336464954209603869,15797277137302207243,3110692119530130491,13141505575537020603,3522580354103673522,1233409220674106307,4336547784941407036,9737309646814709891,16106627310308525704,16412015045585913633,16947946738620281649,16576637744506964019,14687919231849774001,13258750712232107835,4265906691377933960,17920360078275807371,9454120205182077161,9495989607801084808,9940355016833314364,17564643690564275871,38458846427980317,14065342528541434470,17549679813960689843,3713395999952707489,4366224324409940955,1287896998992269086,2773971339899444726,12953408317391530367,14067871115665751102,14678916430787557555,9167230474039070347,14106175373749502906,16412170783309902643,17562208804189487280,6862375579781315463,16411367403310793678,14101816913952031936,1025918214577374711,16078003915762851976,14018300464357166369,14009237450345851891,14464639223948364595,10030427203877534195,2531549873046675234,12912878076058967868,14644733794642024956]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w127,w2,w0,w1,w3,w6],[w139,w121,w2,w0,w3,w6],[w121,w2,w0,w12,w3],[w2,w238,w0,w1,w3,w4],[w8,w14,w0,w22,w3,w6],[w8,w2,w0,w22,w5,w6],[w8,w18,w2,w0,w22,w4],[w8,w18,w2,w0,w22,w6],[w7,w2,w0,w1,w257],[w8,w2,w128,w0,w3,w4],[w251,w2,w0,w1,w3,w6],[w8,w2,w128,w0,w3,w6],[w76,w2,w0,w12,w3],[w8,w27,w0,w22,w3,w6],[w8,w92,w0,w22,w3,w6],[w8,w2,w0,w176,w3],[w95,w2,w48,w0,w3,w4],[w2,w48,w1,w13,w3,w143],[w2,w48,w0,w12,w3,w143],[w95,w2,w48,w0,w3,w143],[w258,w2,w48,w1,w13,w3],[w2,w48,w1,w13,w3,w6],[w7,w2,w48,w1,w13,w3],[w8,w2,w48,w0,w3,w4],[w2,w48,w0,w12,w3,w6],[w8,w2,w48,w0,w3,w6],[w14,w0,w1,w61,w6],[w2,w0,w1,w13,w61,w6],[w7,w2,w0,w1,w13,w61],[w203,w7,w2,w0,w1,w61],[w15,w203,w2,w0,w1,w4],[w15,w7,w2,w0,w1,w61],[w2,w0,w64,w1,w61,w4],[w28,w69,w0,w1,w3,w6],[w28,w7,w69,w0,w1,w3],[w2,w0,w1,w43,w13,w3],[w110,w2,w0,w1,w13,w3],[w2,w0,w1,w347,w3],[w2,w0,w1,w43,w3,w31],[w110,w2,w0,w1,w3,w31],[w2,w0,w1,w348,w3],[w76,w2,w0,w43,w3,w4],[w76,w2,w0,w43,w3,w6],[w2,w0,w12,w43,w3],[w8,w2,w0,w1,w43,w3],[w8,w2,w0,w43,w3],[w2,w0,w1,w43,w349,w3],[w74,w2,w0,w1,w43,w3],[w34,w2,w0,w1,w43,w3],[w2,w0,w1,w43,w111,w3],[w76,w2,w0,w1,w43,w3],[w76,w2,w0,w43,w3],[w2,w0,w1,w43,w3,w37],[w170,w2,w0,w1,w43,w3],[w2,w0,w1,w350,w43,w3],[w2,w0,w1,w43,w3,w351],[w352,w2,w0,w1,w43,w3],[w353,w2,w0,w1,w43,w3],[w74,w28,w2,w0,w12,w3],[w28,w27,w0,w1,w3,w6],[w28,w8,w27,w0,w3,w6],[w34,w110,w2,w0,w1,w3],[w110,w2,w0,w1,w3,w37],[w170,w110,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 193 [10455558056124732913,4268257906987279705,7184582349017641642,6366881877056533307,17560859528753256715,13817942919055717840,12651424671170281747,1241651651577312176,13599758976766524219,5984454038759095099,14074607782584066736,13022315343071072029,13371437679866329220,17677670564202877875,11033393039689730842,10600903095632034875,4268142494628902851,14102271516613770364,6128057633064820063,9447976714630061067,13638040909906042683,63118835]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w354,w2,w0,w1,w3,w4],[w20,w0,w53,w1,w5,w4],[w20,w2,w53,w1,w3,w6],[w14,w0,w53,w1,w5,w6],[w14,w53,w1,w5,w6],[w2,w77,w53,w1,w3,w6],[w8,w14,w2,w53,w3,w6],[w2,w53,w1,w5,w6],[w18,w2,w53,w1,w6],[w14,w20,w0,w1,w5,w82],[w14,w0,w1,w5,w82],[w14,w20,w0,w1,w5,w6],[w14,w20,w1,w5,w6],[w20,w2,w77,w1,w3,w6],[w8,w14,w20,w2,w3,w6],[w20,w0,w1,w13,w5,w4],[w20,w2,w1,w13,w3,w6],[w20,w0,w1,w5,w4,w82],[w8,w20,w2,w0,w3,w4],[w20,w0,w1,w5,w82],[w20,w2,w0,w240,w3,w82],[w8,w20,w2,w0,w3,w82],[w178,w20,w0,w1,w5],[w20,w2,w1,w5,w4,w6],[w20,w2,w1,w5,w6],[w20,w1,w3,w5,w6],[w177,w20,w0,w1,w5,w4],[w20,w16,w1,w5,w4],[w11,w20,w0,w1,w5,w4],[w11,w20,w1,w5,w4],[w20,w0,w1,w5,w4,w6],[w20,w0,w1,w5,w6],[w20,w1,w5,w4,w6],[w20,w1,w5,w6],[w50,w20,w1,w5,w4],[w7,w20,w0,w1,w5],[w15,w20,w0,w1,w5,w4],[w42,w20,w0,w1,w5,w4],[w75,w20,w1,w3,w6],[w18,w20,w2,w1,w4,w6],[w18,w20,w2,w1,w6],[w20,w2,w0,w12,w3,w6],[w8,w20,w2,w0,w3,w6],[w20,w2,w12,w3,w6],[w8,w20,w2,w1,w3,w6],[w8,w20,w2,w3,w6],[w2,w77,w0,w1,w5,w4],[w8,w14,w2,w0,w5,w4],[w2,w77,w0,w1,w5,w6],[w8,w14,w2,w0,w5,w6],[w14,w0,w1,w13,w5,w6],[w14,w0,w1,w5,w25],[w10,w14,w0,w1,w5,w6],[w11,w14,w16,w0,w1,w4],[w14,w16,w0,w1,w5,w65],[w14,w0,w1,w5,w65],[w81,w14,w16,w0,w1,w5],[w14,w16,w0,w1,w5,w6],[w14,w16,w1,w5,w6],[w7,w14,w16,w0,w1,w5],[w42,w14,w16,w0,w1,w4],[w11,w108,w0,w1,w5,w4],[w108,w0,w1,w5,w4],[w11,w14,w0,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 544 [10331246528428395330,17563388614021177147,17563391704199584764,12637657600044814122,17992933503707755442,15797461577691798289,12819561452830143291,4269058119273001136,4254841675577048027,15257548740080734047,14631311023133291445,4746693623917828923,499906409012027888,1652835049232074490,16105919588305301273,9602201637364663361,8367114445507849565,14655266524728017375,3713441967803043000,4125824477860994552,14667576270965673400,13670918062020985784,13536619519169574899,9826270250899651531,4908351988929649851,9808852365963968991,2921782685858955272,12674288178831376863,2157934324870021668,10137692780122726228,7275823825939270840,10211977577875946680,6553108954435437023,12948109205277396957,15837854772566471612,13260559417404676957,7276482051357876099,12921354254076808907,17677155458466782707,9358721221834663197,17927572677088557149,9455462159947975640,9592468160544981215,16072423831960506847,2161118520788512849,6718066137306258900,17561803853127156683,2208364337328683626,12295358821305412667,4514104222661133855,7399235401668746111,13244439307029953714,503136087945819021,16972812500223296440,13262210266843101363,13320302448447817827,12731879059116494269,15802089699696096461,18280894326769232859,18138389471756662983,13025199281782184721,13672282839360785853,9368838807649859722,3396389222483883951,17451257100875527642,9179741499369929634,9980]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w11,w14,w1,w5,w6],[w11,w7,w14,w0,w1,w5],[w15,w11,w14,w0,w1,w4],[w15,w11,w14,w0,w4],[w77,w0,w1,w5,w4],[w8,w14,w0,w5,w4],[w139,w0,w1,w5,w6],[w14,w77,w0,w1,w5,w6],[w77,w0,w1,w5,w6],[w14,w0,w78,w5,w6],[w15,w14,w0,w1,w5,w6],[w15,w14,w0,w5,w6],[w14,w0,w12,w5,w6],[w8,w14,w0,w1,w5,w6],[w8,w14,w0,w5,w6],[w15,w7,w14,w0,w5],[w14,w0,w64,w1,w5,w4],[w14,w41,w0,w1,w5,w4],[w14,w0,w1,w5,w57],[w15,w94,w0,w5,w4],[w15,w14,w0,w64,w5,w4],[w15,w14,w41,w0,w5,w4],[w15,w14,w0,w5,w57],[w15,w14,w0,w73,w5],[w14,w0,w157,w1,w5,w4],[w14,w259,w0,w1,w5,w4],[w18,w2,w77,w0,w1,w4],[w8,w14,w18,w2,w0,w4],[w18,w2,w77,w0,w1,w6],[w8,w14,w18,w2,w0,w6],[w127,w2,w0,w1,w3,w25],[w2,w77,w0,w12,w3],[w14,w241,w2,w0,w3,w6],[w39,w2,w0,w1,w31,w4],[w39,w2,w0,w1,w3,w6],[w7,w39,w2,w0,w1,w3],[w39,w2,w0,w1,w4,w58],[w52,w2,w0,w3,w5,w4],[w36,w2,w0,w1,w3,w5],[w2,w0,w1,w60,w3,w5],[w160,w19,w0,w1,w5,w4],[w129,w2,w19,w0,w5,w4],[w2,w16,w1,w13,w3,w6],[w7,w2,w16,w1,w13,w3],[w181,w2,w16,w1,w3,w4],[w2,w16,w1,w13,w3,w65],[w81,w2,w16,w1,w13,w3],[w2,w0,w1,w86,w3,w6],[w7,w2,w0,w1,w86,w3],[w2,w0,w1,w85,w3,w6],[w7,w2,w0,w1,w85,w3],[w10,w2,w16,w141,w3,w4],[w2,w0,w83,w1,w3,w6],[w7,w2,w0,w83,w1,w3],[w2,w0,w83,w1,w3,w260],[w261,w2,w0,w83,w1,w3],[w26,w104,w0,w1,w5,w4],[w26,w2,w16,w1,w3,w6],[w7,w161,w0,w1,w5],[w15,w7,w2,w0,w1,w31],[w113,w7,w2,w0,w1,w5],[w7,w104,w0,w1,w5],[w7,w2,w0,w1,w68,w5],[w2,w16,w64,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 444 [13582816737819998127,13136752565030738749,16130510808424494285,933685473180959329,7052404418447454171,10017445863005216515,15560576756913103327,17897832092548882911,7052439271652902173,7261714650949874882,14684846730546776843,10073298153487678284,14463504476237974302,13751806589058727092,14100964719158014899,14104627230995758516,3725523353132334324,10141780923078915267,14101809131387405180,17637139323054503108,16950206555133548061,13596593489696580531,16134133311735053747,4313107292609180497,2158573742635895867,12857737196086418374,16072849863936974333,12948951993415496017,5518631330434494640,5493067794524867660,17565080631738579982,17883577771180742173,12733455016182132522,2158566505035457728,12736393942159838182,527448054902738364,5477089644579960095,795883465388981427,629581151298772812,4327549126399434224,2158284571075047903,5477177559964835830,2160800658552381387,17923395130566347622,18210503494443234845,13598816376508327709,7052509246941690040,12908218959273254664,14100967816181100732,4299313921204710134,10493848599054639084,12682626253712958809,13164051649598724795,220099185393472955,6392080886572201227,12631281162958987155,4158324095194768280,16117146069928823731,2158725607644215665,3185543780424723367,20783]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w2,w0,w1,w44,w3,w65],[w81,w2,w0,w1,w44,w3],[w2,w16,w1,w44,w3,w6],[w2,w0,w1,w44,w3,w6],[w7,w2,w0,w1,w44,w3],[w130,w2,w0,w1,w3,w65],[w130,w2,w16,w1,w3,w6],[w142,w2,w16,w1,w3],[w11,w2,w41,w1,w3,w4],[w15,w11,w2,w0,w1,w4],[w15,w2,w0,w1,w30,w3],[w2,w0,w1,w30,w3],[w7,w140,w0,w1,w5],[w7,w162,w0,w1,w5],[w7,w2,w131,w1,w5],[w7,w2,w99,w1,w5],[w56,w2,w0,w1,w3,w5],[w15,w56,w2,w0,w1,w3],[w56,w2,w0,w1,w3],[w262,w0,w1,w5,w4],[w2,w41,w0,w1,w3,w57],[w2,w41,w0,w1,w73,w3],[w2,w41,w0,w1,w4,w58],[w15,w87,w2,w0,w1,w3],[w15,w2,w0,w1,w79,w3],[w15,w103,w2,w0,w1,w4],[w263,w0,w1,w5,w4],[w7,w2,w0,w1,w264],[w39,w62,w0,w1,w5,w4],[w39,w2,w0,w1,w66,w4],[w11,w39,w2,w0,w1,w4],[w39,w2,w0,w1,w5,w6],[w7,w39,w2,w0,w1,w5],[w39,w2,w0,w1,w4,w89],[w42,w39,w2,w0,w1,w4],[w39,w62,w0,w1,w4],[w39,w2,w0,w1,w4,w355],[w356,w39,w2,w0,w1,w4],[w39,w2,w0,w1,w4,w6],[w39,w2,w0,w1,w6],[w7,w39,w2,w0,w1],[w52,w2,w0,w5,w4],[w199,w2,w0,w1,w5,w4],[w11,w2,w19,w1,w5,w6],[w29,w19,w0,w1,w5,w4],[w8,w2,w19,w0,w5,w4],[w29,w19,w0,w1,w5,w6],[w36,w2,w0,w1,w5,w6],[w36,w2,w0,w1,w5],[w8,w2,w19,w0,w5,w6],[w2,w0,w1,w60,w5],[w357,w2,w0,w1,w5,w4],[w200,w2,w19,w0,w5,w4],[w2,w358,w0,w1,w5,w4],[w2,w19,w0,w126,w5,w4],[w69,w0,w1,w5,w6],[w7,w69,w0,w1,w5],[w181,w2,w0,w1,w5,w4],[w2,w16,w1,w13,w5,w6],[w7,w2,w16,w1,w13,w5],[w181,w2,w16,w1,w5,w4],[w2,w16,w1,w13,w5,w65],[w81,w2,w16,w1,w13,w5],[w2,w0,w1,w86,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 378 [9636389667848149851,6589293273670989237,5425649107592871001,12675132605332921845,2177631715119682250,13454658597213187157,14534612092636713786,6161153836126882224,12790749985969310901,18209515505598340596,17056400486116833309,7502427085762067408,13295233588328057803,2160121810490736016,6305566216140085896,2503072690028278187,14607463511465394725,457129142793885058,17893658642025462706,9224119833344584634,9847977154919139362,17323953361205981664,13583383188133160989,795932198107733772,2159541478969280683,17058702159925230568,873277123433384832,7100042494666274828,6979167303174332288,6682413528689155570,16092360622686962143,17873436562846908033,17560440983186783223,15778511633442703456,9857078847820279676,12737086343885848776,4783020853903015097,3727212526830484656,10276048015600563179,9490819112612049379,4674696127000612827,170813854839498]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w7,w2,w0,w1,w86,w5],[w33,w0,w1,w5,w4,w25],[w33,w0,w1,w5,w25],[w33,w0,w1,w105,w5,w4],[w33,w0,w1,w105,w5],[w10,w33,w0,w141,w5,w4],[w33,w0,w1,w5,w4,w6],[w33,w0,w1,w5,w6],[w7,w33,w0,w1,w5,w4],[w7,w33,w0,w1,w5],[w84,w0,w1,w5,w4,w25],[w84,w0,w1,w5,w25],[w42,w204,w2,w0,w1,w4],[w2,w0,w1,w85,w5,w6],[w7,w2,w0,w1,w85,w5],[w10,w2,w16,w141,w5,w4],[w42,w10,w2,w16,w1,w4],[w10,w11,w2,w1,w5,w6],[w10,w11,w7,w2,w1,w5],[w11,w199,w2,w1,w5,w4],[w10,w11,w70,w1,w5,w4],[w10,w29,w0,w1,w5,w4],[w2,w0,w1,w60,w5,w6],[w10,w29,w0,w1,w5,w6],[w10,w2,w0,w12,w5,w6],[w10,w8,w2,w0,w5,w6],[w247,w2,w0,w1,w5,w4],[w144,w0,w1,w5,w6],[w7,w144,w0,w1,w5],[w2,w0,w83,w1,w5,w6],[w7,w2,w0,w83,w1,w5],[w2,w0,w83,w1,w5,w260],[w261,w2,w0,w83,w1,w5],[w26,w2,w16,w1,w5,w6],[w11,w2,w0,w1,w44,w4],[w2,w0,w1,w44,w5,w65],[w81,w2,w0,w1,w44,w5],[w2,w16,w1,w44,w5,w6],[w2,w0,w1,w44,w5,w6],[w7,w2,w0,w1,w44,w5],[w42,w2,w0,w1,w44,w4],[w130,w2,w0,w1,w5,w65],[w130,w2,w16,w1,w5,w6],[w11,w2,w16,w1,w6],[w359,w2,w0,w1,w4],[w142,w2,w0,w1,w5],[w142,w2,w16,w1,w5],[w2,w16,w64,w1,w5,w4],[w15,w7,w2,w0,w1,w66],[w154,w7,w2,w0,w1,w5],[w11,w2,w0,w1,w120,w4],[w7,w2,w0,w1,w120,w5],[w90,w11,w7,w2,w1],[w70,w0,w1,w55,w5,w4],[w11,w198,w0,w1,w5,w4],[w11,w70,w1,w5,w6],[w15,w11,w70,w0,w1,w4],[w11,w2,w1,w55,w5,w6],[w15,w11,w2,w0,w55,w4],[w2,w0,w1,w55,w5,w6],[w7,w2,w0,w1,w55,w5],[w11,w2,w134,w1,w5,w6],[w15,w11,w2,w134,w0,w4],[w15,w11,w2,w0,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 408 [9838323047692292319,10082143981909248907,13297066651603761906,17441525117491214520,858842340113559606,17406191527273543851,14082660505890232605,4074510675597291394,13297030986078010035,17453897938206505864,10041536145241322291,9845429230164021727,6639020743207341487,3817290593385624120,16072233533541682611,2161093062046998417,4258418154450843881,8978240252002908940,4364514925175869919,14536979353541772216,12950576583931050416,868257581263698361,3700622845531609779,12901451865652944043,15818971724294098362,15818985993266520287,5113148754123245304,6402968524108849375,2186639591542918584,10329151359089636072,14434742840500299090,14449997376461682050,6149713845603882370,10329102693666496991,3985452764516709666,14063711360095798060,17893522166884161266,16081378571044869462,1117642703098673569,13411139212755984224,12326898773137682882,13384054662347480987,2912455238484884921,7132753889647567327,11664188731765406239,6871845844180655914,6606602232351370297,2157905893453111775,18414949624690571514,159602]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w15,w11,w2,w1,w6],[w11,w7,w2,w0,w1,w88],[w15,w11,w7,w2,w0,w1],[w11,w2,w0,w360,w1,w4],[w11,w2,w41,w1,w5,w4],[w15,w11,w51,w0,w1,w4],[w15,w11,w2,w64,w1,w4],[w15,w11,w2,w41,w1,w4],[w15,w11,w2,w0,w1,w57],[w15,w11,w2,w0,w1,w73],[w8,w2,w27,w0,w5,w4],[w8,w27,w0,w5,w4],[w8,w92,w0,w5,w4],[w265,w0,w1,w5,w6],[w2,w0,w1,w111,w5,w6],[w29,w2,w0,w12,w5],[w29,w0,w1,w111,w5,w6],[w29,w184,w0,w1,w5,w6],[w184,w0,w1,w5,w6],[w29,w0,w12,w1,w5],[w29,w0,w12,w5],[w15,w51,w0,w1,w5,w6],[w15,w2,w0,w1,w30,w5],[w2,w0,w1,w30,w5],[w54,w2,w0,w1,w6],[w8,w2,w0,w12,w5],[w172,w0,w12,w5,w6],[w139,w0,w12,w5,w6],[w54,w2,w0,w12,w6],[w8,w27,w0,w1,w5,w6],[w27,w0,w1,w5,w6],[w8,w92,w0,w1,w5,w6],[w8,w2,w27,w0,w5,w6],[w8,w27,w0,w5,w6],[w76,w8,w2,w0,w5,w6],[w8,w92,w0,w5,w6],[w361,w2,w0,w1,w5],[w7,w2,w163,w1,w5],[w7,w2,w145,w1,w5],[w15,w56,w2,w0,w1,w5],[w56,w2,w0,w1,w5],[w15,w7,w51,w0,w1,w5],[w362,w2,w163,w1,w5],[w363,w2,w145,w1,w5],[w364,w2,w0,w1,w5],[w51,w0,w64,w1,w5,w4],[w51,w41,w0,w1,w5,w4],[w51,w0,w1,w5,w57],[w51,w0,w1,w73,w5],[w15,w71,w0,w1,w5,w4],[w42,w15,w51,w0,w1,w4],[w2,w41,w0,w1,w5,w57],[w2,w41,w0,w1,w73,w5],[w2,w41,w0,w1,w4,w89],[w42,w2,w41,w0,w1,w4],[w15,w87,w2,w0,w1,w5],[w87,w2,w0,w1,w5],[w15,w2,w0,w1,w79,w5],[w15,w156,w2,w0,w1,w4],[w15,w2,w0,w157,w1,w4],[w266,w0,w1,w5,w4],[w2,w0,w1,w205,w3,w6],[w7,w2,w0,w1,w205,w3],[w7,w2,w164,w1,w13,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 642 [15809039531612539823,12817053988425718143,16130237962876755443,17393429371256569761,12817109655006553629,3899542790940659188,16094490664997561666,9209046628471462976,7052473317905784669,3521748997770370902,7718603361250319869,14389528051547255007,849798182937020603,13900555685060119307,1048138828108839099,17114720614134561852,4265768992620874547,4254506576776018764,14103501298246302476,4268098876913869759,4254551107188666847,14106345727056558979,12817028205009679296,12736068949900509129,12817055102727664979,16085516033606819418,12949345023433886641,12955481707896310777,18284247112182788275,17345012522056358685,17568446431715374621,16124608494752824540,3700958196586643377,3338207321501327189,12324957089338343903,17356656480856921403,14605700617156551610,13969950668492592464,796026882249061300,12732718184549537035,4331888050860964272,17565080612710678331,4327461421038976229,4980402096878533390,4254506622003133243,13596583624502796108,7790647795747438819,4286333884883996171,16092405256842703071,12915230770491083953,13024937115854904819,859021212085120397,15802054515323784363,13025454391565237211,13255140179460735213,14177858620732751003,5899534039007370740,16483368941295246838,8956598884030487537,14043287743660571451,13066362335378072523,14533332948683505868,1012354494695887024,14450022971830176853,2160809431533565312,14680979131831803878,17690666877667900783,14648835158067583005,11181325421235003339,5827879678952953100,903126435739386053,12738912080028801880,13969898109827858633,180824242150756876,13141270571941604107,847817991619918008,2157418528930447839,5258720793760686076,6965849864492911531,17364787191666754015,17753132191602240285,16082866503196279565,15123029503151830288,13633024978515074546,2098107602841640435,836432885554872799,16112596396538443019,17343556168139273473,1582183132494934856,4319738722245767647,9378889325366020946,8]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w2,w0,w123,w13,w4],[w2,w0,w123,w1,w4,w6],[w2,w0,w123,w1,w6],[w7,w2,w0,w123,w1],[w195,w2,w0,w123,w4],[w52,w18,w2,w0,w4],[w8,w18,w2,w19,w0,w4],[w36,w18,w2,w0,w1,w6],[w36,w18,w2,w0,w1],[w8,w18,w2,w19,w0,w6],[w18,w2,w0,w1,w60],[w10,w8,w18,w2,w0,w25],[w18,w2,w0,w1,w60,w6],[w10,w18,w2,w0,w12,w6],[w10,w8,w18,w2,w0,w6],[w8,w18,w2,w27,w0,w4],[w76,w8,w18,w2,w0,w4],[w18,w2,w0,w1,w111,w6],[w18,w29,w2,w0,w12],[w2,w0,w1,w267,w6],[w8,w18,w2,w0,w12],[w2,w0,w12,w267,w6],[w8,w18,w2,w27,w0,w6],[w76,w8,w18,w2,w0,w6],[w8,w2,w0,w125,w3,w4],[w8,w2,w0,w125,w3,w6],[w10,w8,w2,w19,w3,w6],[w52,w2,w0,w67,w4],[w36,w2,w0,w1,w67,w6],[w36,w2,w0,w1,w67],[w8,w2,w19,w0,w67,w6],[w206,w2,w0,w1,w6],[w7,w206,w2,w0,w1],[w62,w19,w0,w1,w66,w4],[w11,w62,w19,w0,w1,w4],[w62,w0,w1,w107],[w185,w62,w0,w1],[w62,w19,w0,w13,w4],[w62,w19,w0,w1,w6],[w52,w106,w2,w0,w4],[w106,w36,w2,w0,w1,w6],[w106,w36,w2,w0,w1],[w8,w106,w2,w19,w0,w6],[w52,w2,w1,w3,w6],[w52,w2,w244,w0,w3,w4],[w365,w52,w2,w0,w3,w4],[w52,w2,w0,w3,w366,w4],[w367,w52,w2,w0,w3,w4],[w368,w2,w0,w68,w3,w4],[w369,w2,w0,w1,w3],[w36,w29,w2,w0,w1,w3],[w8,w36,w2,w19,w0,w3],[w36,w2,w0,w12,w3],[w74,w36,w2,w0,w1,w3],[w36,w2,w245,w0,w1,w3],[w370,w36,w2,w0,w1,w3],[w36,w2,w0,w1,w3,w371],[w372,w36,w2,w0,w1,w3],[w2,w0,w373,w1,w3,w4],[w150,w268,w0,w1,w3,w4],[w374,w0,w1,w3,w4],[w2,w0,w1,w269,w3,w25],[w2,w0,w1,w269,w3],[w165,w33,w0,w1,w3,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 336 [15280137051871086592,1119289335129906672,9804204513376990136,16107270856132769807,9294656532492909888,7785328806683246699,17560435512555812879,1084062518617881392,3713424055370219763,809160095579270156,9015626739842408204,12949345229583616907,16408517468903157984,881531308469171538,13046377316945186315,17559734306139979955,809255998655812621,12949756234751011851,11939054228797961635,10168559144091384410,9609147914680687496,17878824519855043925,12474404565797543197,15123032315665531103,2164195185297252235,3317660753638465035,9358496153466743563,342217533329821133,13267039047438272542,2159541478971531144,13598768864225779677,6557324553427426803,13500659876209958394,6583122369465622008,12761613606179437226,9562474819152984995,6627277607805091640,4275483475657243451,1880825667069284667,5442876770094422810,2379]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w8,w2,w33,w0,w3,w25],[w2,w33,w0,w12,w3,w6],[w8,w2,w33,w0,w3,w6],[w2,w0,w1,w375,w3,w25],[w165,w84,w0,w1,w3,w4],[w165,w84,w0,w1,w3,w25],[w8,w84,w2,w0,w3,w25],[w376,w2,w0,w1,w3],[w52,w2,w1,w3,w25],[w10,w52,w2,w1,w3,w6],[w10,w8,w2,w0,w60,w3],[w10,w2,w0,w1,w377,w6],[w29,w2,w0,w1,w60,w3],[w8,w2,w0,w60,w3],[w74,w2,w0,w1,w60,w3],[w10,w29,w2,w0,w12,w3],[w10,w2,w0,w1,w96,w6],[w10,w8,w2,w0,w12,w3],[w10,w2,w0,w12,w96,w6],[w10,w122,w2,w0,w12,w6],[w74,w10,w2,w0,w12,w3],[w378,w2,w0,w1,w3,w4],[w2,w0,w1,w207,w3,w6],[w7,w2,w0,w1,w207,w3],[w242,w2,w0,w1,w3],[w270,w2,w0,w1,w3,w271],[w272,w2,w0,w141,w3,w4],[w38,w0,w12,w4],[w29,w2,w0,w12,w111,w3],[w29,w2,w0,w12,w43,w3],[w29,w0,w12,w182,w3],[w183,w29,w0,w12,w3],[w29,w2,w0,w12,w96],[w122,w29,w2,w0,w12],[w8,w2,w0,w12,w96],[w273,w2,w0,w1,w6],[w38,w0,w12,w1,w6],[w122,w8,w2,w0,w12],[w8,w2,w27,w0,w12,w3],[w2,w27,w0,w12,w3],[w76,w8,w2,w0,w12,w3],[w74,w183,w2,w0,w12,w3],[w273,w2,w0,w12,w6],[w2,w38,w0,w12,w6],[w38,w0,w12,w6],[w166,w27,w0,w1,w3,w6],[w76,w92,w0,w1,w3,w6],[w166,w8,w27,w0,w3,w6],[w76,w8,w27,w0,w3,w6],[w8,w20,w2,w27,w3,w6],[w8,w248,w2,w27,w3,w6],[w76,w8,w2,w0,w176,w3],[w76,w8,w92,w0,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 368) (nx := s16_x_4) (decHints s16_P 351 [17983400706958266251,12733148646239877473,12661225513400186040,10511174664105638795,16074296058437505438,12369727477841264529,1232310578085612201,1948750950464092842,2157533816465448843,16108136376940215191,12817312838013735649,16198091110051787488,17562345832414125555,3331275699204700957,5828697067231622485,4268192036270521173,809273890809454421,815398600042298158,11737419870272989707,13448345776972079290,2158879945719334224,14101811403981273966,13322174412074393076,2170168581763611867,4259854645805648955,2158263125678350091,11581749384052607902,5484821137312641978,5480383751080655642,6454216890468647391,5815643278339716021,14102242936734396597,17563145402670463824,16072004764142812012,13068287094560781537,14852291800691953600,16135867486789558751,809359433959456737,2170168581599387438,13394232005312056123,2158264015311019504,4288304207266701087,10322001792887163641,13333744257855520707,992943603]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ (s16_d_5_3 ++ (s16_d_5_4 ++ s16_d_5_5))) ++ ((s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8)) ++ ((s16_d_5_9 ++ s16_d_5_10) ++ (s16_d_5_11 ++ s16_d_5_12))))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append s16_l_5_3 (LevelN_append s16_l_5_4 s16_l_5_5))) (LevelN_append (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8)) (LevelN_append (LevelN_append s16_l_5_9 s16_l_5_10) (LevelN_append s16_l_5_11 s16_l_5_12))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 821 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w2,w0,w1,w32,w3,w4],[w9,w0,w1,w5,w4],[w9,w2,w0,w1,w3,w6],[w10,w2,w0,w116,w3,w4],[w2,w0,w1,w116,w3,w4,w6],[w2,w0,w1,w116,w3,w6],[w50,w2,w0,w1,w116,w3,w4],[w7,w2,w0,w1,w116,w3],[w20,w2,w0,w1,w3,w4],[w35,w0,w1,w5,w4],[w10,w35,w2,w0,w3,w4],[w35,w2,w0,w1,w3,w6],[w7,w2,w0,w1,w3,w114],[w274,w2,w0,w1,w3,w4],[w2,w0,w1,w13,w114,w4],[w10,w2,w0,w1,w114,w4],[w2,w16,w0,w1,w114,w4],[w2,w0,w1,w114,w6],[w7,w2,w0,w1,w114],[w274,w2,w0,w1,w114,w4],[w10,w2,w0,w1,w3,w275],[w179,w0,w1,w3,w4],[w208,w17,w0,w1,w3,w4],[w17,w0,w1,w13,w3,w5,w4],[w17,w0,w1,w5,w31,w4],[w46,w17,w0,w1,w5,w4],[w11,w17,w0,w1,w3,w5,w4],[w17,w0,w1,w3,w5,w6],[w7,w17,w0,w1,w3,w5],[w17,w0,w1,w5,w37,w4],[w15,w17,w0,w1,w3,w5,w4],[w17,w0,w1,w5,w4,w58],[w72,w0,w1,w5,w4],[w17,w0,w1,w13,w5,w4],[w10,w17,w0,w1,w5,w4],[w17,w16,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1056 [17110993967958590976,10714543182712013071,2428003295141717177,3738560102549035810,6629863838374760347,13428587999093973552,1133641779174356314,459467634483730569,8142514404214600032,13372523957027452336,13743353095566104836,1097504131524912574,1856038934341311164,5419153333509417737,6535621751439997667,4735103344471730869,339101040764039604,18040050626859233792,3316450334160759408,16354011763355552575,12955664243165952111,4376569879483854348,1690846185615943515,6587476531243036672,11608770909232080122,17985876789753745243,12591708590918284243,3692722597571569082,6150630888729943605,11937834642697182139,13093653935992222651,1947356321267691953,12971575616449647947,12889408120949881691,13092135209129410565,12109704135386187,6574046292481867878,6557341113063421269,4765479557486304187,12818709227959419970,6565775759933748021,6142544764579578708,4277183087660698451,18317650670740780005,13498795566747572998,7349921882524308923,12818709107333839707,5900854286920729403,12901499063282720774,76562293231098263,3110615750327527035,3615030542619316530,12839780267979780369,2462099169548053282,2243550255974429227,2500257435228042941,13524910202170338082,12694252875449283259,9346706159537644139,6929798409752785435,4547557189135049259,3136395066721088176,13236845126252964744,12808838441083233825,13455545930312761579,13708924219359873968,1229125956965219211,13964450515496677660,17523807191634260785,3331735441400116018,13514097915445095339,145025243583331089,30165127378905856,4547680333453205291,12906237937009568527,12906197643246612930,7147972831574240038,3135381287069952811,3099866511041600299,2247843887318443563,7376898728309817779,5696015207129792963,17420822718632301565,13886550522144693283,11168937727964099329,5692558854113395535,4575828312553744820,2236146187373228580,3836823342842011648,17429071516742644168,7203508153747828946,1955295649295459064,9805459331693380130,17422238621061279778,14448155103287544036,396689437681]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w17,w0,w1,w5,w66,w4],[w90,w17,w0,w1,w5,w4],[w11,w17,w0,w1,w5,w4],[w17,w0,w1,w5,w4,w6],[w17,w0,w1,w5,w6],[w50,w17,w0,w1,w5,w4],[w7,w17,w0,w1,w5],[w17,w0,w1,w5,w88,w4],[w15,w17,w0,w1,w5,w4],[w17,w0,w1,w5,w4,w80],[w17,w0,w1,w5,w4,w89],[w42,w17,w0,w1,w5,w4],[w136,w2,w0,w1,w3,w4],[w17,w2,w1,w13,w3,w6],[w17,w33,w0,w1,w3,w4],[w17,w2,w0,w1,w3,w25],[w10,w17,w2,w1,w3,w4,w6],[w10,w17,w2,w1,w3,w6],[w17,w104,w0,w1,w3,w4],[w17,w2,w0,w1,w68,w3,w4],[w17,w2,w0,w1,w3,w91],[w8,w17,w2,w0,w1,w3,w4],[w8,w17,w2,w0,w3,w4],[w24,w2,w0,w1,w3,w6],[w24,w2,w0,w1,w3],[w17,w2,w0,w1,w3,w37,w6],[w17,w2,w0,w12,w3,w6],[w8,w17,w2,w0,w1,w3,w6],[w8,w17,w2,w0,w3,w6],[w74,w17,w2,w0,w1,w3,w6],[w2,w49,w0,w1,w3],[w7,w17,w2,w0,w1,w3,w37],[w129,w17,w2,w0,w1,w3,w4],[w2,w0,w45,w1,w5,w6],[w7,w2,w0,w45,w1,w5],[w100,w2,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1092 [17444678231120772898,12808970861207559288,13993295847481102121,16285697883244298785,9725560998324662721,2029015127667674920,4071425144309029666,7792054253092281372,2893672684799247135,10351798285475191963,15114893009825798971,4483389624875678136,14501311249771600924,2432537748763278321,16951195725910161539,8064798097567300671,4319506484166133245,12912809665160311800,13961826502177833411,3901069324538820081,4518097522078030595,3587268505927666488,10204662745235664440,903455733528179427,17793947042504739256,10313258055048888352,144128996875641482,589797949196476418,11430091345103679,3845823693532507952,17297040879619277315,17294402488840720372,6918021610394783490,9351779381460099168,2027114351364669595,13772908314255040514,212402704970687944,2530498663105561027,2093593842022900534,3682885335284658204,3683074720340384860,13114594777901327138,2233808202471945281,4299299440549704957,4556300429781164977,12759079348883636990,16153039673405485851,1250693525178295905,6150522522618723163,6600473544087352757,13512400972354215803,1384775211105682735,8897814302318803579,13284393731514653441,1273381506218268085,8498545085211063738,17559843425086049215,13092602119966579465,13093567391469545061,6247773674099095074,13309738761451927151,804837307150679749,11316973798526909307,1020914073659845419,13125454855259499387,1819200311042767783,13532683216792641531,13570853935324598551,14682827259949157131,1287204568127238603,12905017129792246961,12370297242043167924,17424066116907674453,1716173897074416854,1291390954734737247,15067847882115567839,12919443835313787184,4259857625755106100,3868927515700301243,431817712398676971,17706393510099009203,12948090483474018747,1293026631024315227,838711567396704603,13768542758777476411,12808904864566022430,4256215917890575891,13978398306181517582,14704107878470258163,1396095053636956919,16203755806200672415,4256077004636288965,13242084270603223313,8939961717263679664,2148524618238860412,816755985557271313,16363234608062471181,3797461641510990583,13480876064367532942,1095846637101321436,2749073180444783604,1119289106149054132,4159130999067302793,3510568371445341059,15580324098544875955,9923833181654690872,9049716570507419,829546622286717030,2452248343111499957,569480]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w18,w2,w0,w45,w1,w6],[w7,w18,w2,w0,w45,w1],[w100,w18,w2,w0,w1,w4],[w379,w2,w0,w1,w3,w4],[w10,w7,w2,w45,w1,w3],[w2,w0,w168,w1,w3,w6],[w100,w2,w0,w1,w3,w6],[w100,w7,w2,w0,w1,w3],[w208,w7,w2,w0,w1,w3],[w100,w2,w0,w1,w3,w4],[w2,w0,w1,w380,w4],[w100,w2,w0,w1,w3,w381],[w100,w2,w0,w1,w382,w3],[w154,w2,w0,w1,w3,w4],[w2,w0,w1,w148,w3,w6],[w7,w2,w0,w1,w148,w3],[w2,w0,w276,w1,w3,w6],[w7,w2,w0,w1,w3,w101],[w180,w2,w0,w1,w3,w4],[w9,w0,w1,w101,w4],[w10,w2,w0,w1,w101,w4],[w2,w0,w1,w101,w6],[w7,w2,w0,w1,w101],[w180,w2,w0,w1,w101,w4],[w9,w179,w0,w1,w3,w4],[w59,w9,w0,w1,w32,w3,w4],[w10,w59,w2,w1,w3,w6],[w59,w2,w0,w1,w68,w3,w4],[w59,w2,w0,w1,w3,w37,w6],[w59,w7,w2,w0,w1,w3,w37],[w2,w0,w1,w383,w4],[w137,w0,w1,w5,w4],[w137,w2,w0,w1,w3,w6],[w2,w0,w1,w32,w3,w4,w47],[w2,w0,w1,w32,w3,w47],[w2,w209,w0,w1,w32,w3],[w9,w0,w1,w32,w5,w4],[w186,w9,w0,w1,w32,w3,w4],[w9,w2,w0,w1,w32,w3,w6],[w7,w9,w2,w0,w1,w32,w3],[w2,w0,w1,w32,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 919 [16970560333733611739,9491455519805415043,13971154382321627915,9454052560470567986,2427660567623512963,13272143724420293042,13873347448244764896,4734972502327296102,1157426224039244212,9805947042377335041,3535757440341710874,11029520798231208929,12326654619726393617,16724294828591000405,12761196792944213521,12326654757165348020,1246108544690924373,1896800576855180107,177442897444046206,5411525182082466843,16653749576138874955,6530751754091376193,13329405516336495274,12758897102513746199,4591481061531750324,18125769766606017329,1684951396170398635,11059515890417222769,1459695299555183385,3738528562981712689,3682134335414800670,3738460707063804691,16948069237379127987,6493682284059877867,2175576380838320826,891173841289917259,4170579157513723733,1950370212995607395,11048651157036866372,16091694896648601529,156225648604744160,3110618118518153906,1373900437452882192,440837298958566064,12788877913701285984,1261008995192353047,4518213447188558081,16236850157466637141,16363234951726183217,16203763495908926236,5192974039138708330,3099383301013844996,2179933594616787972,8868680593667268197,13816795245022941986,1563057876717044098,7090565434055335450,5759036506813918018,8205629934894010758,12258307696914261022,8725854299859621,16320483962359126814,2729405449213299585,11912560260251552286,17153645697990441658,12724351932547070904,16552947769741121855,17356624616259130128,17454148758548712944,8884210156076130832,1374542758260313931,9808314284954879458,2364160066336090550,12948147081927050078,14929166635420853685,144983462148158897,468409691748566558,4756399581105693190,816886564]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w18,w2,w0,w1,w32,w4],[w2,w19,w0,w32,w3,w4],[w10,w2,w0,w32,w3,w4],[w2,w48,w0,w1,w32,w3,w4],[w2,w0,w1,w32,w3,w4,w6],[w2,w0,w1,w32,w3,w6],[w50,w2,w0,w1,w32,w3,w4],[w7,w2,w0,w1,w32,w3],[w384,w2,w0,w1,w32,w3,w4],[w98,w2,w0,w1,w3,w4,w6],[w98,w2,w0,w1,w3,w6],[w98,w7,w2,w0,w1,w3],[w2,w40,w0,w1,w3,w4,w47],[w2,w40,w0,w1,w3,w47],[w9,w40,w0,w1,w5,w4],[w9,w2,w40,w0,w1,w3,w6],[w7,w9,w2,w40,w0,w1,w3],[w40,w0,w1,w5,w4],[w10,w2,w40,w0,w3,w4],[w2,w40,w0,w1,w3,w6],[w26,w2,w0,w1,w3,w210,w4],[w7,w2,w0,w1,w3,w210],[w2,w0,w1,w120,w3,w4],[w90,w26,w2,w0,w1,w3,w4],[w90,w7,w2,w0,w1,w3],[w9,w0,w1,w5,w4,w47],[w95,w9,w2,w0,w1,w3,w4],[w9,w0,w1,w5,w47],[w9,w2,w0,w155,w1,w3,w47],[w95,w9,w2,w0,w1,w3,w47],[w2,w0,w1,w5,w47],[w18,w2,w0,w1,w47],[w2,w19,w0,w1,w3,w47],[w10,w2,w0,w1,w3,w47],[w9,w209,w0,w1,w5],[w9,w2,w0,w1,w13,w5,w4],[w9,w2,w0,w1,w5,w4,w6],[w9,w2,w0,w1,w5,w6],[w7,w9,w2,w0,w1,w5],[w9,w2,w0,w1,w5,w4,w80],[w9,w0,w1,w13,w3,w5,w4],[w26,w9,w0,w1,w3,w5,w4],[w9,w0,w1,w3,w5,w6],[w7,w9,w0,w1,w3,w5],[w9,w19,w0,w1,w5,w4],[w9,w0,w1,w13,w5,w4],[w10,w9,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1022 [434034558809866754,12907383545596872320,788375150358704304,12760304918718327595,12876266809543995941,6582863070203590066,17727770188980887569,12941380199336882192,14923224034060383155,6562009704125490610,16072780756633312347,1587863645531624875,12758434955976052717,3657697920235016436,3545940065504457009,13453759177303635377,18037162023406271380,12388573936214847696,9825510735652563797,1106559447914837432,1220728078984027645,962592709693625771,10715076387093317819,2475279822572353337,13094173668029083923,5621178558856702629,12836841410618778114,13844100440529792188,14998903607110664965,13407484052870290350,16167923076106906869,12690563989304832245,1066042479812714274,6557290203878130176,13111861590849927031,11795263025766166784,6562082978992745531,12538548686784453290,12848490322067237467,13498796960524281665,6562610777427326283,2691950101136486709,5141827531414069858,1964725154178260818,1707165383834442059,18040109866529590773,13498792405551612189,4477705987392124293,11197576348172495059,16070462558713974070,18097195356524520209,2463783443873726943,6667814416470434539,15404721910721684936,16329196578764955176,17882170206272563154,16105474237781474188,12870440077865382384,6665857781992205870,2171635867053859768,9961822599829827765,3616919036015545147,1021009938219382914,17849376767005631067,8897724273774387485,2500256531297808931,9778927206194051963,2371058444258055608,12915809928155900114,16324766705472737529,13096606434049362130,3678045849367488009,8786578271261711491,15370983131506553736,15820503941197078068,11471754077576858552,4049724405356665336,4239394339559045171,9204006077303306291,6974704397606635654,2500256971365220962,13973457342506405151,1926058192740789134,13311377364945146033,14829153781294373819,14679970861701450685,15257013433610588445,13315942553337248560,12326822409164012218,1277821128063809521,6917585906111986476,9707139563037679714,18163543963827308552,616201553717231751,7732128264053454848,13460977845737839725,12835859131914646249,9430650217173850937,11483197401161935003,13501519553738127500,13616873100452334022,700799434666932360]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w26,w9,w0,w1,w5,w4],[w9,w16,w0,w1,w5,w4],[w9,w16,w1,w5,w4],[w11,w9,w0,w1,w5,w4],[w11,w9,w1,w5,w4],[w9,w0,w1,w5,w4,w6],[w9,w0,w1,w5,w6],[w50,w9,w0,w1,w5,w4],[w7,w9,w0,w1,w5],[w9,w0,w78,w1,w5,w4],[w15,w9,w0,w1,w5,w4],[w9,w0,w1,w5,w4,w80],[w146,w9,w0,w1,w5,w4],[w42,w9,w0,w1,w5,w4],[w75,w9,w0,w1,w13,w3,w4],[w75,w9,w0,w1,w3,w6],[w75,w7,w9,w0,w1,w3],[w9,w18,w2,w0,w1,w13,w4],[w9,w18,w2,w0,w1,w4,w6],[w9,w18,w2,w0,w1,w6],[w7,w9,w18,w2,w0,w1],[w9,w18,w2,w0,w1,w4,w80],[w9,w0,w1,w187,w4],[w9,w2,w0,w1,w3,w107],[w7,w9,w2,w1,w13,w3],[w9,w2,w0,w1,w3,w25],[w10,w26,w9,w2,w3,w4],[w10,w7,w9,w2,w1,w3],[w9,w136,w2,w0,w1,w3,w4],[w9,w2,w0,w12,w3,w4],[w8,w9,w2,w0,w1,w3,w4],[w8,w9,w2,w0,w3,w4],[w9,w2,w49,w0,w1,w3,w6],[w9,w2,w49,w0,w1,w3],[w2,w49,w0,w1,w3,w6],[w9,w2,w0,w12,w1,w3,w6],[w9,w2,w0,w12,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1073 [17302830434132945392,7740313382962635293,11226626830603688796,2157930556298043918,9907639776770646704,15242663964954866304,9162606619694649224,18013782271432902794,2159720276691133890,14736525589391210531,17429754045725114543,16077331914432498714,2157262124372142385,11178949790933228451,13533206559515109874,2157481172805350025,3413495635277421491,296667696321998799,11169206497487005682,13599942001588657244,11226404294127026362,6655364995061758008,11170880475239133339,11181533757398692207,17356738793065646210,15819369471911776130,4746605019900534605,11233658192459785974,16108687142038665656,4746657796617779009,2160392874898470905,3685742040397368516,10446583787100866992,9483323526828832819,11170612910127680824,10172568139581689741,17873938889190201555,13307341444004498284,11239287693273250297,14037229517867448760,16297966445241846514,2159266972951943937,2306409282400157924,13267078187799564767,16094839168041126329,2164211914760373073,2158057590707253730,383332780458946436,6639927138018093854,1034927188188929522,6686775828805290424,2338808498120671948,481744458373634816,7740313394624594432,6642809512057933148,14735505970201486028,2721267961957327621,5899475568174903775,9777043976727614917,4288325253894734104,1743804330863209387,9359469498153679667,7828365042858568460,11183294442575617947,6609800114202643007,3689495023028766891,9712074412740638907,16423365554929872691,14952851858697988994,3711964143825915011,9291501226364260831,3108242415220581980,556106778457322162,193790233952853547,5263027742421035,10932407510425337968,14266189758944752537,11237166139099347712,3693220039987210209,5899569258009458303,11943469775781434812,8879296895962010891,13298179427398260147,13218165490569122023,106680185931266821,4211417263100501947,6589312795259124275,1277740199600847807,15419120864069006778,6120566255458184,11059458278038110320,16603462562222361,3465434014200920848,8005623050630029939,18085073046736040432,13551638812943132189,1232184726902886577,18212961292072849852,4746531436334670242,17609601465675100948,1005907130711093719,3727673976823765839,1383541998286484243,3545656257892028899,16361892139595975731,3720929995956466868,17369314019754324821,7052382350118843933,18029513082132306873,2159716868670082829,11617899351790961044,17344858300889129439,17370730616239244829,9208887059427608093,2157540614062931147,3521553121746739174,15]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w8,w9,w2,w0,w1,w3,w6],[w8,w9,w2,w0,w3,w6],[w9,w24,w2,w0,w1,w3],[w9,w2,w252,w0,w1,w3,w4],[w9,w201,w2,w0,w1,w3,w4],[w201,w2,w0,w1,w3,w4],[w9,w2,w158,w1,w3,w4],[w9,w2,w159,w1,w3,w4],[w7,w2,w277,w1,w3],[w23,w2,w0,w1,w13,w3,w4],[w23,w2,w0,w1,w3,w4,w102],[w23,w2,w0,w1,w3,w102],[w23,w2,w175,w0,w1,w3],[w23,w0,w1,w3,w5,w4],[w23,w0,w1,w5,w4],[w23,w2,w0,w1,w3,w4,w6],[w23,w2,w0,w1,w3,w6],[w7,w23,w2,w0,w1,w3],[w7,w23,w2,w1,w3],[w23,w2,w0,w1,w3,w4,w58],[w14,w0,w1,w5,w4],[w14,w2,w0,w1,w3,w6],[w7,w2,w0,w1,w3,w124],[w2,w0,w1,w13,w124,w4],[w10,w2,w0,w1,w124,w4],[w2,w0,w1,w124,w6],[w7,w2,w0,w1,w124],[w254,w0,w1,w3,w4],[w21,w0,w22,w13,w3,w4],[w21,w0,w1,w22,w3,w6],[w21,w0,w1,w5,w31,w4],[w46,w21,w0,w1,w5,w4],[w21,w16,w0,w1,w3,w5,w4],[w11,w21,w0,w1,w3,w5,w4],[w21,w0,w1,w3,w5,w6],[w7,w21,w0,w1,w3,w5],[w21,w0,w1,w5,w4,w58],[w112,w0,w1,w5,w4],[w21,w0,w1,w13,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 985 [17969236869275311963,7052619552934321933,17627062515126246904,8205441910322431773,12789115864506375666,8977395831756862800,18216007022272966929,1246146286380512541,13500449570487120689,9309278192403594075,13356311968860987323,6922305001852362663,7608374201446374898,8884224669248061515,34621442346782617,8070469290433739643,14701545345900787383,76569650456449503,13166122424774760368,13474884118011025334,16361713214577182383,2208418612446311317,4123739556139858801,8205403916027944779,13437469854063622966,12662859039650133328,17991655342143613064,1270922422629144349,16121530120794782394,462361009130257009,13482488157189551792,10067427581473480927,17562837035849333611,2158181256300381981,9543654278185577431,9358351038800590848,9849186696226676208,37279899528404467,17546551409949285880,7502422492413380637,12612473552160022328,2158122295053377291,17531274522886528952,3536283510815021085,9431570429083982387,16083263189755748283,3692588528788438401,4230387180190950235,6565864765550213934,11542694969298607035,2158600515254704926,4733822098861055943,12958859415474844857,1947356047440136949,3443901188364414976,2171262935774215356,3706732672825598682,16979594505083337306,3692286759396978651,6162863052249228115,6945454329827800079,15777999243639746560,6919282349864040570,4225968778263033975,4213828520678813699,3509770117953828920,11759776426267485493,16381249076573087141,137994161077788783,3110617245227804190,2500164622212397618,646108249060738859,12319583288737314410,3149902574025678991,3128702900690400946,3169113302939909807,14029599210635178091,12877640573274251955,3126102884445332066,9706157365009529899,3151313059745327906,13991324168661377163,13194969003806035443,4449199896737788594,12956487494101363627,12912879849491432398,3730052256775779267,18137935148596978627,17558315787142547229,921844021922035841,12908116005631495883,9456621519651941218,12712314514294385451,16078455565040970498,2160199362118810001,2427678921967394745,12696707018491277451,17950769971598395576,3363663937139651,161042378076499970,189678447420010975,13001764078359150731,14462055808894547980,51]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w10,w21,w0,w1,w5,w4],[w21,w16,w0,w1,w5,w4],[w21,w0,w1,w5,w66,w4],[w90,w21,w0,w1,w5,w4],[w11,w21,w0,w1,w5,w4],[w21,w0,w1,w5,w4,w6],[w21,w0,w1,w5,w6],[w50,w21,w0,w1,w5,w4],[w7,w21,w0,w1,w5],[w21,w0,w1,w5,w88,w4],[w15,w21,w0,w1,w5,w4],[w21,w0,w1,w5,w4,w89],[w42,w21,w0,w1,w5,w4],[w127,w2,w0,w1,w13,w3,w4],[w127,w2,w0,w1,w3,w4],[w21,w2,w0,w1,w13,w3,w6],[w2,w202,w0,w1,w3,w4],[w21,w2,w0,w1,w3,w25],[w255,w2,w0,w1,w3,w4],[w21,w2,w0,w1,w3,w31,w6],[w7,w21,w2,w0,w1,w3,w31],[w256,w2,w0,w1,w3,w4],[w21,w2,w0,w1,w3,w91],[w121,w2,w0,w1,w3,w4],[w8,w21,w2,w0,w3,w4],[w121,w2,w0,w1,w3,w6],[w21,w2,w0,w12,w3,w6],[w8,w21,w2,w0,w1,w3,w6],[w8,w21,w2,w0,w3,w6],[w74,w21,w2,w0,w1,w3,w6],[w103,w21,w2,w0,w1,w3,w4],[w14,w0,w1,w22,w3,w6],[w2,w0,w1,w22,w5,w4,w6],[w2,w0,w1,w22,w5,w6],[w50,w2,w0,w1,w22,w5,w4],[w7,w2,w0,w1,w22,w5],[w18,w2,w0,w1,w22,w4,w6],[w18,w2,w0,w1,w22,w6],[w50,w18,w2,w0,w1,w22,w4],[w7,w18,w2,w0,w1,w22],[w2,w0,w1,w22,w13,w3,w6],[w7,w2,w0,w1,w22,w13,w3],[w2,w0,w1,w22,w3,w25],[w10,w2,w0,w1,w22,w3,w6],[w10,w7,w2,w0,w1,w22,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1111 [9478707776030150408,2255341108715324,9694852006140739723,2157761775825094278,10052072752916472360,14425046649040970207,9809553069812774131,11664211013427097404,1725467936101963770,4332479480917007858,3614332354785223135,10018307544348500930,3684764859507008002,7188457661189857928,67978264181711327,4071407492295712783,17546550874450639932,10086125757356197917,2158280516626294923,16085483422287346715,3730048347065496753,14245412546050143774,13849610933011428291,14081381592785259267,10282706563822793667,16988420839454138243,18353272301830660075,14226734575374596893,12912694372007534467,14533642917466321859,16414408841088594867,13990441635573805921,4360544141814182787,17834782213711324035,14663930615891724317,14029240109340000456,144128034535951536,9489611220723637746,144129154465521442,154180339814664962,3458809095230715931,232138514272042123,2159679087915467231,4375440560839835467,873120200183742943,13969922516171989471,16299242842259426081,9494364130223809073,17041588919776192,3729863159284179507,13597426363444895219,29145834384925496,12804931892464220006,189678310105856404,5484805634930898800,434112413102636463,8536123394112270455,8596132861625768807,11912560166231325352,13306633370836447418,4929711181999513080,12805624095141731174,12877121282846763841,13527453645023210226,12771288463260871467,7225738611110685531,4912050004800792091,3110663089391606635,12878191228741915103,4908408314013625222,9417794114995039108,15695944869412277803,11355727827755768169,11069483609449674649,3329763071856161971,13450512840983176171,13449255533133369775,7718598821673504944,13021511368306441355,12369587011617677108,12817029099292961621,7790657645894876855,12310622502781692378,12252900037391985049,12295872351448181145,3360217183687752763,17852468197533195677,14604537763594939165,8938493100743442903,14544825593166808405,12946296679109096391,8943575929507763024,10352452483265815137,12590562948124944849,4084820304478450575,16950914244239624971,16995436841358242739,12818330699069765851,816644240350363059,14693840549363518267,3513708399663428403,14064962206517414668,12402333083789611712,15847000644858720435,12948951961028635451,16085483701570143166,12691721752413453249,877131835764321854,878416551360539819,13672559647826675400,877140190784328627,13311139646484984113,4322324463071466931,15851431792332835835,14101152219942032363,1493094306610]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w2,w0,w1,w257,w4],[w2,w128,w0,w1,w3,w4,w6],[w2,w128,w0,w1,w3,w6],[w7,w2,w128,w0,w1,w3],[w8,w2,w0,w22,w3,w4],[w2,w0,w12,w22,w3,w6],[w8,w2,w0,w1,w22,w3,w6],[w8,w2,w0,w22,w3,w6],[w2,w0,w1,w176,w3,w6],[w76,w2,w0,w1,w3,w6],[w2,w0,w1,w22,w3,w6],[w7,w2,w0,w1,w3,w88],[w278,w7,w2,w0,w1,w3],[w2,w279,w0,w1,w3,w4],[w10,w2,w169,w1,w3,w4],[w2,w0,w169,w1,w3,w37,w4],[w2,w48,w0,w1,w3,w4,w143],[w2,w48,w0,w1,w3,w143],[w258,w2,w48,w0,w1,w3],[w2,w48,w0,w1,w13,w3,w4],[w2,w48,w1,w13,w3,w4],[w10,w2,w48,w1,w3,w4],[w2,w48,w0,w1,w3,w4,w6],[w2,w48,w0,w1,w3,w6],[w7,w2,w48,w0,w1,w3],[w2,w48,w0,w1,w3,w37,w4],[w2,w48,w0,w1,w3,w4,w80],[w2,w48,w0,w1,w3,w4,w58],[w2,w280,w0,w1,w3,w4],[w7,w2,w0,w1,w3,w61],[w14,w0,w1,w61,w4],[w2,w0,w1,w13,w61,w4],[w10,w2,w0,w1,w61,w4],[w2,w280,w0,w1,w61,w4],[w203,w2,w0,w1,w61,w4],[w2,w0,w1,w61,w6],[w7,w2,w0,w1,w61],[w15,w2,w0,w1,w61,w4],[w10,w2,w0,w1,w3,w281],[w385,w2,w0,w1,w3],[w28,w14,w0,w1,w3,w6],[w28,w69,w0,w1,w3,w4],[w28,w2,w0,w1,w13,w3,w6],[w28,w7,w2,w0,w1,w13,w3],[w28,w33,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 981 [17502428816602973664,12344898871131163677,17340281320794462539,1564359330049000235,13453858840054010859,12948695414871029168,16085631973459735989,6603699790180908993,13425476073895621535,3556536971948603963,13093595920692128531,8049898441132788410,16108156491452030905,6980576260005821121,1872249635397259447,13448109063493364275,10643044637196931811,13776757539070792633,12948363017446833853,2103974732131857299,10321471048255143315,18166953281981259251,6128270401449576945,13824146036957723403,5429967017316422579,4173591906712570715,6148463197473807931,15842780423329131323,12330252539962022875,1093282736484625237,11791546680455713725,12818112815922146218,14824042078582521811,5428160011501440498,6137329126332719327,6149699722875591468,6562118122549357643,14034717324541797178,4765479523473707200,12834768243830518850,13813864649648067761,28750421393808965,1157829823800900353,5420427445776331188,9814323492132036080,13065144510145592115,17535710029589820208,13356325434734636317,13527319435445120565,12788823656639625909,8072256831740517877,6559723614535282695,6558850062635894198,18088063276082987099,1422325974808893771,12327969360718607123,3700724270774856533,4518714836470592703,6173051564448146267,5094050727673847723,4733732997635815092,4735002203421062329,7213389310032823339,5430102642214525798,5995228280216896587,9647569340713972195,2257724072894406485,461089011027387816,14694434130353859486,434034543664434355,16068860727102536454,4590373908332150737,12683930965211046741,18110486701280656143,2808848138707853363,1134819437950711846,5212991624176358216,308039242644335461,3098744090909539323,16087387693251855028,18353272301957952225,9598631735651986717,16515599119114293727,9503662848102194747,873168317337863615,6918285678000332629,3748201034063675318,2158354648367346149,28462233916667182,10931093180443504646,12686922153560584601,13105766278605913655,16982721799973287248,2178231416562769884,8897705500378792224,17396875352472512000,2305031564583738653,2158879945225527065,17370156416490213774,6557811574587658075,2399554744557568]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w28,w2,w0,w1,w3,w25],[w2,w0,w1,w219,w3,w4],[w28,w2,w0,w1,w3,w31,w6],[w28,w7,w2,w0,w1,w3,w31],[w386,w2,w0,w1,w3,w4],[w28,w2,w0,w1,w3,w91],[w2,w0,w1,w43,w3,w4],[w28,w8,w2,w0,w3,w4],[w2,w0,w1,w43,w3,w6],[w2,w0,w1,w43,w3],[w28,w2,w0,w1,w3,w37,w6],[w28,w2,w0,w12,w3,w6],[w28,w8,w2,w0,w1,w3,w6],[w28,w8,w2,w0,w3,w6],[w74,w28,w2,w0,w1,w3,w6],[w110,w2,w0,w1,w3],[w28,w7,w2,w0,w1,w3,w37],[w28,w103,w2,w0,w1,w3,w4],[w20,w2,w0,w53,w1,w3,w4],[w14,w0,w53,w1,w5,w4],[w14,w2,w0,w53,w1,w3,w6],[w14,w2,w53,w1,w3,w6],[w2,w0,w53,w1,w5,w4],[w18,w2,w0,w53,w1,w4],[w2,w53,w1,w3,w6],[w14,w20,w2,w0,w1,w3,w82],[w14,w2,w0,w1,w3,w82],[w14,w20,w0,w1,w5,w4],[w14,w20,w2,w0,w1,w3,w6],[w14,w20,w2,w1,w3,w6],[w20,w2,w0,w1,w13,w3,w4],[w20,w2,w0,w1,w3,w4,w82],[w20,w2,w0,w1,w3,w82],[w178,w20,w2,w0,w1,w3],[w20,w2,w0,w1,w5,w4],[w20,w0,w1,w3,w5,w4],[w20,w0,w1,w5,w4],[w75,w20,w0,w1,w3,w4],[w18,w20,w2,w0,w1,w4],[w20,w2,w0,w1,w3,w4,w6],[w20,w2,w0,w1,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1072 [18089829385246956458,11069777174700471637,9847397292303130107,13126633119740017459,12858475932183698273,12804907201675901874,16076640189204969876,12903845724916939489,13196234886286296171,11067678664060846769,16081096981597172920,2173931375238548064,2128401108491273284,10024224618988757471,3798306228125734451,16005215362070690027,13020780926986334675,3589882698032324276,17374811151197115131,12736097652115750173,18096302307382262544,10658872136287685390,5430192430264347539,16130646852047680691,4259840227127049953,6173061927712911839,2157736400418452395,16999750207216517951,16999750207223316147,3696306870156140024,4273667525308184651,17428714362658349535,17562052688009436662,16122638154646658845,807605265873370353,1241774053815082763,4275415439652402367,17425475451001441035,2093676479148457501,13113879141205270301,13241707833460907920,11348224280682942931,6149595737700110716,2124741474532395900,8997025474420011487,5815024239245015867,4535651761917594451,18031913742567553374,3312606561866124829,16082404821644999184,4680272682874675714,13123940887392431606,17820794240685776178,3310233884347621421,16078446613604867920,489708735887619842,17411483283190047328,18031189163886993453,12518559640223440941,15797400140026928913,207064031372509919,598548259405834,13475578894461574658,795785027437750713,6917566527565864995,7836313889544527968,11664658045348087404,4300988211804126011,12759062430483668955,17557981878852181156,11941214947489009709,13441736192828351914,15724946177267727795,361096111320129283,27035551223906862,207108202866875942,206921494687431870,11610503912119729343,3313224556153799391,18067225347358433632,12950806520767838817,2390842109503548925,1359936665597082465,6584813591596870052,12084768015169484666,13447947845658966954,12288196025591028612,16116818418889112411,13450727865627572242,1417004097989144821,13512409303112985393,7353170629908632287,4910612856111636994,9010738497632306,17879853608592400418,2765219568910577965,13524909678029122331,15830682840219131915,144872458385698293,3543759090565131040,2297167802962773512,18210429535471722371,17870427438480138541,1309967099197845805,4768734911553220088,3313723686733030111,14631263362582847602,140225126979203787,15574011045970929152,153599693633498613,3891215656940609567,2512869917032767672,18035677682431307259,9466898433370104365,12300837712431850331,3615822845076593578,13525921956975475336,1018622559546682293]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w20,w2,w1,w3,w4,w6],[w20,w2,w1,w3,w6],[w50,w20,w2,w1,w3,w4],[w7,w20,w2,w0,w1,w3],[w7,w2,w0,w1,w3,w282],[w2,w163,w1,w3,w4],[w2,w145,w0,w1,w3,w4],[w2,w145,w1,w3,w4],[w14,w2,w0,w1,w5,w4,w6],[w14,w2,w0,w1,w5,w6],[w50,w14,w2,w0,w1,w5,w4],[w7,w14,w2,w0,w1,w5],[w14,w0,w1,w3,w5,w6],[w7,w14,w0,w1,w3,w5],[w14,w0,w1,w13,w5,w4],[w10,w14,w0,w1,w5,w4],[w14,w16,w0,w1,w5,w4],[w11,w14,w0,w1,w5,w4],[w14,w0,w1,w5,w4,w6],[w14,w0,w1,w5,w6],[w50,w14,w0,w1,w5,w4],[w7,w14,w0,w1,w5],[w14,w0,w78,w5,w4],[w15,w14,w0,w1,w5,w4],[w15,w14,w0,w5,w4],[w42,w14,w0,w1,w5,w4],[w75,w14,w0,w1,w3,w6],[w75,w7,w14,w0,w1,w3],[w14,w18,w2,w0,w1,w4,w6],[w14,w18,w2,w0,w1,w6],[w50,w14,w18,w2,w0,w1,w4],[w7,w14,w18,w2,w0,w1],[w2,w202,w0,w1,w13,w3,w4],[w10,w14,w2,w0,w13,w3,w4],[w14,w2,w0,w1,w13,w3,w6],[w10,w127,w2,w0,w1,w3,w4],[w10,w14,w2,w0,w1,w3,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1060 [18060759118152594618,3311786347242303789,8621893693471570610,6583033584756237855,13094879202035533240,18282547659181635003,17893414834463031597,13320394404288766509,7061401084794428589,13676219525488651770,2842374684487761355,13279890121815991730,17153636737224945147,11771146819125754538,13284364037374808378,12302527595084393979,3833343544136542810,11791455256921163052,16658255250476621994,6945083332143160897,5411994261018133216,11665482421393594773,208324957206128037,16693337118872823598,795794711407959621,13672562482419337987,4265803781710704062,4268198783372998891,4273165128045768184,13744351318961490699,13672575195757144893,13669466316728090046,7072341062359133683,9442979605217057771,3187094271848615067,13889878824779461315,16992413428288961458,12383557412364958699,15802246033026309035,15869501102058364124,16955187126445464379,14640300638116568043,13527629296317813723,12334246865459153971,940457013013130411,3227689140284623916,2952303070612942899,16108121324482726064,12837713806206219826,189677887795465016,18210502503433963696,2265765093536557,3665802050820157579,2315327433836530872,2895553836592812280,17521591758767042590,3311495045379302189,3665686179996283843,17640092725104815609,3310150321499730733,12691706846519357972,3802378567122094264,1090190926009987618,10605406169690218016,14142111298282713634,16079613045694017012,2512764697806944066,915282629236536116,14430341676965605579,12915395517130519748,12739289937052153036,14824927770262145800,17560885913178131892,16085591428989902725,3311028492240289538,15797460959214103378,3311188931845765965,16096760018011086772,13705262714143881266,17056331215179480509,4818635941653377968,13024501241092517374,14822685934768958963,10055134101147159988,13313481301785978048,13887609446045027516,14642553361070306500,4374054003125830603,14631293363177046796,879106975190420683,14684844947879505067,6065771191651720972,239499793379674892,14684864183768450622,2440986186378724063,5971645335413492510,13308981333828958388,16072418582098947580,16078004098865956898,9008074961319490,2833572498636474544,41990317797465995,16126136432287074480,16285581410172013394,14934744835237883379,13844630275556768948,10019755864988397044,16299250727436562571,3221412956683247793,4317582203825106098,4268159209044699963,5493172922302475768,14064953580889848627,12336353560868633778,219281355473644715,5971495805174804491,14103280874621352639,13992112550599208438,13668533579171969843,3741140760357749502,14893416526221860667,12736965616618163078,12910750859948208330,7449388310011626188,11975880117476857739,7124545839852347254,690994]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w14,w2,w0,w1,w3,w25],[w10,w14,w2,w0,w1,w3,w6],[w2,w77,w0,w1,w3,w4],[w8,w14,w2,w0,w3,w4],[w139,w2,w0,w1,w3,w6],[w14,w2,w77,w0,w1,w3,w6],[w2,w77,w0,w1,w3,w6],[w14,w2,w0,w12,w3,w6],[w8,w14,w2,w0,w1,w3,w6],[w8,w14,w2,w0,w3,w6],[w39,w2,w0,w1,w3,w5,w4],[w39,w2,w0,w1,w3,w4],[w2,w19,w0,w13,w3,w5,w4],[w2,w19,w0,w1,w5,w31,w4],[w2,w19,w0,w1,w3,w5,w6],[w7,w2,w19,w0,w1,w3,w5],[w2,w19,w0,w1,w5,w4,w58],[w2,w16,w0,w1,w13,w3,w4],[w2,w16,w1,w13,w3,w4],[w2,w0,w1,w13,w3,w5,w6],[w7,w2,w0,w1,w13,w3,w5],[w2,w0,w1,w86,w3,w4],[w204,w2,w0,w1,w3,w4],[w2,w0,w1,w85,w3,w4],[w10,w26,w2,w0,w3,w5,w4],[w10,w2,w16,w1,w3,w4],[w10,w11,w2,w1,w3,w4],[w10,w2,w0,w1,w3,w5,w6],[w10,w7,w2,w0,w1,w3,w5],[w2,w0,w83,w1,w3,w5,w4],[w2,w0,w83,w1,w3,w4],[w46,w26,w2,w0,w1,w5,w4],[w26,w2,w16,w0,w1,w3,w4],[w26,w2,w0,w1,w3,w5,w6],[w26,w7,w2,w0,w1,w3,w5],[w161,w0,w1,w5,w4],[w2,w16,w0,w1,w31,w4],[w7,w2,w0,w1,w5,w31],[w15,w2,w0,w1,w31,w4],[w113,w2,w0,w1,w5,w4],[w104,w0,w1,w5,w4],[w2,w0,w1,w68,w5,w4],[w2,w0,w1,w5,w91],[w46,w7,w2,w0,w1,w5],[w11,w2,w16,w0,w1,w3,w4],[w81,w2,w16,w0,w1,w3,w5],[w7,w2,w16,w0,w1,w3,w5],[w2,w16,w0,w78,w1,w3,w4],[w15,w2,w16,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1079 [1205375537993854906,3665801710051953817,11872015548556753079,13592534834964460977,16090380901602702047,15666462573286243922,11042064441861171603,7397687619141585833,6512537049717516861,16108024764640596154,4299316917526116674,5902654462313253802,12948898127472671397,10654015039878737405,16116830629726323423,14824121103964941122,14718572050837796807,12759506829659483636,10627550316814102773,4408648781130275133,11797983908528874207,12619895199653040410,12221257261068294554,18357721265225260861,14898983895243097389,16084880741755722206,18060336529948909906,17370841357062503736,798032128504701229,14209665229964249941,13448138673499745780,13165717944172682081,523672873805938913,11045952223746988827,9611490206994378827,12817374479275712363,7124531656949902838,6468685150974650041,11580250737651768219,17391677102358716325,12300837719586879021,17637835508977688485,17324128700207957549,6563908569479042605,12839589776435575999,17922268724542819320,6582898358609960907,15847010388518065476,17344858264888539423,16209232928776992557,13067952939660328463,12805452695263981050,16112625424138636792,10041760219302589298,10714548082035071883,6561211786489017529,6586063319175587254,9562467717560879899,13122188504806319544,16107202438197278897,10055155982317516146,5447467805872392987,6566852673423368927,6576458015492753223,13212254505018938715,10068794823033090533,16247606144753799713,10055398933878871921,6150522176004676369,6610083269225837279,13453759187433958897,1006760930281649493,1974295633483357091,4702285894159577271,8277483271612903425,5411926412401001593,13023129052152230623,13891122113835024388,17992297263710874037,5839854851506034477,3178823218064993777,17974674344524470963,12970967270412149312,13526767853484328001,5901095596296846921,12989016987772511262,6064578165263836600,4158323957760809758,13452498032817581365,6622312308103525690,5822999146838799701,12877290326876237301,6091996205698953441,3311625824110799755,7389037146114638071,815350767027335600,12982518090120770443,1956058136185162168,4907586734262432290,5508711072525066676,2184778086752642366,7545265964998652388,1946039391799652962,4486292074514281536,16334625303801409715,2173904586504091378,5815566948760324280,16091893978784669251,3841995853647895648,5850392692314713003,10115330320716608277,1954932866771783048,6071269297340159012,12336392627093714187,12914841296403906129,6086816500200629530,16100656406050748602,5927013778347897730,1469]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w2,w16,w0,w1,w5,w4],[w2,w16,w0,w1,w44,w3,w4],[w2,w0,w1,w44,w3,w4],[w130,w2,w16,w0,w1,w3,w4],[w2,w16,w0,w1,w3,w65],[w81,w2,w16,w0,w1,w3],[w2,w16,w0,w1,w3,w6],[w2,w16,w1,w3,w6],[w7,w2,w16,w0,w1,w3],[w2,w16,w0,w1,w4,w58],[w11,w7,w2,w0,w1,w3,w5],[w11,w2,w0,w78,w1,w3,w4],[w15,w11,w2,w0,w1,w3,w4],[w2,w0,w1,w55,w3,w4],[w11,w2,w0,w1,w5,w4],[w11,w2,w1,w3,w6],[w11,w2,w0,w1,w37,w4],[w2,w0,w78,w1,w3,w6],[w15,w2,w0,w1,w3,w6],[w7,w2,w0,w1,w5,w37],[w93,w7,w2,w0,w1,w5],[w7,w2,w0,w78,w1,w3,w5],[w15,w7,w2,w0,w1,w3,w5],[w15,w7,w2,w0,w1,w3],[w140,w0,w1,w5,w4],[w2,w147,w0,w1,w5,w4],[w283,w2,w0,w1,w5,w4],[w162,w0,w1,w5,w4],[w2,w0,w131,w1,w5,w4],[w2,w99,w0,w1,w5,w4],[w284,w2,w0,w1,w3,w4],[w2,w0,w64,w1,w3,w5,w4],[w2,w41,w0,w1,w3,w5,w4],[w15,w2,w0,w64,w1,w3,w4],[w15,w2,w41,w0,w1,w3,w4],[w2,w41,w0,w1,w3,w4],[w15,w2,w0,w1,w3,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1029 [9359185577592862342,816075159013442594,2186572697452118197,3310848913022760264,9430336090008641352,13092667302336723846,17835062837110064965,5411994261503313965,13207016680628898713,13439549822805925637,6581313058519888055,16535977779984106207,12786527806711903665,11598270637908120917,13520076242146399576,16115384172967312051,17391550691728012674,3509248956814796589,3313054507139095467,6174816848720845688,8277435684301944783,12890809641106878045,2246836312642795653,3311753774210162257,16553030960991626664,12338660178744877310,9812774408377043635,7124436994928351835,4765285274724185535,13022738129045992514,5026551046622262340,4229912776498191172,1537769125036014259,5011121519080290085,4812146715616018754,2757685268797137275,1473927353345215270,2759467744553605950,628445955843886619,68084625551962952,11177463978508465186,5409127437514059252,7274129079635130911,1957832281677517793,12979924188788825870,10055170360709607600,3509221248211436616,6046669302398297018,3867085360717281845,1250662361794133903,10761979359811818843,13749352083260366745,9367363390543941053,6151742127128597429,17581877982065025247,14074685257237252877,11192995519906635602,4202794839691713114,3842013443805885899,10583324239041895253,5818882929815370419,12369994047401282389,4230022634533096533,3788336137769188019,6349843111278719915,7578990642645125918,1057081419488804285,16275909365802054603,18146511273373479731,17879217726001302401,3325077440977434413,4907593193992196831,5900848793470771636,7712045193336381230,3135115733456609764,4619315547936074603,3942537584457313070,2462172982681188019,2179772022497109682,3110697802661277875,121635538013173428,5035054363374263040,2162823042864178462,3100172017052156388,6464165474086420482,12906825806288949983,16150665140168306864,4733285082112983729,4899973022465348382,4500785305269262421,5452057441289847835,11965486323608256587,8376725286235112159,4931921261362307851,11965497424016519344,5783038971960734203,17911624476327525309,13295297265225996589,13093166646259119541,5425530891297665457,13815841421861477371,17849946453149016255,12736093868522834221,16095784116611140447,13516111023037177136,11871]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w15,w2,w0,w1,w73,w3],[w15,w2,w0,w1,w5,w4],[w15,w2,w0,w1,w4,w58],[w160,w0,w1,w5,w4],[w2,w211,w0,w1,w5,w4],[w103,w2,w0,w1,w5,w4],[w129,w2,w0,w1,w5,w4],[w10,w2,w0,w1,w5,w4,w115],[w10,w2,w0,w1,w5,w4],[w2,w0,w1,w264,w4],[w39,w2,w0,w1,w5,w4],[w39,w2,w0,w1,w4],[w2,w0,w1,w5,w107],[w2,w19,w0,w13,w5,w4],[w2,w19,w0,w1,w5,w66,w4],[w11,w2,w19,w0,w1,w5,w4],[w2,w19,w0,w1,w5,w4,w6],[w2,w19,w0,w1,w5,w6],[w7,w2,w19,w0,w1,w5],[w2,w19,w0,w1,w5,w4,w89],[w42,w2,w19,w0,w1,w5,w4],[w150,w0,w1,w13,w5,w4],[w69,w2,w0,w1,w13,w5,w4],[w69,w0,w1,w13,w5,w4],[w69,w0,w1,w5,w4],[w10,w2,w0,w13,w5,w4],[w2,w16,w0,w1,w13,w5,w4],[w2,w16,w1,w13,w5,w4],[w11,w2,w1,w13,w5,w4],[w2,w0,w1,w13,w5,w6],[w7,w2,w0,w1,w13,w5],[w2,w0,w1,w86,w5,w4],[w387,w2,w0,w1,w5,w4],[w10,w33,w0,w1,w5,w4],[w33,w0,w1,w5,w4],[w10,w84,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1019 [16073904796031696819,12660520133435742610,1006765301110406139,16361006507050065891,1016448736431158779,13057065929280292448,4621221121567165264,3121526756227952116,12991357563918028315,2789007194686458708,7771293161176056498,209749378850766955,17429523487851282978,12335891940473816621,3823181364462303925,9419316770200314852,2179930833207700267,13080902182354664115,308050937831448810,12914833528746716043,12876230227079051953,13453847841714441026,2501261799569153866,4488025713758612258,12875878224808229552,12346826610786349750,3678141567751400299,459369397131150114,9274331667244548224,10052043193106595891,289424455141732488,2184125831550461022,1016417333421162976,806144625495803488,30117874347475723,11736145530875162104,6498127678267862515,1979945495211451103,3310606281903026203,3312576608000149546,16108778316674157466,14568578239941180066,373243197348247264,6260061804759803166,7712889900656275637,13295717752606666880,17411724625571215801,69999770142632493,17993334263093373426,16091558139655354925,4308644065488616098,9815854336183234715,12889174281946695775,11736245756355119234,12889085727190167027,13598894150195362692,12889175383871270387,9476642116257746102,9839160174891022467,11736246459215218700,3310770801846398452,16087987116166739142,17332998099799242674,4769500219174525741,11169051179776123615,12682277325478866944,10030053722265598136,13165761179808719771,13382649358794295736,13382650495645051065,1956253450471745064,16287471118944678434,16112643320080611763,2173180931286895794,844577961992642696,4969353352506280832,13302328020807355087,13782421903386553849,629588229433125052,14042095663333518832,6668517426082885105,12971563237231336347,4506814774157371577,12949027172358899892,11235244352489867001,13339500172480724403,16946465833704196537,6035632310052195995,5998402387129846197,13599638989588064691,12889191272806587196,16072797867397412556,11192936209226252210,7545371655394948159,10067249348870256155,3311204416690521092,795784634754970700,7389015125097040051,815354612005182347,10046558300484088715,12837664119792376731,17908215232865368200,7746191946462231597,10059966213107746944,1956253450874520050,4476728319607419426,14042095832257015288,10018451023122411004,10054488512606011874,3713495167244885891,9839098582965158016,2224]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w2,w0,w1,w13,w5,w4],[w204,w2,w0,w1,w5,w4],[w2,w0,w1,w85,w5,w4],[w10,w2,w0,w1,w5,w4,w25],[w10,w2,w0,w1,w5,w25],[w2,w0,w1,w5,w25],[w10,w2,w0,w1,w105,w5],[w10,w26,w2,w0,w5,w4],[w10,w2,w16,w1,w5,w4],[w10,w11,w2,w0,w1,w5,w4],[w10,w11,w2,w1,w5,w4],[w10,w2,w0,w1,w5,w4,w6],[w10,w2,w0,w1,w5,w6],[w10,w7,w2,w0,w1,w5],[w42,w10,w2,w0,w1,w5,w4],[w144,w0,w1,w5,w4],[w2,w0,w83,w1,w5,w4],[w26,w2,w16,w0,w1,w5,w4],[w90,w26,w2,w0,w1,w5,w4],[w26,w2,w0,w1,w5,w6],[w26,w7,w2,w0,w1,w5],[w2,w16,w0,w1,w44,w5,w4],[w2,w0,w1,w44,w5,w4],[w130,w2,w16,w0,w1,w5,w4],[w11,w2,w16,w0,w1,w5,w4],[w11,w2,w16,w0,w1,w4],[w2,w16,w0,w1,w5,w65],[w2,w0,w1,w5,w65],[w81,w2,w16,w0,w1,w5],[w2,w16,w0,w1,w66,w4],[w2,w16,w0,w1,w5,w6],[w2,w16,w1,w5,w6],[w7,w2,w16,w0,w1,w5],[w2,w16,w0,w78,w1,w5,w4],[w15,w2,w16,w0,w1,w5,w4],[w2,w16,w0,w1,w4,w89],[w42,w2,w16,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1074 [12693589477723998640,700794320399138822,13286475468496980152,9478820166875119841,13513253577044309259,2158700922232418792,12805452727027731250,9817918154050761144,10036469875732501215,17708962084990191630,10043294766717266989,16107272238822623408,1119343899304300482,9851774523907016758,9837321225277245579,16085600807770098847,10053453886403950386,4491021991927501752,17907245263241939723,1119347402521218093,13513253578521229398,10055301616628185224,9799842522324829711,12743489299667779584,10052109412142844038,13297755882755998792,12957664855447341067,1093990839453874360,13533145290342356096,17921743623950301320,9547887061806841133,7203739461536274612,16771194866214078464,795786573759691184,13118877060185652403,9852800630161869241,2102606361967234739,17435834060179844600,15195017292362414216,6987437273884887179,16096138697065157343,9455463285777773746,9659989401146006408,16744653961459107343,9279817371298092529,13261954309290382047,3311002524091101704,122969792773655373,16112642645634849536,2729196964812537810,1973058251370917918,627296976014154603,207973853525817776,815349319542505540,13269229305595224799,17994613677393381560,6685362739505749549,4322661742060733083,17677675863924978491,13381244254608891437,17561852209543430371,12942003491296730669,13889350698418320217,3311641923234612016,11172475455906028334,901862378396388507,9809717340700602568,16104359855914944642,17811628971487103202,10045481734758774935,326663976673551910,16117870654797089540,808594323988319202,10055274415080911627,16347926473343986436,2493666184891698365,2670398962570843323,2488276750161785928,16347860571300341752,9655205183711053958,17431195005217558408,3312448484160698378,3311087289755367550,5730082988253075484,10211718147663169678,12733172447603515355,13045571691577378128,795823265081611088,11599600868082098421,17073683485802333059,16347931801366507000,6163224666031311752,12989545166489657992,5231925273374443656,13261756111894381029,3312650353080793216,9491527727143868627,17936480484631377285,6412613451891695149,6266778640624908334,16506244465367562459,16095551567987662724,11600961680950255586,12935327282151505496,17522935477557570442,13262128809228196792,2891883074188684793,5227495339284007682,17691250800978855973,15409116636197822624,11664074707432528987,4183654437652546089,4919551359604967859,6026083629939691419,6691542401021221715,16116727172619525154,15195090364538167362,16522913141464560944,168777153]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w7,w2,w0,w1,w5,w66],[w15,w2,w0,w1,w66,w4],[w154,w2,w0,w1,w5,w4],[w2,w0,w1,w120,w5,w4],[w2,w0,w1,w5,w173],[w90,w11,w2,w0,w1,w4],[w90,w7,w2,w0,w1,w5],[w11,w70,w0,w1,w5,w4],[w11,w2,w0,w1,w55,w5,w4],[w2,w0,w1,w55,w5,w4],[w11,w2,w134,w0,w1,w5,w4],[w11,w2,w0,w1,w5,w6],[w11,w2,w1,w5,w6],[w11,w7,w2,w0,w1,w5],[w11,w2,w0,w78,w1,w5,w4],[w11,w2,w0,w1,w88,w4],[w15,w11,w2,w0,w1,w5,w4],[w15,w11,w2,w0,w1,w4],[w29,w0,w1,w5,w4],[w2,w0,w12,w5,w4],[w8,w2,w0,w1,w5,w4],[w8,w2,w0,w5,w4],[w285,w0,w1,w5,w6],[w29,w2,w0,w1,w5,w6],[w29,w0,w1,w5,w6],[w2,w0,w78,w1,w5,w6],[w15,w2,w0,w1,w5,w6],[w2,w0,w12,w1,w5,w6],[w2,w0,w12,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1007 [1052493459892837275,3311601852147868127,14191650934569130215,9849902716332930384,2932675656402121800,356592876012827694,10059641239392904516,17525952241537859136,6073588656493867718,2932525008796644063,614813789705516574,9164250501840061448,2922595653065061860,2171900632349400878,5815566948760324280,17992694496511729219,4919886684757430061,10027302126964998626,12974296096824460632,17691573296913576671,17678179696288038701,17691640731393373197,17500824472412458797,12734689973072476601,2462047186409077424,11212593259858812827,18226876012224574175,17487205471878094637,3314071942742979072,10055309942171075823,13718209830855010486,16140670115582163128,9532071719022931971,1124502085764690099,3039354202460643104,3603969387678775733,13069080647166676379,12732617584550030835,15824412706829115216,4818582349706026907,3312889707160229571,11192957876913609565,16130657044901650261,3312881584347659250,6909330317390093279,18280587936526361909,11409393929307544481,11183380927681397727,16072314850321870253,6150150968236945411,2160656757681823387,11201593526699876139,16109144924657996511,628445672269280515,16093816343590019211,16068918962861264258,12817000630708422403,17430413011176866339,2342024971257073725,12693876587120668687,9235244495854117384,5412748623506062832,16088136617627237880,1093515852629539843,4467274920061800239,2161550948897738784,10048707204277543499,16092491626206977931,2315448506575627779,12732484554476102171,13045577793975168505,3822161409809222960,16171122256920839138,31770735119380055,2461417672736290206,6072271814505031307,502502139985464144,3312600620738775996,3310340035854699315,16528480380480359195,13066362335165110449,18142961122223865336,5887013453629686077,8933952054900362030,13046377363810524059,6201263950422495408,10446161918548816053,16190743987819036339,3692480796838718288,5814346495797444179,2395338527941856011,11235130135756356571,795971565214489579,6031222946696784723,13382745201489155039,1432043723964726969,16192151360118848948,16112519568247430736,4464164050721946578,12890721652458780017,12948821025611927728,16077352639180518622,6141653941648342338,2184440112114652428,814392393828881723,4275474852022530495,16094198067050362197,15788485880476728083,6885990833649278939,6616918010219454254,12948856209983989051,12950737204996158398,12705462819707624947,12431927146282569904,14218916062419434296,1431955234339097424,4464539524227027900,9940492978289858001,16072849958724942719,17657295503712370451,16112537518124380477,4490212932882513106,5815656833751196639,21771]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_15 : List (List Nat) := [[w8,w2,w0,w1,w5,w6],[w8,w2,w0,w5,w6],[w2,w0,w1,w212,w5,w4],[w2,w0,w1,w5,w6],[w7,w2,w0,w78,w1,w5],[w7,w2,w0,w1,w5,w88],[w213,w7,w2,w0,w1,w5],[w15,w7,w2,w0,w1,w5],[w2,w0,w1,w388,w5,w4],[w284,w2,w0,w1,w5,w4],[w2,w279,w0,w1,w5,w4],[w196,w2,w0,w1,w5,w4],[w2,w0,w163,w1,w5,w4],[w2,w163,w1,w5,w4],[w2,w145,w0,w1,w5,w4],[w2,w145,w1,w5,w4],[w2,w0,w1,w5,w389],[w15,w51,w0,w1,w5,w4],[w15,w2,w0,w64,w1,w5,w4],[w2,w0,w64,w1,w5,w4],[w15,w2,w41,w0,w1,w5,w4],[w2,w41,w0,w1,w5,w4],[w15,w2,w0,w1,w5,w57],[w2,w0,w1,w5,w57],[w15,w2,w0,w1,w73,w5],[w15,w2,w0,w1,w4,w89],[w42,w15,w2,w0,w1,w4],[w286,w0,w1,w5,w4],[w2,w214,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_15 : LevelN true s16_T 6 s16_d_6_15 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1009 [18280713281810349555,795874536312746557,8985840087624561125,14538147066883518943,2679062691591695863,3312878780763409163,17670768510077606877,4465254505986642237,16103854385815347010,12889191752290662179,13064797783232294485,5827864908927728057,816653531712893109,7545371657433208075,217166788057150050,794116027754067285,13741486283818741771,3509765226393234238,16515601318137149525,14750708297825824947,17351450931736819024,12739192052399727645,9923753181881426122,3174005350589027596,3833250337357197535,3183142429854429407,9584749969129034437,6004806649981475669,16072312658755575755,17894369489306603922,6147627644080202301,5820151612268350667,15842577033049816563,13455307480047235899,15042239739775910716,13019896609336810459,17879067517313532620,14198829544411160449,2931949324462567504,332030021178623664,3508501520453402628,5206165568998088838,577366798483601588,7091032549706722048,10017206386177507874,4038410230068077576,2761975294211688627,16431586307662584606,12816996228966058801,698591499780833837,4611723427693601342,16094091440510066756,815350758439258403,289424455409873819,3336643815389914206,16150477836646236896,3595031406218052131,5900874410936193205,4468184401391343662,2584835640392549380,16150717634262867535,815350674180030531,136284478678187509,2539459204870015840,3692371945710420002,5998218782360439563,16109443976697750018,4463665506015901971,10055389106868051811,279088134301005256,7091399867720618058,7801692501418387890,11186710516426498271,5816877224560967694,13302369083668536075,3310717694955961848,2776100000585024661,10067890622918305830,829507324509963272,9240807991504240821,10055310079604023176,3521686313847617119,3737859445342543344,6555322639632086359,16115337387850042251,12915749512390466864,14250619587630654859,16069703234089870837,13137808692050706353,10016865342305554656,4464487046834379915,5814346477101835715,13453435021093107891,16538130395111666488,13309352818448578738,1007490061715967480,4465525589270301667,12818015895636249552,3714153871690299576,13642562331346138251,14729081587449332,4901412139285029424,949692938066473951,18342945594194670559,6617233483348268317,6927204748184707723,13308137045363925426,2363035983620989448,2775974540365987872,3675465872065439782,9850278382727939152,1434497205]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_16 : List (List Nat) := [[w215,w2,w0,w1,w5,w4],[w2,w0,w158,w1,w5,w4],[w2,w159,w0,w1,w5,w4],[w2,w390,w0,w1,w5,w4],[w156,w2,w0,w1,w5,w4],[w200,w2,w0,w1,w5,w4],[w2,w0,w157,w1,w5,w4],[w2,w259,w0,w1,w5,w4],[w2,w0,w1,w126,w5,w4],[w391,w2,w0,w1,w3,w4],[w2,w0,w1,w205,w3,w4],[w2,w164,w0,w1,w13,w3,w4],[w2,w164,w0,w1,w3,w6],[w7,w2,w164,w0,w1,w3],[w2,w0,w1,w216,w3,w6],[w7,w2,w0,w1,w216,w3],[w392,w2,w0,w1,w3,w4],[w2,w0,w287,w1,w3,w6],[w75,w2,w0,w1,w13,w3,w6],[w75,w7,w2,w0,w1,w13,w3],[w10,w18,w2,w0,w1,w4,w115],[w2,w0,w123,w1,w4],[w18,w2,w0,w1,w107],[w18,w2,w19,w0,w13,w4],[w18,w2,w19,w0,w1,w4,w6],[w18,w2,w19,w0,w1,w6],[w7,w18,w2,w19,w0,w1],[w69,w18,w2,w0,w1,w13,w4],[w10,w18,w2,w0,w1,w13,w4],[w10,w18,w2,w0,w13,w4],[w18,w2,w0,w1,w13,w6],[w7,w18,w2,w0,w1,w13],[w10,w18,w2,w0,w1,w4,w25],[w10,w18,w2,w0,w1,w25],[w18,w2,w0,w1,w25],[w10,w18,w2,w0,w1,w105],[w10,w26,w18,w2,w0,w4],[w10,w18,w2,w0,w1,w4,w6],[w10,w18,w2,w0,w1,w6],[w10,w7,w18,w2,w0,w1],[w10,w18,w2,w0,w1,w4,w80],[w26,w18,w2,w0,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_16 : LevelN true s16_T 6 s16_d_6_16 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1016 [3461873273881635254,11182526057340486915,13081702422186544027,11168932938720676688,11734402025935327,11172112040372078256,4157016748392206816,481746485841842179,5815613061400128256,579569438089754635,2486517517835724901,5815609349284496452,815350838509910027,10055135293502251624,815348592978636352,10034620036290587059,5309943020893019019,10024491895578571743,5815558773900163174,17595045539285601035,5816597156547234605,12853952519484425227,795946560298016553,13045554116174068149,4990896242474813872,6860072205958792499,15361207167669917083,4986404187671633419,1006566660021368900,13970037637700681501,12865418707503462579,11207410582723358896,795823265081134581,8531893598034080835,1844641084895140610,434052079305116491,4463423332745108254,5447467804760154148,5994626675258628016,1536191128676574008,6004761982290711347,1536191132971543011,3725579931069137887,1566888988116847595,10784807886490841435,882200521678730073,5994672727765599203,13148091393642223013,13022890140755932225,4193646911647346692,13428078436289276755,11230624202339228074,3184382778126742331,225799054401449883,8562507002022848,8022104971615159263,16623314489461706631,16622903907867110913,3666138866960244225,4917350710622860000,9358643019529617408,12732708949811709640,4463186233546444592,9995580543895911332,4890772520476096523,13262969526951362043,17906588886383214067,7785747457651898496,9995532525373143227,9803352059191769259,13474777550802659510,14447557206139936264,12747754771575862982,3946062825544922826,9830350895026780379,6803866672509709420,7800509149303550131,14848274979692281359,9279715645921238518,3527216743607438860,16720611632577708815,4259995899276076020,13045533889248038792,9358677629524150752,12961556737910606399,9712162372733078458,9839154690270475023,13349758947728066572,30236604266186422,14055594743397300352,9487830673970366150,4463159450228262968,3528635447862934500,16082627108176745439,9815740160660913219,9443911047207515848,12736998588307696748,12352389681427559216,7798884026628652012,17022458842798142344,7798945979516041275]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_17 : List (List Nat) := [[w26,w7,w18,w2,w0,w1],[w18,w2,w0,w12,w4],[w8,w18,w2,w0,w1,w4],[w8,w18,w2,w0,w4],[w18,w29,w2,w0,w1,w6],[w18,w2,w0,w12,w1,w6],[w18,w2,w0,w12,w6],[w8,w18,w2,w0,w1,w6],[w8,w18,w2,w0,w6],[w18,w2,w0,w1,w212,w4],[w18,w2,w214,w0,w1,w4],[w215,w18,w2,w0,w1,w4],[w18,w2,w0,w158,w1,w4],[w18,w2,w159,w0,w1,w4],[w217,w2,w19,w0,w3,w4],[w288,w2,w19,w0,w1,w3,w4],[w10,w2,w0,w1,w393,w3,w4],[w10,w2,w0,w289,w3,w4],[w10,w217,w2,w0,w3,w4],[w2,w0,w1,w394,w3,w4],[w2,w0,w1,w395,w4],[w396,w2,w0,w1,w3,w4],[w2,w0,w1,w397,w4],[w2,w398,w0,w1,w3,w4],[w10,w2,w290,w1,w3,w4],[w399,w2,w0,w1,w3,w4],[w400,w2,w0,w1,w3,w4],[w10,w2,w291,w1,w3,w4],[w10,w2,w0,w292,w3,w4],[w401,w2,w0,w1,w3,w4],[w10,w2,w0,w293,w3,w4],[w10,w2,w0,w1,w187,w4],[w402,w2,w0,w1,w3,w4],[w2,w0,w125,w1,w3,w4,w6],[w2,w0,w125,w1,w3,w6],[w7,w2,w0,w125,w1,w3],[w2,w19,w0,w1,w3,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_17 : LevelN true s16_T 6 s16_d_6_17 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 980 [4229095621676545731,13900017781010795532,1084313013160490688,16622903875724935364,16190458116191239681,12731871532697456114,792827805233980001,16121793800026733342,14574739063232514753,17344403467131433206,4464003876057385776,11834886729336077381,6776598784157625867,3528254448355536060,2164917551810415531,13669924462189027576,12912016992549389107,12734689968270930099,3725442313165815283,4267196897448111675,12745381299998678892,830137810335948979,7929595662233023755,16190972528464456763,12948222622725539058,13282204964573613552,9501428883987151536,5814344690395787791,3312340084492869131,7792702860449537814,830137810335871759,8986156776845966414,852374359585739743,8961612750509331423,3527128570501491820,12803929113051335435,13168719031584318048,800322075818131936,229695723508468507,16192872725222523059,2745800540138703744,12696610535434292066,13970368420484526848,7717880493847392454,814595205441153819,3705352034663296030,6982463670507825920,12683042677293768800,8072439581811704032,11065344469854827232,1005307976589227952,102329056505608551,12220934489189627760,11065651561366253824,13815240125693559329,8916154677505011991,3573490929470154363,5425484826364050222,12876401714655893433,1309178265356872482,16365591982555391006,8617486156044711857,12941541806557118905,2162633490005099700,3595031881284731367,3630571883079086931,8884224669251114782,7168423816992602521,2162011055301070854,8531893598232342551,1844641084895140609,21128288470584139,13020386191931539531,8897705812187388311,412527623443736422,28728570162477936,72074883826606102,8603975357121935280,13445944964822614454,13219867794946917556,13218471591041137527,794797399076861879,8863990723921513284,5438949460493709312,4907621799822838528,8864408671513955099,10717077970800325088,13095434035648857273,11771025955651853989,13454597726085000474,12298578375665752448,2208371005620724920,12327251212158327688,9847888836239220568,840578469384136842,8870059070279192843,8458855349018]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_18 : List (List Nat) := [[w10,w2,w0,w1,w67,w4],[w10,w2,w0,w1,w3,w107],[w10,w2,w19,w13,w3,w4],[w10,w2,w19,w1,w3,w6],[w10,w2,w19,w1,w3,w25],[w10,w2,w0,w1,w3,w25],[w10,w2,w0,w1,w3,w6],[w2,w0,w1,w67,w107],[w185,w2,w0,w1,w67],[w2,w19,w0,w13,w67,w4],[w2,w19,w0,w1,w67,w6],[w7,w2,w0,w1,w3,w67],[w206,w2,w0,w1,w4],[w2,w0,w1,w13,w67,w4],[w2,w0,w1,w67,w6],[w7,w2,w0,w1,w67],[w2,w0,w1,w67,w4],[w62,w19,w0,w1,w4],[w106,w2,w0,w1,w107],[w106,w185,w2,w0,w1],[w106,w2,w19,w0,w13,w4],[w106,w2,w19,w0,w1,w6],[w2,w19,w0,w1,w3,w6],[w52,w2,w0,w1,w3,w4],[w2,w19,w1,w13,w3,w6],[w52,w2,w19,w0,w3,w4],[w52,w2,w0,w3,w4],[w52,w2,w1,w13,w3,w4],[w52,w2,w1,w3,w4],[w2,w19,w0,w68,w3,w4],[w2,w19,w0,w1,w3,w91],[w29,w2,w19,w0,w1,w3,w4],[w8,w2,w19,w0,w3,w4],[w74,w2,w19,w0,w1,w3,w4],[w29,w2,w19,w0,w1,w3,w6],[w36,w2,w19,w0,w1,w3,w6],[w36,w2,w19,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_18 : LevelN true s16_T 6 s16_d_6_18 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 878 [13432905541889782240,13166121464482407845,16624782327329301942,1665780438411219217,8896703934556633975,11607097720077119489,4466036644966336682,13297625257297542117,13440351368152786871,12143025180617257239,1888618168085216017,9805948387375557393,2195469764730572314,7757142128302104171,7718741683443195934,7718734217780256798,17446792910296246046,9361394961841911101,18017701075825100968,16086477100317345341,11869882362888888931,13498796317723047256,4947944853995606363,17694044931030523428,2162963532637091389,17777598302355148295,12012303856678173217,3340126910071462686,6510835044428506079,11810027405329951262,9361395416651703646,16881248404543974901,2193780915840570801,11937387030699180772,3310180910997301162,9683829185276543098,814599302871298528,604572701033980895,11979008451851936735,17323941264261692600,7718732047000303165,12258360443146461214,12682671712970123787,16653866248796626694,16149480184555904513,7710327754829037169,2196459053020306295,13297550661537933915,4466069291171095979,7196539611129307078,11915012861376215102,7125153213176658618,4907647548069410304,504528366420445979,16243101458274654064,7743578511729114609,1241651696551728919,12592523787563687706,1657447838527681249,4464957838080306039,4463100316865361846,16099092207888490247,72586919619195507,17775947620223737601,8606792089798218813,2162538621149737952,2193670262017667559,13166299588339857376,12989625178969781686,17371990933988929766,13295391546307999501,12347537869641947061,4465237364309719819,3997924407530467671,4117047291665349474,4466006755483164945,12268895117715881157,11059451661170072225,12342028693361282585,3314294955977711897,1232362762646107435,18062922015009796492,4463377405931779901,12254599951952677495,15437771876686094267,6817]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_19 : List (List Nat) := [[w36,w2,w0,w1,w3,w6],[w36,w2,w0,w1,w3],[w2,w19,w0,w12,w3,w6],[w8,w2,w19,w0,w1,w3,w6],[w8,w2,w19,w0,w3,w6],[w74,w2,w19,w0,w1,w3,w6],[w2,w0,w1,w60,w3],[w160,w2,w19,w0,w1,w3,w4],[w129,w2,w19,w0,w3,w4],[w2,w0,w1,w13,w403,w4],[w149,w150,w2,w0,w1,w3,w4],[w10,w69,w2,w0,w1,w3,w4],[w69,w2,w0,w1,w3,w6],[w7,w69,w2,w0,w1,w3],[w2,w33,w0,w1,w13,w3,w4],[w2,w104,w0,w1,w13,w3,w4],[w2,w0,w1,w13,w3,w37,w6],[w93,w2,w0,w1,w13,w3,w6],[w7,w2,w0,w1,w13,w3,w37],[w149,w7,w2,w0,w1,w3],[w2,w99,w0,w1,w13,w3,w4],[w2,w268,w0,w1,w13,w3,w4],[w10,w2,w0,w1,w404,w4],[w10,w2,w0,w1,w3,w405],[w188,w33,w0,w1,w3,w4],[w188,w2,w0,w1,w3,w4,w25],[w188,w2,w0,w1,w3,w25],[w2,w33,w0,w1,w3,w4,w25],[w2,w33,w0,w1,w3,w25],[w2,w33,w0,w1,w105,w3],[w2,w33,w0,w1,w3,w4,w6],[w2,w33,w0,w1,w3,w6],[w7,w2,w33,w0,w1,w3],[w2,w33,w0,w1,w3,w4,w80],[w10,w2,w0,w1,w3,w406],[w98,w84,w0,w1,w3,w4],[w98,w2,w0,w1,w3,w4,w25],[w98,w2,w0,w1,w3,w25],[w98,w2,w0,w1,w105,w3],[w84,w2,w0,w1,w3,w167,w4],[w84,w2,w0,w1,w3,w4,w25],[w84,w2,w0,w1,w3,w25],[w10,w2,w0,w1,w407,w4],[w2,w0,w1,w105,w3,w167],[w7,w2,w0,w1,w3,w167],[w10,w2,w0,w68,w3,w4],[w10,w2,w0,w1,w3,w408],[w189,w2,w0,w1,w105,w3],[w189,w7,w2,w0,w1,w3],[w10,w165,w2,w0,w1,w3,w4],[w10,w165,w2,w0,w1,w3,w25],[w10,w26,w2,w1,w3,w25],[w10,w8,w2,w0,w3,w25],[w10,w52,w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_19 : LevelN true s16_T 6 s16_d_6_19 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1119 [1246172260637457843,1921723860199741771,4463375868113433311,9745210842786042215,10898131774672571409,12779961697383693816,18138964982398339860,12760311541591426877,12889203374933162917,1250612753096227716,12950870037846405467,6530520329414720419,1263046328493062821,1271350731410641178,17373390187783569589,15365709914661053757,18249675697741717372,17678077959785801021,10094664491574486589,10898131336255220241,7124560377120119788,1937741891016273403,12779890943895146913,8349524081361201685,1005307998607705902,16102259514609990487,7729380615333002594,16168036701002373499,13261334780792799362,17416663733324264520,172949379802920765,15723109602687299963,4267602286972974526,16130727687634137361,1491055681795374002,6535667612602405742,3183040111549946549,511354282634425055,13845761524885039206,18067057491627941582,5410259894917140288,18020360144520694545,17658918760916035040,17815671090353123808,7079688715168872626,6558841973762076763,14455645880433476,6919493879442965936,11059486865239341824,12686922153560683289,3098482797241563143,1842266185319702571,18090497383198866703,17703844429671258891,12948755486829647933,13155042622653083135,10358193268103004660,12935428332207660939,9274407769498886421,16551999525401166233,14042095580503588785,9778637577500469384,2252354563347295051,340466773976165876,13284311864621265513,10070857850740759429,1415117030083320712,4753735879864200097,14175128653376357343,2187390480581362866,3722380960129124396,11040779774572302650,12876370207584691634,9821078762290903842,17319572560480729947,64664135782107197,3573922621602596272,863299539820330255,6595582693811620693,18090497383199477595,6610065067423371099,13165353817918376107,11029515303950661185,9502435522020545713,13428346117351523256,10451460027536423447,16108126545770821833,17560442610601463746,12990641922854266941,576469562226464824,10032815698273143680,13812999265212259251,13022075565915611567,13066515980016268731,13489753910575584443,12372885305980966235,12804984189048148385,13166015917821637701,9417789588647252453,8897717875671726939,1043528379606440345,12746791525971360529,9852568715408569791,12037547564876913493,16209962847310676959,6581313470109060437,15058216628729372933,16074957604388829953,17705828334706750339,8871559668682193872,9502589790207061946,6128128038757334964,17920139237751066891,1690846236075226173,2911100695]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_20 : List (List Nat) := [[w10,w26,w2,w1,w3,w6],[w10,w52,w2,w0,w3,w4],[w10,w52,w2,w1,w3,w4],[w10,w2,w0,w117,w3,w4],[w10,w2,w0,w1,w3,w91],[w10,w29,w2,w0,w1,w3,w4],[w10,w2,w0,w12,w3,w4],[w10,w2,w0,w1,w60,w3,w6],[w10,w2,w0,w1,w60,w3],[w2,w0,w1,w60,w3,w6],[w10,w29,w2,w0,w1,w3,w6],[w10,w2,w0,w1,w3,w37,w6],[w93,w10,w2,w0,w1,w3,w6],[w10,w2,w0,w12,w1,w3,w6],[w10,w2,w0,w12,w3,w6],[w10,w8,w2,w0,w1,w3,w6],[w10,w8,w2,w0,w3,w6],[w74,w10,w2,w0,w1,w3,w6],[w10,w36,w2,w0,w1,w3],[w10,w7,w2,w0,w1,w3,w37],[w10,w160,w2,w0,w1,w3,w4],[w10,w2,w211,w1,w3,w4],[w10,w103,w2,w1,w3,w4],[w10,w2,w0,w294,w3,w4],[w10,w129,w2,w0,w3,w4],[w2,w144,w0,w1,w3,w6],[w7,w2,w144,w0,w1,w3],[w7,w2,w0,w1,w3,w295],[w26,w2,w104,w0,w1,w3,w4],[w2,w0,w1,w207,w3,w4],[w161,w2,w0,w1,w3,w6],[w7,w161,w2,w0,w1,w3],[w2,w0,w1,w68,w31,w4],[w2,w0,w218,w1,w3,w6],[w113,w2,w0,w1,w3,w6],[w7,w2,w0,w1,w31,w37],[w113,w7,w2,w0,w1,w3],[w2,w147,w0,w1,w31,w4],[w113,w270,w2,w0,w1,w3,w4],[w113,w2,w0,w1,w3,w271],[w113,w2,w0,w1,w409,w3],[w272,w2,w0,w1,w3,w4],[w2,w104,w0,w1,w3,w6],[w7,w2,w104,w0,w1,w3],[w2,w0,w1,w68,w3,w91],[w2,w0,w1,w68,w3,w296],[w46,w7,w2,w0,w1,w68,w3],[w410,w2,w0,w1,w68,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_20 : LevelN true s16_T 6 s16_d_6_20 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1055 [1270331083700667359,8579703892452907544,1636420433055079296,9633500281762722171,12762756527593845016,8176877192387360703,746265435639383815,13270748397216053008,10932411903975167925,1259619605612575385,17848109685797845883,13193138840679718189,8349692510791733734,1880166182625875825,17887733137331526170,13020717595185667003,11608741097462152117,4445926667639759130,16073769642785320442,1246112475055759507,1878460233720051993,11581774611089560543,11811634680400255921,3310527327852555227,1923236298344570813,1918898105979615765,17561100356551571994,5814447988717606973,16126596354794430645,16114690509361844563,4463372411659482771,10312772416679529353,17853570092868550933,16734796451912213821,10368761822673714673,2683580035110051605,2971795992193578257,12131437032364348383,1264591598043992346,13094798282028780570,6575520789035704011,12698253354142523169,10931433765151912184,1709036324590749113,11059513250202851505,3521686394979687961,8609494332914317498,8174044978468898683,7717367736773883831,18091377498665993339,13236449700866340785,13822356339045309975,12367779171490927539,1491055750444985173,13889350698955221614,1924544171547496752,3832797567742852634,9738614254812258604,2469738557644501727,2502099214413010454,13372508580947800498,13523107450385018388,16506037405117385643,12775337872320240561,13526911100558470676,16092136707378592698,12980142740841651826,1366075790981445042,13088370041990263268,1842442470641270299,12961706888488135258,13500133316947453274,15372230221282759137,13455261265820786522,6531815587014399317,13020219419133719738,16259501252356549684,2689136137343610357,7717792366026994354,13124973333854992836,16139646982428376562,8868005314247506800,1996584546385333009,4592669824025449758,1997551311810704353,7738991088099218750,13020383376910785314,10354305831326685599,5921103114294297131,12903012322487154101,5817164253259946922,13022206900107062169,6582948928022742192,12300239570594881368,16336951925121722412,17589565956984351553,10745101978987197841,13093567978319598617,5624807784756390682,6074044956029506846,7728760776902637855,570923]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_21 : List (List Nat) := [[w2,w0,w1,w68,w3,w6],[w7,w2,w0,w1,w68,w3],[w2,w0,w1,w68,w4,w58],[w2,w0,w117,w1,w3,w91],[w46,w7,w2,w0,w117,w1,w3],[w2,w0,w117,w1,w3,w6],[w2,w0,w1,w111,w3,w4],[w2,w0,w1,w96,w4],[w2,w0,w12,w96,w4],[w122,w2,w0,w12,w4],[w8,w2,w27,w0,w1,w3,w4],[w8,w92,w2,w0,w1,w3,w4],[w166,w8,w2,w0,w3,w4],[w8,w2,w27,w0,w3,w4],[w76,w8,w2,w0,w3,w4],[w8,w92,w2,w0,w3,w4],[w2,w0,w1,w411,w3,w6],[w265,w2,w0,w1,w3,w6],[w2,w0,w1,w412,w6],[w29,w2,w0,w1,w111,w3,w6],[w2,w0,w1,w111,w3,w6],[w29,w184,w2,w0,w1,w3,w6],[w184,w2,w0,w1,w3,w6],[w29,w2,w0,w12,w1,w3],[w29,w2,w0,w12,w3],[w140,w2,w0,w1,w3,w6],[w2,w147,w0,w1,w3,w6],[w2,w162,w0,w1,w3,w6],[w2,w99,w0,w1,w3,w6],[w2,w0,w1,w182,w3,w6],[w2,w0,w12,w1,w96,w6],[w2,w0,w1,w96,w6],[w122,w2,w0,w12,w1,w6],[w8,w2,w0,w12,w1,w3],[w8,w2,w0,w12,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_21 : LevelN true s16_T 6 s16_d_6_21 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1012 [818348439751048627,1895555914135837361,7419239849881328305,8019515979941179221,3310923270857910006,17414041751898689320,1882034121462591296,1984810962577007265,7729374531741480219,5094772623905885035,13092257801037946411,17029592717450955429,12800274278594752015,6456661106074434064,1591497548481321637,12988873630361390877,2163058211227484081,11665482413532660199,136267373072788058,11666207493096335134,4497757332464904794,16623315060691856128,137111315762604913,12963517659711924030,11072310513964930607,818135233372242426,18130664147062094843,18110486689210294033,18091517815351741195,18139406094766635964,12979160531414612924,16158337540256694207,16083829782789480331,1842266182466475538,17374803597374791485,18129697357704792875,16108245550831172369,13617684871970280531,17373475568990665979,12734989343337965341,10068982369299306768,10609295293003338719,16363179829478795565,13372237006667502513,1106655230698335645,12912903814929294135,15722944719035956942,12922303648275904563,16517947483071656112,816647627300221747,4464214982044529931,4465663442853423882,17370123271748706081,12330076351554640656,4296080783214357333,4274265662043069753,12368479580260088211,1431929433375029651,16938488575968916406,4254280914898250555,4265213771352325116,3547524874347209651,12948897387002065211,12948378878691292496,5260151458809658867,18166979596478909243,4196778376358214459,9312869196313725755,1410716384086657877,816457611987734795,839271612369183711,11048356077018919851,5966625034047770037,6365938520631207227,12779990152381139733,6581260708418412373,1563789093247313243,12338549421819930033,4050235479601812747,6132233267284826971,13669468695008980641,1566602737530583971,12948854815325856603,840830993097736147,12950843670786709819,10655272602002765219,810268137007217316,17701974070282312203,13464702803005237821,12733217927946675123,11665911364783831632,6170131191261975838,13304723168868479157,11578959198572355808,11795132187650177851,12075240298518393135,11114304139771382590,13426806414044642107,1553489057776640947,12267228900393396889,17560818945810473951,801166541795221848,5817026996219089211,1272359112165626847,11808255794509583759,41404009382]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_22 : List (List Nat) := [[w74,w2,w0,w12,w1,w3],[w172,w2,w0,w12,w3,w6],[w2,w0,w12,w182,w3,w6],[w183,w2,w0,w12,w3,w6],[w139,w2,w0,w12,w3,w6],[w2,w0,w12,w96,w6],[w122,w2,w0,w12,w6],[w74,w2,w0,w12,w3],[w166,w8,w2,w0,w1,w3,w6],[w8,w2,w27,w0,w1,w3,w6],[w2,w27,w0,w1,w3,w6],[w76,w8,w2,w0,w1,w3,w6],[w8,w92,w2,w0,w1,w3,w6],[w166,w8,w2,w0,w3,w6],[w8,w2,w27,w0,w3,w6],[w76,w8,w2,w0,w3,w6],[w8,w92,w2,w0,w3,w6],[w413,w2,w0,w1,w3,w4],[w7,w140,w2,w0,w1,w3],[w7,w2,w147,w0,w1,w3],[w7,w2,w162,w0,w1,w3],[w7,w2,w131,w1,w3],[w7,w2,w99,w0,w1,w3],[w7,w2,w99,w1,w3],[w262,w2,w0,w1,w3,w4],[w2,w147,w0,w1,w4,w58],[w2,w0,w131,w1,w37,w4],[w103,w2,w0,w1,w37,w4],[w2,w99,w0,w131,w1,w3,w4],[w2,w99,w0,w1,w3,w414],[w415,w2,w99,w0,w1,w3],[w266,w2,w0,w1,w3,w4],[w263,w2,w0,w1,w3,w4],[w2,w0,w1,w416,w3,w4],[w417,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_22 : LevelN true s16_T 6 s16_d_6_22 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 1017 [2165012409737090315,2161500084466420565,10655269057939762415,16193449704478544152,5902767884733135777,13169052653506837157,16410575941693844131,7052421428928130721,18434046615640318908,16409605522639759933,795794996823375826,18251118774735944507,4272773738529763551,12731873737976777531,13826577647651099571,3331436341699681779,15118834339831602973,18019212874602921457,12273750097021358637,4299308365271141131,16869987161489720250,16085487824845849554,11808207713064431201,2280127490883390302,16193442457506627058,6128080457740574544,795797927336283659,16085471331988059518,4463877271139888993,801262037263120986,16216067333863089119,3318582936157216945,16137257277847559953,17009545283815525795,12758892429596769777,17345048657162621104,12961143337252753181,12932257647639985,15679793389252977631,12961605862948486643,2585026449058427373,8139620524006161842,13446019590582910385,4268617128658777434,4259617807041552189,15837539156486250459,17344837269863480819,15547467305267768605,854872425593690063,17426609148363363708,12948103756412559133,8951816793312708547,12267233406307578847,16090022262822133565,17637261482030659296,17569626625065898557,17371278757228141373,15039015287767788349,16077142847323888019,13817570397097546931,14105271263709672784,4465258230432087543,6043657243190099402,4463322059137601787,1259914415163800715,827630266913554911,14083283236077280523,11357370434354803655,1955149795871333820,5425458325234588484,14176611306372469218,6137295054530540226,3687386768457011547,3311601758463303882,1004514659594847497,4052041681739864295,11939353476277307483,6581266877961558954,5819752818524441514,4204973759826858719,6780911618823865251,3311566426873106713,6156040130222150953,9635598418206501466,6565862693634419368,13296235691972934485,16121571181380247205,7055657741504653872,4805822849860380228,13094666008937569060,3108090204601066676,4912092533101386530,4921109942566066971,2255864567894029419,8088993000010987186,8836592135715832862,12990479514339058356,13308897879761070922,4677750910435467768,9636139126268118443,12085333366619354552,11665917651732616571,12935233843783947690,1536186083812345269,1972882448821147050,5425616652761504580,12837425122012688866,13212430399513913271,11059515889729946289,3355989992902277817,10850898265937967906,12331606871100185378,12982542582288219051,18312966474978081457,2467429622244040962,8481061970518571]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_23 : List (List Nat) := [[w2,w0,w1,w418,w3,w4],[w419,w2,w0,w1,w3,w4],[w2,w420,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_23 : LevelN true s16_T 6 s16_d_6_23 := levelStep_fast (nl := 821) (nx := s16_x_5) (decHints s16_P 86 [16255627482165356070,10715384144086112179,13364316952313772411,13022890149345866817,12358548525061468164,12341089052464217003,13022925341344865051,33146910644]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ (s16_d_6_3 ++ (s16_d_6_4 ++ s16_d_6_5))) ++ ((s16_d_6_6 ++ (s16_d_6_7 ++ s16_d_6_8)) ++ (s16_d_6_9 ++ (s16_d_6_10 ++ s16_d_6_11)))) ++ (((s16_d_6_12 ++ (s16_d_6_13 ++ s16_d_6_14)) ++ (s16_d_6_15 ++ (s16_d_6_16 ++ s16_d_6_17))) ++ ((s16_d_6_18 ++ (s16_d_6_19 ++ s16_d_6_20)) ++ (s16_d_6_21 ++ (s16_d_6_22 ++ s16_d_6_23)))))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append s16_l_6_3 (LevelN_append s16_l_6_4 s16_l_6_5))) (LevelN_append (LevelN_append s16_l_6_6 (LevelN_append s16_l_6_7 s16_l_6_8)) (LevelN_append s16_l_6_9 (LevelN_append s16_l_6_10 s16_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_12 (LevelN_append s16_l_6_13 s16_l_6_14)) (LevelN_append s16_l_6_15 (LevelN_append s16_l_6_16 s16_l_6_17))) (LevelN_append (LevelN_append s16_l_6_18 (LevelN_append s16_l_6_19 s16_l_6_20)) (LevelN_append s16_l_6_21 (LevelN_append s16_l_6_22 s16_l_6_23)))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 912 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w9,w2,w0,w1,w3,w4],[w2,w0,w1,w116,w3,w4],[w35,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w114,w4],[w2,w0,w1,w114,w4],[w2,w0,w1,w3,w275],[w17,w0,w45,w1,w3,w4],[w17,w0,w1,w3,w5,w4],[w17,w0,w1,w5,w4],[w17,w0,w1,w3,w4,w115],[w17,w2,w0,w1,w13,w3,w4],[w10,w17,w2,w0,w1,w3,w4],[w17,w2,w0,w1,w3,w31,w4],[w46,w17,w2,w0,w1,w3,w4],[w17,w2,w0,w1,w3,w4,w6],[w17,w2,w0,w1,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 973 [12857815338099795494,2995497049532933153,17473511796159853097,16286618268496815760,12691179472007786801,2242230419957097223,10055174534878797324,3403383697706005119,1946685344340534893,2880249096558937264,7372946155849080419,10901932355774520182,6804428226537240471,2520381808458527207,2298584818140478010,13513897194669105584,4976272044770791232,5494168710437684251,5712609725234753088,4923635284469548297,7041349753443534004,3390436072115560886,15128535969525986383,16592742276911068224,13077058078153310223,16792521153432566167,8978628887324261,85868775067033617,1230101594235871250,3108242612337781506,12963078704131367526,12911542943910093233,356557598546260491,2031427936849711346,14191598934660198991,126334917365789184,13046683200706995811,10445644666630775602,17311386783751271142,17604347722918477603,7202191442377438018,17523632529275380464,16594513805249560548,3107619052447904946,230266451942126123,12839797928214143019,28819447370361634,17919831228344698640,1155086444837666980,2590465889331577089,1233070404730355968,1239100311717617487,7431039792644318723,72169747561601894,8893474248939713202,873417358197142363,7710395640001884016,1192345634057420956,72192834840276992,13094655209957471664,7762951674954191109,2459442291262368539,3107812642379208625,13119744801459093291,12759298262927848034,3112746811650673586,12980530104104272561,7362022267497618273,17848296044520599586,13164622805220404152,1971244315144795576,12750072605373215003,1020915180956160690,4013470009921811067,12913319015935324467,12941438309012025530,4547566010220229812,6994762552055639604,4481419307490677347,13770106609206524795,3545091755042634551,1147269173293570833,16986182729738218295,16955221279207830773,6562622827667484651,2665777709405090795,12768008321763063103,17704099791414171070,6898163540315975953,17536754328704627633,61992975188]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w50,w17,w2,w0,w1,w3,w4],[w7,w17,w2,w0,w1,w3],[w17,w2,w0,w1,w3,w37,w4],[w17,w2,w0,w1,w3,w4,w80],[w17,w2,w0,w1,w3,w4,w58],[w9,w0,w45,w1,w3,w4],[w2,w0,w45,w1,w5,w4],[w18,w2,w0,w45,w1,w4],[w2,w19,w0,w45,w1,w3,w4],[w10,w2,w0,w45,w1,w3,w4],[w2,w0,w45,w1,w3,w6],[w7,w2,w0,w45,w1,w3],[w2,w0,w168,w45,w1,w3,w4],[w2,w0,w168,w1,w3,w4],[w2,w0,w1,w190,w3,w4],[w100,w2,w0,w45,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 907 [5432670637522204265,2340482244293038614,4553477042633583403,3796739764729887291,18136896282311735705,3328495868043191122,3690661291117919375,15131038247116029231,12031616076251574755,12779832219076015679,8214578574346140437,439975093733537536,792751366950241286,17487477537949851653,5832918166229352644,4344264681794395,13236839415045685762,23925854182244354,7256619073198033771,4687975751979104,8864779526487601600,3108331466375501747,7726122120088912562,10613606750483655451,7607343018071602073,3110618635936379753,13149150980067209535,3110715446781260386,15632041618676183729,16292684668122346034,13701042010924869227,7359979233145335329,12704199789670469874,3402613527444070537,4763436234022461449,144718966577803842,13034088444109806594,7053202303450030625,14053601422686446142,10313841281796167158,11812979253805522958,72058698348234288,153125353842314225,1224980198475201296,2477264437592682503,1707746834590543366,612871148846387579,9201259205230596352,2021903059334037867,18282506713550261688,17370697183447212373,5409127790487343515,2143095281081749905,4113109301448487806,3679776328532562251,3657815913418265393,16227366861509570348,4399437469077014513,15186448826398060817,144221162099097808,8498856615301486126,157643725175726560,16145441090246766594,16174519862862837361,8606791649772074871,11606287371194249906,1954135349792977383,1650370773555394331,2459493300104274610,2162027026278646304,144680843627860450,5413804224722706689,7017213080303211154,1259626579389513734,16285545118975397907,1177124266497]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w100,w2,w0,w1,w3,w4],[w421,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w66,w4],[w208,w2,w0,w1,w3,w4],[w2,w0,w45,w1,w3,w4],[w2,w0,w1,w148,w3,w4],[w2,w0,w276,w1,w3,w4],[w2,w0,w1,w3,w101,w4],[w2,w0,w1,w101,w4],[w59,w9,w0,w1,w3,w4],[w10,w59,w2,w0,w1,w3,w4],[w46,w59,w2,w0,w1,w3,w4],[w59,w2,w0,w1,w3,w6],[w59,w7,w2,w0,w1,w3],[w59,w2,w0,w1,w3,w37,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 834 [434062793990333024,1275154986084015655,1004751015131446091,2306406097147874189,1161964888726462240,11236782521882578865,8867623035412209425,8176011837711261968,10901932355774520094,16680772161979594647,16290331697451441697,2602537298138639941,4932605855566926564,5430850637913781364,12989546924778755220,4775858172883901249,2644902245809669956,1736188383746469407,1289344445263717092,7359979387703360379,3535662029212806754,4763443943488759553,338494079029588546,49511138035040770,1004313437686325264,17517543357127635430,4629730118481635035,8877914900396704176,8775008199007691643,16074216446283444510,8594868609201937616,7959188303176757687,13611614402011429683,17584499366781740641,1448826754114446385,3599189762012026131,554203398358189172,5423538690824889955,8057185123716863124,1004586279694113598,2165652189734891534,279468660096032561,5624422421080780923,18234497325062316095,2316504831799727078,12876355453158142254,72623499248735010,6919371742602472227,8869754952737751296,10016128746907513617,72349817975660767,1004603433350594816,154849042064478574,13236393949896630495,7717112721809027762,2513319870167526171,3542944366012195506,1417804786749742769,2165656449530531313,1817506684944978195,4518213450813281099,4472937816094141419,3688977393450934495,4026610539787509563,3688780373679092555,1008453503123930559,16010681757149029166,909179502538620465,123568004402725087,5063178504365605956,3098487541706992390,3110724137518499328,144126049503809009,195821591520784386]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w137,w2,w0,w1,w3,w4],[w9,w2,w0,w1,w32,w3,w4],[w2,w0,w1,w32,w3,w4],[w98,w2,w0,w1,w3,w4],[w9,w2,w40,w0,w1,w3,w4],[w2,w40,w0,w1,w3,w4],[w2,w0,w1,w3,w210,w4],[w90,w2,w0,w1,w3,w4],[w9,w2,w0,w1,w3,w4,w47],[w9,w2,w0,w1,w3,w47],[w2,w0,w1,w3,w47],[w9,w2,w209,w0,w1,w3],[w9,w2,w0,w1,w5,w4],[w9,w0,w1,w3,w5,w4],[w9,w0,w1,w5,w4],[w75,w9,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 904 [5148091456131919991,8410220632427127007,16653753646281488791,16293590111033098241,279890007790320289,1005396112499941408,675277101483483102,17447616080068534018,6582889425089466125,3882680066309555734,144150381071661947,2328094865443127846,18428643496714961359,12857882625459417143,18082197956727874226,3099077766271799205,12804572735365885995,11508017626276440898,3108242732252786911,2603558791144276514,12837837920453925668,153159968328123572,11482804799242174978,2314913967515585778,66711780901719984,2638907023751776112,2157837757595019938,2314850621154525232,2158352180233570224,8205689805458571856,6774996496359585543,8390683188199364455,16666548408570813303,18060044920054357489,2500146997755554396,12989537196301476395,2624749453691773505,17502425515409302244,16511449971202122933,2613412234017857089,4921029076317441860,5423623237257600583,13309740958272053835,16453886829568223733,16078732633225567825,9021441633194814944,3315176138147515186,2772917895397342030,9041956454584950395,2516331518106732464,15556077367208054258,80490721441621175,16319738260075558370,16320336396109199281,2172933474482200049,16078464965650395883,8907260148426351377,13371797707966255583,16311635614487591316,2461603271557683154,7491142134527794730,4022585090414555618,2403538680953905789,2661872708339770974,2171212493015949314,2514886772181245429,7090462854211838950,9940357111972037222,2157259545333959071,2788540048652513473,3324133830052393394,6898256769372527387,13484162262435045932,12836012072797642700,7556139437741189922,12817854915060834918,17442175273904006695,2428040649096769565,7491968882370806239,14552012063198018463,15417829091570417055,17932436111477350285,6885344063900475287,2766047941311192318,4495268150797820518,16292653605058519552,18213434442988510979,14700314335653671709,123440]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w9,w18,w2,w0,w1,w4],[w9,w0,w1,w3,w4,w115],[w186,w9,w0,w1,w3,w4],[w9,w2,w19,w0,w1,w3,w4],[w9,w2,w0,w1,w13,w3,w4],[w10,w9,w2,w0,w1,w3,w4],[w26,w9,w2,w0,w1,w3,w4],[w9,w2,w0,w1,w3,w4,w6],[w9,w2,w0,w1,w3,w6],[w50,w9,w2,w0,w1,w3,w4],[w7,w9,w2,w0,w1,w3],[w9,w2,w0,w1,w3,w4,w80],[w146,w9,w2,w0,w1,w3,w4],[w2,w0,w277,w1,w3,w4],[w23,w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 986 [2306377535529558450,2940581305710158287,279945513726440222,7360823693580050466,1945219896370650886,7136289918530215736,2644258592776446566,3594461503640259374,15217136741769222065,1612621182466582455,7359979804310026214,8884245405461700358,2340482346924192379,3100643782806350635,5262447921836064,6588773359258306167,7735982855171348976,477763621950567857,13401498630486361632,194413311087901440,15204349283293725216,8070750723445358615,7749440875499355131,7088948396047407025,3593628539783444978,16212959762631040498,3615030548168383985,533120639740261137,2382411236729052007,13240406412908178219,4035143588732042549,6609995007379594075,6591969260924678507,9449079489616218305,1034698647419729848,10305394764247922463,1161975982878752871,17784551582407328048,72586987809368937,72058696938315520,11718151800738422735,13373356306667885995,11462525144506505623,12788849444693605576,1324447596508026807,1159597400772129043,13236386004277924783,13742086518152016407,12614005247690798526,13093599365937024859,4908343857895922608,13095499476648673759,15820504318939435294,3593742905755957663,12780049289893837747,14679438803449502485,1747923820208700877,11367397426573090289,7255944853601012626,12828416690943500833,6891405851388617394,11059516509187188154,14770601794959264537,4746650508919509384,17857191657598027259,13490488512150492096,16072496439786279293,6603686486870441200,12374581114052787115,3184822481075769651,18136188360911026047,12635907712888832797,13478444356963752722,7734206131500154897,8873415867549449035,12086607928558720946,14764484906807398416,16695514966219370975,12838393864750463760,4746745757326938114,12614589154980827294,193654805954539524,6155136491099093762,339098017170410347,8897705548121374721,16608566446908996352,1239367408487461087,11245795519993164081,1491565674639765879,3969759754175854873,14245267115281363219,13165247991373019001,11044266592083856177,12566367551126190427,17831411690331591135,3705155978962361178,17566276445544141279,2158129838642607994,224197]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w14,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w124,w4],[w2,w0,w1,w124,w4],[w21,w0,w1,w22,w3,w4],[w21,w0,w1,w3,w5,w4],[w21,w0,w1,w5,w4],[w21,w2,w0,w1,w13,w3,w4],[w10,w21,w2,w0,w1,w3,w4],[w21,w2,w0,w1,w3,w31,w4],[w46,w21,w2,w0,w1,w3,w4],[w21,w2,w0,w1,w3,w4,w6],[w21,w2,w0,w1,w3,w6],[w50,w21,w2,w0,w1,w3,w4],[w7,w21,w2,w0,w1,w3],[w21,w2,w0,w1,w3,w4,w58],[w14,w0,w1,w22,w3,w4],[w2,w0,w1,w22,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 972 [7378338162381649526,8751821304483836343,7651373764636461945,11793572426831488862,7377371315660793319,16459327789845308955,17534012064843646642,5149501648287560989,5072802964888123163,5280827579101299779,17806777412620904011,6010973355910487846,13206583934551482847,7382497405535746678,8635642904842739184,7052534910907719175,16171019292717261734,7372919455299545892,17753666592289023526,3128630011867817712,17776418142369047007,7052421780604098077,482641677310178251,7712052280746339104,12886520311992182320,5899485036329251510,2192797680703567463,8205277535181086192,5124519621418229233,17549109866941324787,12729175790950674586,8342669800511582988,18262623668132606320,15471960867724584733,6946658936537185142,8612976023738215168,2500256966114978551,8502902207391742627,9358383484125259655,12819315407109438113,8626535596624846326,8070575736635225857,12760583092083263352,1953272804316131883,17489366615847559862,2788486934231590941,7089425264125356843,16084638994946270898,12877681581815411841,17776471220529474354,7072452600820684829,16113068213758506786,1635570495454885505,1975747914771867057,3109369070717743387,7722304137049792299,5899488132909414530,5418035630583265848,7162047990888764235,11779197784218495379,7089760201715467059,12080808395744183090,3108501466399235997,3570989380396397234,16936695900659953537,859038896298522091,4300915188418130765,12588517662444664888,8205477286036550635,12320418385150012214,14570058249129556136,2160212316660624558,2159997047237894072,2766961938361903576,4044991894963827554,3842478909389222891,3691320816251746995,3696104235658161980,5899468001135965363,2178109973102272049,15758626392717087199,11167908787690028602,4681571106205639139,2505441697537405418,11045952314711223067,3113841776975328843,15428754747748954795,9483784129513663275,7725558742093081387,8223822174556484279,2171263466486359582,26588831132987306,6935088427547381250,166072324257885958,17869632148313350146,1958505284651845875,16285018451623297088,2]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w18,w2,w0,w1,w22,w4],[w2,w0,w1,w22,w13,w3,w4],[w10,w2,w0,w1,w22,w3,w4],[w2,w128,w0,w1,w3,w4],[w191,w2,w0,w1,w3,w4],[w2,w0,w1,w22,w3,w4,w6],[w2,w0,w1,w22,w3,w6],[w50,w2,w0,w1,w22,w3,w4],[w7,w2,w0,w1,w22,w3],[w2,w0,w1,w22,w3,w4,w80],[w2,w0,w1,w3,w88,w4],[w278,w2,w0,w1,w3,w4],[w2,w0,w169,w1,w3,w4],[w2,w48,w0,w1,w3,w4],[w2,w0,w1,w22,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 917 [2313475827525625382,6946248160194855344,12676211283052519454,5622293571016662527,465965159320518658,35948532720141830,10511147506321128208,434070723858464777,12830890607047803643,148537698178769586,6566272858542536288,18301276671739060256,8102025481462387167,410142056744681591,12682357681287192320,27039718343506703,6944673909486678112,292049938886537328,40700623183786416,17704260549432331083,11893432394090277149,6929670601116262879,434042119265480704,10397406021218736903,2500256494835249296,11791315677407478753,3308979341496168362,3247833234932704806,13822340979999563731,13834490156200850131,11363906440029100720,2377061352462717881,15978141264426668185,13672576430942333730,16999793497454067134,13744053345956179771,13672576280773253885,12951105540816354750,4273069086809333235,17199496418927955377,3034849720007508912,15783774366135696381,13087987436810359733,15914430385287150493,9205277594686512347,12876354392669952265,18062313264748821794,18244463714270044151,13372518481643385645,11778303782477288244,3255340787316339619,3184822485303612115,14053749557324626483,12434965894872577778,14096033817745809164,982685407987444752,16072316770961113802,6919630224606022049,12321021408483237984,361136176570760187,5432671081136959595,3108808312568254539,2305960665581843122,18157108530356953828,5849695025096699456,5786860737515581230,13012188274366932048,4775013748215913284,2180222037893268036,208430041440490571,3335374978971460718,17370666199383163616,8075817330611894813,1446800834086433057,13020250779675833115,74978854910942980,15190483273548763443,5022845210597533118,11664281382107159483,5425705182645565854,2158826973903396336,12817028716244086827,17319469723029282291,3677103192303233821,9108361436529930687,3594435590570930183,8103776923812319021,121667834014101616,33142929920075]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w2,w0,w1,w3,w61,w4],[w2,w0,w1,w61,w4],[w2,w0,w1,w3,w281],[w28,w14,w0,w1,w3,w4],[w28,w2,w0,w1,w13,w3,w4],[w28,w10,w2,w0,w1,w3,w4],[w28,w2,w0,w1,w3,w31,w4],[w46,w28,w2,w0,w1,w3,w4],[w28,w2,w0,w1,w3,w4,w6],[w28,w2,w0,w1,w3,w6],[w50,w28,w2,w0,w1,w3,w4],[w28,w7,w2,w0,w1,w3],[w28,w2,w0,w1,w3,w37,w4],[w28,w2,w0,w1,w3,w4,w80],[w28,w2,w0,w1,w3,w4,w58],[w14,w2,w0,w53,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 971 [7040927335979333350,17502378982777597982,6148278689355134192,13038187982382374387,7363474386568561729,10706264970758472518,7040933479142286516,12817186393962734006,6051463459431898893,17600098258725683679,1145679310088055837,13077058053765823232,16792521153571663511,7378935115329533541,7377432194768297771,6637736519193536999,33542950249986618,7632743984726033,66985572771628550,12684061452151152523,6944663876999841719,8645627056784015280,2376769221078818295,12709267128859110187,1155017564712498687,16153037429552161247,44027747787208881,1132246356740661115,12830675582447108575,18134902724191527602,9732198532278334459,2502613513519495944,3125975023228300059,13969932446811308726,2480095308738693915,17447555357825437227,13198775841837796381,13142677016852738751,7377657237684215682,15123851898193585698,3128650626653494769,9530790106963317083,12750121233593473819,13295332751204622955,15220792295465152754,5425483754526561074,10620443073539815827,16403010656201304425,3724991340924265059,2098098944591200727,12935229982756688339,5412755088075341502,17720515592224500715,12919996013889129501,3251034601136165102,13969936156921967551,12964524941099395893,14708184892626296718,4273104553965254904,16085482779855536015,17424954240645592785,7365981419684334877,12876494745994748454,3257706800529225762,11066271222868432179,3690756219690333363,13020438261656662859,15219266087963147828,16364988108520758834,11542694970011605681,2270587763781772259,16070945872700104616,4900391412356287649,5063173743847348996,2278826956254026502,12875897301696446587,7722313726416326582,2316828973418729951,3128641880065540016,383334262691074167,5425440728911230640,5425437419979977910,2137527596080984071,3108331949450328995,2457825285315719858,10613606750483655451,7607343018071602073,2742176649128883049,17488242827161702182,13198773646445493533,17575023913684640559,8246785212588750667,2337499074359465851,15122843587857732063,2172555170352848814,15011]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w2,w0,w53,w1,w3,w4],[w14,w20,w2,w0,w1,w3,w4],[w20,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w282,w4],[w213,w2,w0,w1,w3,w4],[w14,w2,w0,w1,w5,w4],[w14,w0,w1,w3,w5,w4],[w14,w0,w1,w5,w4],[w75,w14,w0,w1,w3,w4],[w14,w18,w2,w0,w1,w4],[w14,w2,w0,w1,w13,w3,w4],[w10,w14,w2,w0,w1,w3,w4],[w14,w2,w0,w1,w3,w4,w6],[w14,w2,w0,w1,w3,w6],[w50,w14,w2,w0,w1,w3,w4],[w7,w14,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 1059 [514079008231653920,2314320183830716528,2500256625614579488,1254004087693712914,12845027184446175681,2822477897477999377,8163890514176907031,8823240232544466800,17518481894796558442,46067673690947101,2841777832540008567,6965518440902565362,12794196534316368354,12845027184446175685,11073821492824198049,2451282816237807963,16126860240997085728,17509465321887366625,13322174875471712029,17428827352857716597,5700980923477990897,3131956533746851675,2314897636494649127,1964767579375693831,2514265019108040740,9159752461632857124,1965383307034588279,12988977567584974519,17374448070108465476,17428824033908461341,8617525149642796666,3315463095108782923,5181297524813480423,16068849788355216926,1946685344231877857,2766941241399595008,2766941241179767526,17428859218300903904,2513271503997312508,16005214741687312864,12835261281744193126,144592041653967617,2500108168716839682,18209407831106177854,2450556343191339053,2767016697535050242,18154043232296774434,17158140505810129375,12739277834998711910,3310181107806428940,5777551747058704944,207107790550205151,16113929976235089672,206933296813902594,11741498169406547500,12710970014202462694,17636973713735483393,2729427862146568237,434064100935446558,6985609688152923904,3414400319162941542,5648043897360752170,3314371008405720672,2162311520901586689,3312247503226083079,8896499785993936689,3312028115901904663,16102466617093849104,2500256736157869330,7958387714756131491,3110623128527009280,4226649002077249330,7743578332573298810,207001785816151991,1359936952905723906,2160057777376634793,13451026832441859871,12054812019402581172,4184652459711895975,14196154496142146106,2749076752464621044,12080658211850042682,3088304596806745511,8429805271502729771,17437126312528414202,9087691073074638365,12591706457142129119,1359982349145987851,16225903289988453340,14624242124764994539,2161093084058741739,16135095840668770255,16995436009111796994,15828203115719293659,18076232577762188508,2512729513591173421,10493835310767394225,2858223589862633882,12262645581500001067,11935442750412661009,17428829004690443179,3536134176831829197,3722870757218531901,12266180560974160698,2160067673104129699,12297063250501251951,4193882814773642155,206884305433124652,16870816199968218936,33684368446145]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w2,w19,w0,w1,w3,w5,w4],[w2,w0,w1,w13,w3,w5,w4],[w10,w2,w0,w1,w3,w5,w4],[w26,w2,w0,w1,w3,w5,w4],[w2,w0,w1,w5,w31,w4],[w46,w2,w0,w1,w5,w4],[w2,w16,w0,w1,w3,w5,w4],[w2,w16,w0,w1,w3,w4],[w11,w2,w0,w1,w3,w5,w4],[w11,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w5,w6],[w7,w2,w0,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 1008 [7727626861693765126,122072181294674027,4901894532414849092,14124266825910087,1164243968722187,1563131063027556203,8102503985618232031,9380424834664685312,9796225393373596523,12693591685477067627,2512845226237455622,17787169823613029124,12793347903557702189,10055344095777447704,1984956586745596080,1953307989905804059,4939116308271696779,10046686552856402097,2461417409340345197,12804218125063054987,10041649599267243080,13309339439403508447,10019190550238998008,13865183259693660867,3665801482654566073,3665801847287363584,3665687302055746321,9202977232988089843,13387154126789808123,459369362650528536,306319548727951499,16070892152796158747,6846316616111486258,3310153080903515660,16099087934266191875,3312734934646331442,13098350082186666147,12894917002186660278,12838398464059190050,4775579523490046386,5921655352142279391,12962700229623909259,16081876200274677985,2188523878060412466,6072037452653290596,7053767511753647172,307392862172220955,2607009269696226404,12838390687156941284,1957696613172245170,3665798946140334862,16443818660688117319,1975873280575544913,10817067836117819830,10017206397139305506,12855039582141096075,13045612092117086641,16440593551996497392,3310679282085520419,3311349978561266276,2763878960088630404,2892017009131939867,2905088156122432040,3313034003404309541,2865465832444484532,1968339550198756379,1122972818681973595,2512827496049946106,3310483135990476281,5832799561459909251,6126353402494317915,6489445454305950223,4976233852596035829,10017208854930922278,12855039582141096075,12732609581552628145,2612701857329532720,17455462372838879732,2545342060767233069,4995300421018710596,1950728549196637220,16075339678841156123,7234491958269384274,1246117317410102034,4764825036124201250,16222283831167111903,1315407612688412145,5971564327941103390,18353334109372281417,2161370066936650532,15042007224210414518,16191796035318010036,16096478549819569488,15040108364798229282,17722840965192556116,9596595852966954285,6111580292739979973,13068129862254482143,13045609484115660976,12408355478404027728,12914850025834916915,4234873740492749514,17492874473201511499,3310923273140564908,12514286940396925696,16123500155405012651,3311744053689578546,4818761077136160211,5971588341048880630,3311769902186867475,6266106127519165397,230534800552943525]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w2,w0,w1,w5,w37,w4],[w93,w2,w0,w1,w5,w4],[w2,w0,w78,w1,w3,w5,w4],[w2,w0,w78,w1,w3,w4],[w15,w2,w0,w1,w3,w5,w4],[w15,w2,w0,w1,w3,w4],[w2,w0,w1,w5,w4,w58],[w2,w0,w1,w5,w4,w115],[w2,w19,w0,w1,w5,w4],[w2,w0,w1,w13,w5,w4],[w10,w2,w0,w1,w5,w4],[w26,w2,w0,w1,w5,w4],[w2,w16,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 978 [12682254209995949296,4775579523490046386,4650963880930009823,3333335385354985262,5137572393431294687,5063458857392817988,4847089140602651718,4927746151748486468,16088060059829159454,4928712905846797922,1963009454869070932,15361200969899958286,6945115654626477028,306282021070681627,17457113839299724980,5971584345826423853,12710924394065232974,16429976625534468529,11827618380632048643,1978894118798885972,8607469879399247991,12259996921667706737,7453934466833732319,13229208780710311542,1956323940959025012,17922183429376862990,7234542082873136685,815350781457406726,4620172817247945611,4818609993319248932,4680697919440811080,311966788426662462,7399444019299684134,2283789202520989691,1955763756151300831,18094056359101996532,16122206729012114763,2335963039413878370,1091267686958543360,3311307892644250127,6580567591219045603,162204628260413373,5696807731391036165,2157983649761410859,12838370672600330966,1670259473922679842,5971568359311418079,16089887072100490818,16081865480036303474,16430315662111158386,4949988477376081394,16263822368227767478,2586797239097765472,3594441443526836838,144681634722165587,5630379152642342960,6944663205653398043,13399019214048616448,5622307487962543584,17902616660925689332,2164668874381891373,3312448152637737667,16133914736863344839,16099806279996510066,12863088780667302000,2458393234048696076,6922083136099982832,5201083635471712991,64975102224641522,16107981080216842332,10965693908690798466,17994618857395555211,17923344513927723053,626153212581209901,13009729640547790987,13081613033029995336,9658169274609666905,16069547788709364447,17835063262434451858,13007674701453469997,3311714588420550136,3311851448642172265,2440810824244839305,13979981384411897603,12683841916612051177,16105040690063879672,14496519383809571474,17730547019452853752,10043291648973142317,733515775157008560,7052665801064603787,17311911597654798342,17501040929862068781,689859356593086665,1052516499244425951,16170787962612982495,2789688090523191733,13184317943593461787,8205430770923350050,5833585535374796833,16103233928651089192,17337220239680571554,4068208397191719469,1105029174521376245,17907120855463898618,4873703664482031661,3313139555691897567,5887013200618019002,4916573938611364085,17607402553605403359,4858379066157]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w2,w0,w1,w5,w66,w4],[w90,w2,w0,w1,w5,w4],[w11,w2,w0,w1,w5,w4],[w2,w0,w1,w5,w4,w6],[w2,w0,w1,w5,w6],[w50,w2,w0,w1,w5,w4],[w7,w2,w0,w1,w5],[w2,w0,w78,w1,w5,w4],[w2,w0,w1,w5,w88,w4],[w213,w2,w0,w1,w5,w4],[w15,w2,w0,w1,w5,w4],[w2,w0,w1,w5,w4,w80],[w146,w2,w0,w1,w5,w4],[w2,w0,w1,w5,w4,w89],[w42,w2,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 965 [4747399966784369906,3310676460292023362,16499550713430117319,5166437112625835507,12889071512190115630,2442169549880303193,17601356168763032287,12889113996858534701,16081831241825066571,9851657325446570865,16522777804539208415,5900874748842946034,12833882260024486324,17337526259612057841,16730302728330279725,13415654442439656159,1097103582315496159,17807759741324247792,17438204144437432277,2677868400011788333,10583362564760892127,3313139557159480827,16094093528127521978,3312878372264039106,16088760983031570252,5015696736567293890,4512477031023506245,16122638123794788831,14074685259482445058,3311594208681678394,11230057696490348444,12410446474552030181,3822237471821681459,50959804917941676,816220455252536821,4994689947523043509,11523448061408531723,15777923551084027385,1030585640371216363,16135322096824934379,3313385849297436610,12889032950580174825,16916578889108419921,3310659057740492272,16090567575361216301,3905196082088269266,383006985132444467,16092781304264021259,12627195619022157778,13187348808267462648,3739566081402876128,795784619764175027,16916429235383110451,14610710984507862512,9167410622825802810,17428702476285220855,3313191440661622270,11736373129856081672,15793551815878585846,18001696458007691999,2440720151375490349,1946030440817493517,17645220990200706528,3311237391610596653,15194965603499590715,16068918550024145744,4918004460451532642,153164370708550624,17592258895651893727,16431586307053983277,17502374833498631666,16430430161228660013,4994004924660854259,4927746141515433012,17430089640494423838,6117018883491573293,157074870147277535,16081881360658334782,6926045708347656914,16069320774927658482,16347848041987205745,3314230272420883958,4084765155322421134,13643019750793424373,17438766723116098271,3310708816313446567,2373677444235452320,16088180439868026912,13658342312057456818,53249330233814517,16347861635765109828,17319844643401293661,13596368147151044893,6926736707429794016,16503643904817362213,1093800404421249841,5787159803420783883,6003492595763774208,3316371179560452277,17500706689649672198,17501076134434192899,806678137717252316,815348585128014005,16336559102335709779,17398213786151830081,6570176109718738989,3311460951219974628,3310959773514654799,3332737738095641566,2752919710848185055,9164250543771726363,3311553895349572875,4554340109823314847,2534525893961786151,2464070476464128735,17680017429662696159,14054415793299680045,13045589889739150426,214281989168]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w2,w0,w422,w1,w3,w4],[w2,w164,w0,w1,w3,w4],[w2,w0,w1,w216,w3,w4],[w2,w0,w287,w1,w3,w4],[w2,w0,w1,w5,w4],[w75,w2,w0,w1,w13,w3,w4],[w75,w10,w2,w0,w1,w3,w4],[w75,w2,w0,w1,w3,w6],[w75,w7,w2,w0,w1,w3],[w18,w2,w0,w1,w4,w115],[w18,w2,w19,w0,w1,w4],[w18,w2,w0,w1,w13,w4],[w10,w18,w2,w0,w1,w4],[w26,w18,w2,w0,w1,w4],[w18,w2,w0,w1,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 918 [7040927335229826278,1378633787328357926,8119759171155399441,10561586684231565746,7215930990194328754,17469471743712585243,12834768222693801773,5425468189127625505,5990319807009861104,2612350764510474975,7040824852487483472,5622715574878889499,18387622449863721474,16149416122238885685,10416908408729780659,13143222448589907120,1170363158339059297,4188415798249006055,13194270875319756394,4777884310402857332,1991421057339418178,7434865272479147534,17669682781893176816,17739103065886522669,3310163319465390160,434070723849357263,1187545756581167755,10017701043974118896,278941736287010818,12905984042066787827,6558936676281233584,17919946094201077762,6918101190428354349,5816453569014956038,36146642466060299,1375096568129564808,6052606955906608629,6016015208955264501,2159538604187662603,4396322387730019123,5983967837894169867,816571257666658181,5814346477179286323,4482404218429366453,278998047375962929,3845575774354158384,4485025436483497934,13067951642886666411,2450488584591203002,3342270922422439456,279121953751727714,229159265129673477,7377775808062095408,6934963343600912048,12817277984408535472,16185055278214283750,148392152752058548,16109444003237725151,17501181932163009027,15470589158282319629,13173147027749918390,13174948342600749494,5989207426234496726,198226510416208608,4463208234239134271,16099361713002110928,278943067565117187,14321627069987813837,13164984932047219766,2909355508283067313,279170666358399016,12831845028455483102,1431917016967626224,7739205035514531636,13386580917809081275,361377783916005830,1009896826946454287,1431970125309088735,16082618707220828039,7710637761317767443,490899154122420224,2191852997435198270,16135836605221989120,14324283415122937107,12344560856647941622,12901593624135576331,1993699563960056496,3946009840843426571,1098599991954325199,2357126495797971762,1431982573297470307,2374253571266787014,17518451836642861299,1012115013050043168,13696536133611942064,224]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w18,w2,w0,w1,w6],[w50,w18,w2,w0,w1,w4],[w7,w18,w2,w0,w1],[w18,w2,w0,w1,w4,w80],[w146,w18,w2,w0,w1,w4],[w2,w19,w0,w1,w3,w4,w115],[w10,w2,w0,w1,w3,w4,w115],[w2,w423,w0,w1,w3,w4],[w424,w2,w0,w1,w3,w4],[w2,w0,w289,w1,w3,w4],[w217,w2,w0,w1,w3,w4],[w288,w2,w0,w1,w3,w4],[w2,w0,w290,w1,w3,w4],[w2,w291,w0,w1,w3,w4],[w2,w0,w1,w292,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 900 [15038874543632371021,18352697023711727796,16135266061794667349,16136747043811930130,4465059408090364419,2584787176191561633,12908406295135039665,2357126132893004218,4463260792874480139,12733031709928196930,12325132871832152912,2158213246089868043,14442060917316121449,12732575612329308982,3684220142448456496,2374326151632073231,12370732509593149683,17510826228405087149,16078182667311612701,4465340879057320707,51422744529275825,12805619865489533803,738309622807834800,2357074767167173087,3499646530451802976,13052521383940263435,3328163424809906912,432820555046040032,16068851321104500270,2191852996817455139,71502010195325408,6945463228901154995,2163891729057479424,12725360874479430443,1382773832996123828,8150954003663400960,8893362684019372144,1154648150349438843,10131295639085722401,11059602064360033099,6281949423609783263,12686922797822575583,8894900364079993063,2584921031109780447,5415068415959742141,2464087072604205667,3690615727474287154,5445329424027949863,12788898353306494617,12876412460519830039,5414651333539391778,3738618756496725555,3166661607026700915,10850496085578855204,3616709574489586025,2441266092189037090,10532559584446524203,13215614603630763667,8606916815504213876,8945238744151351153,1979781955144823474,10498367812395725943,8607143549813221707,3690142108488173545,12804465543782282033,10838357500989025090,144150381071741078,8904247514779295794,16799186037839749115,9119949958851768370,2613243665678287284,12819905650305016900,3334319803976816273,5168082582501269138,16608874730597050654,1613615116973291028,1167344834000723942,4845293831317743902,10716626561354805616,7343412783585997118,8894618053249492555,5166112244264853262,13237461715525284987,12710070707517719732,10425921627892054807,713340494133388894,3737707444222287646,7121010676787621893,289358132534173798,537984090028315]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w2,w0,w293,w1,w3,w4],[w2,w0,w1,w3,w187,w4],[w2,w0,w1,w187,w4],[w186,w10,w2,w0,w1,w3,w4],[w2,w0,w125,w1,w3,w4],[w10,w2,w19,w0,w1,w3,w4],[w10,w2,w19,w1,w3,w4],[w10,w2,w0,w1,w3,w4],[w26,w2,w19,w0,w3,w4],[w26,w2,w0,w1,w3,w4],[w2,w19,w0,w1,w67,w4],[w2,w0,w1,w3,w67,w4],[w2,w0,w1,w67,w4],[w425,w2,w0,w1,w3,w4],[w106,w2,w19,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 776 [8083933067668140774,3737774901728080247,7395730254389275513,16810690251256699766,16585401076549579954,136826958047306938,812814950274730875,805652073187709668,10837383160165319796,3593642024813271918,8863618546993413738,14044892445104813023,16104978258294686730,16164331612998232883,7151144118674251537,10609907878460256263,704443949596510976,2500256460515051131,554025541969738571,3314939286234661166,6926653739197542002,4466501966031384583,8504493184953329875,18145437760363271,525523715856800539,12786033810517460743,12087436959825990118,7743683870740973473,17849869542494323679,2611515044641838141,3764440135016822647,17805959447848251882,4917361941425890365,13404681131733711530,1690925900126093798,1975749504067660561,1836229860179555505,504532557313559436,554114737650196363,1231085148178552689,12787609864180406127,8193427711145873783,8176212563895707415,1690670035032072606,8410221029006356967,8637937559739791737,8606908158736167214,8610321629731844208,11666323506881119199,17835448568756257759,4466059992707339325,3099011706999450276,7217913681395348144,13166039326186038340,1965456659824686198,8882188791304008772,5148094274055140423,4930112795316762395,339059236598466228,8587788375374868523,17810332109596652212,7729420990393865277,5184837216542908250,8535565145294403255,4464244231203354480,13022010410704090885,2194062457761635844,136337769665044964,8554339008264472240,2191879118196331487,16149470522680739703,16655786942167369585,3347392642220810145,45853666331320234]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w2,w19,w0,w1,w3,w107],[w2,w0,w1,w3,w107],[w185,w2,w19,w0,w1,w3],[w2,w19,w0,w1,w13,w3,w4],[w2,w19,w0,w13,w3,w4],[w2,w19,w1,w13,w3,w4],[w2,w19,w0,w1,w3,w31,w4],[w46,w2,w19,w0,w1,w3,w4],[w2,w19,w0,w1,w3,w4,w6],[w2,w19,w0,w1,w3,w6],[w50,w2,w19,w0,w1,w3,w4],[w7,w2,w19,w0,w1,w3],[w2,w19,w0,w1,w3,w4,w58],[w150,w2,w0,w1,w13,w3,w4],[w69,w2,w0,w1,w13,w3,w4],[w69,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w13,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 987 [16149470522680739703,4464954985154475895,13436248961345251188,16696734663836138356,13166957932907824368,554820097790097335,279059394541342832,13166014292022468247,8554389138983975767,5697501747619555691,8552734914182060568,4468106421488087159,16682527049493482615,1635623701552428721,8072453872501551467,8607854370088907744,1690774793693159275,3346812100043437947,1231826715833446763,1635212894409552250,72340198598566251,17775909137228685057,1235180303372288061,16099095793609823199,8624802664970680643,13692604259308631825,13725937984601977575,4473958354543330271,2512763947089755003,12804034369987610293,1855882285621658694,16243095633342738811,16243095634204604083,4735167459710318594,13094052549369115755,12759110522571668982,7755580620993853365,7717781470771380866,13077163666740524100,1635206247471847095,16084526565378340529,1802530459880143923,1274329436828826491,5425448570279254689,13953476220377864571,1709031265797251352,12755951102673229585,11606167524431566775,13285529534607522027,7074583991107825941,1263826904890176223,1688625826006983647,4464655191730338321,17640799112250743524,16093118438311933501,4890728348175636067,12595066299414327571,17898394610191694523,12757118704206714429,5447026006449289479,8896605638162977975,12144581159653808049,13020111833528967441,11953011996320962967,1751796584165861914,16114911502982058401,2208365899178815027,16121620590685728248,4463606064852151043,1273862417893547956,2530637453206821546,4463202499513474851,12989624989244943302,5434606252203291062,13166721671051589451,8868405365444385463,13221285905967408817,8869484752801590135,31930917311721745,12686187012110164231,6944851754437641942,1152939111873481472,4463548876695080960,13814518207732593142,4473966383318040703,5201078196260371451,1279090432579657611,12830882740278657281,504726544101483186,2603558185569428998,2326998889153043236,2307745022629388546,12691709045044862754,17370913729316589607,144680834716211005,1131375333046620283,12788840579542202231,1171267954549464599,17806392760337907184,18139111128866825277,207599987425672075]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_16 : List (List Nat) := [[w10,w2,w0,w13,w3,w4],[w26,w2,w1,w13,w3,w4],[w46,w2,w0,w1,w13,w3,w4],[w2,w0,w1,w13,w3,w6],[w7,w2,w0,w1,w13,w3],[w2,w0,w1,w13,w3,w37,w4],[w93,w2,w0,w1,w13,w3,w4],[w2,w0,w1,w3,w426,w4],[w149,w2,w0,w1,w13,w3,w4],[w149,w2,w0,w1,w3,w4],[w188,w10,w2,w0,w1,w3,w4],[w10,w2,w33,w0,w1,w3,w4],[w2,w33,w0,w1,w3,w4],[w98,w10,w2,w0,w1,w3,w4],[w10,w84,w2,w0,w1,w3,w4],[w2,w19,w0,w1,w3,w4],[w2,w0,w1,w13,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_16 : LevelN true s16_T 7 s16_d_7_16 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 873 [11245809592984516699,1707176201102406065,4466366281774839950,11417101618259157472,4463241047632739296,7746120677181131591,2890774061859804849,16243109563856685857,17650980346794808754,16103779290904719841,2240327453021771026,3476211026917207545,9601098132347549983,17686725979528428769,5841462621733087037,3450121360709562641,14059669457255077040,3535661761021156858,16123500185138970097,89506909073046658,11640729843487611409,17370853383344714719,10025049034731915069,8610802684541251691,4463466489560591243,13216797954187452247,7717838232359121382,1953177195954379547,13236479026570244282,8617424543449286423,16172839366530025655,13233391958694082420,12820089268595292024,2622296080048342498,4891262337230642731,5279544654546902062,8147165276328184649,17573357005366360945,7716593273534150205,1459566484238415329,4702237828684473454,4734484344317680455,5035786021033495326,1361240137659198254,1644628083454579985,169734337791622011,54588564869962496,12684888284874399675,16070453984422739447,13500390561552534899,8349646487469407067,6557341113063421375,2719457151712997467,3108455571578552322,9332548079334228523,13813074087001407992,8076564433274375055,13236479014743833367,2468522487039164439,2157259415012273922,2458975489484783772,6949160200430559264,2604243534533227042,4463149870880174619,4464056651634313271,144684201973774408,13114515255391060959,13504949479004962949,8896929197984934747,4463167433838477659,6567007688450572424,6583040264464752475,411429042227379471,459402963716103003,4465327828916629595,18267690267917023432,8480303387970693181,7710435507107268352,17919823308166508700,8917276797922449709,9079792439915868278,6043627778596117623,8761599929855188592,12784363032045467513,12760641273284464918,2405045376652416951,15469909997440213344,10237498965070250246,1950464868325487004,12795167767941693761,7700]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_17 : List (List Nat) := [[w10,w2,w0,w1,w3,w167,w4],[w2,w0,w1,w3,w167,w4],[w189,w10,w2,w0,w1,w3,w4],[w189,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w3,w4,w25],[w10,w2,w0,w1,w3,w25],[w2,w0,w1,w3,w25],[w427,w10,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w105,w3],[w10,w26,w2,w0,w1,w3,w4],[w10,w26,w2,w0,w3,w4],[w10,w26,w2,w1,w3,w4],[w10,w2,w0,w1,w3,w31,w4],[w46,w10,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w3,w4,w6],[w10,w2,w0,w1,w3,w6],[w50,w10,w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_17 : LevelN true s16_T 7 s16_d_7_17 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 995 [13165917835235109819,16623988788736407739,8133425427340046768,13477216204444220921,12786016602893826923,8133495916947553211,16334973092024924345,3108719887693590085,3335412966031584030,4463882085999948956,4734483992265548825,5279544655496965020,12707891628810652489,13500429654233034982,13932865357983757745,18112188435899004344,6583027265238752107,9553225143169693013,1004836764775724728,7224939717270960920,10683859810673519428,3334320364891425097,14043467580852350507,6248017835806633561,17330941975321661924,797554594193315901,1786125547002858325,1242419083384394124,7583481758780733368,13313076004229984538,13814529174815094711,13237971253903210695,17939875766212212919,9502466037767673917,16699122977328723390,13887893279912015280,18124094275077845224,9697058738041708539,10655371013775417275,10655268758156604855,8896562991893820856,10127746240691801211,13239379574354836347,2161551330117417143,1359994857247072024,1431875677281276088,6070280273346371219,13372517254805785467,9244501895399428276,13526474695216967803,13284304150985160375,8867787024465640069,1043447154212952985,4464670885068102417,4890781725437343928,12723759369378568389,6562126925195197941,16108110916585766842,2169226575797258386,1563131202820829466,14461616610622941713,6043684000483818264,1707179180564094471,7743782812023644539,31533022846219959,16077312671020947319,8175923845775039379,13261504270468112145,12760586412029867781,8174439116600447255,16073293263020300049,5854106328996114482,4465276415734845456,17848080245059608773,537915068503525693,17450236325081245566,6575732324855540503,1707281071146212164,2168126635494837022,1295754093992862059,4734885971433283931,13164122316577905527,8481881821409926006,10655370874441339871,13166311287205246911,1953255212180418838,9849637760272938417,6582973002892906859,3647696061922507537,13021227772069744922,18021799644800465303,8869298368295072136,14258854520913199483,4463473025600925208,12788950913112568090,9502470649786446102,3764435063036245428,6176048121455384655,16085237131447831483,17373074661620708515,3312601064302931469,13514901019119450257,17705237688544072671,12780012043296126013,16098747969335509269,1847566056990422947,17373686300018359793,10922549934506494525,1231471747841438027,8570650786238919035,13453759178390854531,9805942451835869108,28186]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_18 : List (List Nat) := [[w10,w7,w2,w0,w1,w3],[w10,w2,w0,w1,w3,w37,w4],[w93,w10,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w3,w4,w80],[w146,w10,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w3,w4,w58],[w2,w144,w0,w1,w3,w4],[w2,w0,w1,w3,w295,w4],[w428,w2,w0,w1,w3,w4],[w46,w26,w2,w0,w1,w3,w4],[w26,w2,w0,w1,w3,w6],[w26,w7,w2,w0,w1,w3],[w161,w2,w0,w1,w3,w4],[w46,w2,w0,w1,w31,w4],[w2,w0,w1,w3,w31,w6],[w7,w2,w0,w1,w3,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_18 : LevelN true s16_T 7 s16_d_7_18 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 924 [6586019643887181708,12265617312618635139,12795816963416461594,14418494941162068213,10095400898284981272,6561884388350210444,3665800958050280111,12286169409792847348,17391523183229379041,2453259937258316557,7729390485168437104,5022711069104872219,12733096696837420724,8552611698664218543,12779828050233093115,7745808589079312054,8869479614413661879,13193021361889177979,8583299553504753525,16886963279409297291,8622040191802765313,8579276492663060151,12220934627700075281,11059601624148298571,554102449518195898,8869753300064866682,8622062006920376698,8176139375662362903,13193138842363148139,339101040797594086,8869689363365566238,1984699282563933035,11067513284613157915,11059621856239373195,12726200215670593915,17647268376137162503,12804823885315902269,16103589668038555832,12948939077213205171,33627153062001430,16077851180821577730,569675909824930,4629730135795697526,32845232241050032,4463371468475014695,3099006538418161499,4928111370009866928,5146232472697054308,5841522434168799534,5148871422809202449,5149610517877520155,8409509768846408478,13205371145361518710,16437700898101754228,9111873991171583490,11491846976997609956,8867894891400751878,1975691656882427825,1255223562321599300,1230806370653484721,12759068355004129771,13411179493239900944,6498123834254402483,10655373893849574459,1493191683134344731,1250661427648862481,1255165026745114929,3310358937017916081,1431934609395998627,7080856987916451355,10033442117937471922,2604281367737037346,1288675083537396251,4477786611379225570,2500696405737976443,4804001533248397073,4910086307970163755,12961153079973266100,5035785125692654667,4472322584082262830,16077309786833424868,6128234487202300801,11186364101583753397,15039020038521665505,2140299637074157332,1491133004857087310,16086317671893369598,3311741174060995713,16074210268768024019,16094375099695504051,4463878265197256371,28373499]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_19 : List (List Nat) := [[w2,w0,w1,w31,w37,w4],[w2,w0,w218,w1,w3,w31,w4],[w2,w0,w218,w1,w3,w4],[w113,w2,w0,w1,w3,w31,w4],[w113,w2,w0,w1,w3,w4],[w2,w104,w0,w1,w3,w4],[w46,w2,w0,w1,w68,w3,w4],[w2,w0,w1,w68,w3,w4],[w46,w2,w0,w117,w1,w3,w4],[w2,w0,w117,w1,w3,w4],[w46,w2,w0,w1,w3,w91],[w2,w0,w1,w3,w91],[w46,w2,w0,w1,w3,w296],[w46,w2,w0,w1,w3,w6],[w46,w7,w2,w0,w1,w3],[w46,w2,w0,w1,w4,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_19 : LevelN true s16_T 7 s16_d_7_19 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 969 [3326803613747273259,4464208641562217323,5138241996012643340,5002187128825988932,4980496433172176708,3117619814746696494,1243350018381517233,5094048051759422276,8391407232557900188,8534849339716276587,8607469879395513968,7743782840662869787,2196087332911780164,8192583206863927067,7959117784650585931,12804062641346032657,12804266020671538193,12876950321669805894,4689395394576299074,1446852933985221406,7044719582248660916,4920018881930697979,8884214166284671851,4340891249810785247,12877676658525162315,11253175173827965631,12763114580037055153,4463381364079662150,1709029294642326523,5107790003304903697,7069329957692038978,2649206343602385506,2427917542961191719,9544217796352840267,16093650938294154207,4786268615741494723,4767075552873996068,16459322604743041579,4952620334603519667,3137951163995667957,1950539905619993266,12818542229325272129,12174709166267544641,13813303885804134187,2501462769563090418,7419349107013973035,18157340784782914859,7719083685180511199,7731470956857092891,17757512752568889197,7740313673587280957,1975706129119819445,5094907881251452527,4630461583233762271,6117132353909732459,4767942815517688799,7729403375891061547,1275716837140848468,8534849520155065211,1978171227906143856,7745790996158461719,16693331800653196100,8751821304483836337,5094815063168469881,4918128991673789214,3336819737618793439,6570236384121107637,8897784322463587195,8897795531463964597,3133146039141998149,3110857173185757663,16077451352445562356,4903148929739636307,811786252155853179,12989142480166602217,3335553553335796810,1563561278614416277,12749995183914762587,17678111908560179684,6147660601051405373,1229715654435390431,14473590298082202965,6580063951211811005,1085563090307323313,816577964397628251,6114497745441042913,16912007807669362563,10330347010447506000,12752803391805865461,12750166570624028545,1250787912294922929,3759931378938992731,1926046795419015861,4912095321245068062,12818612598052282804,5425481048715374148,1259626577053130283,12750043755809150897,15509634485883]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_20 : List (List Nat) := [[w29,w2,w0,w1,w3,w4],[w2,w0,w12,w1,w3,w4],[w2,w0,w12,w3,w4],[w8,w2,w0,w1,w3,w4],[w8,w2,w0,w3,w4],[w74,w2,w0,w1,w3,w4],[w285,w2,w0,w1,w3,w6],[w29,w2,w0,w1,w3,w6],[w2,w0,w1,w3,w37,w6],[w93,w2,w0,w1,w3,w6],[w2,w0,w12,w1,w3,w6],[w2,w0,w12,w3,w6],[w8,w2,w0,w1,w3,w6],[w8,w2,w0,w3,w6],[w74,w2,w0,w1,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_20 : LevelN true s16_T 7 s16_d_7_20 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 929 [2820982564777765273,4774408409856463839,1288675065286332850,4508826579420182242,10511982776245244895,2163391921549114670,16174404295778043751,5438597151966899859,12784442921813743479,17615578676565567766,16810690226470464829,16819668585113144180,73943158635755893,12730600777077257135,1673102598523141622,16081951098267608031,16099088646789624704,16081953501096088787,17508629568249901952,11867349067329072445,1948727426876676503,17372986631267456185,18424437162614061574,3311565956609350941,16114418026604967356,1517907794545676387,795829080475353833,16104095981826250953,1786473159575075027,14044769372816686577,14042030886167346168,5839795006103030620,4918570991947099793,5134583285547277126,12992482168322409483,4463605077370069681,12750509762384802070,12929434508118168036,16999747255788587806,4383093066718499807,12733151501654865163,4040592231144673470,4450364979656176619,799416332505231541,13468308620522525009,15847018421535490301,13822637891370357471,2179162656213704189,13396960605116893963,854535884104211998,816836181767237109,2755625633514984415,10941799931112472049,4465651349220709643,14474815338723076414,6128233941741457101,5637929377847365813,4464602011187327157,16092716845736127594,15039117095508989411,5814346486497235124,816571348700302126,6516213834843525305,12097758565739376309,6168401749474609931,838711570761243707,16115298984910697813,11580250778698118771,817978707851676446,8367108749615215962,18080610611119767226,11664107153156391213,860519557131793330,16790050464831712757,4464388315322138098,1258261291107577738,5839780695978320863,6477266226901850769,846181884041552863,6509121660371466573,4465827270995020555,17371052189567609310,16073133764357620765,4408449038651617779,4485007886778233013,5839789533429195743,4557067828036951953,16851974996652585141,4467209038938979827,11664216648431427455,8573345022780325366,11062239692560471217,4465612647895707833,2159829922623125966,2157944706510741432,2512729513550536557,2584797170076962993,1267268482188123794,5839780833417405407,795763091072191633,17791996160669269497,16131680546896985917,13358766186943086323,1535619599990568272,17344871991853430769,11009353925532398141,1517162566465686318,13046377612534133067,15857709720256024752,854713189245223391,1901608790053139723,17947138157876913119,16113567066142849456,3199939286515]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_21 : List (List Nat) := [[w2,w429,w0,w1,w3,w4],[w2,w0,w1,w212,w3,w4],[w2,w0,w430,w1,w3,w4],[w2,w0,w1,w3,w431,w4],[w2,w0,w1,w3,w6],[w7,w2,w0,w1,w3,w37],[w93,w7,w2,w0,w1,w3],[w140,w2,w0,w1,w3,w4],[w2,w147,w0,w1,w3,w4],[w283,w2,w0,w1,w3,w4],[w93,w2,w0,w1,w37,w4],[w2,w0,w1,w37,w4,w58],[w2,w162,w0,w1,w3,w4],[w93,w2,w0,w131,w1,w3,w4],[w2,w0,w131,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_21 : LevelN true s16_T 7 s16_d_7_21 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 911 [7082794325794433433,3455350676901900898,16810690228892343079,2171067699468047538,2405396913988703721,17344889584039436641,12759062017997357629,11937240593821734676,10498243954260306187,8534849190792194379,8410224449608906352,1362653446723292017,5445335147389614489,5035789545219863273,1290602781281102638,4950611872260035614,4919972255000357147,16941185626742000455,13488258296720396049,17431548543827631952,1029940101225312644,12824879169897452811,18064758707658404346,13452803267270195889,16203685338728608244,17702430578676965593,6265968173086262573,17830841228059413813,12348505000177756733,6410052804403269549,16874613603316667407,2327791710696809649,11647158417435015850,12479093057834208762,11587973844164040170,12311352458574408478,4920943363333925662,12853379224406463010,307400477922827041,2326998889153043207,3311311210238050336,483767662013465622,4464711060504718146,4611691377859622222,4765569433972965892,3124128933388400235,16087617316672942776,4912110770603115106,13216687678284330676,7742819423008539062,7753346342066002795,16088237432674629305,4464575122526978243,5093858013233411422,5095461259969816244,1663029346391173985,12786920125153521947,12766320321595788049,7124486470860191410,12817573373759138627,1636010307327246614,9245312684137911342,2163829707079006071,11665482413532660199,12818403909575551578,12876605171549750754,2181717901495023798,5616803138339819706,12012994026577730448,5412839332978639988,1016488910362725188,4629831260819031927,8214568391865033439,4901071988671406107,12722827599147020292,7943775395028336756,8101983445313707941,351067948602106912,5617246000201916282,4748768996444583808,4907546417329513892,12682893033859050011,504528688887543298,12694247476712320500,17789533269609492082,1276660616508420173,1808499476261889051,1688123598555793227,4276503]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_22 : List (List Nat) := [[w93,w2,w99,w0,w1,w3,w4],[w2,w99,w0,w1,w3,w4],[w286,w2,w0,w1,w3,w4],[w2,w214,w0,w1,w3,w4],[w215,w2,w0,w1,w3,w4],[w432,w2,w0,w1,w3,w4],[w2,w433,w0,w1,w3,w4],[w2,w0,w158,w1,w3,w4],[w2,w159,w0,w1,w3,w4],[w2,w0,w1,w3,w434,w4],[w160,w2,w0,w1,w3,w4],[w2,w211,w0,w1,w3,w4],[w103,w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_22 : LevelN true s16_T 7 s16_d_7_22 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 872 [16102463926003238663,305693345760311812,6492858171000298359,8622886561546103386,3098514708746690631,5071861598223018752,17415955405933157419,1975703071353837373,12704079829066494436,8596047603080795545,7718684565127656415,11818817224007611818,7757352963126133983,16078450050276607668,1956256251950533892,338589432782406210,3310746062152532482,16287966259065266430,8889701671249784465,8868004551764682678,16072028699260662250,5410151051054454051,1980255301644548977,12788898354412033209,8885199072713090999,11052151387797230058,4691368814477776665,5421934505194795329,13051200775619781089,3322000737417969136,2622324862347777513,1963767642024338500,16797052846352319668,12819825292027802034,3335529678159718326,8574984661429218202,13195547045638607840,289358132750452228,16316549469448747291,1226642689922772625,32112345560166160,8232006930469352711,7716760832160895721,8773312564816679393,10716626561354805579,3357072244398666046,178842333884788369,504526655209539505,16826079287537774069,13237407087456242548,16810690252283529137,8896714929566169012,7743856999172387179,8072468147635918519,2202900426788090596,16459328096818345911,13206652489722685714,10501243259470682948,16078450050276596526,2819868014657613316,10498536300607549874,2625076010253662539,4464167989034823156,12988987979331500998,13340298387802745122,2501322032071540378,4806106249373494139,8625776107695796959,5422817425012493947,10498376254789194932,8897731553694038299,13035970269415519199,2390111086200507063,1844617746167370975,1448777067198209815,13020348187447413579,12766320353976327060,12879118315840609778,1290750970521902914,1446856220394905374,13453536651354248681,131284767130]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_23 : List (List Nat) := [[w2,w0,w294,w1,w3,w4],[w129,w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_23 : LevelN true s16_T 7 s16_d_7_23 := levelStep_fast (nl := 912) (nx := s16_x_6) (decHints s16_P 140 [4629769095350743520,8220440898286250240,16824116061249199934,13207733307128256930,13338414946410674036,3128515103028442996,8869763302220833458,4735176125834984113,1988703799668421707,12879608063439517979,16087617355327648439,4464951697741661298,5095739088531323862,10858711327651567540,518507]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((((s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2)) ++ (s16_d_7_3 ++ (s16_d_7_4 ++ s16_d_7_5))) ++ ((s16_d_7_6 ++ (s16_d_7_7 ++ s16_d_7_8)) ++ (s16_d_7_9 ++ (s16_d_7_10 ++ s16_d_7_11)))) ++ (((s16_d_7_12 ++ (s16_d_7_13 ++ s16_d_7_14)) ++ (s16_d_7_15 ++ (s16_d_7_16 ++ s16_d_7_17))) ++ ((s16_d_7_18 ++ (s16_d_7_19 ++ s16_d_7_20)) ++ (s16_d_7_21 ++ (s16_d_7_22 ++ s16_d_7_23)))))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2)) (LevelN_append s16_l_7_3 (LevelN_append s16_l_7_4 s16_l_7_5))) (LevelN_append (LevelN_append s16_l_7_6 (LevelN_append s16_l_7_7 s16_l_7_8)) (LevelN_append s16_l_7_9 (LevelN_append s16_l_7_10 s16_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_12 (LevelN_append s16_l_7_13 s16_l_7_14)) (LevelN_append s16_l_7_15 (LevelN_append s16_l_7_16 s16_l_7_17))) (LevelN_append (LevelN_append s16_l_7_18 (LevelN_append s16_l_7_19 s16_l_7_20)) (LevelN_append s16_l_7_21 (LevelN_append s16_l_7_22 s16_l_7_23)))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 355 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w17,w2,w0,w1,w3,w4],[w2,w0,w45,w1,w3,w4],[w59,w2,w0,w1,w3,w4],[w9,w2,w0,w1,w3,w4],[w21,w2,w0,w1,w3,w4],[w2,w0,w1,w22,w3,w4],[w28,w2,w0,w1,w3,w4],[w14,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w5,w4],[w2,w0,w1,w5,w4],[w75,w2,w0,w1,w3,w4],[w18,w2,w0,w1,w4],[w2,w0,w1,w3,w4,w115],[w186,w2,w0,w1,w3,w4],[w2,w19,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 355) (nx := s16_x_7) (decHints s16_P 1004 [1109689873057370854,12818935571726867308,12819057605822079409,2293168830030439604,3424688889387761253,17532787470338690818,15127790108184231844,1123352548383674608,17086726420484286005,3397651400046567487,1175192384928113251,2661927886040249010,7561895433170385519,3129759020101018610,12876436924493246747,16585388201019420962,4825156497151767794,1954110610722939318,17574817499086894619,17379936749035972178,5694572145392300386,4014874613627690766,10336872091312129010,12864803639120819447,17632185350781243169,8932847157096714152,7291158488873847627,17732343402259964514,3346004438777459237,12876498310159334543,17858284651545591074,10087657982972310018,7352113086597345917,7357590687012687350,7039603296842272991,7448740910971917899,15050878110565908302,13811710985508818424,15051007950764062397,8824442192212844350,7360612657321271091,17996104701321832287,1004974384813055501,16203755806072907326,14335754701567291397,16081547995304037872,17499546553135528160,15025679752742987515,17153631392231463682,3108805976791908786,17356704091664704178,1006099001596835424,7257017652841860911,16594439845891334038,17309569358156406007,17356660823588786160,1004548169735841274,11471517963200168607,2237710537989550323,16078966991649469431,17445667763084194561,11118105115921698845,16203677003929664151,6698825028665669217,7091764096241985231,11685481106122383218,11534246343060881887,12873441846536245727,17727842014473890594,16264220207167464123,10156481236222239332,9159021048411306447,4845671573856825782,1287847831337039935,2001270461689736284,16090129658849376927,2440707035128352224,1016513556872780483,10778322661359598751,6905978528959784116,8078883984235339617,14964456193137948367,2440926797495410171,9199959164992867578,3593865883255039482,12417301517159308786,17884321527979769551,2159025282150601501,2159025990858598051,18226549398152046275,2734501135282431158,6981061069111685862,2169327928426033182,5773081489001656147,3416510006269188912,134936331316060003,16088016694351589227,2375439756174423361,2376633502502765023,2160674347817845215,7300095500796170196,16479074724181336674,5401995468180704097,16481287097415807611,2400945467447959440,6555353822593690411,10500457314553557737,13135675498383874969,16097665320397201636,16097667519420458577,16629531382281627729,16641616784573706673,17847781040180213734,13351848513394225274,17322918168104337636,17362485369305613597,7713486922318874568,11743714654399250911,7052398387896646447,3899539354546805617,7358308659940843999,16111453805110303515,17632922271077726305,18027845665461231591,2160991008411023282,17325875489628908518,7743577987944683293,7725940530197564919,2796777951]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w2,w0,w1,w13,w3,w4],[w10,w2,w0,w1,w3,w4],[w26,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w31,w4],[w46,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w6],[w2,w0,w1,w3,w6],[w50,w2,w0,w1,w3,w4],[w7,w2,w0,w1,w3],[w2,w0,w1,w3,w37,w4],[w93,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w80],[w146,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 355) (nx := s16_x_7) (decHints s16_P 938 [1006784177056585839,17394152865180786510,7883302612750000596,17785470783103111647,2161304611027244061,16076073356350316470,7896813394183788913,1276521940603313649,11168735621453476319,12785129033166872429,9358386503223154615,10489247546480270832,17737460055394686129,8023195672148654109,2160372823219510780,13387092689736478584,16120667827930643185,15572872160878382209,17927074182258917855,17743906495085104090,17545846087377543128,13853600038863739991,10122672147280436729,18410604194604186159,14308463760158666504,10131161760073709769,10511323593702019551,10511358778057214412,10132247168816826574,17392941304838484071,2157909734829561629,3034853354673125240,1174060135689427819,1053733394313609968,2807731013277572971,13740210881580965361,2157526102163353366,8868000770934880090,12469889786016166267,6998015141513187115,17489240141979127323,15428754769232095773,3322377732338350833,1953324316784684817,16121230736542573023,2157965151866670241,12804150984316149722,5267316766691521777,13276417783164003403,17343889758586018658,17488004878645336861,17675293418107648797,2158794715459832605,3126327969061751659,9158944139708120511,2157986370720686518,13001726226718646246,16094474246603206881,1089337966860392369,13380721275416147291,14775739933027266785,13691470285129703647,16480995262586322768,10851870342557289360,12769659832822837727,5815524502570472720,10715393147625844917,16081963607161287135,5445103457170070961,16109861409324840121,2239693364229619633,18041312415215207935,12674813879995199517,17983086478097249491,10355778786701548573,5583089103027382513,4331885331089264203,16112010425624813389,10632885803318900417,10440670606977523606,11223497597203373977,10714549058696771867,1005814622482251595,1287975677401817069,16481906948087697584,1202910929362558449,13065137015405562645,18108831488005760176,18158461878827167524,17906220932477612255,8205475086947348473,6493621742169693682,16117728977092730797,17491171359896501953,12804493087265729508,16203747135036573169,3121763234763421261,1975876399989383019,2159107554916032283,16099181323950421021,12823204021195109073,3322315060176404959,12952100859104638315,5434452885773349297,6709783346287307668,17785242522124048887,17929356963523034397,5436323858638150941,32281846154434458,193670295955026359,1980618326977410859,18166951709524318750,13437176552898891291,6894605840073093601,16072043939707374840,16111233588936358977,12733854905630698193,16109627351587584855,5407597904589134801,10500592349965760798,2159873583709278687,11096058014768667117,16275887802335058937,17328449185113676177,16098963145446393739,17849751365886459201,5425565792755771677,10440670735049483449,8875353452037353035,1957722177535008555,10849704425664847643,8878598119393040025,11177355801956159967,16275886890375924507,2157701086928907923,16110705306770479949,12961842283777267169,969399185844]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := (s16_d_8_0 ++ s16_d_8_1)
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append s16_l_8_0 s16_l_8_1)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 29 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 29) (nx := s16_x_8) (decHints s16_P 44 [1081422598857363437,18315948308242084855,13353106875905678214,17418603888835011828,17311721470333698001,12704641293254347745,12029594757607257265,19227]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 9910453571124286722
def s17_R : List Nat := [0,1,2,3,4,5]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,10,[4,0,1,3,5],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,10,[4,0,1,3,5],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,14,16,30,32,33,56,63],[0,3,5,6,9,17,34,41,47,60,61,62])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,16384,65536,1073741824,4294967296,8589934592,72057594037927936,9223372036854775808]
def s17_QM : List Nat := [1,8,32,64,512,131072,17179869184,2199023255552,140737488355328,1152921504606846976,2305843009213693952,4611686018427387904]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_10 : List (List Nat) := [[w2,w0,w1,w3,w4,w435]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_10 : LevelN true s17_T 10 s17_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [200672]) s17_cfg (LevelN_nil true s17_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 11 := lowSearch s17_B s17_l_10 (by decide +kernel)

def T_raw : Nat := 9910453571124286722
def wit : Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [13, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_one_not (T := T_raw) (Tp := s17_T) (V := 12) (p0 := 1) (p1 := 3) (by decide +kernel) (by decide +kernel) s17_B (by change LowN true s17_R s17_T 11; exact s17_L) h hlt

end PEqualNP.Outside.V_meta_128291__k12

theorem PEqualNP.Outside.V_meta_128291__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910453571124286722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910453571124286722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128291__k12.upper, PEqualNP.Outside.V_meta_128291__k12.lower⟩
