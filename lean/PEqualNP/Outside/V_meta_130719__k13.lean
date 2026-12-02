import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130719__k13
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
def s0_T : Nat := 10272304543006887566
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,7],[0,5,6])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,128]
def s0_QM : List Nat := [1,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_3 : List (List Nat) := []
def s0_d_3 : List (List Nat) := decS s0_W 1 [8451]
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := stepQ (nl := 0) (nx := []) (decH s0_P_3 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)
def s1_T : Nat := 12154837912427341998
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3855,4,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,7,11,13,15],[0,6,8,9,10,12,14])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,128,2048,8192,32768]
def s1_QM : List Nat := [1,64,256,512,1024,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 127 6 7 128 34630287489 4398046511103 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcc00cc00cc00cc,0x3300330033003300,0xf8f8f8f8f8f8f8f8,0xff88ff88ff88ff88,0x7700770077007700,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee00,0xee00ee00ee00ee,0xcceecceecceeccee,0xcc44cc44cc44cc44,0xf0faf0faf0faf0fa,0xddccddccddccddcc],[0x88cc88cc88cc88cc,0xf5f0f5f0f5f0f5f0,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x4444444444444444,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0x5500550055005500,0xcc00cc00cc00cc00,0xffccffccffccffcc]]
def s1_P_3 : List (List Nat) := []
def s1_d_3 : List (List Nat) := decS s1_W 15 [0x4310847310426104,0x1029431910421009,0x1042349042339043,0x4230794236904259,0x10a9429910428910,3167298]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := stepQ (nl := 0) (nx := []) (decH s1_P_3 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 15 = s1_d_3.length := by decide +kernel
def s1_P_4 : List (List Nat) := [[15,1,0,2,3,4,5,6,7]]
def s1_d_4 : List (List Nat) := decS s1_W 12 [0x9523c91052310b95,0xf952310e952310d,0x3101a50a23105231,0x52313a0523102a52,0x10552310454a2310,35]
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := stepQ (nl := 15) (nx := s1_x_3) (decH s1_P_4 17 [0x900f800f87654321,0xd00fc00fb00fa00f,57359]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 12 = s1_d_4.length := by decide +kernel
def s1_P_5 : List (List Nat) := [[1,2,3,4,0,5,6,7,8]]
def s1_d_5 : List (List Nat) := decS s1_W 1 [143620]
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := stepQ (nl := 12) (nx := s1_x_4) (decH s1_P_5 13 [0xf900f876543210,51556057338]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)
def s2_T : Nat := 1736164148113840152
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,2,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8],[0x3232323232323232,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := decS s2_W 15 [0x1319213092130433,0x5930491323913292,0x2653017930691301,0x302a930299308923,410190521]
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := stepQ (nl := 0) (nx := []) (decH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := by decide +kernel
def s2_P_3 : List (List Nat) := [[9,14,0,1,2,3,4,5,6]]
def s2_d_3 : List (List Nat) := decS s2_W 12 [0x21c940421402134,0x214021e94021d94,0xa140216402154f9,0x184021741a021402,2]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := stepQ (nl := 15) (nx := s2_x_2) (decH s2_P_3 17 [0x800f700f8765432,0xfc00fb00fa00f0,285]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := by decide +kernel
def s2_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s2_d_4 : List (List Nat) := decS s2_W 1 [531]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := stepQ (nl := 12) (nx := s2_x_3) (decH s2_P_4 12 [0xf900f876543210,721146]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)
def s3_T : Nat := 6755502521843736
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (255,5,[0,1,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(255,5,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 12 [72092988865589504,4539883780636688,0x2011002001001031,0x1100210100202100,555810849]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4],[0,1,2,5,6,7,11,12])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,2,4,32,64,128,2048,4096]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 12 12 255 2 8 256 257 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s3_P_5 : List (List Nat) := [[2,3,4,5,6,7,8,1,9]]
def s3_d_5 : List (List Nat) := decS s3_W 1 [205060]
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := stepQ (nl := 0) (nx := []) (decH s3_P_5 12 [0xfa00f876543210,251]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)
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
def s5_T : Nat := 10015595447176825598
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,4,5,9,15],[0,10,13,14])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16,32,512,32768]
def s5_QM : List Nat := [1,1024,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 6 4 16 1118481 16777215 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_4 : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := decS s5_W 1 [205060]
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := stepQ (nl := 0) (nx := []) (decH s5_P_4 1 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)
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
def s7_T : Nat := 16918611970910518258
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,3,19)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (252645135,6,[0,3,4,1],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (2863311530,6,[2,4,1,3],true) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
theorem s7_s_3 : SliceProp true s7_R s7_T (11141290,5,[2,4,1],true) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
theorem s7_s_4 : SliceProp true s7_R s7_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
theorem s7_s_5 : SliceProp true s7_R s7_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
theorem s7_s_6 : SliceProp true s7_R s7_T (16711680,3,[1,0,2],false) := mkSlice (w := 16) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_7 : SliceProp true s7_R s7_T (1426085120,3,[4,1,2],true) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(252645135,6,[0,3,4,1],false),(2863311530,6,[2,4,1,3],true),(858993459,5,[0,3,2,4],false),(11141290,5,[2,4,1],true),(3855,4,[0,3,1],false),(3342387,3,[0,2,4],false),(16711680,3,[1,0,2],false),(1426085120,3,[4,1,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 28 [0x60020070030040,0x3021113021213005,0x1302031300002011,0x202130213130103,0x323031110031210,0x3011003021003211,0x2130101130210130,4507044462866448,0x3112004213022003,0x3100403211210423,49]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,4,5,6,7,8,11,12,14,17,19,22,23,25,27,29,30],[0,2,3,10,16,18,20,21,24,26,28])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,16,32,64,128,256,2048,4096,16384,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824]
def s7_QM : List Nat := [1,4,8,1024,65536,262144,1048576,2097152,16777216,67108864,268435456]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 28 28 2047 17 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,127]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xffffccccffffcccc,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xcfcfcccccfcfcccc,0x2222222222222222,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xf0f00000f0f0000,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xaaaa0000aaaa],[0xff0fff00ff0fff00,0xfffff0f0fffff0f0,0x3333000033330000,0xf2f2f2f2f2f2f2f2,0xcccc0000cccc,0x3330333033303330,0x8888888888888888,0xcececececececece,0xcccceeeecccceeee,0xf0f0fafaf0f0fafa,0xf0f0c0c0f0f0c0c,0x3333330033333300,0xf0f0f000f0f0f00,0xcc00cc00cc00cc,0xf0f0f2f2f0f0f2f2,0xffff2222ffff2222],[0xfff00000fff0,0xf3f3f3f0f3f3f3f0,0xf8f8f8f8f8f8f8f8,0xffff8888ffff8888,0xff02ff02ff02ff02,0xffff0202ffff0202,0xfffc0000fffc,0xffff00ccffff00cc,0xa0a0aaaaa0a0aaaa,0x3303330033033300,0x202020202020202,0xffff0a0affff0a0a,0xaaaa0000aaaa0000,0xa8a8a8a8a8a8a8a8,0xfffcfffcfffcfffc,0xfc00fc00fc00fc],[0xfffffcfcfffffcfc,0xfcfc0000fcfc,0xffccff00ffccff00,0xaaaa8888aaaa8888,0xff000000ff0000,0xf0f08080f0f0808,0x8f8f88888f8f8888,0xf0f02020f0f0202,0xff00ff22ff00ff22,0x2f2f22222f2f2222,0xffffc4c4ffffc4c4,0x3333020233330202,0xcccccececccccece,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0x5555cccc5555cccc],[0xfcfcfefefcfcfefe,0xc0c0e0e0c0c0e0e,0x3030323230303232,0xfcfc5454fcfc5454,0xc0caeae0c0caeae,0xfcfcfc00fcfcfc00,0x303030003030300,0xf3f3f300f3f3f300,0xf0f0f0c0f0f0f0c,0xf0f0fffcf0f0fffc,0xf0f000c0f0f000c,0xfcf00cc0fcf00cc,0xfafaf8f8fafaf8f8,0xfff0ccc0fff0ccc0,0xf0f0ccccf0f0cccc,0xfafaf2f2fafaf2f2],[0xfff03330fff03330,0xffffccc0ffffccc0,0x3333333033333330,0xccccfffcccccfffc,0xececeeeeececeeee,0x8a8a88888a8a8888,0x2020222220202222,0xffcfffccffcfffcc,0xcf00cc00cf00cc,0xcc0ccc00cc0ccc00,0xcfcfcfcccfcfcfcc,37529424241186,0xdddd0000dddd0000,0xc4c4c4c4c4c4c4c4,0xa0a00000a0a,0xeeeecccceeeecccc],[0xcccc4444cccc4444,0xa2a2a2a2a2a2a2a2,0xff0cff0cff0cff0c,0xffff0c0cffff0c0c,0xf0c0f0c0f0c0f0c,0xffffffccffffffcc,0xffcc0000ffcc,0xf0fcf0fcf0fcf0fc,0x2222aaaa2222aaaa,0xff00cc00ff00cc,0xaaaa2222aaaa2222,0xf0f0fcfcf0f0fcfc,0xff00ffccff00ffcc,0x8888aaaa8888aaaa,0xff33ff00ff33ff00,0xccc0ccc0ccc0ccc0],[0xfffffff0fffffff0,0xc0c0ccccc0c0cccc,0xcccccc00cccccc00,0xccffccccccffcccc,0xcccc0000cccc0000]]
def s7_P_4 : List (List Nat) := []
def s7_d_4 : List (List Nat) := decS s7_W 3 [0x5425a80542a9805,4692131]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := stepQ (nl := 0) (nx := []) (decH s7_P_4 0 []) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[0,2,3,4,28,29,11,30]]
def s7_d_5 : List (List Nat) := decS s7_W 80 [0x213039689429a306,0x130db642130cb6aa,0x6a930642180d9642,0xa130542a93039642,0x2130996ca213054b,0x5a130642130eb66a,0x4fb1305425a30542,0x42180096421300c6,0x21e90b965421e906,0x1302c61c21304964,0x4c13064213c30642,0x1306c6421305c642,0xf905964261f90652,0x308c6427c1306421,0x9c6420a30596421,0x1306520a13064213,0x130642130bc642ac,0x1a6ca2613064ba6,0xda526130da64263,0xc1306426102a6213,0xc959642130dc642c,0x59642ec130641920,0x962957130642102a,0x6471307a62971309,0xc6471303a6472180,0x64200d130642130f,0x213010d6ea213039,0x1804a64213020d64,0x10c964230d130642,0x13064192301a6542,0x30652130fa6440d2,0xd306579130557921,0x306521303a652150,0x6470d213064260d1,0xd19213064210c9b9,0xd3064213090d680,0xd6421b0d306421a,0x642180d0d642180c,0x2180f0d64e0d2180,0x1301d06421300b64,0x13064791300b6479,0x42111d306428a]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := stepQ (nl := 3) (nx := s7_x_4) (decH s7_P_5 36 [72342643249594386,0x5102031012102132,28768]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 80 = s7_d_5.length := by decide +kernel
def s7_P_6 : List (List Nat) := [[0,2,4,3,1,5,6,8,7,10,13,11,14,16,12]]
def s7_d_6 : List (List Nat) := decS s7_W 107 [0xaa421306429a1306,0xd93978942130d97,0x642a91300974213,0x97421301b642a913,0x6a4213066a421300,0x1d300974213021d6,0x974213094964213,0x7542130097426130,0x2130097421309909,0x4974213009397894,0x7421e9306421e930,0x130497421341d049,0x51d62b4213062b42,0x9754213049742130,0x2161d3064213049b,0xf930697521303b64,0xd0697421f9306421,0x420a130697421371,0x26130697420a1306,0x3069642130596974,0x4b7213099696521,0x1b7421304b642613,0x747261307426130,0x645b261307542613,0x4261306b745b2130,0xb4261307421306b6,0x61308b77b4213067,0x261307421308b642,0x13064213081d6294,0x96a1d421306491d2,0x9421305974192305,0x2130997547213072,0x30b1d64197130647,0x397894721307421,0x3062947130647213,0x642130d1d6c1d421,0xea42130642e1d130,0x394a789421304a7,0x30642130f1d64213,0xab749b130549b21,0x30742130ab654213,0x9689521306541921,0x65421301a7521303,0x629521306421301a,0x4213002d652130bb,0x22d13064213012d6,0x21306432d2130642,0x42d64192130b9754,0x96452d2130642130,0x921362d072921309,0xc964192130c9741,0x7a772d4213064213,0x6421307a64192130,0x5421830642130fa,0x130642182d054218,0x92d0747913054792,0x29421302a7294213,0x421303a7421302a6,0xa2d306421303a629,1057]
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := stepQ (nl := 80) (nx := s7_x_5) (decH s7_P_6 794 [0x207710fc10f1373,0x10fe10f20d10f238,0x1020f3f10f02020c,0x20f09141010d10f4,0x220f110f109110f1,0x320f109119102009,0xf2590101420f214,0x61620f2810f42052,0x4920f10820f720f1,0x120f010143131412,0x4520f01610202417,0x13b20f1a20f02031,0xf119141310220f4,0x9210fd20fc20f121,0x10e20f4141190201,0x30f120f20f232020,0xf21203c20f020130,0xf141230f3410130,0x8032080108023d2,0xf430f1623104330f,0xf6730f630f02530,0x830f029010261631,0x210a30f930f630f3,0x30f630f13430f041,0x830f530f3c30f10b,0xf024242a30f32020,0x1097017026030310,0xf120f210f171702,0x40715710e30f7d3,0x40f041753902f30f,90338143434282256,0x7171510210319715,0x202042102f30f071,0x240f302020201410,0x21709440f340f14,0x20251f00f31110f3,0x540f509542020421,0x740f30640f130210,0x40f51412514840f0,0xf10105f00f134519,0x5150950257509a40,0x840f451513b40f02,0x310c40f1013940f,0xe40f559d40f20168,0x207371910f55920,0x20050f20f40f238,0x13250ff40f01150f,0x3010305130301035,0x310350f14012430,0x550f0450f3021818,0x20202012650f0214,0xf850f03750f0320,0x4120141203a50f95,0x8550ff30f0a10f0,0x83b50f202302840f,0x3212121206804203,0x13215930210c50f1,0x1213104120303414,0xf5d50f1341202082,0x6161610416120e50,0x36940f065024061,0xf3394150f50f394,0x5190204391914154,0x2e50f450f139539,0x60f2141020060f23,0x2020a40f510f2031,0x20f750f0103260f1,0xf4904141b20f490,0x9360f04140250fb4,0xf560f490490460f4,0x291030610f030660,0x910850f760f13291,0x960f1860f0102912,0xf0162150216950f0,0xf240f606440fa60,0x40fb60f329010274,75242863133364260,131592]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 107 = s7_d_6.length := by decide +kernel
def s7_P_7 : List (List Nat) := [[0,1,3,2,4,9,8,5,7,6,11]]
def s7_d_7 : List (List Nat) := decS s7_W 18 [0x4213009642130d96,0x421303b642130496,0x6426130642130696,0xa647213064213059,0x64213b2d06421304,0x9642130b96542130,0x641921306421309,0x642130396894213,0x42130bb6294213]
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := stepQ (nl := 107) (nx := s7_x_6) (decH s7_P_7 451 [0x10d10f210c10f212,0xf10fe10f710f1212,0xf3120f020f03121,0x20f320f031110f22,0x20f120620f520f34,0x920f21110f820f27,0x20fb20f110f1a20f,0xf3e20fd20f2301c,0x30f030f012f20f22,0x1015720f10230f31,72431638229872661,0x630f01010102530f,0xf520f3830f730f23,0xf3b30fa30f02930,0x1d30fc30f0101023,0x62101f30f0e30f40,0xf6140f040f5820f,0x2025c30f60220f24,0xf65202440f06340f,0x840f740f640f540,0xc40fb40fa40f940f,0xe40f2a00f206d40f,0xf520050f21f40f25,0x202d30fa00f0a00,0x40f210250f7150f5,0x50f350f7121f00f3,0xf70640f307550f14,0x2850f750ff00f650,0x50f7a50f307950f1,0x50f2120c50f2103b,0xfe50fb10f121210d,0x310f0060f2101f50,0x20201260f160f020,0x630f0330f80920f8,0xf4460f360f8e30f4,0x350f202440f08520,0xf660f04560f02024,0x60f860f0a40f4760,0xa50f41b60fa60f49,0xd60f2c00f2c60f41,0x70f21f60f20e60f,0x202040430fc00f0,0xf270f0090404170f,0xa20f0921370f070,0x2009450f2f30f009,0x550f1150f51470f0,0xf670f2640f32570f,0x1015170f560f0770,0xf0a70f970f870f30,0x410f0b20f410fe10,0xe50f750f4230f010,0x1870f02a40f660f0,0xd70fc70fb70f0190,74326947635556594,0x190190c20f19f10f,0xf01760f0f50f850f,0xf40950f1250fd40,0x50f32180f470f0a6,0xf30101380f280f2a,72435891671337072,0x1b60f010102680f]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
theorem s7_n_7 : 18 = s7_d_7.length := by decide +kernel
def s7_P_8 : List (List Nat) := [[1,9,28,29,30,31,32,33,34]]
def s7_d_8 : List (List Nat) := decS s7_W 1 [4330245]
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := stepQ (nl := 18) (nx := s7_x_7) (decH s7_P_8 27 [0x320f087165401302,0x720f620f520f420f,0xfa20f101920f820f,0xd20fc20f0b20]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)
def s8_T : Nat := 781386458359925464
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(13107,5,[0,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,6,7,9,11],[1,2,5,10,13,14])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64,128,512,2048]
def s8_QM : List Nat := [2,4,32,1024,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 6 6 64 1090785345 68719476735 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P_5 : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := decS s8_W 1 [205060]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := stepQ (nl := 0) (nx := []) (decH s8_P_5 1 [0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)
def s9_T : Nat := 12462776235714718964
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (52428,5,[2,3,0],true) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(52428,5,[2,3,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,10,11,13],[0,3,9,12,14])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,16,1024,2048,8192]
def s9_QM : List Nat := [1,8,512,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 5 5 32 1082401 33554431 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_5 : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [205060]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := stepQ (nl := 0) (nx := []) (decH s9_P_5 1 [0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)
def s10_T : Nat := 255020220199601034
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
theorem s10_s_1 : SliceProp true s10_R s10_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,7,8],[0,5,6,10,12,15])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128,256]
def s10_QM : List Nat := [1,32,64,1024,4096,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 63 3 6 64 4161 262143 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa,0xfcfcfcfcfcfcfcfc]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := decS s10_W 2 [90248912964]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := stepQ (nl := 0) (nx := []) (decH s10_P_3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[0,2,3,1]]
def s10_d_4 : List (List Nat) := decS s10_W 1 [73780]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := stepQ (nl := 2) (nx := s10_x_3) (decH s10_P_4 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)
def s11_T : Nat := 9851868124129320412
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (4042322160,6,[4,3,0,1],true) := mkSlice (w := 4) s11_B s8_B s8_L (by decide +kernel)
theorem s11_s_1 : SliceProp true s11_R s11_T (16711935,6,[0,2,1,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
theorem s11_s_2 : SliceProp true s11_R s11_T (858993459,5,[2,4,0,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
theorem s11_s_3 : SliceProp true s11_R s11_T (808464432,3,[3,0,4],true) := mkSlice (w := 4) s11_B s6_B s6_L (by decide +kernel)
theorem s11_s_4 : SliceProp true s11_R s11_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s11_B s4_B s4_L (by decide +kernel)
theorem s11_s_5 : SliceProp true s11_R s11_T (5570645,3,[2,1,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
theorem s11_s_6 : SliceProp true s11_R s11_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
theorem s11_s_7 : SliceProp true s11_R s11_T (251662080,3,[4,0,1],true) := mkSlice (w := 8) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(4042322160,6,[4,3,0,1],true),(16711935,6,[0,2,1,4],false),(858993459,5,[2,4,0,3],false),(808464432,3,[3,0,4],true),(4042260480,3,[3,1,0],true),(5570645,3,[2,1,4],false),(286331153,3,[2,3,4],false),(251662080,3,[4,0,1],true)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 22 [4509097722642528,0x2021211031110007,0x1103031100002111,0x201110202100301,847865484354321,0x4013232104003112,0x311322200211110,197138]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,6,8,10,12,15,19,20,21,31],[0,5,9,13,16,17,18,22,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,64,256,1024,4096,32768,524288,1048576,2097152,2147483648]
def s11_QM : List Nat := [1,32,512,8192,65536,131072,262144,4194304,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 22 22 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffccffccffccffcc,0x5555000055550000,0x2222222222222222,0x3333000033330000,0x30003000300030,0x3030303030303030,0xffffaaaaffffaaaa,0x5544554455445544,0xddddccccddddcccc,0xbbbbaaaabbbbaaaa,0x3333222233332222],[0xffcc0000ffcc,0xeeeeeeeeeeeeeeee,0xffffccccffffcccc,0x8888aaaa8888aaaa,0x1111000011110000,0xdddd0000dddd0000,0xf0f05050f0f05050,0xff00ffaaff00ffaa,0xffcc0000ffcc0000,0x5555444455554444,0xaaaa0000aaaa0000,0xaaaa0000aaaa]]
def s11_P_4 : List (List Nat) := [[8,7,17]]
def s11_d_4 : List (List Nat) := decS s11_W 8 [0x950533975053675,0x9219505326950527,0x2390950534925044,4841772289]
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := stepQ (nl := 0) (nx := []) (decH s11_P_4 3 [528]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 8 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[0,5,8,22,4,23,24,25,3]]
def s11_d_5 : List (List Nat) := decS s11_W 26 [0x4312b9604389166,0x50431676043c9126,0x2629041219605327,0x9629431286290531,0x12504d9125043126,0x6196043491260e93,0x3126605312660412,0x3123964312686994,0x5f93126051209505,0x43120a6053127960,0x4315926043159860,0x431a98604315950,4397717]
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := stepQ (nl := 8) (nx := s11_x_4) (decH s11_P_5 49 [0xf20726410f350432,0xb10fa10f10807100,0x600f043b10f0a10f,0x6510f1310fc10f51,0xfd10f1700fc10f1,0xf20d10f1110f160,32801]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 26 = s11_d_5.length := by decide +kernel
def s11_P_6 : List (List Nat) := [[1,0,5,2,3,10,6,23,11]]
def s11_d_6 : List (List Nat) := decS s11_W 10 [0x6043127604389126,0x629043126043121a,0x950431266043122a,0x4312605312504121,18004601232]
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := stepQ (nl := 26) (nx := s11_x_5) (decH s11_P_6 140 [0xf701d00f20610f1,0x910f1810f04201d0,0xf410154201a10f4,0x8c10fb10f050180,0x61808e10f01d10f,73184525289845007,0xf15c00f7120f1041,0xfc00f010910f610,0xf520f420f5320f22,0x700f612010f15c00,0x1700f1010f2010f2,0xf3700f3220fb10f,0xfc10f1620f216a1,0x20f720f63400f332,0x20f01420f0920f28,0xf1f00f0f00f0303a,0xe20f7d20fc20fb20,0x10f3e00f2020f20f,0xe00f30520fd]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 10 = s11_d_6.length := by decide +kernel
def s11_P_7 : List (List Nat) := [[4,9,2,22,23,24,25,26,27]]
def s11_d_7 : List (List Nat) := decS s11_W 1 [274725]
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := stepQ (nl := 10) (nx := s11_x_6) (decH s11_P_7 19 [0xf0c10f1876501432,4768650130042128]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)
def s12_T : Nat := 200976200024851146
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s12_B s6_B s6_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (255,3,[1,0,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(43690,3,[3,2,1],true),(255,3,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,9],[2,4,8,11,13,14])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,512]
def s12_QM : List Nat := [4,16,256,2048,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 63 3 6 64 4161 262143 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s12_P_3 : List (List Nat) := []
def s12_d_3 : List (List Nat) := decS s12_W 2 [69612998724]
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := stepQ (nl := 0) (nx := []) (decH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[0,2,1,3]]
def s12_d_4 : List (List Nat) := decS s12_W 1 [135220]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := stepQ (nl := 2) (nx := s12_x_3) (decH s12_P_4 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)
def s13_T : Nat := 166072770328658510
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (255,3,[1,0,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(255,3,[1,0,2],false),(3855,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [16]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,9],[4,7,8,11,13,14])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,512]
def s13_QM : List Nat := [16,128,256,2048,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 2 2 63 3 6 64 4161 262143 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 2 [210541613124]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := stepQ (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := [[0,2,1,3]]
def s13_d_4 : List (List Nat) := decS s13_W 1 [143620]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := stepQ (nl := 2) (nx := s13_x_3) (decH s13_P_4 4 [12816]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)
def s14_T : Nat := 12948046500200494
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,7,9,11])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,128,512,2048]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [205060]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := stepQ (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)
def s15_T : Nat := 6819274196269592
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,9,25)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s15_B s3_B s3_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (65535,6,[0,3,2,1],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
theorem s15_s_2 : SliceProp true s15_R s15_T (858993459,5,[2,3,0,4],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
theorem s15_s_3 : SliceProp true s15_R s15_T (2863311530,5,[1,3,2,4],false) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
theorem s15_s_4 : SliceProp true s15_R s15_T (4278255360,4,[0,2,1,4],false) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
theorem s15_s_5 : SliceProp true s15_R s15_T (16711680,5,[0,1,2],false) := mkSlice (w := 16) s15_B s2_B s2_L (by decide +kernel)
theorem s15_s_6 : SliceProp true s15_R s15_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
theorem s15_s_7 : SliceProp true s15_R s15_T (808464432,3,[4,0,3],true) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(4294901760,6,[0,1,2,3],false),(65535,6,[0,3,2,1],false),(858993459,5,[2,3,0,4],false),(2863311530,5,[1,3,2,4],false),(4278255360,4,[0,2,1,4],false),(16711680,5,[0,1,2],false),(168430090,3,[1,3,4],false),(808464432,3,[4,0,3],true)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 19 [0x213150050070060,0x211004003020215,0x203211102001003,0x1302210421102200,0x220042230221042,0x1021002021204221,36356900258064]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,9,11,12,13,19,20],[1,5,8,10,14,15,16,17,18,21,22,23,25,27,28,29])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,512,2048,4096,8192,524288,1048576]
def s15_QM : List Nat := [2,32,256,1024,16384,32768,65536,131072,262144,2097152,4194304,8388608,33554432,134217728,268435456,536870912]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 19 19 65535 8 16 65536 (ofL [281479271743489,4503668347895824]) (ofL [1152921504606846975,1152921504606846975,255]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0x2222222222222222,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xa0a0a0a0a0a0a0a0,0xfcfcfcfcfcfcfcfc,0xecececececececec,0xa8a8a8a8a8a8a8a8,0xa0a0a0a0a0a0a0a,0x3030303030303030]]
def s15_P_5 : List (List Nat) := [[0,1,12,11,13,14,15]]
def s15_d_5 : List (List Nat) := decS s15_W 7 [0x563261053261056,0x4191063271053271,0x4102963209108632,50]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := stepQ (nl := 0) (nx := []) (decH s15_P_5 8 [1698705936]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 7 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[1,0,2,6,4,7,8,24,3]]
def s15_d_6 : List (List Nat) := decS s15_W 5 [0x9632410863241056,0x9632094106324103,3293444]
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := stepQ (nl := 7) (nx := s15_x_5) (decH s15_P_6 53 [0x1510f410f0310f10,0x510500f05232610f,0x7162310710f1010f,0xf07404104016110f,0x210f900f23201910,8394753]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 5 = s15_d_6.length := by decide +kernel
def s15_P_7 : List (List Nat) := [[10,2,5,19,20,21,22,23]]
def s15_d_7 : List (List Nat) := decS s15_W 1 [3293445]
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := stepQ (nl := 5) (nx := s15_x_6) (decH s15_P_7 10 [100396253984]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)
def s16_T : Nat := 9290504843165597934
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,5,15],[0,10,11,13,14])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,32,32768]
def s16_QM : List Nat := [1,1024,2048,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 4 5 32 33825 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_4 : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := decS s16_W 1 [205060]
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := stepQ (nl := 0) (nx := []) (decH s16_P_4 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)
def s17_T : Nat := 9840260365123821738
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,9,13),(3,1,9),(4,0,16)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (3435973836,6,[0,4,2,3],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
theorem s17_s_1 : SliceProp true s17_R s17_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
theorem s17_s_2 : SliceProp true s17_R s17_T (2863311530,5,[3,4,2,1],true) := mkSlice (w := 1) s17_B s12_B s12_L (by decide +kernel)
theorem s17_s_3 : SliceProp true s17_R s17_T (252645135,5,[0,4,1,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
theorem s17_s_4 : SliceProp true s17_R s17_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s17_B s6_B s6_L (by decide +kernel)
theorem s17_s_5 : SliceProp true s17_R s17_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(3435973836,6,[0,4,2,3],false),(858993459,5,[0,2,3,4],false),(2863311530,5,[3,4,2,1],true),(252645135,5,[0,4,1,3],false),(2852170240,3,[1,2,4],false),(3342387,3,[0,4,2],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 41 [0x321100030050040,9327307999154178,0x3231000002113212,0x1100211110102100,4504699946471457,0x2101303101202121,0x1100202120313100,9043483962712113,0x1002001303212132,0x2200421310200103,0x220031010041230,0x2002122022003212,0x3200213100411302,0x1220032013032132,0x2004233112002112,0x2100300100312313,824246320]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,13,15,16,17,18,19,23,27,31],[0,2,6,9,11,12,20,21,22,24,25,26,29])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s17_QM : List Nat := [1,4,64,512,2048,4096,1048576,2097152,4194304,16777216,33554432,67108864,536870912]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 41 41 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xf000f000f000f00,0xfffff0f0fffff0f0,0xf0f00000f0f0000,0xcccc0000cccc0000,0xaaaa0000aaaa,0x8888888888888888,0xaaaa0000aaaa0000,0x7777000077770000,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa],[0xfff0f0f0fff0f0f0,0xf0f0f000f0f0f00,0xffffff00ffffff00,0xff000000ff000000,0xffff0a0affff0a0a,0x2222aaaa2222aaaa,0xffff0f00ffff0f00,0xfff00000fff00000,0xff000000ff0000,0xfff00000fff0,0xf0ff0000f0ff0000,0xff000000ff00,0x8880aaaa8880aaaa,0x333f0000333f0000,0xa0a0aaaaa0a0aaaa,0xa0a00000a0a],[0xf5f50000f5f50000,0xfafaf0f0fafaf0f0,0xf0f0fafaf0f0fafa,0x3330fff03330fff0,0xccc0ccc0ccc0ccc0,0xaaaaa0a0aaaaa0a0,0xccccc0c0ccccc0c0,0xa0aaa0aaa0aaa0aa,0xfff00a00fff00a00,0xf0f00000f0f00,0x7777707077777070,0xffff0000ffff00,0xa0a00000a0a0000,0xf0faf0faf0faf0fa,0xffff00aaffff00aa,0xff550000ff550000],[0x8888000088880000,0xcccc4444cccc4444,0xaaaaaa00aaaaaa,0xaaaa00aaaaaa00aa,0xf0f0fff0f0f0fff0,0xf0fff0f0f0fff0f0,0xaa00aa00aa00aa00]]
def s17_P_2 : List (List Nat) := []
def s17_d_2 : List (List Nat) := decS s17_W 1 [480163]
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := stepQ (nl := 0) (nx := []) (decH s17_P_2 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := by decide +kernel
def s17_P_3 : List (List Nat) := [[7,6,41]]
def s17_d_3 : List (List Nat) := decS s17_W 9 [0x9194049864750494,0x9509042986194752,0x4a41523a41fa304b,5101012816]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := stepQ (nl := 1) (nx := s17_x_2) (decH s17_P_3 6 [2232336]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 9 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[6,7,43,44,41,42,45,49,3]]
def s17_d_4 : List (List Nat) := decS s17_W 48 [0x5152049514249195,0x9857420495120496,0x6195152291954204,0x8195742291951229,0x2986571502954229,0x425a29514201b510,0xb915305b94209051,0x547a2090515306a5,0x5179306951509059,0x95158a30514239c9,0x3065303986575303,0x86195753019519a,0x5120c9651520c953,0x9051520aa51420aa,0x9089510908657150,0xe93065d915305140,0x515204a515793051,0xa051530ca5715ba0,0x300a575e9305715d,0xd930865130896575,0x5991793051a30865,5119512192561289]
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := stepQ (nl := 9) (nx := s17_x_3) (decH s17_P_4 44 [0x302850415048010f,0x16e20f6635243021,0xf100f0710f130210,0x1030f030ff20f200,30576]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 48 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[1,0,3,2,6,11,13,7,76,83,21,56,17]]
def s17_d_5 : List (List Nat) := decS s17_W 76 [0x5142291951420495,0x2961202965152029,0x3b61420298671420,0x6a6b914230614230,0x596147a230614230,0x5961530595142090,0x306144b230614308,0x69616b423065b142,0x9612306696142090,0x1423391961a92306,0x48a23061420397b6,0x2303961420903961,0x2303961230396615,0x8b01964230398674,0x90196149a2306142,0x6196152301961420,0x8196742301961230,0x209061420c954230,0x2090651520905154,0x4209086714209061,0x90f969914209061,0x7154306153065142,0x152302a615a92306,0x142300a61e942306,0x306715305152ba05,0xea6152300a615e92,0x306d914230614230,0x30661430866141a2,0xea6612306f969912,0x3066d91230661230,0x230ca613086511a2,0x1430867142da0614,0x42309b6142305a67,0x1794305179423061,0x4230896991a92306,0x14230ab614308951,0x230f92a614bb2306,5581713505]
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := stepQ (nl := 48) (nx := s17_x_4) (decH s17_P_5 279 [0xf920f190910f192,0xf0d20fc20fb20fa2,0xfe20f920f616a00,0xf5121130f030ff2,0x810f230f0e20f1a2,0xf20f310fb20f0410,0x30f0c20f330f810f,0xf530f1230f030f4,0x20630f330f130fd2,0xf930f2902101730f,0x30f13a30f930f630,0xe10f1d10fa30f297,0x30fb10f120f10f01,0xfe00f619c30f26b,0x30f3d30f25c30fd3,0xf41e30f7f30f40e,0xf29352619040f6f3,0xf3040f04140fe20,0x140f030f17240ff2,0xfc30f20240f130f4,0x540f0440f340f010,0x640f5a30f39340f5,0x4440f02039740f02,0x4740f020f7840f39,0x31940f39210f840f,0x1b40f120f010a40f,0x210b40f20523807,0x220fe40f0d40f521,0x40f140fe30f7230f,0xf050f740fe40f29f,0x8710f5308250f150,0x1250f035150fb40f,0x1093404101a40f20,0x130093450f4a40f0,0xf3550f450f09550f,0x840f240ff30f4330,0xf320f050ff40f70,0x30f0a10f01082053,0x650f08a10f0a10fb,0x9091850f750f650f,0x201750f420f940f0,0x900f1520f850f10]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 76 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[1,0,2,5,3,4,60,83,9,105]]
def s17_d_6 : List (List Nat) := decS s17_W 17 [0x6142305961420295,0x61423069614230db,0x5142301961423039,0x3051542306142090,0x1230651423066152,0x614230867142306,0xa69914230614a923,5668049383596802]
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := stepQ (nl := 76) (nx := s17_x_5) (decH s17_P_6 313 [0x20f10a20f5920f34,0xfd20f810fc20f0b,0xf0101610f21010e2,0x5230f130f030ff20,0x430f12610f330f52,0xf0101010101530f2,0xf12630f104101620,0x1720f930f830f730,0xf3d30f56b30fa30f,0x5010f20fe30f2e00,0x40f040fe00ff30f6,0xa00f561340f240f1,0x10130f540f23440f,0x640f56a20fa00f50,0x940f840f740fa00f,0xf110fb40f31a40f,0xf930f010f0330f01,0xfc40f043640ff30,0xf110fe40f0110fd4,0x250f150f0050ff40,0x450f702c40f43141,0xf750f650f1550f2,0x40f1430f2b20f485,0x72d40f950f4740f0,0xf10c50f1b50fa50f,0x8f50fe50f020d50,0xf271280a30f310f,0xf310f260f160f006,0xf560f460f0720360,0x40f310f140f28c20,0xfd20f660f2e40f88,0x1760f940f240fc00,0x860fc00ff40f130f,0x9a50f450f2c00f3,0xa60f1f20f2101009,0xfe20f2010209f00f,0xa40f340f530f2f00,0x60f060f2f00f050f,0xf0b60f10c10f0096,0xd60fc60f0c10fb30,0xf10e60f1550f0202,0xf1410f31410f150,0xf070ff60f121216,0xf030210f170f10e6,0x210f0210f0102270,0x70f1041370f0650f,0xf1820f250f10124,3608358]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 17 = s17_d_6.length := by decide +kernel
def s17_P_7 : List (List Nat) := [[8,2,41,4,42,43,44,45,46]]
def s17_d_7 : List (List Nat) := decS s17_W 1 [1319685]
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := stepQ (nl := 17) (nx := s17_x_6) (decH s17_P_7 22 [0xf1f20f0876543120,0xf330f230f130f030,0xf730f630f530f430,154204208]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)
def s18_T : Nat := 16918593107414149834
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,6,13,14],[4,5,8,10,12])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,64,8192,16384]
def s18_QM : List Nat := [16,32,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 4 5 32 33825 1048575 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_3 : List (List Nat) := []
def s18_d_3 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := stepQ (nl := 0) (nx := []) (decH s18_P_3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)
def stop_T : Nat := 18410996750100889838
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,2,18),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,3,5,1,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,5,0,1,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,5,3,1,2],true) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[0,2,4,3,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (11574427654092267680,6,[4,5,3,1],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (2863311530,5,[3,1,4,2],true) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,5,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,5,2,3],true) := mkSlice (w := 17) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,3,5,1],false) := mkSlice (w := 20) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,3,5,2],true) := mkSlice (w := 3) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (144680345676153346,5,[4,5,3],true) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (2314885530818453536,5,[4,5,3],true) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (61680,4,[0,1,3],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (4629771061636907072,3,[4,3,5],true) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (217017207094444032,3,[3,0,5],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (983055,3,[0,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (2852170240,3,[2,4,1],false) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (13511005043687472,3,[0,5,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (844437815230467,3,[0,5,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (289360691352306692,3,[4,3,5],true) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (47850746051952640,3,[5,1,2],true) := mkSlice (w := 17) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[0,3,5,1,4],false),(1085102592571150095,8,[3,5,0,1,4],false),(12297829382473034410,8,[4,5,3,1,2],true),(4294967295,8,[0,2,4,3,1],false),(11574427654092267680,6,[4,5,3,1],true),(2863311530,5,[3,1,4,2],true),(67555025218437360,5,[0,1,5,4],false),(12297641735351828480,5,[1,5,2,3],true),(17361376567555522560,4,[0,3,5,1],false),(9838263505978427528,4,[4,3,5,2],true),(144680345676153346,5,[4,5,3],true),(2314885530818453536,5,[4,5,3],true),(61680,4,[0,1,3],false),(4629771061636907072,3,[4,3,5],true),(217017207094444032,3,[3,0,5],false),(983055,3,[0,1,4],false),(2852170240,3,[2,4,1],false),(13511005043687472,3,[0,5,4],false),(844437815230467,3,[0,5,4],false),(289360691352306692,3,[4,3,5],true),(47850746051952640,3,[5,1,2],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 385 [0x410010310a00c0,0xa00e00f006002107,0x1021a02111a02021,0x2001a02011a00b0,0xa00502031a02131b,0x1a01011a03211022,0x200170410130212,0x3032113009020212,0x1001a02001204311,0x2111203221022a0,0x3002010212032313,77742150810419458,0x31204211300300d0,0x3031217043313021,0x1001302101a03021,0x401110501413210,0x22202131a040013,0x1305211022205221,0x1323230411100423,0x5043013020213032,0x4132104031103101,72357773598459138,0x1311010211040011,0x4111105114232004,0x80402110402130,283747282912027,0x5314122005312112,0x3321230543321200,0x223041043323054,0x2005134312001004,0x513321200523411,0xa032110054121120,0x5334112003002112,0x3323230410323230,0x421002302121b043,0x2304131004121005,0x411433200502410,0x1143320053142320,0x5314132004101005,0x1410200533211200,0x1210052110220053,0x2304231004211002,0x511402200421321,0x3310031110031210,0x5234312004311004,0x1321200321311200,0x4131120021311054,0x5411022003111105,0x321230511400200,0x1220043141320010,0x1005024122005213,0x2200513401210202,0x3043232123053121,0x5214022005403212,0x1312200511202200,0x2323052141220054,0x2005214302301003,0x541202200541100,0x4121220054321120,0x3112005314022105,0x31a0411423200523,0x1023031110221010,0x2005234312304214,0x502212200543102,0x230000051242320,0x3024102306215431,0x3311200502211200,0x1120032121220054,0x2105002112005004,0x521100200522402,4504707997433872,0x3022102a04021004,0x500211220202150,0x1140121041043123,0x3232305214322303,0x32102032022a0542,0x3154310230040141,0x4112004313232306,0x602410321330321,0x3121130051140321,0x2005413232306435,0x543202200102202,0x242320050241020,0x2102a04003212305,0x602410323330301,0x241023054210221,0x4022004113112002,0x1200411202200413,0x50241320051032,0x3213306114233123,0x540311210652410,0x1120022051120022,0x3112003233022302,0x1200411431200421,0x1050232323021143,0x4023232304012132,0x423230100421230,0x2123041140220041,0x6415103213004023,0x1311200411400200,0x1131021141120021,0x5114233006134013,0x3200521302230633,0x43032123031242,0x3213306503214113,0x3132012a0100402,0x1140321020232123,0x4032104003232303,0x3210403102210101,0x3031142320040341,0x5413022305104312,0x431200542102200,0x2133032141220051,0x4103213306412023,0x421410321330202,0x1215031140310231,0x3006114233113003,0x1423300631423411,0x1050331121063151,0x5214002305421012,0x1413200421312200,0x3223043121220031,0x2005104212305024,0x3311102310421411,0x321054331121060,0x1305412022304114,0x623411321300413,0x1032143041110220,0x4032133107412024,0x611403311310611,0x1033010040232333,0x4032132106412024,0x202140503411210,0x3323061142310030,0x3005103212304324,0x1423300613321212,0x41310220060051,0x1003213304211022,0x1210413433230642,0x5332141230052231,0x3106432023213306,0x2311310622311102,0x4352231131050352,0x3233303112002a05,0x2240202170642100,0x4220241033042110,0x4103304304132306,0x2510321430623431,0x4040042123070264,0x2305432022301021,0x1312423300521433,0x65021143130065,0x3213306133214123,0x3531423300642510,0x132b041320124061,0x2b03012102b02122,0x1311431300302210,0x3031143141330041,0x4002306214304133,0x200140211140402,0x101b020314020114,0x1004233001001b02,0x631502211300651,0x2131130031143120,0x6215433113006433,0x2300641312423300,0x1343130062354131,0x6134312113006235,0x1300613521431300,0x2141130061152343,0x3004233232306133,0x421230611543321,0x33042210224050,0x4233233306024104,0x653431410330410,0x72161353142340,0x3307216025114234,0x1302300402421100,0x2330010114064331,0x5411003006411004,0x623531102300623,0x230064110241330,0x1022113006235411,0x621102423300621,0x230065110242330,0x4024133006114231,0x611402211300631,0x230061140221230,0x5114023006215114,0x621402411300623,0x230062140221230,0x5234023006135214,0x2300542202230611,0x221230065321140,0x6112024113006514,0x2300611202412300,0x1040023061354120,0x3113004104022304,0x3541311300623431,0x64132131330062,0x4313006234314113,0x3431212300621513,0x65343121230061,0x3213306215334113,0x3411211300641323,0x60242341130062,0x4233006524234113,0x531423300611502,0x3060251142330061,0x4211002004214022,0x1102200100423200,0x220010242320021,0x2002114022005124,0x412202200402212,1361326627]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,15,17,21,23,25,29,31,32,35,36,37,38,40,41,43,44,45,46,55,56,57,58,59,60,61,62],[0,4,9,10,11,12,13,14,16,18,19,20,22,24,27,28,30,48,49,51,52,53,54])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,32768,131072,2097152,8388608,33554432,536870912,2147483648,4294967296,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,65536,262144,524288,1048576,4194304,16777216,134217728,268435456,1073741824,281474976710656,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 385 385 8388607 31 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,1073741952]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,9007199254740991]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c0,0xffffffffcccccccc,0xff000000ff0000,0xffffff00ffffff00,0xa0a0a0a0a0a0a0a0,4278255360,4294901760,0xffffffffff00ff00,0x2222222222222222,0xff00ff00ffffff00],[0xffccffccffccffcc,0xff00ff000000ff00,0xff00ff00cc00cc,0x3333000033330000,0xff000000ff000000,0xff000000ff00,0xffffccccffffcccc,2863311530,0x8888888888888888,0xaa00aa00aa00aa,0x3300330033003300,0x2a2a2a2a2a2a2a2a,0xccccccccffffcccc,0xaaaa0000aaaa,0xff00ff00cc00cc00,0xffff0000cccc0000],[0xf0f0f0f0c0c0c0c0,572662306,0xffffffff00cc00cc,0xcccceeeecccceeee,4294967040,0xffff0000cccc,0xffffffffffccffcc,0x4c4c4c4c4c4c4c4c,4294954188,0xffffffffffff0000,0xcc00cc00cc00cc,0xffffff00ffffcc00,0xaa00aa00aa00aa00,0xffffffff0000aaaa,0xccccffccccccffcc,0xffff0000ffcc],[0xffffffff33003300,0xff000033ff0000,0xffffffff00ff0000,0xff00cc00ff00cc,0x3333330033333300,0xaaaa0000aaaa0000,0xaaaaaaaa88888888,858980352,0xffff0000ffcc0000,0xffffff00cccccc00,0xffffffffffffcccc,0xffff0000ff000000,0x3333333333003300,0xffff0000ffff00,0xffcc0000ffcc,0xffccccccffcccccc],[0xffffffff0000ff00,0xffffffff88888888,4291624908,0xaaaaaaaa0000aaaa,0xff00ff00ff33ff00,0xffff3300ffff3300,0xff00cc00ff00cc00,0xf0c0f0c0f0c0f0c0,0xffff000000ff0000,0xff00ffaaff00ffaa,0x3f3f3f003f3f3f00,3435973836,11141290,9570295239278626,0xcccc0000cccc0000,0xcc00cc00cc00cc00],[0xf0f0f000f0f0f000,16711680,0xffff00aaffff00aa,0xffffffff00aa00aa,0xffcc0000ffcc0000,0xff005500ff005500,0xff33ff00ff33ff00,0xffffcc00ffffcc00,0xffccffccccccffcc,0xff00ff00ffaaffaa,0xccff0000ccff0000,0xffffffffcccc00cc,0xffffff00ccccff00,0xaa00aaaaaa00aa,0xffffffffff000000,0xccffccccccffcccc],[0xcc00ff00cc00ff00,0xcccc0000cccc,0xffffffffcccceeee,0xffff00ffcccc00cc,0xff00ffffff00ffcc,0xeeeeeeeecccceeee,0xff00ff00cc00ff00,0x3300330033333300,0xffffffff33330000,855651072,0xffff0000ff00,0xffffff00cccccc,0xaaaa00aaaaaa00aa,0xff550000ff550000,0x8888aaaa8888aaaa,0xc0f0c0f0c0f0c0f0],[0xf0f0c0c0f0f0c0c0,0xffffaa00ffffaa00,0x88aa88aa88aa88aa,0xaaaaaa00aaaaaa,4294953984,0xff00ff33cc33cc,0xffffff00ffccff00,0xccccccccffccffcc,0xcceecceecceeccee,0xff00ff00ffffffcc,0xffff0000ffffff00,0xaa88aa88aa88aa88,3439316172,0xff00ff00ff22ff22,0xffffffff000000aa,0xff00ff00ff0000],[0x33003300ffff3300,0xaaaa8888aaaa8888,0xcccccc00cccccc00,0xff00ffffff00cccc,0xff00ffffcc00cccc,0xff00ff00ff00cc,0xffffffffaa00aa00,0xff00ff000000aa,0x88888888aaaa8888,4294914816,0xaa00aa00aaaaaa00,0xffccffccffffffcc,0xffffffffcc00cc00,0xcc00cc00ffffcc00,0xffffffff0000cccc,0xc0c0c0c0f0f0c0c0],[0xcccccccc0000cccc,0x33000000330000,0x3333333300002222,4281597696,0x33cc33cc33cc33cc,0x88888888ffff8888,0x2222222200002222,0xcccccccceeeeeeee,0xff00ff00ffaaff00,0xaa00aa000000aa,0xffaaff00ffaaff00,2863267840,43690,0xff00ff0055005500,0xaaaaaa00aaaaaa00,0xffffffff0000ffcc],[16711884,0xffffffffccccffcc,0xaaaaaaaa00aa00aa,0xcc00cc00ff00cc,0xffffffccffffffcc,0xffffffffffffff00,0xc0c0c0c0f3f3c0c0,0xffffffff00ff00cc,0xffffff00ccffcc,0xc0c0ccc0c0c0ccc,0xff00ff005500ff00,0xcccccceeccccccee,0xffffffffff00ffaa,4278190080,0xff00ff00ff000000,0xccccffffccccffcc],[0xffaaffaaff00ffaa,0xcc00cccccc00cc,0xff00ff0000003300,0xff00ff000000cc,0xcc00ccffff00cc,0xff88ff88ff88ff88,0xeecceecceecceecc,0x55ff000055ff0000,0xaa00aaaaaa00aaaa,0xaaaaaaaaaa00aa00,0xa2a2a222a2a2a222,4289396480,3435982574,4278255530,0xcccccccccccceeee,0xffff5555cccc4444],[3435986892,0xffff8888ffff8888,0xff00ff00880088,37529424241186,0xff00ff00dd00dd00,0xffff0000ffff2222,0xffccffcc0000ffcc,9607678634631714,0xaa00aa00ffffaa00,3438202094,4294901930,0xaa00aaffff00aa,0x5500ff005500ff00,0xffccffccddccddcc,0xffff000055550000,0xff000000cc],[0xffff00ffffff00cc,0x3300330000003300,0xf0f0f0f0f0c0f0c0,4281532416,0xff00ccccff00cccc,0xff003300ff003300,0xccccff00ccccff00,0x33330000333300,0xcc00cc00cccccc00,2852170240,0x3333333333330000,0xaa000000aa0000,730144440490,0xcccc00cccccc00cc,0x33ff000033ff0000,0xff00ffccff00ffcc],[0xc0c0f0f0c0c0f0f0,13369548,0xcccccccccc00cc00,0xffff000000cc,0xffffff00ffffdd00,0xc0c0c0c0e2e2e2e2,0x3f3f00003f3f3f00,0xcc00cc33cc33cc,0x88aa88aaaaaa88aa,0xff00ff00ff00cc00,0x7700770077007700,0xaa00aa22aa22aa,0x2200220022002200,0x2222002222220022,2863268010,0xaa00aa000000aa00],[0xffffffffff005500,0xff00ff000000aa00,2863302792,0xf3c0f3c0f3c0f3c0,0x3f3f0c0c3f3f0c0c,0xffffcccc00ff00cc,0xffff0000ffff3300,0xcc00cc00ccffcc00,4294901964,0xff000000ff003300,3439263744,0xff00ff000000cc00,0xffccff00ffccff00,0xaaaaaaaa00002222,0xffffffffff00cc00,0xffffffffff00ffcc],[0xffffffff8888aaaa,0x3333000033333300,0xffffff000000ff00,0xffffccccffcccccc,0x55005500ff005500,0xcc00cc00ff00cc00,0xffdd0000ffdd0000,0x3300000033000000,0xeeeecccceeeecccc,0xffffffffaaaa0000,0xffff00ccffff00cc,858993408,0xff00ff00ffccffcc,0xff00ffff0000ffcc,0xa2a28080a2a28080,0xff000022ff0000],[0xff002222ff22,0xffffffff22220022,0xcccc00cceeee00ee,0xc0c2e2e0c0c2e2e,0x3f3f3f3f3f0c3f0c,0xff00ffffccffcc,0xcceecceeccccccee,0xff00ff00ff33cc00,0xff000033cc,4294936712,0xff888888ff888888,0x7777770077777700,0x8888ff888888ff88,0xffffffff00220022,0xffffffff00002222,0xffff0000dddd0000],[4291611852,0x22aa00aa22aa00aa,0xaa00aa00aa22aa22,0xaaaa2222aaaa,4294945280,0xcccceecccccceecc,0x3333002233330022,0xffddccccffddcccc,0xff000000ffaa00aa,0xddccffccddccffcc,0xcccccccceeeecccc,0xff00ff00cc00ee,4278211840,0xff00ff00ff00ffaa,0xffaaaa00ffaaaa,0xaaaaff00ffaa],[0xcc00cc00ee00ee,0xffffff00ffff5500,0xff0000aaff0000,0xff000000ff00aa,0xffffccccddddcccc,0xffffff00ff55ff00,4294967244,0xaaaa88aaaaaa88aa,0xff00ccccffcc,0xffffffff00aaaaaa,0x3f3f3f3f3f3f3f00,0xccccccccccccffcc,0xffffffffaa00aaaa,0x33ff330033ff3300,0xccffcc00ccffcc00,0x3300330033ff3300],[0xccffcc00ccffcc,0xffcc00ccffcc00cc,0xffffffffffcc0000,0xffffffff00ccffcc,0xffffffffffcc00cc,0x33ffcc0033ffcc,0xff000000ff330000,0x3333cccc3333cccc,4278242304,4278203136,0xaaaaaaaa8888aaaa,0xffffffffffcccccc,0xff003300ff00,0xffff3333cccc,0xffffffffcccccc00,0xc0f0c0c0c0f0c0c0],[0xffffccccffffcc00,0xc0c0c0c0c0f0c0f0,0xcccc0000ccff0000,0x33003300ff003300,0xffffffff000000cc,0x7777000077770000,0xffff0022ffff0022,0x2222000022220000,0xaa000000aa000000,0xaa000000aa00,0xffff0000ff550000,0xcccccccccceeccee,0xffff0000ffff00aa,0xffff5555ff005500,0xffff0000ffffaaaa,2292877482],[56075093029632,65280,0xaaaaaaaaaaaa0000,0xff330000ff330000,0xffffffffffff00cc,0xffffffffcccc0000,0xffffccccff00cc00,0xcccccccc00cc00cc,0xff00ff0033003300,0xffff0000ffffcccc,0xffff000033330000,0x3333333333333300,0xccccccccccffcccc,0x8888888888aa88aa,0xffff3333ffff3300,0xaaaa00aaaaaa],[0xcc00cc000000cc,0xffffff00ccccee00,0xff00ffff0055aa,0x3f3f3f003f3f0c00,0xffff000033cc0000,57170309690316,0xff00ff0000ff33cc,0xff00ffff0033cc,0xf0f0f000c0c0f000,0xffffff00ffcccc00,0xff333300cc,0xff000033cc0000,0x77007700ffff7700,0xffffff00888888,0xffffff0088888800,0xffff00ff88880088],[0xffffff00ffff8800,0xff000077ff0000,0xaaaa0000aaaa2222,2298448008,0x7700770077777700,0x22002200ffff2200,9570299531952162,0xff000000ff222222,0xffffff00dddddd00,0xffffffff00222222,0xffffffff22222200,0xffffffff22002222,0x2200220022222200,9570295809703970,0xb3b3b300b3b3b300,0x3f3f2a003f3f2a00],[0xffffaa00cccc8800,0xcceeccee0000ccee,0xff5500aaff5500aa,0xffff00aacccc0088,0xc0c0c0e0c0c0c0e0,0xc0c0c0eac0c0c0ea,0xff0000aaffaa,0xffffffff008800aa,0x3f2a3f003f2a3f00,0xffffffff33223300,0xffaaff00cc88cc00,0xaaff00ff88cc00cc,0xffffffff00cc00ee,0xffffffff33003322,0xffaaff00cc88cc,0xffffffff3300bbaa],[0xccffccff000088aa,0xff00ff00cc00ee00,0xffaaff00ccaaee,0x33222200332222,0xff005500ffff5500,0xcccccc00eeeeee,0xff00cc00ffaacc88,0xffc0ffc0d5c0d5c0,0xf0c0f0c0d0c0d0c0,0x3f3f00003f3f2a2a,0xffff330077553300,0x2a2a2a002a2a2a00,0xc0c0c0c0f3c0f3c0,0x808080aa808080aa,872362752,0xcc330000cc330000],[0xffffffff33cc33cc,3439315968,0xffcc0000ffcc3300,0xffff00ffffcc00cc,0xaaaa0000aaaaaa22,0xff33ff33ff33cc00,0xcc00cc33ff00cc,0xffff00ccffcc00cc,0x33ff33ff33cc33cc,0xffff3300ffcc3300,0x3300cc003300cc,0x3333ffff3300ffcc,0xcccc0000ffcc3300,0xff00cc00ff33cc00,0xff00cc00ffffcc00,0xaa00aaaaaa88aa],[0xff003300ffff3300,0xff33ff00ff33cc00,0x3333ffff3333cccc,0xffffffffccccff00,0xf0f0f000c0c0c000,0x3333330033330000,0xf0f0f000f0f0c000,0xffff0000ffcc3300,3438210798,16776960,0xff000000ffcc00cc,0xcccccc00ffffcc00,0xcccccc00ccffcc00,0xffffffccccccffcc,0x88888888aaaa88aa,0x3333333333cc33cc],[0xccccccccccffcc00,0xffff0000ffcc00cc,0xffff00ffff00,0x88aa88aa888888aa,0xc0f0c0f0c0c0c0f0,0xffffffffff88ff88,4287168392,0xffffffff77007700,0xff008800ff0088,0xff77ff00ff77ff00,0xff00ff0088008800,0xffff000088880000,0xffff00008888,0x7744774477447744,0x88ff888888ff8888,0x7777777777007700],[0x88888888ff88ff88,0xffffffff22002200,2228258,0xff22ff00ff22ff00,0xff00ff22ff00ff22,0x2222220022222200,0x2200222222002222,0x2222222222002200,0x2222222200220022,0xffffffffeecceecc,4006407884,0xeecccccceecccccc,0x3333220033332200,0xffffffff0000aa00,0xddffccccddffcccc,0x3333333322002200],[0xcccccccceecceecc,0x55ff44cc55ff44cc,0xbb33aa00bb33aa00,0x55ff55ff44cc44cc,0xffffffffcceeccee,0xcceecccccceecccc,0xffffffffff550000,0x3333333300220022,0xaa008800aa0088,0xff55cc44ff55cc44,0x33bb00aa33bb00aa,0x8800aa008800aa,0xaa00aa00880088,0xff55ff55cc44cc44,0xee00cc00ee00cc,4008627404],[0x3322330033223300,0xffffffff5500ff00,0xffccffeeffccffee,0xcc00ee00cc00ee,0x3300332233003322,0xffccddccffccddcc,0xffcc5544ffcc5544,0x3300bbaa3300bbaa,0x3300330033223322,0x3333000033332222,0xff00ff00ff005500,2861083272,2290657962,11184810,2863311360,2852170410],[0x3f0c3f0c3f0c3f0c,0xf3f3c0c0f3f3c0c0,0xffffffffffffcc00,872349696,0xffffffffaa88aa88,0xffccffcc33003300,9757796331596458,0xaa88aaaaaa88aaaa,0xaaaaaaaaaa88aa88,0xaaaaaaaa00220022,0xffff000000cc0000,0xffffffff88aa88aa,0x88aaaaaa88aaaaaa,0xffffffff00003300,0x2200aaaa2200aaaa,0xaaaaaaaa22002200],[0xffffffffffff3300,0xaaaaaaaa88aa88aa,0xffffffffffccff00,4291624704,0xffffffff3300ff00,0x3333ff003333ff00,0x3333ffff3300ff00,0xcccc0000ffccff00,0xffcccc00ffcccc,0xaa22aa00aa22aa,0xaa00aa22aa00aa22,4278255564,0xffffffffff003300,0xffff3333ff003300,0xccccff00ffcc,0xff88ffaaff88ffaa],[0xaa22aa00aa22aa00,0xffffffffff33ff00,0xffffffffcc00ff00,0xccccffffcc00ff00,0x33330000ff33ff00,0xffaaffaaff88ff88,0xff000000cc00,0xffffffffccffcccc,0xff000000ff00cc,0xffffff00ff33ff00,0xff000000ffcccccc,0xffffff0033333300,0xff0000ccffcccc,0xcceeeeeecceeeeee,0xaa888888aa888888,0xf0c0c0c0f0c0c0c0],[0xaaaaaaaa00aaaaaa,0xccccccccffcccccc,0x888888aa888888aa,0xc0c0c0f0c0c0c0f0,0xffffffff33333300,0xaaaaaaaa000000aa,3435973632,0xccccccccffffffcc,0x8888aa888888aa88,0xc0c0f0c0c0c0f0c0,0xaaaaaaaa0000aa00,3435921612,0x3333333300003300,0xeecceeeeeecceeee,0x88aa888888aa8888,0xaaaaaaaaaa00aaaa],[0xeeeeeeeeeecceecc,0xffff0000ffff00cc,0xaaaa0000aaaa00aa,0xeeeeeeeecceeccee,0x88888888aa88aa88,0xc0c0c0c0f0c0f0c0,0xaaaaaa00aaaa,0xffffccccccffcccc,0x888888888888aaaa,0xff33ff33ff33ff00,0xaa00aa00aaaaaa,0xffccffccffcccccc,0xaa00aa00aa00aaaa,0xccffccffccffcccc,0xffccffccff00ffcc,0xcc00cc000000cc00],[0x3300ff003300ff00,0xcccccc00cccccc,0xcc00cccccc00cccc]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := decS stop_W 1 [9081509380]
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := stepQ (nl := 0) (nx := []) (decH stop_P_3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[385,9,256,0]]
def stop_d_4 : List (List Nat) := decS stop_W 10 [0xd60829512aa5cd85,0x60295702a8b29591,0x95109d5d09957a3d,0x1d6a89605131d609,0x17d521d8960a9d52,0x21d4cd530510923a]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := stepQ (nl := 1) (nx := stop_x_3) (decH stop_P_4 5 [801]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 10 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[6,0,386,388,390,387,389,7,1]]
def stop_d_5 : List (List Nat) := decS stop_W 163 [0xcd8a61b9d23198a6,0x1423197cd6123196,0x1959869b423198a6,0x61219598fa6491d9,0x959ba6142195922d,0x61a1d42195967421,0x21959614195999c9,0x96741959829679b4,0xb219596741959992,0x59671219598b6712,0xd142319610923a19,0x986142195933d68c,0x693a19596123a195,0x29614893a1959614,0xb423eae96750598b,0xea8610923a0ea69,0xa614693a0ea6123a,0x239cd19614893a0e,0x98a6131d23019614,0x123198b8a612b231,0x27d6146931941d6,0xd86142aa5cd57426,0x1d109260612aa0ac,0x26029691d1260869,0x861260837d691d4,0x61aa608296491aa6,0x469aa6061fc2aa60,0x25aa061489aa6061,0x530675aa0829610c,0x691d5308296182e2,0x26047d67400d6029,0xd82964b360829674,0x861453092e653094,0x7d42602961257d60,0xb2a29676084a2966,0xa6142db2a996742d,0xb902a296142db2ac,0x202a674202aba674,0x9679b4202a61a1d4,0x45a02a2967402a82,0x202a67402a992967,0x4c671202a8b6712b,0x10989302a612302a,0xb02a8614202a77d6,0xc614f0d8902a6125,0x709260fa616a2605,0x2608fa67d9608296,0xab2967e5d426067,0xa4d61a3d23606746,0x96131d2360674260,0x2c9d029610960a99,0x296142c9d0ca674,0x746022d2967443d6,0x3d26067b960ca296,0x296742010dba671a,0x745a60ba6742010d,0x99ba61096099eb6,0x60671092d5d06746,0x16a6099c967131d2,0x60829674b3d60296,0x2967420d9d2961c7,0x7fb2602967420bcd,0x608b29572606b296,0x3d2967460ccd9967,0x6742d5d02967460c,0xb1d6029674bc6029,0xb2d6712b20a2e674,0x616a2606b672b260,0xc60a4d6142d5d099,0xd6123010d4c674b,0x893010d610989301,0xb6061092c1d60614,0x612c1d608614695,0x89c1d6061469c1d6,0xd60614f0d6960614,0x53d46936061469dc,0x8960521d48960396,0x61b2e250b4d621d4,0x530f5d671508be9d,0x9d6153099c2e69a4,0x14d2e5306146953f,0x270d30614530e2e6,0x6131d2f2e306131d,0xa92961097a0a999,0x61a3d27a3067b1d5,0xc6c2506131d27a30,0x30296103e2530610,0x610c255b067a3d5,0x1d5a5306109ecd53,0x13e6131d53099613,0x610cd1d530612530,0xbbc530612b530c2d,0x23e61530c2d8b612,0x30c2dfcd61530c2d,0xfcd69a4530c2d615,0xd2d0ad5306153099,0xdba61092317d3961,0x923a006d6142317,0x530621d48953a061,0x89530a9d621d6a89,541]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := stepQ (nl := 10) (nx := stop_x_4) (decH stop_P_5 62 [0xf200f71010ad0f87,0x2001f181f181f900,0x311f29e0f28e0f22,0xe0f055ea0f829e0f,88630482442793754,0xf06c00f01c00f15,0x81f43881f781f0e1,0x1f781f0981f310f9,8921000]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 163 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[0,2,6,8,4,3,9,1,19,38,7,30,10,212,13,14],[16,12,35,29,70,23,526,235,249,388,389,396,85,43,420,421],[422,432,440,459,460,461,462,465,78,258,5,390,218,392,394,395],[397,21,400,403,404,405,416,424,425,430,433,435,444,448,454,463],[467,472,193,477,481,483,496,507,521]]
def stop_d_6_0 : List (List Nat) := decS stop_W 250 [0x301ad714253033e7,0x49187d5308714695,0x3043e71253080dd7,0x78c42530ba71425,0x425332d7153e4253,0xc97163e4253078c1,0x9b4253071453097d,0xd2978c453082978c,0x42532ad78c453097,0xe78c173e253078c1,0x25393e78c1253083,0x71d925f98e978c14,0x2dde97141dd253e9,0x142533dde9714253,0xf9879b4253f9e97,0x1250f98fa7491d95,0x998a77425f9298a7,0x425f9ca8a71425f9,0x9ba714250f922d71,0xa1d4250f9774250f,0xf971450f999c971,0x7450f9829779b425,0x50f977450f999297,0x771250f98b7712b2,0x3a0f971092530c4d,0x7142530a3e710925,0xc4d8714250f933d,0xd71253a0f9871253,0x530c4d71469530c4,0x7146953a0f971489,0x30b3e7148953a0f9,0x7142530c3e714695,0x53039714695303ad,0x7142530d3e74dd42,0x253087148953040d,0x74915308a7d75dd1,0x30c971443d23198a,0x2b7d3198a71443d5,0x8a71b9d25308a714,0x423198a7125306cd,0x146dd23198a71c7d,0x3198a714792198a6,0x109423198a7142b9,0x988a7142319c98a7,0x7142e3e530714231,0x5307cd71f3e42530,0x5969b425308a7142,0x4219599c6da14219,0x3970b14792195971,0x2195986147921959,0x5971421959ab61d9,0x1959fa6491d94219,0x977142b919597142,0x1959c97710942195,0x9671421959877142,0x25a1959774219592,0x9671421959997714,0x6a21959714219599,0x9671421959ca7714,0x42319597146c2195,0x4914b931959751d1,0x9ba7109231959397,0x423194ad61423195,0x195971425b195961,0x4261d195967c1423,0x80d79b1423195971,0x4319598714231959,0x8714319598297491,0x95983970b1231959,0x6142c23195971231,0x319597142e2d1959,0x423195963d714fc2,0x5961423a19593971,0x9319593971423a19,0x9614692319597146,0x3195939714693195,0x9714893195961489,0xd250597147989505,0x7491d950598714d7,0xdb592971250598fa,0x71425db599977425,0x5922d71425db59ca,0x74b9505929714250,0x2505977425059ba7,0x14505999c971a1d4,0x59829779b4250597,0x7745a50592977450,0x2505977450599929,0xd771250598b7712b,0xe1425307125308e7,0x9871092530e7d704,0x96c25059716c2505,0x4c714250597dd710,0x4e14253071253059,0x5971092530d4d71,0x989530597109253a,0xad878cd142530710,0x42505977d7125304,0x253071255b059871,0x142505933d724e14,0xa0598712530d4d87,0x71469530d4d71253,0x3a05971489530d4d,0x148953a059714695,0x44e7146953034e7,0xf0d8950597148953,0xe97142b93eae9714,0x3eac9e97109423ea,0xea61423ea8e97142,0x1d14230ea7146c20,0x4e064914b930ea75,0x971420eabb614235,0x30eaba7109230ea3,0xea7142332dea6142,0xb14230ea77c14230,0xea8714230ea80d79,0x1430ea8297491430,0xea83970b1230ea87,0xea71420ea3c61230,0x4fc230ea7142c230,0xa39714230ea63d71,0x1423a0ea61423a0e,0x30ea7146930ea397,0x97146930ea614692,0x8930ea6148930ea3,0x97142b9e4d319714,0x319e96142e4d319c,0x1416d319e9614f4d,0xa9e971d923198e97,0x423195ad61092319,0x301969b42319e961,0x7142301973d71fb2,0x301987146930191a,0x61230198fa7491d9,0x1d019861423198dd,0x19614bc30196137,0x923019eb714d1d3,0x929771092019a971,0x2319298a7742019a,0x8a71425a3198a774,0xa23198a714231999,0xd7142319ca8a7146,0x3019ba7142301922,0x19710c4230197742,0x1999c971a1d4230,0x9716a23019c97143,0x3019829779b42301,0x1977430199929774,0x1230198b7712b230,0x198b61423192ad67,0xd614239dd1961230,0x230194c6142319ad,0x939710923a301971,0x9893019610989301,0x33d712332d198610,0x23a3019871423019,0x19714693a301971,0x69893019714893a3,0x9714693019e1d714,0x41d39714231941d3,0x4231941d61489319,0x64e6148931941d61,0x77182d4260714230,0x60bdd7182d236039,0x97174e4253071423,0xcdd606182d895303,322]
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := stepQ (nl := 163) (nx := stop_x_5) (decH stop_P_6 571 [0xf2021926b0f20805,0xf7411f70101f0d80,0xb13497611fa9511,0x208023f90e96b0f,0x195950f420580805,0x1f219281f181f171,0x59710b9281f2018,0xa07101381f591071,0xb00f381f401210f0,0x5457914251b1450a,0x4392b1a439439212,0xb1b8945891a54395,0xf453b59142781f12,0x45b2981f1744b210,0x92792592a4210f6b,0xf81fe81f177b2a27,0x8b415917b8b27252,0xf10161745b58b5,0x1f071711f021721f,0x14bbd0f085029b30,0x61110f1214191f10,0xb0a0291f41217021,0xa403b1a01b087146,0x542513a710ab2402,0x51891010cbbb7040,0xb8085028bbab9b1b,0x9029082cb3b4a583,0xa2301f42301f2922,0x4972781f68b272b1,0xf6b0b5b981f34b0,0xb5f9691f22a0e9fc,0x20691ff81fe81f37,0x291f191f29b02020,0x71208cbbb0208ab0,0xa50f791f1ce0f171,0x91811f021f00f101,0x11f0802891f16916,0x1f02317021911f19,0x1f20f01f06087179,0xb91fa91f7031099,0x1f991f891f189101,0xb91ff01f808028a9,0x12811f2922902082,0x513159314310c91f,0xa11f01791f101f0a,0x1029a0f42312b1a8,0x757902059d91f320,0x91fe91f71519411f,0xa9401511f950f4f,0xf497781f171611f1,0x17981f315914b821,0x70f00a6b0bd91f5b,0xf37b921ff902ae97,0xb21f3e91fe81fa21,0xf020232f91ff81f,0x4209b891f320a995,0xab991f291f532432,0x2b91fbba11f8a91f,0xdb8a11fdb5cb541f,0x2091609234231db4,133392]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 250 [0xf7d7d3df1d425307,0x14693603b7142360,0x6ad71489530f7d7,0x4250a908d7146953,0x2d307142584e3071,0x7194e2530614695f,0xd2360877190d4260,0xd8714236018d7190,0xd453099712530dd,0x307190d6a2530719,0x8953018d71a4e425,0xb4e0614226d60614,0x53d142360714226d,0x23c4e0653d423606,0x30710942d2360714,0xa0d42606109edd25,0x39749a0d4236077,0xd4530996a0d4236,0x397a0d46a25307a,0x2fdd5307a0d46953,0xa297142530d4e714,0x14236028d7742600,0x3600a714693600a7,0x8d7e4e4253061489,0x953005d714695302,0xe61415d236e97148,0x1415d260714230f4,0x2530714236027d77,0x774253027d705e14,0x20ed6061415e2530,0xd9971425325e0714,0x9251ed3071453038,0x360614f4d2360710,0xd71416d360614f4d,0x36cbe97109236025,0x977109260cb71092,0xc2530cb774260cb2,0x6071400d2aa60710,0x142aa607142c0daa,0xacd612aa6084a74b,0x691d142606142aa0,0x2b9aa6071426037d,0xa60871092aa60614,0xa60712aa6086142a,0x142aa6029749142a,0x25aa07142aa60397,0x87710925aa077b14,0x425aa02977125aa0,0x92530735e4253067,0x791d125308791d10,0x302ed691d4253029,0x8712530837d7145,0x5aa3082974915aa3,0xaa3071fc25aa3071,0x714895aa30714695,0xd360771400d260,0x71400d3602974914,0x36047d736d142360,0x29745e1425307142,0x253047d77400d530,0x3d77ad4b42530774,0x53055e714c0d530e,0x716a2c0d5307142,0xb1426071469c0d53,0x874b1092360791d4,0xb423602974b12360,0x309c7142360e3d74,0x765e14253074b425,0x85e5307142575e30,0x74b145302ed74b14,0x3094d74b14253f3d,0x71253094d8710925,0xad53074253094d29,0x74b53082964b1098,0x341d74b4530e3d29,0xd148ad53074b1425,0x614530e3d3ed736,0x2557d308714257d6,0x835d7144ed236071,0xa7167d4260612360,0x126084a771092604,0x5ed87742604a2977,0x749136084a712360,0x3606ed7136084a29,0x4a71fc23604a7142,0x4893604a71469360,0x4a767d425302971,0x753084a29710c253,0x8a5e714253095e7,0x71469b5e53071253,0x30c5e714b95307ed,0x7142539cd071425,0xd360c97109401d36,0x1401d25383d71401,0x371d07142d5e5307,0x901d530a971401d5,0xd260614e5e230610,0xed618ed236061448,0x9445d3607123609,0xa971448d2f5e061,0x423006e610945d53,0x42606142360aed71,0xd71ced4236071bed,0x4253071458d25392,0xd79b42360e97116e,0x383d8e971253089a,0x610925352de97125,0x42b902a77142db2a,0xac9771094202a771,0x6714202a87714202,0x425a02a774202a29,0x2a7714202a99771,0x714202aca77146a2,0x2302a712b9302a87,0x142302a46d751d14,0x302a71092b9302a7,0x4b9302a2974914b9,0x55d2a61423026e61,0x71092302a3971423,0x25b02a6142302aba,0x8c977c142302a714,0x9b142302a712302a,0x2a87142302a80d7,0x714302a829749143,0x2a83970b12302a8,0xa74942302a297123,0xfc2302a7142c2302,0x3d714256d302a714,0x9302a397142302a6,0x2a614692302a7146,0x489302a397146930,0x302a614289302a71,0x71479211d6071489,0x260a97f1d1479260,0x7179260a98710979,0x42605c714260a99c,0x792607742609c671,0x7142360ded7146a,0x1fb2360665d14236,0x79693607123606b6,0x3071cc42aad30714,0xcc42607142aad11d,0x4d71cc236039771,0x614236eed6142360,0x4236073d777b4260,0xbad714693601a71,0x4230badab7142dc3,0x9260714260a9ab71,0xb771d9260877109d,0xd94260297714260a,0x2360fa774260fa67,0x297491d936087109,0x1c12360871d93608,0x1423607123608fa7,0xab714236075d7e5d,0x4360ab2974914360,0x236071d9fc236071,0x71d946936071cad4,7940379488]
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := stepQ (nl := 163) (nx := stop_x_5) (decH stop_P_6 337 [0xd0f1616161010850,0xf5151210096161b,0x1f009690969410a3,0x31201a1f71a1f1a,0xa1f1616396403101,0xa401f6a5a13a1f62,0x9397a1f6410f1617,0x1f396001f6395a6c,0xfebfbeb7a1f6a63a,0xfca1fba1ffb7aaa1,0x650c20c39da1f8e0,0x8a6afa1f48e0f5a5,0xe0feb7a1f618a7a5,0xba1faa1f8a0cfb48,0x1c2b1f1c02ca1f08,0xf5a652b1f61c2b1f,0xf162c7a12c6a29e0,0xcd0f44b1f4b1f311,0x1f5b1f4b1f8a02c4,0xb1f6b1f6b1f6155b,0xe0f5a77b1fb11f16,0x9a7b1f7a21c9a6a9,0xaa1f9a2cfb9e0feb,0x1f7b1f2ca1f8ba1f,0x91f59a8a0ccd0fda,0xf037b0f12094a09c,0xa30fd80f100902a0,0xf19b1f641f1101f0,0xf71713c7bb1fab1,0xf8b0feb1f1db1fea,0x3c9b1f790794cfb1,0x1f3c1f2c1f1c1f4c,0x1fab1f1c1fd20f4c,0xc5c1f8b0fbb1f02c,0xf1db1f85c6916913,0xc1f29718c1fc97c1,0x94cea0ffb1f8c1f5,0xf25ca30f71ea0f82,0xc21f25c8b0f299c1,0xac1f1ac1f3d21f2,0x31020c0f61c90101,0xf060607de0f0131,0x26cdacaba0aa7ae,0xf0aa2caaa16c2ba,0x6cdaca0d1fba0ae]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 250 [0xd23607142360c3d7,0xd7714d0d26071403,0x371d6086142360a4,0xc236077f1d426061,0xd360614bc360614b,0x971092360eb714d1,0x260a92977109260a,0x22d714260a999774,0x12b9360ca7142360,0x36099710945a3607,0x607742360ba71094,0x1a1d42360710c423,0x360c971436099c97,0x60779b42360716a2,0x74360829714b3d23,0xb236077436099297,0x36067123608b7712,0x3607123608b612b2,0x14b1d236071d2d42,0xdb99774260db297,0x614260dbca71426,0x1443d26077142c9d,0x298a771c7d426077,0x714260998a774260,0x26022d714260ca8a,0xca774b960296714,0x10942010d7712b96,0x2602977142010d67,0x97710945a6077094,0x7109260771094609,0xba77109260eb71c,0x774260ba6709426,0x1426068d7710c426,0xd4260785d1426067,0xc971a1d4260671a1,0x16a260c977146099,0x4260671260cac977,0x297714b3d260779b,0x8774608296742608,0x26095d2971c71260,0x297713d426029774,0xa7426029774fc260,0x6029679a4260297d,0x967426099297745a,0x46a2602977460992,0x29eb71c742602977,0x774260ca29774260,0x712b2606712b4260,0x1420bcd6712608b6,0xb2606da146a26077,0x6b67142606b771f,0x607714236e067126,0x178d4260771dad42,0x6099779a42609977,0x71426099eb7146a2,0x260c3d771d2d4260,0x26077142d5d06714,0x606714bc606714bc,0x714b1d2607714d1d,0xfed6142010d20d6,0x7123608a2d71426,0x2360a2d70fd14236,0xc7142b93010d7109,0x2b93010d71423604,0x4c610923604c7109,0xd87143604c612360,0x23010d3971423010,0xe61423010dba7109,0x1423010d71423046,0x3971423010d29749,0x925b6061423010d,0x936074942360ba71,0x71092360ac710948,0x936039710923a360,0xfd61098936061098,0x1236032d87142301,0x25b60871426077d6,0xb60397125b608614,0xc871422fd6061425,0x1469360c97123604,0x6033d73fd1423607,0x97499b4236071423,0x2360ac8749436082,0xb23607123a360871,0xd749123606b7491f,0x266d60649142301f,0x9d614230d9d29714,0x1469360ac714230d,0xd603971489360ac7,0x7142c1d606142c1,0x693a36071476d236,0xa5d714893a360714,0x1469893607142360,0x5d7146936014d7,0x424d693607146936,0x3971469360e1d71,0xd896039714f0d26,0x614896086d39714f,0x936041d714f0d260,0x6d614f0d89606148,0xd253080d71489608,0xd7491e0d530871e0,0x69530397125308b2,0x61e0d69253071e0d,0x95303971e0d69530,0x1469530b2d71e0d8,0xb2d71496d530b2d7,0x530b2d71e0d69530,0xd42530ba71e0d96d,0xb4d714253056e734,0x4250b4d7142566e0,0x714250b4d39776e1,0x344d07125304fd39,0x714253086e710925,0x3ead071255fd3039,0x7125344d0871425,0x5344d0714695344d,0x145344d088d71489,0x306fd71425306fd7,0x714530995c714695,0xd2ec0716a25305c,0xc67142ec05c7714b,0x6a7927a07742ec09,0x25077142507fd714,0x714250e9d77148fd,0x2508b7712b792507,0x77145a50e9d77179,0xa508b7712b795a50,0x771496e250771795,0x2ec3079fd142ec30,0x614fb2ec30765d14,0x2ec306b61fb2ec30,0x304c7afd14253071,0x7142530f5d714795,0xe425307bfd142530,0xfd712c25305c71a6,0x12530cfd6142530c,0x305c71b0d25306b7,0x65d148953071fb25,0xd30765d14530a6d7,0xfb298d30614fb298,0x996b71298d306b61,0xb71530996b614530,0x7d6953071fb25306,0xd71424d89530714d,0x30fad71403d530fa,0x51d9a42530714895,0x25307499a4b95307,0x79a42503c69a7c4,0x695303979a42c253,0x69a4895303979a4,0xd9a4253079a48953,0xbb6da9a4b95307bf,0xfd9a4253079a4250,0x99c979a5308c96a,0x69a4fb253079a453,2600150320]
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := stepQ (nl := 163) (nx := stop_x_5) (decH stop_P_6 459 [0x1206139a0f2eaea0,0x7c062d1f2ee0f310,0xc090090d1f7c3706,0x990702d1f1301077,0xf202e21f011fba0,0xf0270932a0f0367b,0x101bb1f0ab1f79b1,0x20f5d1f14d1fce0f,0xf726d1f4d1f6d1fd,0x1f5d1fa9511f7411,0xc7d1f03c27d1f061,0x9ad1f9c18c9d1f8,0xbd1f20609bd1f9c,0xed1fac09cd1f009,0x60e1ffd1faa3ae0f,0xf497990ad1f49ac0,0x7301ed1fcd1f0db1,0xc01eb1f321313701,0xb741f01bc010e1fb,0x9972e1f0790fb1f0,0x4ce92e1f02990992,0xcacc9d1fcc0e99a0,0x1ffa25e1f704e1f2,0x1f1c1f2fa27e1f6e,0x25a0ffa28e1f02c1,0x2c1ff9209e1f5a0f,0x1f2cc0da20a9011f,0xf089ce1fbe1feaae,0x3c1f389018c02de1,0x302fe1f3e21fee1f,0x841f128e1f304c1f,0xe1f01dcb00f15e1f,0x617e1fd11fdcdc16,0x1f1fbca93fa32131,0x1ae1fda2009ac893,0x101f1f1be1f0fd1f,0x12f1f01eace1f010,0x369096201de1f213,0xc1f3f1f3f1f2110f,0xad1f9c4f1f0c9635,0x5f1f9cbd1f61c961,0x6f1f05f1f3636c92,0x1f32609034f1f5c2,0xf217f1f38c1f267c,0x4e1f3108f1f187f1,0xf1f2af1f89f1f609,0x8f1f6f1f61af1f9,0xf0df1f8cf1f208ec,0xf1f8ec2ecfe0f5d0,0x9ff1f32329c1f31e,0x4002f844a844a22,0xf31931ac1f548404,0x121102f102f23520,0x502151541b964515,0x56202f5229525352,0x3a5202f25256256]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 250 [0xdfd53079a25306b6,0x9a4bc530a8d79a42,0x530a8d79a4bc5306,0x69a4253b6e69a489,0xb2501b79a4b1d530,0x507712508b1b7712,0x14250d6e7714c6e2,0x1b7714d1d501b77,0xe6e4253077140bd5,0xb6d71469530b6d71,0x4d530b6d71489530,0x97146953092d7142,0xd004d71cc2362d03,0x2362d01bd7142362,0x71211d362d039714,0xd01a7142362d073d,0x4253004d71469362,0x3971cc45309977b,0xc895303971cc6953,0x4d7146953004d71c,0x4530ab7142bd5300,0x6b77b1fb253077b1,0xb42530ba77b12530,0x530714530f6e9977,0x46953073d7107e42,0x88d7148953073d71,0x253f9d3971469530,0xd071453ead01a714,0x3bd5a507146953ea,0x714250efd17e7714,0x50d0774550d09929,0x71425027e7712b25,0x37e07712550d06b7,0x49153083d8771425,0x30fa7109d9530997,0x710cd92530770925,0x5308fa77d9530829,0x530716a2dc530772,0x74530ab2977e5d42,0x7e53077cad425307,0x71d2dd9253071424,0x8fa7491d972d308,0x272d3075d71272d3,0x7491472d30ab714,0x530fa71403d272d3,0x996d530fa710903d,0x6491d9b8d530710,0x25304bd871a3d253,0x53075bd42530fa71,0x469dc53071403ddc,0xffd7146957e53071,0xd53075d71403d530,0x71425367efa71496,0x8d530714f0d250fa,0xd4530a6d2971469c,0xe76bd142bd530754,0x7e530714530a6d00,0x7bd1092530714697,0x52d77bd42530297,0x425052d297710925,0xa4d714d0d5a53077,0x14d0d27a07742530,0x997714d0d5a5077,0x9253010e7145371d,0x30610931d2530710,0x9270d30eb7131d25,0x9971095a530a9710,0xc2530a97109530a9,0xa971b1d2530a9710,0x7a0a9297710927a0,0x71427a0a9997742,0x70d0a97710925d8d,0x709250a929771092,0xa999771095a50a97,0x9250a9ba7710950,0x968d7710c250a977,0x3d250a929771250a,0x297745a50a929771,0xa9ca2977450a999,0xa9771487e2507725,0x25097eca7712b250,0x30771b1d250a9771,0xb2530db7a7e10925,0xdb712530db8b712,0x443d5302979b4253,0x308a771b9d253077,0x7125308b8a712b25,0xa30ca71427a3022d,0x10945a7a30712b97,0x30eb710947a30997,0x7427a30ba710927a,0x27a30710c427a307,0x147a3099c971a1d4,0x7a30716a27a30c97,0x14b3d27a30779b42,0x7a3087747a308297,0x7747a30992971c12,0x7a308b7712b27a30,0x8b612b27a306712,0xb61fb27a306127a3,0x2d427a307127a306,0x3071427a30c3d71d,0x14bc7a30614bc27a,0x27a30714d1d7a306,0x771096c250714b1d,0x22d29720e1092530,0x77125304c774530,0x530ca29710c2b953,0xba771a3d253077b9,0x250bbba7742593d0,0xba774250bb29774,0xc4270d30774270d3,0x53077109255b0710,0xc2530c9785d1092,0xba71095a530eb71,0xc109530997745a53,0x9ba710953099eb71,0x1c10c25307745309,0x253077109d1d5307,0x710c2530eb77131d,0xb7e3071253068deb,0x712b0c2530710c42,0xd125308771255b08,0xc9716a5a530c9785,0x99cac9716a53099,0x9714530f5dc97153,0x2530c9714530f5d9,0x774b3d530297131d,0x8bd2971c7530829,0x977fb25302977425,0x5308b296725306b2,0xd29774530ccd9977,0x4bc53029774530c3,0x99774b1d5302977,0xa12b5a530712b253,0x30eb712b6a25307d,0x712b2593d0712b25,0x7e307712b250c7e7,0xda12b25307712b2d,0x998b772b2530b2d7,0xda15a5308b712530,0x30c2d7da125308b7,0xd71fb25a53071425,0x530c2d6145a530c2,0xa530715a5306b614,0x14ecd253071d2d45,0x5306b714bc5a5307,0x9714e7e2530716a2,0xc2d9971dad45309,0x9a45309902d71453,0x930e7178d6a25307,0x4d1d530997145309,0x5307140bd5309971,0xa20ad53071c1d2d2,0xa4d71253040e616,0x1d1d530ca674bc53,0x30eb71253040eca7,0x142530f7e71b1d25,0xe8d71096c250bb7,0x12530bb4c7109253,0x4ce8d71270d304c6,0x125304c08e712530,0xd5307145304ce8d7,0x914530f5d74914fd,0x5307491b95306b74,0xe42530ba7491418e,291530343319376]
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := stepQ (nl := 163) (nx := stop_x_5) (decH stop_P_6 297 [0x2319356565825656,0xf030c0f484080193,0x402f080402f54302,0xa0ba960faa260804,0xd1f43a706cda3ac,0xf4602f502f502f80,0x2f30ea7020140602,0x4802f2d1fd91f070,0xfc7027fc07c702f,0xa02f3a02ff902fc,0x91f21936d1f02192,0xfc009b02ff91f20e,0xf130199c02f2b909,0x193fab02f0990c02,0x16132a0f067b0f20,0x37d1fd9d02f01209,0xd1f8cf02fd9d02f0,0x5494497f02fb02f9,0xf023012f201b9492,0xfcd1f212f112f012,0x2fed1fac312f4112,0x2f0e1f4512f0341,0xf4512f312f212f0c,0x12f1234241920412,0x2e1f202fbc312f2,0x1f5250ccf02f960f,0xf691f20207e1f6e,0xe1f9e1f0208e1f52,0xf2a02fde1fce1f5a,0xb92b9712f3194612,0x340812f43fe1f2d9,0x2f612f14d9034020,0x2f0414a12f912f81,0x2fb12fdc712f0411,0x2f2324412fb12fc1,0x2f1f51d12fd9d9d1,0x4a60202420414]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := decS stop_W 76 [0x3d07109253a93d07,0x20bb06d619bd2539,0xbb7109253a0bb714,0x89530bb710989530,0xd39710942317d614,0x3006dba710923006,0x7109270d3a307142,0xd3061098970d3039,0x425338e071098970,0x25307425303cba71,0x989530ac7109abd,0xa30710925c1d3071,0x92530f3d71098953,0x710923a364d0710,0x55b3087148e09253,0x307146955b307491,0x425358e621d7c425,0x33d7125308e8d71,0xb425303c7142360e,0xd308745303c82979,0x49170e5308712566,0xd3087491566d3087,0x712530f3d87125c1,0x5068e6123a364d08,0x6b7142578e307142,0x488e2530712c2530,0x8e6142390e80e071,0x469530bbd7125309,0x14d714695c1d3071,0x6d895307146953ac,0xd714895c1d307147,0x3cbd07148953ac41,0x1469530f3d714695,0xe1d7146953af8d07,0x3a364d07146953a0,0x71489530a5d71469,0x953a071489530f3d,0x8953a086d714f0d8,0xd714893a364d0714,0x53a307142364d0a5,0x1469530a0e7e5d42,0xe1d7142574d0e1d7,0x53041d71469574d0,0x7148953014d71469,0x30e1d714f0d69530,0x3d46953039714895,0x307b0e4695303975,0xd469530614695dcd,0xa8e7b0e469530653,0x3b8e0e1d71469530,0x21d4895303971469,0x5306148953f9d397,2217097]
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := stepQ (nl := 163) (nx := stop_x_5) (decH stop_P_6 98 [0x11f6396269202010,0xff12f6e11fe12f6e,0x22ff12f8e12f2022,0x206f1f3a7010240,0xf343123087f1f303,0x89f1f503501508f1,0x22f02020802af1f0,0x208ec4db0941f021,0xfdf1f508cf1f4040,0xfef1f29122f08a41,0x322f222f2ff1f402]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1076 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[0,2,3,4,6,9,1,8,5,10,12,7,11,19,23,14],[16,18,21,15,25,17,43,35,13,29,38,47,22,70,60,37],[30,58,20,88,89,105,77,90,78,126,124,85,127,79,170,51],[133,50,167,45,168,166,142,71,163,138,223,52,639,673,93,42],[172,1116,1173,55,182,240,194,241,225,119,150,75,143,1021,1050,27],[176,221,250,175,224,251,185,438,446,447,448,449,450,455,483,517],[590,132,622,197,688,758,812,831,875,894,205,87,1038,1072,144,1150],[1171,1303,217,402,202,407,417,222,262,433,436,454,457,458,459,461],[463,464,465,466,467,475,54,476,478,484,485,486,487,501,507,207],[203,512,519,520,525,527,529,534,536,537,236,557,577,578,579,584],[591,592,263,605,615,616,149,660,667,689,690,691,698,712,713,714],[725,186,760,761,762,764,765,772,799,814,826,842,844,845,165,848],[861,866,867,868,870,871,873,874,878,890,895,896,909,927,931,939],[940,948,949,954,986,1002,1003,1004,1007,1008,1017,1020,1051,1054,1055,216],[1114,1120,1122,1155,1186,1188,1189,1191,1198,1224,1231,1241,1246,1291,1302,1314],[254,26,1318,1400,1402,238,201,177,1413]]
def stop_d_7_0 : List (List Nat) := decS stop_W 217 [0xd250714c6d253e97,0x7c8e1425307714c6,0x6d25308142530d8e,0x4c6d25303980b14c,0xad398e8e14253071,0x87d2530871425301,0x25308142530f8e71,0x425300dd749187d4,0xc0e71409e253071,0x8c14792507109253,0x253088c142b95308,0xc142530c988c1094,0x302978c142530888,0xc14219e53088c425,0x7d78c14253097d88,0x429e253081425309,0x78c14253039e88c1,0x5f9e97147925f9e9,0x42b953f9e981d942,0xe981094253f9e981,0x3f98e9814253f9c9,0x7147925049e71425,0x50f99c7da14250f9,0x80b1479250f98142,0xf9871479250f939,0x814250f9ab71d925,0xf9fa7491d94250f9,0x871425f98a714250,0x250f987142b950f9,0x714250f9c9871094,0xf9297714250f988,0x871425a50f987425,0xf9997714250f999,0x87146a250f981425,0xd25307714250f9ca,0x98146c250f97141d,0x530f9851d142530f,0x1425302dd74914b9,0x9ba81092530f9398,0x425303dd7142530f,0xf971425332df971,0xc142530f9814255b,0xd0f9714253059e77,0xb142530f98142561,0x988142530f980d89,0x30f982984914530f,0x980b12530f988145,0x53069e712530f983,0xe7142c2530f98142,0x5e2d0f9714253079,0xd814fc2530f98142,0xc4d398142530f963,0x142530c4d7142530,0xf9714253a0f9398,0x69530f939814253a,0xf9714692530f9814,0x9530f93981469530,0x3071489530f97148,0x5303ad39889e1425,0x71425323d40d7142,0x40d81425f2d040d,0x253040d81d0e4253,0x74dd142530714dbd,0x25040d714253099e,0x8142b953040d8714,0x40d814253040dc9,0x53040d3980b14253,0xe714a9e25307142,0xb9e253071092530e,0xa7d75dd142530714,0x142530a7d8125308,0x8a814253db8a749,0x43d253071443d253,0xa8142b7d5308a814,0x5308a81c7d425308,0x71423198a6146dd2,0x95308a814792508a,0x8109425308a8142b,0x3088a8142530c98a,0x9614792195961425,0x142195961d942195,0x9597142b93195977,0x231959c971094231,0x9597142319598714,0x2319592974914231,0x3970b14231959714,0x2523d59714231959,0x14792b9505981479,0x598147925059c98,0x50595c81479b0d25,0x7da1425059714792,0x925059814250599c,0x479250593980b147,0x59ab71d925059871,0x91d9425059814250,0xdb5971425059fa74,0x7142b95059871425,0x59c9871094250598,0x7142505988714250,0xa505987425059297,0x7142505999871425,0x2505981425059997,0x71425059ca87146a,0xe7d7142b9530e7d8,0x6c2b950598142530,0x5988146c25059714,0x14253059812b9530,0x81425305946d851d,0x305981092b953059,0x9530592984914b95,0x597142530c9e714b,0x530593981425355d,0x714253059ba81092,0x55b05971425304ad,0x987c142530598142,0x530d9e712530598c,0x98142561d0597142,0x5980d89b1425305,0x4914530598814253,0x598814530598298,0x25305983980b1253,0x59298142530e9e71,0x2c25305984942530,0x597142530f9e714,0xfc25305981425e2d,0xd814256d53059814,0xd4d3981425305963,0x142530d4d7142530,0x59714253a059398,0x695305939814253a,0x5971469253059814,0x9530593981469530,0x9714289530598148,0x423eae9614895305,0x30ea7142b930ea71,0x714230eac9710942,0x14230ea714230ea8,0xea714230ea29749,0x14230ea3970b1423,0x9e98a7142e4d3196,0x42319e909d714231,0x5d7142319e930d71,0x9e935d7142319e92,0x14792319e9714231,0x19e971423191ae97,0x42319a9e971d9423,0x9e97142b9319e971,0x2319c9e971094231,20]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1963 [0x920b92b962026262,0x542342320202398,0x373923901942423,0x81908281f30181f3,0x9481f381f3093090,0x727381f072309230,0x2481f81983231982,0x4f96205050804505,0x5f964581fb9046b9,0x81f681f890323bc0,0xb936b9881f63b937,0x9b81fa81f404981f,0x4103c81f00930308,0x1f6d81fc81f6a479,0x91ff81f6a4689e8,0x92d81fba9946b942,0xa81f29929903299b,0x94a506191fb9300a,0x82a2d8106128212b,0xb2d061391f7f11f,0x91f0189f918491f1,0x1f89691f6107615,0x42481321323a2d05,0xa2d3093414232791,0xd23209232891fc2d,0x8f11f190193219c2,0x21f1111f6101891f,0x76b91fa91f1991ff,0x1b910cb34c91f1b9,0x6b93d91f8932bcf9,0xa1f03f91f47e91f1,0xb7943d2d080d3890,0xd2d6a4991f79204d,0xf3a1f1b918972a1f,0x1f2cc461624244a1,0x9932b92a1fba99a9,0x30a160dcf91f2992,0xb9eb5b91f090d160,0xb94b906404a9391f,0x741641a91b90129,0x69058e2d076101b9,0x95491fb92b950809,0x105b46a1f05a1f5b,0x1f8681f01b492b92,0x91fb94b95404c9d9,0x81f54c90f184b935,0x81b9340c14151818,0x941671b91074151,0x3131097a1fb90303,0x1f03b81f0a0d8a1f,0xec4961b9030a1f69,0xdbcc2d381f01c80,0xc0dd2d3c81f030b,0xfcaa1f09a1f4303,0xb9739703739076b9,0x30798b2b6101b907,0x303030d0d2321242,0xa1fba1f10f2d3030,0xf193240b919019c,0x5a1f19b92f0f192f,0x10ea1fda1f609a1f,0xa1f6a1f821191b90,0x2a4da1f49ba1f0a,0x92b921281f24902a,0xd90fa1f2490492a4,0xf0bcd9249bc49bc0,0xa7a05a49ea1f4ca1,0x2d7a47ae2d034045,0x3037392394e2d34e,0x819003d300b1f30,0x30154a232621216,81120533151294377,0x6121020612018261,0xb1f0305040a9c940,0x6902b1f19013d23,0x3230908069080308,0x93823235b1f8192,0x272703e0d095b1f3,0x3199ba616189e0d7,0x92308b1f29927b1f,0x1fab1f169b1f1242,0xf130acb1f0154abb,0xb1f7b1f1896f9db1,0x1df0d6db1fcb1f9,0x291214b31d21d11d,0x1d0313c1f402f0d6,0xd4c1f31303250610,0xb1f4035c1f1a6111,0xd300903021d61038,0x424f9f0d631d8923,0x3d8c1f41d2848142,0x3cc1f53d8f9643d3,0xdf96ec1f8b41f63d,0xb3d4ba3d93d83d73,0x6d1f5d1f41d14d1f,0xa988d1f1817d1f4b,0x3d3469d1f401da90,0x3d48489ad1f40947,0x82f9811d69d3d69c,0x8ad0f8098483d585,0x3dc946dd1f889e3d,0x9890e1f846fd1f4f,0x48493d5421dc929c,0x9481e1f09309301f,0x31d0900951d2e1f8,0x8484a3d0953d3092,0xf3934d24d14d04d,0x4b3963d2394b3984,0x9404dc3d3941d216,0x479451d88e1f8948,0x79394ae1f8469e1f,0xd4b3d4b4344b7929,0x33d9a4b9a09a8914,0x9be1f8424d5854b3,0x4de1fce1f1981988,0xf51d0f1ffe1fee1f,0xb190198892f1f1f1,0x834de3d4b843d194,0x434a9c9424261689,0x813241d391c41fc9,0x233d328c1f791362,0x9343d194f1f3f1f,0x326f1f44d353d093,0x644d63d23cc1f092,0x6f1f8ec1f1981932,0xf8f1f17f1ff21f16,0xaf1f173d016769f1,0x96183d0610cb354d,0xf163cf1f893264df,0x3ef1f74d93d7df1,0x4da3d080d389ff1f,0x902db79268927938,0xd54d798b7f1fb3d7,0xf3167202f2102f84,0xf2689402f302f4d1,0xf1f5d1f2cc896102,0x2993161202fba998,0x1f0dcef1f26d1f99,0xf1f8d1f090d1637d,99596237660848377,0xa9101602f0093c91,0x310a4da94061d94d,0x4d902f69d1f1a901,0x70a4d61d40a02f1a,0x6061ad1f0160711f,0xf902f94d40407a61,0x54d4074dc3d70b02,0x3212c02f18096901,0x6913216169321691,0xe3d5bc4de02fb4d0,0xdd1fbd0f1b049261,85313351604883231,0xc91d4d8c913f3d10,0x12f132fd1f1c930c,0x10e1f61670312f82,0x312fd4d3b02f7a6,0x910412f309012424,0x512f31e1f130910,0xf1f2e1f0323d0a0d,0x851dec04961603f,0x64d44d04de0d01c,0xc0d084d14d30b0d,0xfc712fe4d08924d3,0x291717037390134d,0x2b618e1f2b167024,0x27917912030ab101,0x3030d0d02329e1f1,0x36086141640ae1f,0x9005df4d6be1ff2d,0x1911911972161011,0xb12fa12f60e4db4d,0x1f119010191ce1f0,0xd490712fe02f82de,0xee1f2a07aa12ff4,0x2fe1f62149203d2a,0x90492c12f2a49049,0x4dd920f1f4964d0d,0x5a049b12f05d7a06,0x1413d7a316401f1f,0xa07ac4d897a3f1f6,0x74d030d12f7a35a7,0x4d74d3e12f2f1f7a,0xd115d115d115d16c,0xf122f022ff12f615,0x2f4f12fa904ea222,0x454ea422f4094632,0x9622f569d3d5522f,0xf50954722f5022f6,0x6922f5ea822f5f01,0x4eab22f54a22fc94,0x9811f454122fc929,0x900925dc22fea450,0x22fe22f5454222f0,0x9840f39132f032ff,0x2f522f232f739ea3,0x25d5332fea4ea4e2,0x9294394432f54794,0xea9a05eaf22f4ea7,0x5ea532f54032f59a,0x2f4732f632f19519,0x32f25da32f932f83,0xfea190195eac32fb,0x689f96ea5132f822,0x6f989e32f2d32f89,0x1891891896080721,0x1f10f28712189189,0x212121920f208212,0x189180042f70f32f,0x2181120f87212180,0x6f9128061f96f0d1,0x35d80f9616170871,0x7216f91cc0f6217,0x301201dd32f45d01,0x1d202020761f12f7,0xd8b2df92022fb2d1,0x1898212808212645,0x178fb21de32f55d7,305099382]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 193 [0x191a71423198e97,0x7714792019714792,0x1984d714b0d23019,0x7da1423019714230,0x923019814230199c,0x479230193980b147,0x1971423019ebd71,0xb1423019714211d3,0xa398142301902d77,0x9230198714230191,0x9ab7142dc301971d,0x1d94230198142301,0x1971423019fa749,0x2371d019714d0d23,0xeb7f1d1423019714,0x142019a971423019,0xa98710923019a977,0x1423019a98123019,0xa71423019a929849,0x2b93019871423198,0x9871094230198714,0x230198871423019c,0x1987423019297714,0x25a3019771425a30,0x9977142301999814,0x46a2301981423019,0x9ca8146a23019771,0x46c2301977142301,0x3019712b93019871,0x42301946d751d142,0x1971092b9301971,0xb930192974914b93,0x93971423019bb714,0x423019ba71092301,0x30197142332d1961,0x77c142301971425b,0x1d301971230198c9,0xd79b142301971426,0x4301987142301980,0x9871430198297491,0x2301983970b12301,0x1929714230193c71,0x142c230197494230,0x30197142e2d30197,0x142301919d714fc2,0x963d714256d30197,0x23a3019398142301,0x93981423a3019714,0x9301939714692301,0x1961469230197146,0x2893019398146930,0x1971489301939714,0x1489301961428930,0x3b0a7d3d142530a7,0x42533b0a39814236,0x2530771425d6d071,0x81425301ae70ae14,0x303980b1425d6d30,0x4252ae3071425d6d,0x603b8142360f0e71,0x82d423607182d423,0x3ae7182d2530a971,0x182d425308142530,0xbdd7182d25303977,0x1425cdd307142530,0x6001e74ae1425307,0x1423603be6d81423,0x60e6d714255ae307,0x71d92530e6d71423,0x9425308d3d142360,0x3d142530a98d3d1d,0xae3071425306ae7d,0x714236009d714257,0x423603b87142603b,0x3b81423603b88109,0x3603b3980b142360,0xab71425308ae7142,0x25303bfa8145303b,0x3b8142539ae0714,0x5303ba98f1d14253,0x7125303ba9881092,0x303b997142530aae,0x98146a25303b8145,0x30f7d7142530f7d3,0x1425306ad3981425,0x3b714695303b398,0x895303b398146953,0x71425300a08d814,0xf2d0a97147925f2d,0xd8bae14253071425,0x8d71425f2d3008,0x91425f2d30814253,0xa71425f2d303984,0xd25300a81425323d,0x90d4253040d814db,0xa71442d253040d81,0x53029d714253f6d0,0x71425cae307190d2,0x53030d814236029d,0xd42530ae98190d42,0x8190d423600a8190,0x236071425300a18d,0x90d47925308190d4,0x25308142530ddd71,0x190d2530877190d4,0x18d749190d425308,0x425355d0a7142530,0xa7142526d00a71,0xd253039d753d4253,0xd06142526d307142,0x53d1425307142526,0x36039d753d425306,0x1442d253030d8142,0xa81442d2530ae98,0x25300a81442d2360,0x81442d23607dae14,0x25307147942d2530,0x10942d2530714edd,0xae97a0d4253030d7,0x423600a8a0d42530,0x98a0d1423607a0d1,0x425307a0d142530a,0x7142530eae77a0d,0x253039749a0d4253,0x81425307d0a7a0d4,0xd30d71411e25300a,0x42521e3071425307,0xd8131e4253030d81,0x30d71411e253030,0x42b953030d814236,354399437393281]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1603 [0x42f02616f931d202,0x2035d222f501f894,85301289275192880,0x9f904040a928912,0x1241d1f913901021,0x230794813542f102,0x33dd41f5428c1f79,0x143d021f19414230,0x303090097104a9f9,0xbf97037392397390,0x742f30642f717348,0x93093090819021f,0xa9942f65d335d53d,0xc1f0923097373647,0x765d63d031f7232c,0xec1f198323191272,0x25269942f810cc0f,0x476347a42f4c9250,0x9f905059a05b42f0,75790380385366545,0xd075d1018102671d,0x9f986971d5485185,0x90500906075d45d6,0x31f0090b42f3030,0x9085d47908050527,0x161f916111f6891f,0x52f1252f152f4b16,0xd131f76552f452f3,0x304652f106101d73,0xd11d83d231f5f9cb,0xf8971d32300d1675,0x2f1361631852f752,0x2f421d93d331f795,0x1089c52f03b52fa5,0x5d031da3d95d80d3,0x2fb3d794db79403a,0x7e52fa5d4285d415,0x61252f314d1f431f,0x3ab1424062ff52f1,0x7262f3848947162f,0xf5d1fbacc4621673,0x1362f299e52f1352,0x2126d1f992990326,0xa17d1f531fdca52f,0x1462f00a130452f0,0xd016b52f03200a0,0x322f1552f8d1feb9,0x4141a99d1f1f91a9,0x422f704240804106,0x7610160ad1f3c0f,0xf24243407405a434,0xc3d4c0f522f70562,0xf910404038381d70,0x18722f1515052169,0xb5d71d662f251518,0xe3d2822f5b037c5d,0x22f1b0802a21621b,0xf820752f2dd1f89,0x15455df3d8a22fc9,0x91c90c187962f874,0x41318f3d1fd1fc9f,0xe1f8b22f7040415,0x3875a7076155d787,0x9274024962f562f,0x62f103131e1f1f91,0x2f2e1f2c22fa0d0a,0x26121f9023c52f44,0x82051d225dec02a,0xd2065d04d2e22f1c,0x314d2f22fb0d0300,0x4d2032fc0d02a5d0,0x230b62f28903032,0x139f9134d2132ffc,0x246a67232f17037,0x6108e1f4a0f332f7,0x219e1f798b072b0,0x3ae1f2432fd0d023,0x80105219af903030,0x310303030840340,0x2f60be1f2532ff2d,0x21f19632fd62fc6,0x1f1f91732f19ce1f,0xf191231910119de,0x2391d0b62f662fcc,0xa91d049c62f02c2a,0xdee1f2c832f2a05,0x249fe1f2932f2a00,0x2302d920126742f,0x900d0f1f2ca32f2a,0xdd900d0d90f62f24,0xab5d0072f891d000,0x2a91d04d62f06b5,0x172f1f1f6bb32f5a,0xd347272f36b4b5d0,0x6bc32f5a07c5d381,0x1d03481d372f2f1f,0x6176297281dc5d38,0x3913912102026032,0x3428131010239201,0x2910194241030542,0x1a10410414029a90,0xf5054572f472f569,73488159378572914,0x72f5151215080969,0x12872f1229501615,0x41f672f8729972f2,0x1f772f820206162e,0x1529c913a72f48f4,0x72f1876162978404,0x90306315417546a,0x7390313040090705,0x9127229705739739,0x373901072b72f72,0x7054123029621717,0x1717170572f16741,0xc72f05054591a094,0x3212310672fd72f4,0x72f0512521081212,0x121203213809305b,0x620e72f210121212,0x31fc72f230202061,0x3d249233c20233c6,0xfd72f2d9202801f0,0x9972f023e72f0801,0x82f3631813261323,0x92139363018b1310,0x39103062391051f3,0x82f301270082f392,0x15361216019282f1,0x3810f5a90a954a10,0x591030631382f312,0xc9323101030d9010,0xf501650582f5482f,0x505a9101c944a682,0x16482f782f513151,0xa82f982f882f34a5,0x782f35151f582f31,0x2f2fb40616820202,0x3182251f682f80b8,0x2f1382f312312312,99450075712458696,0xa0fd82f181515626,0xf823ba0f1515123b,0xd5d1612512d5de82,0x515123d5df82f182,0x2f16092f1823d5d1,0xf82fe82f50916c8,0x130315306d0f513a,0xa90192fc90a90a90,0x92f6130a90301410,0x3123292f0192f202,0x2f10d79161013102,0xf10d7910de5d7939,0x12318b7915050592,0x1214121792392f79,0xb1010179792f692f,0x31351fe5d212030a,0x83823892f1c20f32,0x12f10f3451f592f3,0x392731f128931013,0xd939103012601391,0x9179105099131301,0xd9a92f992f3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 226 [0x30ae98142360ae97,0x2530ac9e98142b95,0x600a87142600a714,0x9423600a8142b93,0x80a81423600ac981,0x91423600a8142360,0xa81423600a2984,0x23600a3980b14236,0xa814b0d25300a814,0x530fae77b1425300,0xa7140be25307142,0xdc5300a71425383d,0xafa814530ab0a714,0x425301be71425300,0x300a81425302be71,0x2530a90a8f1d1425,0xe712530a980a8109,0x4be253071425303b,0xa77425300a29814,0x4530990a7145a530,0xa8146a25300a81,0xb95300a851d14253,0x87c1425300a84914,0x28d398142c25300a,0x14253028d7142530,0x5d714253005d398,0x695300a398142530,0xa39814695300a714,0x895300a714895300,0x5be714236cb4a714,0x1425306be7142530,0xfbd308125fbd3087,0x415d253e97491425,0x7be71415d236071,0x71415d2530814253,0xed30714253027d7,0xd78be14253071425,0x253038d814236038,0x3080cd1423607714,0x51ed3070cd147925,0x30614f4d25307142,0x71416d530614f4d5,0x53025d714236025d,0x9714236cbe971092,0x4260cb7109253cbe,0xcb871092360cb771,0x49142360cb812360,0xcb9c8142360cb298,0x4253cb92d7142530,0xcb87b142530cb81,0x2530cb2987109253,0x308142530cb99874,0xd5aa3081400d25aa,0x4b1425aa308142c0,0x3084a8142aa604a7,0x1a7142aa606125aa,0x71425aa071425aa0,0x30abe7149be25307,0xd791d14253071425,0xb95aa30814253037,0x8810925aa307142,0x125aa30871425aa3,0x30298491425aa308,0x425aa303981425aa,0x4a84b1400d253081,0xd5304a81400d2360,0xd1425304a8491400,0xbbe71400d2360736,0xd2530a98142530,0x30771400d2530814,0xd530297491400d5,0x7d736d1425307140,0xd25303981425304,0x84b142c0d5308140,0x304a8142c0d3604a,0xc0d5304a87ad1425,0x7142c0d36074914,0xd530a9814cbe253,0x77142c0d5308142c,0xc0d53077ad142530,0x142c0d5303984914,0x84a84b1423604a8,0x2530e3d4a84b1253,0x253084b142360714,0xb1425301a84b1479,0x4d891d4b14253084,0x53094d74b1425309,0x874b10925307142,0x4b425302974b1253,0x53084b1428ad5308,0x25303ed836d4b142,0x4b142530e3d84b14,0x57d307142530e3d7,0xd7144ed253071425,0x530835d714236035,0x604a87142604a712,0x10923604a7142b93,0x6084a714236084a8,0x98491423604a8123,0x604a3981423604a2,0xc814dbe253071423,0x530ebe71425304a9,0xa812511d304a7142,0xd4253077b1425304,0xa8710925304a8167,0x5304a29871253084,0xa7142530994a8742,0x5305ed8716a25304,0xa29749153084a712,0x1e425304a8153084,0x6ed7141e42530714,0x1fc25304a7142530,0x304a7146925304a8,0x714895304a714695,0x5e4d3081425307ed,0x425e4d30c98142b9,0x607142b7d530e981,0x1d25301a81401d23,0x308142530fbe7140,0x2530a981d9401d25,0x401d2b953081401d,0xc98109401d53071,0x1d530c971401d253,0x30714245d3607140,0x1448d25061448d25,0x530614245d530a98,0x7125309ed618ed2,0xd530e97109445d53,0x14216d530e9814f4,0x236071416d530e97,0x71425300ce7151e4,0xe530e98142530aed,0x81458d236071421c,0x253071458d25301a,0x81ced4253071bed4,0x360e98142b9360e9,0x142360c9e9810942,0x302ce71423608e98,0x71425323de971425,0x392de9714253061e,0x971425309ad71425,0x5308e981425383de,0x7142dc530e981d92,0x352de971425303ce,0x1425371d0e981425,0x4ce71092530a9e98,0x4253a2de97142530,0x5de971425305ce71,0x1425305ad7142535,0x6ce71425332de97,0x9b42530e9714253]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1781 [0xf080610106413a1,0x2f10d10482f161c1,0xf5961f5d10d16139,0x1091a91a61650192,0x8a7397e5d16582f0,0xd92f1c92f050f5d4,0x3903c930592fe92f,0x3181313a93131231,0x3123183131313131,0x2521813131303131,0x990321352120f92f,0x2890631310131312,0x882f162313131f5d,0x92f982f0131692f2,0x3a1d303a1d313037,0x306163030a2f131,0x1fc92f6d0f36d0f3,0x12820321084c2355,0x82f2892f0320a2f0,0x2f2020d902490492,0x3d34324c30651fd9,0x9e92fa1d3a1d3291,0x2319092309050562,0x703090308101983,0x69062602a2f20127,0x4a2f693a2f592a2f,0x80969015a2f59050,0x4a2f69132126a2f1,0x8a2f7a2f02306901,0x7a2f05a2f2061621,0x10829c9139a2f482,0x4590707616078404,0x6107c97659469a2f,0x590ba2f307aa2f13,0x1309a0590599a09a,0xa2f2ca2f01230190,0xa2f02c012612490d,0x90fa2f296b01249e,0xfa2f4ea2fda2f102,0x2930ca2f2b1d010,0x2a2f6013a120b1d8,0x4a2f12006d8206d0,0x46956126d16d0107,0x6916d59006db1d59,0x90400905906060,0x1326d05905907059,0x6d03013030313138,0x326d064b2f230691,0x935b2fba2f262160,0x616b2f09812595d0,0x1917b2f095361294,0xf6b2f5b2f5616150,0x38b2f5151401f7b2,0x5159b2f650098b2f,0xcb2f1bb2f536d151,0x1ffb2feb2fdb2f5,0x812c2f51c2f0c2f4,0x1010216313c2f361,0xcf0f5c2f4c2f1618,0x2010910913136c2f,0x26907c2f252582a9,0x56d46d011936d125,0x2f121291366dcf0f,0x9a154239a51910bc,0x461cb2fcc2f5bb2f,0xf53db2f580953610,0x38e0f80946d544c2,0x838035009eb2f310,0x95c2f3fb2f09309,0xc2f56d352935751f,0x7160c2fec2fdc2fc,0xffc2f513dc2f1250,0xec2f66d046c2f1c2,0x2c2f1d2f0d2f6161,0x1095b2f723232019,0xf52d2f0970170954,0xd2f76d0a94d2f3d2,0x95d3107d2f309016,0x5d0922d2f0520509,0xd2f2139d2f08d2f9,0xf4d2f232820851f3,0x51f76d2328d2f951,0x232061320202126a,0x32329d2fb51f6d2f,0xfbd2f3032ad2f082,0x27ad2f50950946b2,0x917570467a901270,0x4290410a929a9142,0xf136294617061509,0x2973c0f3dd2f4cd2,0x702974c0f7237616,0x97b2f083ed2f2893,0x21bd2f2703061011,0x6dfd2f1986d19019,0x2e2f86d1e2f0e2f3,0x19119053e2f76d4,0x2f10819014144e2f,0x19119fd2f6e2f5e,0x99e2f0588e2f7e2f,0x9151972161011911,0xe2f121fbe2fae2f1,0xe2f46dc51f0e2f2c,0x28229de2f2cd0f2a,0xe2f2be2f56d01e2f,0xf66dd51f2e2f383e,0xf2f8fe2fee2f3ce2,0xf2f1f2f3de2f2100,0x382f2f3ad2f28321,0x3210612f2ffe2f2,0xd9249e51f3e2f282,0x5424019a133f2f12,0xf51f5f2f4f2f8051,0xf163f2f123232126,0xf3c1d510119545f2,0xd672d2f10c1d24f2,0x6d96d07f2f36d186,0x94cb2f61b6d86da,0x90e2f654db2f5695,0x2fa99e0f50996d55,0xf090bf2fa95009eb,0x9c1d1e2f4fb2f8b2,0xc2fd6dc6da6d095,0xfc6d7176d73d2f39,0xd2f41c2fff2f5ef2,0x3f0ad6db6d72e2f4,0x4141192c2f103f00,0x2f314e2f24214106,0x1393c2f31031305e,0x61f2137f2f175e2f,0xd64c2f00a10203f0,0x3f23cd0f4a96d546,0x9a6d30356d5c2f30,0xd8d2f46c2f6e6d00,0x3f1e6db6d203f66,0xf3210dd2f1262125,0x2f04c0f0bf2f2603,0x2cd0f30c6d2e0ddc,0x6d0d6dee2f2ec2f3,0x67616161f74a0f2e,0x61fef2f232061372,0x2d930ff2f2fc2f32,0x90d2fd928921ed2f,0x3fd90703f2d904,0x103f303041d2f320,0x7803f23920323930,0x1803f3903f10d32f,0x6713990e32f7a03f,0xc03fb03f18a99081,0x99013999ba8a508a,0xba99d03f29903061,0xf03f299ba2e03fd9,0x3fa92fd9013f520,0x2d92013fd9361fb,0xfb2fbd91992f2d92,0x4143a8a0461fc03f,0x3f576213f4ab113f,0x3f1513f7413f0431,0x3029ab891342921,0x42989134613f2989,0x298713f050613205,0x298908929895313f,0x13f329513f30413f,0x2f32f1202123207,0x1216b1671fb31212,0xfb16b042f13031fb,0x8a813f5eb3a59021,0x952161018a913f54,0xf913f23061689518,0xa8a1671302025561,0x204b13f00aa13f00,0xf189d13f10a0c13f,0x13f2021300a02a13,0xb03f16718a01260b,0xdb2d8a515b1d513f,0x16c03f418a1a6106,0x3ae13fc1d018a076,0x26210123410501f,0x2923913030621612,0x161010f96c13f131,0x863d03f1f6d81832,0xda2df6d023f81801,0x1616713121023f35,0x1010206010510542,0x716f03f3121123f0,0x5d123f713f013f50,0x1a90302101303214,0x6132181820121010,0x318255d180121202,0x323d21023121016,0xe13f3442f03691f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 175 [0x2b9302a7714202a6,0xac9710942302a714,0x7142302a87142302,0x302a29749142302a,0x3970b142302a7142,0x792307ce7142302a,0xa9714792601a714,0x8714792607147926,0x2360881094792360,0x7491479236081479,0xd42360714b0d2360,0x84d71423605c71b5,0x7da1423607142360,0x479236081423609c,0xa7147923603980b1,0x360ebd7142aad301,0x71cc423601a8142,0x4236071e71cc4236,0x60714211d3601a81,0x7b142360714211d3,0x2601a714236002d7,0x88109423601a8714,0x423601a81423601a,0xd71423601a3980b1,0x4260a971d94230ba,0x360871d9426071d9,0x9d9236071d942b9,0x360871d942360881,0x71d942dc36081d92,0x42360ab8142dc360,0x3608142360ab71d9,0x942360298491d942,0x6071d9423603981d,0xd942360fa81c1423,0xe30a97142360fa71,0x714d0d236071428c,0x1423607142371d60,0xa97142360eb7f1d,0x71092360a9771426,0x42360a9812360a98,0x8142360a9298491,0x94236087142b936,0x60887142360c9871,0x874236029771423,0x425a360771425a36,0x6099771423609981,0x77146a236081423,0x142360ca8146a236,0x260db7142360ca77,0x96077142608a7714,0x977109426077142b,0x671426087714260c,0x71425a6077426029,0x26002d7da7142607,0x2607714260997714,0xb71c71426077146a,0x714260ca7714260e,0x20d7142b96020d7,0x4260c920d7109426,0xa2d814260820d71,0x42360a2d7142b936,0x360c97146c236071,0x60712b93608714b9,0x4236046d751d1423,0x360710942b936081,0x1094b936071092b9,0x3602974914b93607,0xd714236055d714b9,0x23010d6109423010,0x60c97142360bb714,0x7109423608810923,0x942360810943608,0x710942360298491,0x423603980b109236,0x6071092360397109,0x942360ba8c5d1423,0x32d7142360ba710,0x71425b60c9714236,0x1425b6061425b360,0x2360714249d60c97,0x9814236081e77c14,0x23608c971423608c,0xc9398143608c971,0x142360f6d8814236,0xd36088142360f6d7,0x714261d360714261,0x236080d79b142360,0x6087491423608814,0x7142360829849143,0xb123608714360829,0x6007d71236083970,0x4914236030d81423,0x603c7da491423608,0x749423602971423,0x491423608142c236,0x74914236080d8c5d,0x95d29814236012d,0x714236095d714236,0x2360298142e2d360,0x8113d423607113d4,0xc2360714fc236029,0x9d714236091e714f,0x4256d36071423601,0x6039714236063d71,0x142360ac3980b423,0xa360398142360ac7,0x3981423a36071423,0x6936039714692360,1402612352788]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1963 [0xf423f323f223f606,0x23f723f5c623f523,0x23f1a23f5c923f18,0x8a09d1d59323fa9b,0xd1d59f23f07dd23f,0x233f5969133f033f,0x3f423f69333f5969,0x3f59ea0f590959f2,0xc959c9533f598a43,0x8a733f59a959633f,0xb0f833f59c9523f4,0x933f8aa9d1d59098,0x3f59d1d623f0917d,0x3fd33fc33fb33f83,0xb33f033f395c39e3,0x7917d59043fe1d5c,0x1d143f5907d8ae1d,0x133f723f5c79439e,0xf599a5c9ae1dc33f,0x9598a343f243fd33,0x543f443f07d19591,0xf843f743f17d643f,0xf433f5c19598a943,0x1414614618a59e33,0x31f176127d761414,0x7d61b43f620d1418,0x10146e43f15147d3,0xf167d57d13a0f43f,0x541637d1a1296153,0x614729447d296161,0x9515650f1040a90,0x3f5420d4253f5905,0x1d11f4f43f5c9035,0x97360f101051260f,0x5453f10199413913,0xf4791054794553f1,0x163f0f467d57de43,0x7d0f414653f16050,0xf171853f753f761,0x53f690753f710446,0x6b53f50a53f50549,0x175420d120dc53f1,0x27d091527d853f4,0x7177d71739040705,0x17054d70f1705739,0x77d70953f7070f17,0x1a094bb0f61713a1,0x3f05056c0f44f0f5,0xa53f2e0ff53f4e5,0x6163f5063f05061,0x97d01087d5051065,0x6b7d30d563f17a7d,0x909060c7d30d1010,0xf5095497d5e50f56,0x94504863f569ae0,0xf1de7dd7d409a7d0,0x467a9509063fc63f,0x9587d163f4097570,0x7d09f7dd63f00910,0xd0073ff63f5563f8,0x4173ff7d5f63f7d7,0x73f4e7db7d0273f1,0x10100a473f373f00,0x910519573f54f1d5,0x191019f7d673f401,0xc63f863fc7d30d10,0x6905051065050615,0xd4c9873f5050773f,0xf9a973f074765420,0xf105056508d05b43,0x73f4c73fb73f1f50,0x7773f102d01910d,0xf128d018d13a108d,0xd5457c0f56910183,0x506018d37d56902,0x3f40090870f09009,0x508c0f047d09097,0x28d5f0f05150615,0x1383f04283f14061,0xe95161618d97d01a,0x3f3a02d5583f483f,0x83f1461651783f68,0xf6105a83f983f408,0x9a7d0c83f103ab83,0xf0f794640f1d38d0,0x83f38d4728db7d4d,0x3ff83f41fa6c11fe,0x3f574fa4ab149909,0x6fa483f7293f0419,0xa991e83f991011f4,0x3f9979949905017f,0xfa4983f583ffa18,0x3a0153f0a150a161,0x16a83f04393f00a,0x654493f53a5eb151,0x112d5383f12d0eb0,0x3f601b9071b91016,0x693f1593f661f122,0x17993f893f16793f,0xf761f1111f60a93f,0x3f76d93fc93f1b93,0x707e93f107071632,0xd423fcb40a3f048d,0xf1a3fcb616196d16,0xa3f58de9070702a3,0x7a3f6a3fe975a3f4,0x68d1aa3f9a3f8a3f,0xa3f778d17e971615,0x22d7070523fea3fd,0x6041b3f0b3ffa3f7,0x103a2b3f0e9011a1,0xda6d0623f80d3b3f,0x96b3f98d88d07080,0x8b3f43a47b3f7940,0xdb6bb3f4a8d69b3f,0xb6d26df5d794723f,0xd7df0fdbb93f593f,0xdcb3f98d88d58d48,0x3ffb3feb3fdb3fa8,0x16823f2c3f1c3f0c,0x4c3f3c3f7c11f717,0xa3ffa7673a75c3f0,0x7d6c3f1471cb3f74,0xf107c3f1fa17a8d5,0x57d39ac3f9c3f8c3,0xd70cc3f7bc3f67d1,0xc3f011a161417177,0x3fcc7fa6ec3f68dd,0x1fccc93f693f1a92,0xdb3ffafa3f5a3f01,0xd3ffc3f1717eb3f,0xc0a10160a23fdc99,0xfb3f0b3f071d3f0d,0xa010c40ffc3f7c3f,0x3f30d6b3f6a3f010,0x51c40f102d3f170c,0xf4d3f3d3fc7d130d,0xa3f108d06d3f75d3,0x610100d3f11c3f07,84748764937417121,0x93f793f1ab23f90d,0xc3f12d1b3f0a3f0d,0x950404a974510102,0xf4e950548d3f569e,0x904c9754c97c99d3,0xb8d4604009050900,0x904101bd3f009461,0x41029b8dcd3fa91a,0x1d40605975674106,0x7617016d23f7b8dd,0xdd3f707d405a4160,0x3fcd3ff23f40ed3f,0x559501e3f0e3f7fd,0x70033f70502e3f50,0x4133f7043a4022d,0x50959233f16148d,0x595159333f159159,0x3f1a3f5596559691,0xf4e3f51c0f3e3ffd,0x3f233f1a5e3f51c0,0xa51a51a030f6506e,0x1a591a591a591a51,0xf52a3f1a51a51a69,0xf3e3f5dd3f1a8d3,0x19e3f58e3f7e3f1c,0x151515050951370f,0x757559765c8d4595,0x559e904503e3f09,0x405d8d707e3f705,0x5e9559058d8e3f4,0x7e8de95e953a5054,0xbde3fb1d509e3f19,0xd7f8de9402dee3f5,0x4e3f5b0433f5b509,0x5e91f3f565590e9,0xa3f5e3f1b7e95e95,0xe94161b1615e908,0x3f1b059533f1b505,0x15e9d8d09a3fe968,0x591c90f1015901c9,0xc8d54642f3f59c91,0x4741542917574597,0x91591633f0c40415,0x78d1540c29715915,0x3f4f3fc8d573f3f4,0x75420d46f3f5975f,0x7170716733f757c9,0x9e9575a70767678d,0xf0705975467f3f45,0x8f3f450094f3fed3,0xf4575f3f2f3f1e3f,0x5595052e3f057833,0xe9196f3f419de90,0xaf3f0a9109100906,0x90600910109101,0xf3f1009109109101,0x16e13f0933fa0db,0xd0612b3f0b83fa0d,0xe906161a1604529,0x40d705729d017dec,0x1cc6d0b33f1c3a70,0xd88d4e940d070d7d,0xb0d40d040e90e940,0xd0e7db0dd6d0c33f,0xd33fc0d0e998d38,0xf03a04f1d0c0dc1d,0xc0e9040ff3ffcef3,0xa7171705710e33ff,0x4ffa7360f7e5d8,0x170571a40f14104f,0x16043f740de1d467,0x70204f7072b06170,0x4f559729de90d8d,0x467075597573a763,0x94110d0504617b3f,0x404105414297917,0xf5655908b3f404f4,0x3f4e950e954e9504,0x2f0160143fd0d09b,0x45173f0610d0dff,0x1059059059059107,0xf40505105051170f,0x1a160403a7416243,0x59560343ff2d0516,0x804f704f604f0605,0x197a04f16904f119,0xf3fde3f191190191,0x91010c04fb04f60e,0xee3f30d19d04f141,0x90e90e9432d0ff3f,0xd049b04f02a604f4,0xa0e90443f2a05a32,0x1d92f49d72f543f2,0xf53f653f492a0616,0x97e9019de90e9161,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 250 [0x8936039814693606,0x6071489360397142,0x8714893606142893,0xd4253081e0d2530,0x71e0d2530397491e,0xd25307142530b2d,0x1e0d2530b2d7491e,0x59d7109253059d7,0x4d14792507491253,0x8834d1094253083,0xd142530834d14253,0xd142530ace89ce34,0x4d61479250b4d734,0x92560d039814250b,0x3981425304fd7147,0xd0ba810925360d0,0x14255fd307142536,0x881425360d080d8,0xd0839849145360d,0x425344d039812536,0xd03981425344d071,0x25360d0814695360,0x814695360d071469,0x530714895360d039,0x71425023d7bce142,0xd3980b14253023d8,0x4792530814253023,0x14dbd79253081d0e,0x5c814b0d253040d8,0x792530814253040d,0x14792511d3081cc4,0x92d77b147925308,0x7b14792507147925,0x1a39814792ec01a7,0xd979253081479250,0x71d979253088109,0x79530ab71479dc53,0x9c81d9b0d2530714,0x92530fa81d942530,0x71479d0d5307147,0x792530814795371d,0x9792530a98f1d14,0x95c71792530a9881,0x42530a99c812530a,0x3099714795a53071,0x771425305c814795,0xa79253087425309c,0xb714792530ca8146,0x4792ec071479250d,0x95087147927a0771,0x479250c98714792b,0xa508747925029771,0x14795a5077147925,0xd250871479509977,0x4792505c871479b0,0x250874792509c771,0x479250ca87146a79,0x3071479cce250771,0xd42ec30714b0d2ec,0x4d7142ec305c71b5,0x142ec307142ec308,0xc308142ec309c7da,0x2ec303980b14792e,0x81425307fd71479,0xb9530851d1479253,0x1479b95308109479,0xbb7da142b9530849,0x9b0d253071479250,0x5308148fd2530710,0x795308c987c14792,0xd07da142530c9814,0x253085c714792561,0x305c814792503c71,0x49425309c7491425,84866091805987592,0xa425302971479253,0x3089fd147925308d,0xd253071b5d4b0d25,0x14b0d253081b5db0,0xded7142530dce7da,0xd147925308142530,0xc714253084d5c865,0x25305c81253084d5,0xe765d1425307da14,0x425309c7142530ec,0x30714fb7925308da,0x7925306b81fb7925,0xfce717925306b714,0xda142503c7142530,0x30997da14298d307,0xda14fb25308da145,0xb25306da1fb25307,0x6b7da1425306b81f,0x7125306b6da12530,0x25303981425300de,0x479695303980b479,0x3039814796953071,0x4798953071479895,0x3071424d25303981,0x7d25303981424d25,0x8714d7d2530714d,0x1cd42530811cd253,0x307142530fad7491,0x42b95308109a1e25,0x79a142530c989a1,0x42530297499a4253,0x3970b9a4253079a,0xe9a14253089a4253,0x79a142530a8d8b1,0x94253079a42b953,0x30879a42530c979a,0x7da9a4253079a425,0xde253079a4253099,0x7b1e9a4253079a41,0x30a9d79a42530a8d,0x87b142501b79a425,0x501b8142501a1b39,0x142501bc987142b9,0x501b8742501b2977,0x42501b02d871425a,0x1b87146a2501b871,0x2501beb81c714250,0xb87142501bca8714,0x5301b851d1425301,0x14250bb1b74914b9,0x1bc977c1425301b8,0x142561d01b715308,0x5301b8142503c1b7,0x42530b6d398142c2,0x1b398142530b6d71,0x4695301b71469530,0x1b714895301b3981,0x4253092d81489530,0x2d82de14253077b1,0x92d398491425309,0x1cc42362d0714253,0x2d0714211d362d07,0x62d01a3987b14236,0x81425303de71423,0x301a3987b1cc4253,0x425301a04d81cc25,0x253081cc2530a971,0x491cc42530871cc4,0x3004d71cc2530397,0x30714253eed61425,0x42511d3084de1425,0x81425301a1bd87b1,0x5de712511d301a39,0xd92511d307142530,0x61e81425306de71,0x1d94253087b14253,0x3077b142530a987b,0xa7b142530877b425,0x30887b109425308d,0xe7b14253087b1425,0xe77b1425301bd87d,0x5301aab71425308d,0x1a81425301afa814,0xd5301a714d0d2530,0xf1d1425301a814d0,0x1a881092530a91a8,0x25301a99812530a9,0x1a8145301a99714,0x25301a398146a253,0xd81425301aba8109,0x301a881425301a80,0x125301a839849145,0xd1a814253073d398,0x253073d714253073,0x9814253088d39814,87666393507]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1677 [94558340522458922,0x4f492a0e9003f490,0x19de90373f214f11,0xf8de919314f32d0,0xd04c04f05a704f7a,0x414f0743f5a0e932,0xa416843f4f8d514f,0x2d5746614f4e92f7,0x943f5a7009de8d42,0x103f7a0714f7a47a,0xf914f814f45a022d,0x30909de8d22d0473,0x7c14f39d30950d37,0x1980750d370739d0,0x4f50d59d49dd14f3,0x24f3190819872902,0x14f8198783224f01,0x950d3739d293987c,0xf50d59d49d324f31,0x87c14f8198729424,0x3029627390690303,0x37030624f3524f70,0x673769d197296030,0xf4724f346234f962,0x24f924f322967824,0xf3535624f3029699,0x4f0a24f30b24fa24,0x909309524f084962,0x9e24fd24fc24f302,0xf24f3039d3050d4,0x9080134f42dd24f7,0x97b191234f042d31,0x4942d07f24fb24f1,0x49d334f0b0d14f3,0x9d04959dd9434f49,0x24f0493134f0496,0x1210261320202392,0xa501942120305612,0x934031c90a913014,0x27d13429512944aa,0xd429721229730098,0x21f0324261232360,0x414009d21f44a56c,72410709615522835,0x191861f41024794,0x1b43f04105102169,0x947d40537d405056,0xe43f479051256500,0x4f21299124134141,0x4f34a4f43f010153,0x21467d160d634f53,0x1634f03100a153f1,0xf12121305931f410,0x34f23e0f2834f734,0x10101461613e0f19,0x4f4b34f76a34f13a,0x426a4db4266c47c3,0x4fe34fd34f6a7402,0x44f144f044f132f3,0xf040734f12124242,0xfdc1414934f14834,0x931f90d344f10a34,0x444f24734fa92620,0x544f54c924205124,0x242370f12834fc92,0x5744f644f2012121,0x4934f242546844f2,0x944f50c904142540,0x5041407b34f4c90,0x4b44f047c074a44f,0x4a92024232013130,0x414074c44f06c34f,0xaa0d44f405a44f0,0x2022972421243263,0x724242023e44f20,0x26230547ce44f041,0xf0413140444f2424,0x52d04054f2421f44,0x1020a910361154f0,0xf321961f253f8206,0x44f101424a31f544,0xf4a4012054f144af,0xa31f353f8254f534,0x20354f320101010,0x2102061828454f2,0x4f10310644f21021,0x4f2020744f121225,0xf131154f4a501325,0x9270d844f1212154,0xf201201212302013,0xf10754f25654f554,0xd130554f2954f854,0x2f12879d20654f79,0xa50122b453f02054,0x4f1079d179d854f4,0x553f18954f270d75,0x321270d52d12370d,0x202ab54f20405120,0x24920b26de0f653f,0xc02d920202de0f2a,0x3d34293f1f405a48,0xc27c034295a47c41,0xf230201612101948,0x4166a4f1f4024b54,0x2093552d340452d,0xe54f2d54f0198202,0x4f54f25269521980,0x164f2489d20c44f2,0xd2392aa42944faa4,0x2395364f289d3999,0x9a52025429a24254,0x4564f2464f419019,0xaa2192321952664f,0x4f4524764f24a925,0x2f9269964f569286,0x4c92a64f54c92525,0x242092c64f4b64f5,0x999d2392b64f5209,0x64fd64f2864ff923,0x2074f5299f64f25e,0x9a251920ac64f299,0x74f4195195252542,0x2664f4374f274f21,0xeb6c474f26252195,0x72525256c574f265,0x420b34f4c34f924f,0x424794270279460d,0xf32774f674f6a712,0xf00a0297396f9d34,0x974f19f96a61f874,0x4f201905a74f26f9,0x6c44f0f54feb0b7,0xf25964f2513aa89d,0x2424242944faa164,0x9d2723202324b64f,0xf50364f20c74f279,0x2f74f0193062dd74,0x52221f1950a062d,0x90249464f042d74f,0x64f2462d0249020d,0x7a664faa40347a05,0x38bb9371232974aa,0x84f313072107130,0x284f37184f369019,0x39484fa9d3731309,0xfa9d584fa9d37397,0x29a9484f184f0684,0x31f303784f731310,0x31f30b09b10184fb,0x51519b784f284fc,0x1884f295101953f,0x84f984f318070701,0x80b31fa53f8729a,0xf83c84f0b84f4061,0x15c53f298c31fb53,0x387010129782974,0xf083a9d060b9b703,0x1703710313031484,0x91010d84f2973217,0xf139177d39150572,0x1f297420f141420,0xf702974f84fe84f9,0x4f703030c24f3094,0xf0f329617370b078,72653000842351382,0x5050105120950819,0xba39309035095030,0x4f14991194f41799,0x294f10a01901f88,0xc24f0bd24f5b031,0x3ec0334f0b094f1b,0xf72d1fc0a24f71c0,0x49584f321f080494,0x9072d6061016160b,0x53f321f642f9b304,0x190694f839c9b49e,0x984f2a039c72d08]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 232 [0x301a7146925301a8,0x4895301a39814695,0x253077143bd25071,0x7142530ade79de14,0x2530297bde142530,0x29714250efd6c1e4,0x5a550d08742550d0,0xda7142550d087142,0x9987142550d002d8,0x530cde77142550d0,0xde71425d8d307142,0x350d012d8142530d,0x25350d012d749125,0x83d8714253ede071,0x914253083d812530,0x9ab8142dc530a984,0x9d925308142530a,0x530871d925308871,0x7142530ab87142dc,0x309987d942530298,0x1d96a253071d9425,0x72d3087742530fa7,0x7142dc72d3071d92,0x72d30814272d30ab,0x272d30fa7491d942,0x5308142530fde714,0x92530fa749109d92,0x3087142b8d530710,0xd92b8d530712b8d5,0x3087491d92530881,0x1d95308297491d95,0x5308fa81c1253087,0x308125308fa71d92,0x4dc53085bd1d9425,0x142dc530fa8491d9,0x4253071425300ee7,0x984914dc53075bd1,0x53075d8142dc5303,0x91d94530ab81d942,0x1ee7142530abfa84,0xe5d1425307142530,0x530ab714253075d7,0x9814530ab2974914,0xe425308142530ab3,0x71d1e4253071d9d1,0xd4253071d9fc2530,0x71d9469253081ca,0x948953071d946953,0x5308142530c3d71d,0x30fa9ad81d9403d2,0x1425304bdfa81425,0xfaffd81425304bd7,0x3d2530fa8142530,0x75d81403d2530714,0x6d530fa8142530fa,0x7491469d53071429,0x4253071469d53029,0x981425302ee76bd1,0x4253071469d25303,0x84914c8d53073ee1,0x30297142c8d53039,0x1422bd530854d425,0x6bd54d142530854d,0x6d854d14253000e8,0x30a6d754d142530a,0xd814ee4253071425,0x81d74912c253081,0x53012d81d812c253,0xd81425305ee74912,0x3081d71469253081,0x148953081d714695,0x425307146ee25307,0xd771425052d77bd1,0x3052d87109253052,0x84914253052d8125,0x79d0714253052d29,0x371d79d0714d0d23,0x71092379d0a97142,0xd253081425307ee,0xd7714d0d2507714d,0x42530714d0d25020,0xd7142530a4d78ee1,0xe14253071425308d,0x8671425371d089e,0x7f1d42530715371d,76138006520681223,0x614bc2530714253,0x714d1d530614bc53,0x2530a981092530eb,0x8742530a92987109,0xa99981425a530a9,0x712530a9ca714253,0x9250a9771427a0a9,0xa9874250a9297710,0x250a999871425a50,0xd771250a9ca7714,0x8d30a97109250a92,0x710925d8d307125d,0x30a98109270d30a9,0x2530a92984910925,0x71092530a9ba8109,0x30a92981425aee30,0x8142530bee749425,0xa97113d2530a929,0x2530db298113d253,0x9981425a530db874,0xa2530db8142530db,0x7142530dbca8146,0xb9530db814cee253,0x9810942530db8142,0x530db88142530dbc,0x871443d25308142,0xd4253087142b7d53,0x8742530298a871c7,0x998a81425a5308a,0x146a25308a814253,0x7a308142530ca8a8,0x109427a3087142b9,0x308871427a30c987,0x7427a3029771427a,0x7a30771425a7a308,0x7da1427a3071425a,0xa309981427a3002d,0x81427a3099771427,0x27a3077146a27a30,0xb71c1427a307146a,0x27a30ca81427a30e,0x5071427a30ca7714,0x20e14253077146c2,0x22d7714253022d8,0x71092b9530814253,0x53099874b9530297,0x712b9530ca8142b9,0x593d0812b9530ca7,0x1094250bb8710942,0x70d308714250bb77,0x1092530c98710942,0x5308709425302987,0x945a5307710945a,0x997710945309981,0xc710925308109453,0xba871092530eb81,0x742530ba77094253,0x253081090c425308,0xd810c425307710c4,0x302cd7109425302c,0x8714253068d81425,0x255b07714255b0c9,0x87142549d0c98714,0x530c987142530dee,0x85d142530785d142,0x53081a1d42530c98,0xa1d42530771a1d42,0x30c987125308c981,0x4253099c987145a5,0x9c9771453099c981,1331977]
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1956 [0x84f03d2e24f492a0,0xf794f2a684f0c0f0,0xc0f742f0b0d90894,0xa00b30494f4f53f0,0x994f20606a84f05,0x24207920203923b2,0x5360207920407039,0x530f04794060a94f,0x4f994f03bb94f404,0xf4e94f039d94f4c9,0xb94f992062390f94,0x4050c90c9069069,0x502850207039039,0x3f309f6d3030408b,0xf13210730a4f0902,0x980605094290a4,0x5097d87d509050f6,0xf03b9d61a4f3ca4a,0xc9d0090a7d3033a4,0x1420462941607d9d,0x63f3020e9d236a4f,0x4f418a4f050f0915,0x4f4c9d7940b7d69a,0x4fba99aa4f52308a,72455956744958234,0x119c7d1820f4820f,0x4f30093513d9db9d,0x309737364da4fca,0xf03fa4f4a309f9d3,0xf319f9d8fa4f7ca4,0xa4f8190198f9d0b4,0xb4f30ca87009030d,0xb61f863f8292b4f1,0x403030a908cab9d8,0x73703b4f3a904303,0x4f65d44dc2d3b4f0,0xca37ca4fd7de0d0a,0xb4f303c9d0e7d303,0x3da4f0303030f1d4,0xf891f08305b4ff6d,0x97d9dc63f942f6f1,0x20320297206b4f72,0x130316b4f0837b4f,0x7606297161297313,0x7b37071297129703,0xd31ff9d7088b4f30,0x32321e31ffa4f070,0x61fd63f313231830,0x210602323132e9dc,0x3f2020d31ff7d206,0x73f3023131e31ff6,0x23032328a4fd61f0,0x161421f722b421f7,0x3f37067602b421f7,0xe61f273f30306017,0xd902a23239a4f236,0xd9217b32d928b4f0,0xfca02ad90d90373f,0x473f304902d929b4,0x306020305a303030,0xb4f231f31f573f2,0x1821027b4fd9041f,0x825b4f818721816,0xf32ab4f3ab4f6b4f,0x1249041f673f21b4,0x3bb4f232302d9202,0x190db4fcb4f8bb4f,0x34232620392b4f08,0x4234382320239242,0x3703970373923232,0x40793408eb4f309b,0xc4f3260860fb4f3,0x61c4f33938020c4f,0x9032991c4f2fb4f3,0x327037392d929929,0x4942379022b02b20,0x2c4f2499b26eb4f2,0x20347a037a0490d9,0x190192a910209b9,0x61023234c4f3c4f,0x516c4f05c4f10102,0x4f5123f83c4f5458,0x9009030090805c,0xc4f0405321072107,0x507104c90696c4f4,0x73f2123021056904,0x70ad027c4f051207,0x2720ac4f29c4f021,0x873f206162052025,0x42f1013031520ad0,0x76160716107313a,0xbc4f30721461307,0x40b42f9a0f302903,94664998581269488,0x1010321019050505,0x612490b73f20cc4f,0x9c73f020c42f1012,0xd73f029d42f10124,0x2930cacc4f02904,0xad02d71dec4fdc4f,0xd4f0d4f06918d051,0x429028d47952d4f1,0x50d4f0807c4f305,0x4f183fbc4f299ba5,0xc4f6101513d4f51d,0x15d4f04d4f13a109,0x7d4f5c4f06106d4f,0x4f2ad4d4f8d4f75d,0xaddd4fcd4fbd4fad,0xdb6c4f06fd4f0253,0xf2ad5d4f085d3a02,0x3e4f72e4f1e4f0e4,0xad4f604e4f3ac4f0,0x4f2cc063ad020e4f,0xf05e4f1e4fbd4f6d,0x5052e4f013ad6e4,0x57d4f48040c90505,0x4f691ad545807e4f,0xd4f5042ad030508d,0x204290705051610c,0x58045fd4f0305205,0x93f7f1f794046080,0xf8e4f991b9992945,0x8f1fb9ba991619e4,0x510a1b93600a693f,0x2392793f9f1fb90,0x3056101b9042301,0x3046161b91a1b931,0x93f0300989ae4f10,0x172ab1be4fba9929,0xf142140ce4f29416,0x792600a14a510a93,0x3f152f991f6be4f4,0xde4f6252f12429b9,0xfa91f6199ba3ee4f,0x52f130a01c93f352,0x3f552fb91f1500a4,0xf4f04fe4f10610d9,0x4fe901a164d4fe90,0xf4f3a3f4f52f4f1f,0x76f4f1461515f4f4,0x9f4f058f4f7f4f40,0xf4fbf4f0af4f103a,0x479475d4f43a8b4c,0x4f291617df4fbf4f,0xfa4ab14994ff4fef,0xf4f7105f04005f54,0x5f1019942913911,0x54a40f14305f152,0xdf4fba1fa4606417,0x6d4f994990501991,0x50fa4fa47f4f2f4f,0xf4f0405f4a34f0a1,0x19505f54cf4f5018,0xf4705f605f0170f1,0xf0103f4f1910805,0x4905f53a516101c4,0x112d0f4f5d80f065,0x14101040a05f6016,0x3f04102144ad0610,0x230161c05ffe4fe9,0x3f652faf1fc91f03,0xadd05f0a05f70428,0x48d6a54d43e05f4,0x43d44ff05fc05f04,0xf4f10a3f0015faa,0x383f4b4f3f05f10,0x3b323bf9610cb031,0x2da1a1060cb3115f,0x101210613215fda3,0x8d4fcb5121315fda,0x1ad323a01f4a5016,0xad31515f415fa01f,0xd20815f26a782d05,0xa3f079315f42ad58,0xf320291f4f1ad4f4,0x329483f31a15f915,0xf3069d3030310d4f,0x141f2f4f1bd4f5a3,0x2021d15fc15fb15f,0x4f1a4f141f583f20,0x4a506a3f2aa2121d,0xb9d7be15fb15f3ca,0x7a3f5025ff15fca0,0x25fc15f915f03f4f,0x15fcd4f8a3f36ad1,0x25207ad415f215f1,0xfcf1fd91f6258ad4,0x3f7ad683f37ad752,0xa15f07ad4f4f029a,0x392d515f05d15f2,0x6dd4faa3f1815f03,0xfe15f7b92d5f4f01,0xf4b2f92d852f5125,0xf292d783f6161303,0xd325f62062d4f3a4,0xf80103815fe05f92,0x30503b3125f0425,0x3031016101a13b3,0xad68d3b060616215,0x613475ad66ad4a53,0x25f5ad10c1810161,0x7bb7b60341413145,0xd130aa407bb82d29,0x210149ad82d01678,0x3f304aa714813101,0x91f3211f6f4f06da,0x161211f952fdf1fe,0x6211fea3f7883f6,0x5f36203042010107,0x40427309ad525fd0,0x44f3725faa029712,0xf7f4ffa3f414242b,0xfa25f925f825f521,0x4c64f0202aa21b25,0x521fa52fef1ff91f,38975]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 223 [0x30c97716a2530c98,0x712530cac9816a25,0x142530779b425307,0x7714b3d25308eee,0x2530829814b3d253,0x5308874530829774,0x4253095d2981c712,0x2977425e2d02977,0xd425302987425e1e,0x9874fc2530298713,0x2530298da7425302,0x98745a53029779a4,0x3099297742530992,0x2987453099297425,0x42530298746a2530,0x9874253029eb81c7,0x25a5308742530ca2,0x7712b425308712b,0x25a5308b8712b253,0x309987125308b771,0xa1425a53081425a5,0xa5308da145a5307d,0x425a530eb8146a25,0x253061425302ad71,0x25308125308b612b,0xa142530ca8da146a,0x5306b871fb25307d,0x3087125306b77142,0x309902d871dad425,0x8145309902d71425,0x25308146a253002d,0x9a425309987178d4,0x998146a25309987,0x253099eb81c14253,0xdd714253099ca814,0xd425309981425309,0x8142dfd530998178,0x3030e871d2d42530,0x71c16a2530771425,0xd425307142530add,0xd871420ad53081d2,0xbc253087142530c3,0x5308714bc5307714,0x14d1d53077142d1d,0x2530812530caeb77,0x1420bd5308714b1d,0xd530714b1d253077,0x43cd530c9710943c,0x30871094f1e53071,0x142530fee7102e25,0xe2530710fe425307,0x71421fe530710912,0x425307146c25020d,0x714250bb20d712fe,0x5b020d7142530fed,0xd71425303fe71425,0x254fe307125308a2,0xa2d70fd142530714,0x42530a2d81092530,0x5fe716c253087491,0x46c26fe307142530,0x530710946c253081,0x9146c253081096c2,0x253071425307dd74,0x1425307fe751d109,0x530bb814258fe307,0xb81425304c7142b9,0x70d3071092b9530b,0x10925304c71092b9,0x145304c6125304c6,0x3084914b953030d8,0x53089d8da4914b95,0xe1094253084914b9,0x810925393d039850,0x30bb71425393d0ba,0x142530bb8814270d,0xbba81092530bb398,0x425309fe7142530b,0x53071423afe0bb71,0x9142530bb8bfe142,0xb398142530bb2984,0x9423006d7142530b,0xa7109270d3039710,0x255b30714270d30b,0x3c87c10925307109,0x92c2530710942530,0x19d74942530ba710,0x94253a3081092530,0xc398109489530710,0x92530ac71092530a,0x7109253a3039810,0x374d0398109253a3,0x928953039810925,0x5306109895303971,0x99bd253039810989,0x2e71099bd2530710,0x42530cfe71425302,0x307142530badfe81,0x530ba2cd81425efe,0x2d81253032d87142,0x255b308491425303,0x7142530ffe77c14,0x3077d71425b3000f,0x8714255b30881425,0x14255b3081255b30,0xd0814255b3039849,0x2530c987c1425349,0x142530100f721d14,0x53087c1425305ad8,0x530200f885d7c142,0x142530300f77c142,0x52fd3077c1253087,0x8c97125304c87142,0x4253a30c98491530,0xc9714692530c981,0x425400f307146953,0x500f73fd14253071,0x261d360e07142530,0x7142561d3033d814,0x561d30814253033d,0x7499b42530749142,0x32e307142530600f,0x971425303c881425,0x530812d749453082,0x8849145399d08812,0x30812d749145303c,0x8712530ac874915,0x425700f3071253a3,0x30849142521e3081,0x53030d849131e425,0x253012d30d8142c2,0x749170e42530814,0x9d080d8da142599d,0xa142c25308142539,0x307da14253012d8d,0x1425306b8491fb25,0x530849125306b749,0x3c89d7491800f42,0x142c253089d81425,0x53084914253042e8,0x425303c849152e42,0x1425303c80d8c5d1,0x3042e7425303c297,0x8142380e03c71425,0xe03c8152e425303c,0x4253062e81425390,0x7491abd425308491,0x3062e7c5d12c2530,0xe81abd4253071425,0x32e3084914253022,4789285]
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 1956 [0x5f08f4f0b3f025f1,0xc4fc25f013825f72,0xb3f0102a83fb52fe,0xa1f925f3241f4a51,0x3dae4f0c52fff1f0,0xf4f06022b3fb83f2,0xb3f1030613160249,0xf30306d25faf4f03,0x28ad030303030c83,0x2428ad08ad24088d,0x6da5d84dd2dd25f0,0x5fbf4fc9d98d38de,0xcf4f06b3f015f3e2,0xb4247b3f2d9de25f,0x702792426a40404d,0xd4f8b3f202424794,0x209b3f206af25f4f,0xf6c247946a47a8d6,0xbb3f4262135f035,0xf6a102f4246c0794,0x235f06a470e4fcb3,0xd26a4db3f260d6c4,0xf402335f60d42460,0x2b01fe52f202f2a1,0xb94feb3fb01fe83f,0xf0ab01fdf4f21e4f,0xa400c3fe9d450fb3,0x820f0ad435fe25f6,0xa501c3f19535f479,0x5f2e4f2c3f635f43,0x294144f674f7b7f0,0x4f3c3f835f735f40,0x935f4a50164e4fc9,0xf3a1f303b190a35f,0x38e4f0d0ff52f302,0xd0f4c3f7f83fde4f,0x35fb35f674fe34f0,0xf4f0d0fd35f7474c,0x7b735fe35f4005fe,0x77ba35f5425ff35f,0x45f6a4244f774f0,0x62f402f4a1f0145f,0xf0093fee4f39e4f0,0xf4f04774ff34f5c3,0x245f4235f04105ff,0x45f735f12741045f,0xf245fe35f6a42740,0xf835f1213445f345,0x45f13645f545f145,0x3845f935f033b047,0xa45f945f429725f,0x2fab9931915fa35f,0x47b5193f29831316,0x29262f2a0f08298,0xf0300a7c3f04293f,0x8c3f1305c45f1b45,0x445f035f0205f102,0x1e94f9c3f0101021,0xf131b45f854f34a5,0x212ac3fb45f13e94,0x3135f52d70d305f1,0xcc3f5954f12745f1,0x5f0101d45f295101,0xfe45f1417499ba34,0x1f45f901fd45f645,0xa506dc3f1c45f0a0,0x2ec3f4230bb055f4,0x5f3bbf45f26cba99,0x5f155f2fc3f0a005,0xb15fba99945f5082,0x96ad0255f299ba31,0x55f2303c15f0d3f1,0x2f123021925f5033,0x4f23aa2502991236,0x5f01601d3f2aa07,0x213b4455f02845f4,0x55f1155f307bb136,0x210655f101555f04,0xf0393f20a462f103,0x1607202062126ba4,0x23555f142047b294,0x505f12d3f3020e9d,0x5f24d3f1435ff31f,0xad421a45f535f060,0x705f1025d3f1210,0x16171021a45f755f,0x140f15f21404a74f,0xa74f6d3f130255f,0x255f14f15f0805f1,0x655f955f14855f10,0x3f16ada55f0855f3,0xf341f905f6e4f27d,0xa55f301040123635,0x55f401294b74f017,0xd4f325341f493f33,0x2425069525282323,0x350b30353690c97c,0x9052309230903090,0x4a904040a9050506,0x2da506926904a910,0x4150c96950656915,0x4c9154149d3fc90,0x3009309030090094,0xf30301610b8d261d,0xd31301360bd3fb55,0x40727329cd3f294,0x610402961d6aa4d4,0x141a91b91b906401,0x514041064041029,0xd6a902f413430301,0x29a05fc55f42994,0x124070704add55f4,0x72406aa02f410416,0x291313031424ad0,0x6351301540402961,0xa44f50ed3f303061,0xfc55fd55f4030303,0xd55f32f55f343e55,0xf34e55f34290e3f2,0x29065f343229f55,0x62f29b02f34165f3,0x537d05f41e3f2925,0x365f2e3f080265f3,0x65f0465f7c07a1d3,0x5f96aa89d665f45,0x5f01765f3b03033b,0xa605ba65f4965f86,0x15f0765f801b492d,0xf1215080969d3d11,0x7030090350515b65,0xda2515b0d65fc65f,0x16981da215f51b0,0x1691518b91b95621,0x1f51515151509510,0x7015056525651f6,0xa5150315f4025125,0x5f65f698190e65fd,0xf50954b65f569d3d,0x75f5621f075f5621,0x75f375f1ad275f21,0x21b6162075f5b874,0xa2415f175f1b802a,0x2d545ad5c8d48204,0x782d2972071f4848,0x575f075032297292,0xb775f072675f71a1,0x5f2171fd8d202022,0x8080580508232067,0xe8d3013193051190,0xc295a30e65f34030,0xf2b4d975f0aad20a,0xb0badca02271fde3,0x4db75fe02f6a1f05,0xcadee3f0cad662fb,0xadc75fcac65f965f,0xa0cad275f8865f7c,0xad0aad3020241f4c,0x375ff8db5d07204b,0x9d292c5d29c4d34,0xac475f29acd65f24,0x5f7d75f371f72073,0xda506101202972a6,0x65f080b018215151,0xb062302016214927,0x342d4d3da2569d01,0x202292f3f2962f29,0x95401c9406140727,0x415290c14131b91b,0xa212f41541641415,0x94f3f31033f3f6,0xf6ad4d312f483803,0xe75f9ad40525f5f3,0xff75f414e75f1207,0x5f4761085f0196f3,0x7130aa47bb01bb08,0xead07dad730fb218,0x471085f07c480aa0,0x717037610185f161,0xf3f172979ad27072,0x4032404152964137,0x72308f3f2285f320,0x19119140727e75f2,0xc049f75fd92040ca,0x9201621ac019dd9a,0x10201260af3f202a,0x1030091b91303016,0x6260161385f0385f,0xf0a62f512f8a1f10,0x29d327207102bf3,0x10202120203485f2,0x85f7030126061020,0x3040d30fad300904,0x507230685f3fad20,0xf2fad71c070785f7,0x4d985f0250727885,0x2faa1f0ca0ef3f2e,0xf3fb62fe4da85f71,0xf2302016103b85ff,0xf32020239072731,0x10707785f072d94a,0x50749d85fc85f272,0x30aa05f85f2e85f0,0x202020122b0004f2,0x565f23e85f2565f0,0x12570d104fe85f23,0x2c85f720202021a2,0x907364ff85f2799d,0xa1d85f5060707273,0x7ec0485f0b5675f1,0x306210161fad6a72,0x1013912139173930,0x30154a717095f57,0x272707072721095f,0x321195f2022b0707,0x13775f0610121010,82480002834563330]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 79 [0xf81253012d80d7,0x566d308491425309,0x7142566d30749142,0xb00f71425a00f30,0x2e2d3c00f0714253,0xd71425308bd29814,0x530d00f71425308b,0xf71e00f425307142,0xf25307142530f00,0x7142530110f71401,0x310f714210f2530,0x1425410f30714253,0x30ac714692530ac8,0x14289530ac814695,0xd303981489530ac7,0x76d25303981425c1,0x7142530bbd39814,0xd2530ac81425c1d3,0xd81476d253071476,0x53a308142530acbb,0x8146953a30714692,0x53a3071428953a30,0x142530f3d3981489,0x3981423a364d0398,0xa5d39814253cbd0,0x7142530f3d714253,0x3cbd081423a364d0,0x253a30a5d814253a,0x4d08142530a5d714,0x95374d0714692537,0x9814895374d07146,0xe39814510f25303,0x692895308142530a,0xd398146989530714,0x30e1d39814253014,0x46953014d3981425,0x98146953005d3981,0x30398146953f8d03,0x3072e3981424d695,0x69530e1d39814695,0x8d0814253014d714,0x2530e1d81469253f,0xd7142530e1d71469,0x53005d7146953014,0x7146953f8d071469,0x3072e71424d69530,0x1469530e1d714695,0x39814253041d398,0x306ad39814f0d253,0x8953041d39814895,0x148953610f039814,0x39814f0d89530398,0x88d398148953086d,0x4253041d71489530,0x41d714f0d253071,0x4f0d895307148953,22580036136305]
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := stepQ (nl := 1076) (nx := stop_x_6) (decH stop_P_7 698 [0x720720ac25195f70,0x3304f885f1202072,0x5f8ead8124016515,0x79614e0f37963168,0x512542298b121234,0xda5016101f25f402,0xa030613102315151,0x2052080501042109,0x1029610291313031,0x295f23c030631023,0xf4d395f490281813,0x4f0495f2c02c23c0,0x2184c595f32c1260,0xc6b005d695f4aad0,0xaad704f0795f6b04,0x804f695f395f191,0x3295f280803595f2,0xa124016904f108,0x4f23985f975f151,0x82601a2126471fa,0x99c2895f02a11901,0xa12fda1fca0ca121,0x4f0c62ff4d2995f,0x2ac95fb95fa95fb,0x6041910ca09c242d,0xfbadcad95f8c3191,0xf05d3e95fb12fea1,0xa5ff95fc04f0d62,0xad062d8c305a1a5f,0x6019e95f995f119b,0x95f301901a5fc95f,0x16103d95f2419088,0x1911911980193210,0x41910a85fb75f191,0xfc75f7f0f192a5f1,0x31294571f0192b85,0x212a5f721f03a5f,0x21fd04f202060106,0x909b264a5f249217,0xf49049072d25a5f4,0x42040404047a06a5,0x91d2084a5f309b42,0xd4c38a5f7a5f23c0,0x5f8c49c9a5f49032,0x8a5f212120ac0aa,0xaa5fda5a5f149b02,0xa5f495f3c2080190,0x942d0ba5f4c0a2f8,0x54f8c0d14f4a95f4,0x2d0ca5f4d74f02ab,0xaaa5f6a5fb95f9c7,0x4912302010984f2,0x4900b2a02049d10b,0x21da030610161012,0xd9202c01fc12f249,0x49da5f2c01ff04f2,0x4f20ea5f20d90490,0xdd9490da49671f01,0x14f2492493b04959,0x2a2492da249fe0f1,0xd92492d9202fe0f,0xb5fc12f2490fa5f2,0xd90492a1b5f5d0f0,0x9214f5d0ff62fda0,0x37a5f1316b24924,0x14f419a5f41072f3,0xc3972f3ce72f0193,0x34f172f7a5f795f4,0xa5f4f95f0024f491,0x462d05a414f408c9,0xf514f02b5f490a5f,0x4f5a03b5f6b9c494,0x3272f1dad30310a8,0x342964134614f131,0xdad329d12f347410,0x714fdad3372f2934,0x4d12f3429e12f429,0x34295a4ead3814f,0xa4b5fbb40347aead,20320949495]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1595 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[0,2,4,5,1,3,7,6,9,8,13,18,10,11,12,22],[27,26,15,32,14,17,16,40,24,36,44,49,42,20,31,33],[28,46,57,53,25,59,48,61,56,69,62,64,68,63,54,65],[94,80,120,21,86,41,75,98,96,74,52,100,51,116,72,67],[477,23,1306,82,76,81,29,111,83,99,66,540,563,603,644,665],[683,684,838,1031,1060,1121,1122,35,1134,1135,1136,1172,1188,1244,139,1335],[1351,1596,1648,1862,136,114,417,450,471,472,473,478,479,480,481,482],[484,487,488,489,495,496,497,498,499,500,517,542,557,606,607,611],[614,624,646,659,691,701,711,748,117,768,101,777,788,151,792,793],[794,858,859,106,935,936,58,189,1038,1040,1041,1046,1049,1053,1073,1080],[1124,1142,1151,1161,1221,112,1292,1298,115,152,1319,1325,1327,121,1438,1492],[113,1576,173,1708,122,155,125,95,1947,1948]]
def stop_d_8_0 : List (List Nat) := decS stop_W 49 [0x301ad714c6d25307,0xe7187d4253071425,0xc1425307142530c0,0x50f9714253f9e978,0x71d94250f9714792,0xb9530f98714250f9,0x9810942530f98142,0x530f988142530f9c,0x9849142530f98142,0x2530f98142530f92,0x7142530f93980b14,0x53040d71425303ad,0x7d7142530e0e7142,0x1425308a7142530a,0x9250597142319596,0x5971d94250597147,0x42b9530598714250,0x9c98109425305981,0x4253059881425305,0x9298491425305981,0x1425305981425305,0xea6142530593980b,0x97142319e9614230,0x230191a714792301,0x9a971d9423019714,0x7714230197142301,0x4230197142b93019,0x9871423019c97109,0x4914230197142301,0x2301971423019297,5667989212302100]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1408 [0x7575719281f181f4,0x1f381f5050537350,0x1964681f581f5048,0x964640781f606364,0x36981f3194881f20,0x3032f0fb81f2a81f,0x6d81f041934c81f,0x9f81f4e81f040404,0x91f291f191f091f1,0x1fba6591f491f2a3,0x91f2a791f691f638,0x2a43991f0ba3ba08,0x2912912912914294,0x91f4040181f4c1d4,0xd91fc91f42ab91fa,0xa1f4642af91fe91f,0x7575719a91ff81f0,0x3a1f2a1fd1d53731,0x319b91f434344a1f,0x11f7a1f26a1f5a1f,0x40281f44c48a1f3f,0xaa1f199a1f42a429,0x1f2ada1fca1fba1f,0x1f0b1fd1d1fa1fea,0x33b1f1312b1f2a1b,0x744b1f799074b99,0x7c91f9907091f027,0xf7397aa1f2745b1f,0xdab97b1f737296b1,0xf834e81f832585b8,0x35d91fb95191f8b1,0x33937193ba1fb938,0xab1f3299b1f36b0f,0xfc9cb1f3c93bb1f7,0x70bc929eb1f37db1,0x87e91fc90291f876,0x39239ed0f737ca1f,0xc1f392390390fb1f,0xca39e1d1c1f29730,0x9981f23902539039,0x5f91f39539391f03,0x737da1f395a1f239,0xc1f5c1f4c1f3c1f3,0xf0095095c491b496,0x9381f5492a049b81,0x1f5492a497c1f094,0x1f49d1d5142a497a,0x8c1f2972973c1f7b,0xf7d969c1f747e1d3,0xd9497bc1f37d9ac1,0xd9491f2a7027672b,0x4c1f7ea1f2a7272a,0xa82581f8086c4a29,0x3a1f4a2a4a0834a2,0xcc1f375c1f8382a2,0xec1fdc1f59359329,0xf70d1ffc1f590590,0x1fe1d3d1f2d1f1d1,0x596b593295d1f4d,0x592a03881f681f59,0xf9b1f2a34a1f592a,0x63641964612936c1,0x1d209646406d1f60,0xad1f01412d02d19f,0xccd1f5010bd1f313,0x52d42d532d22d407,0x63e1f041934062d,0x365e1f3419372d04,0x1f92d282d3406e1f,0x1f6141929a2d4312,0x16ce1f7c1be1fae,0xb2d40ee1f313de1f,0xb03df2de2dd2dc2d,0x6f1f5f1fb2d45b43,0xaf1f9f1f8f1f7f1f,0xdf1fcf1ff40fbf1f,0xc2d46464ff1fef1f,0xf5102f19002f5f1f,0x13d5402f3302f202,0x3434802f702f602f,0x2f902f319436f1f4,0xc02f3771fb02f2a0,0x1f429404022d44c4,0xf02fe02f19d02f7f,0x2f212f3b112f012f,0x3b512f412f13d131,0x90993712f131612f,0x2912f812f99014b9,0xf1fd2d9902032d99,0x2f2102fb12fa12f8,0xd12f293920d399e0,0xf022f20d3f12f23d,0xb9252dab95bb9122,0xdb90b9222f3172d3,0x935b9322f39f1fe2,0x3f12f193f02fb93b,0xf329422f3fc0f339,0xfc93622fc93c9522,0x6c929822f3993722,0x2dc90342dc920bc9,0xc9012f2202faf1ff,0x9239010bc0f922f3,0x20d3b22f392a22f3,0x3903933dc22f2999,0x82d2392039252ca,0x2f2395bf1f03d39,0xf922f320d112f399,0x9132f032ff22fe22,0xd490095091b495c4,0x7c549232f0913b92,0x43b49b02f5cf1f49,0xbe22f022f4913d51,0xdd933d3432f30d3,0xd95532fd95d96123,0xd732f323d29632f,0x202522bd96d9493,0x2f3bd925df1fd93b,0x4a30df22f122f21,0x3013b352d4a26c4a,0xa343b2702fef1f4a,0x29932f832f032f34,0x32fa32f590103593,0xe32f23dd32fc32fb,0xf142f33d042ff32f,0xb59059329342f242,0x593b03062d59f1d6,0xf422f3b3802fff1f,0x2f442f45b4293132,0xf842f742f642f54,0x2fb42fa42f942fa5,0xe42fd42f294c1dc4,0xf152f052ff42fb2d,0x352f4442fc1d4252,0x2f8a652f552f452f,0x94a52f952f852f75,0xf40d40d352f5f1f1,0x3731d52f75757c52,0x29062f53d52943d5,0x240d419262f162f5,0xf0929462f231363d,0x40d452f42973d562,0xf6f1f194762f2092,0x962f862f34343552,0x293cc0fb62f2a62f,0x2f863d03419c62f3,0x2904e62f843d0d6,0x43652f42983df62f,0xf372f0272f30172f,0xf1f1944c4572f472,0xfc52fb2d672f48a7,0x72f872f772f8a172,0x72fc72fb72fa72f9,0xf72fe72f73d53d1d,0x83d131182f082f8a,0xf7a542f4b043282f,0x74382f740752f8f1,0xd03097772f0263d,0x2993d582f0290f95,0xf882f0950d0782f3,0xa193642fda5b0982,0x2f3252852f9f1f3d,0xf35872f8a82f3427,0x770f5770f23f9782,0x430bc82f329b82f3,0x2f37a34e82fd82f3,0xaf1f3742f0b629f8,0x92f309972f87952f,0x9ca3480f09480f20,0x34243d0192f240f,0xa3d292f02907a50d,0xfbf1ff9842fca029,0x72f0862f20252a52,0x92f350d039a72f3,0x2f692f0592f492f5,0xcf1f5a942f1b5c79,0xfb62f49095095a8a,0xf09453d54098a472,0xa492f5095882f892,0xa3d535a92f0960d8,0x2f742cb60d2b5309,0x532393d229473db9,0xa42f2b65a60dc92f,0x8a572f278adf1fcb,0xd8a592f982f2b72f,0x8aef1f3b42f6c060,0x92f3408a82162f83,0xf92fe92f38a692fd,0xa2f406a6b36a38a,0x2f93d05983d01a2f,0x3d5a2f4a2f3a2f2a,0xa2f8a2f7a2f6a2fa,0xf1f6ac42f6b038a9,0xa03762f262f598af,0x938a792f0b82f308,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 58 [0xd303b8142533b0a7,0x1425d6d3071425d6,0x5303b8142530f0e7,0x182d425307182d42,0x3be6d814253001e7,0x142530e6d7142530,0x5307d3d1425303b8,0x14253009d7d3d142,0x25303b81423603b7,0x81d9425303b81479,0x5303b81425303ba9,0x8109425303b87142,0x25303b81425303b8,0x80b1425303b84914,0xd300a81425303b39,0x1425f2d3071425f2,0x29d81425300a40d8,0x253029d71425300a,0x7190d425300a814,0x300a39d8190d4253,0xa814253039d71425,0xd253071442d25300,0xa0d1425300a81442,0xa30d8a0d1425307,0x14253030d7142530,0x3600a7142530ae97,0xa8147925300a8142,0x25300a81425301a0,0x8142530a90a81d94,0x95300a871425300a,0x8109425300a8142b,0x3080a81425300ac9,0x8491425300a81425,0x5300a81425300a29,0x1425300a3980b142,0xfbd30714253cb4a7,0xd71415d253071425,0xd142530714253038,22149954131724]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1389 [0x12470daa2f652414,0x5146180d25609414,0x2f46464527645751,0xf5050137310719da,0xb2f575740fa2fea2,0x6992b2f07a01b2f0,0x268252060b3d67a0,0x35642124164b2f50,0xb2f3252680f5b2f8,0x80f58b2f87b2f346,0xf35034362680f436,0x6c9bb2fab2f309b2,0x9718c3d630cb2f3,0xf562652525641536,0x39fb2f0f9516eb2,0xf02520c2f0f90603,0x509509aa2f5061c2,0x9546095056509509,0xc2fd90faa2f5a250,0x4c2f3c2f49095092,0xc2f094ea2f5409ea,0xea6ea509509d90f5,0xa63090535009ea29,0xb5a65063646c2f61,0xea6ea127d3d6cb6c,0x5b2f4b2fb3d170d4,0xf09690c2feb2fc3d,0x8c2f70d469d3d2c2,0x2fbc2fac2f9c2f09,0x19457515146141cc,0xc2f1361c2f231527,0xf26261414203c2fd,0xd2f10fc2f15ec2,0x4151d2f175146161,0x14014c2f016b2f31,0xda2f13d2f2d2f414,0xea2f161ea08b2f14,0x14148c2f144d2f16,0xd2f5d2f151617614,0xc2f5f92368252426,0x5256421242d2f269,0xf562652525264153,0x950953d2f256ac2,0x9546095295095095,0x234a080b2f250950,0x71fbc2f202302ea0,0xf01026a252621248,0x19d2f0508d2f57d2,0xd2f5ad2f764146a6,0x596a80d2562cd2fb,0xb2f350590f1d1b2f,0x1fcc2f80d6aea059,0x1212412d14152597,0x2d4dd2f152194212,0x2310219fd2fed2f1,0x1e2f0e2f14e0f013,0x24e0f3e2f2402e2f,0xf214195e2f144e2f,0xe2f7e2f512d456e2,0x2f215239e2f13518,0x39be2f0f90150ae,0xf2820152e3d0f903,0xf023ae2f2f3d7e2,0xdfe2fee2fde2f26d,0xf80f2f35262124f3,0xf34322f2f8f3d1f2,0x3f3d6d0f4f2f83f2,0x6d0f6f2f24305f2f,0x2f8f2f1017f2f303,0xf2f52f924119149f,0xf2f315bf2f2311aa,0x3f9343190f4df2fc,0x4d13690ff2fef2f,0x2190f1818152190f,0x235e0f8e2f299235,0x203f103f20bf2f20,0x5e0f14145e0f303f,0x3f2503f07a5403f2,0xf03404703f029960,0xd51a5214d2525803,0xb03f4624a03f5024,0x14dcb1252124114d,0x1ad03f2d9252c03f,0x3f540e2f245e03f,0xf1acb013f1a214df,0x24d1a32023202113,0x51313f21295213f1,0xd151a24d103fde2f,0xd497c513f1415a34,0x13f313613f012944,0x4d54d15a1a24d507,0x44d1a14914915494,0x56101611a74d564d,0x1414145151629529,0x3f1a0203f1ee2f0,0x4141542b0fb13f1a,0xd13f5c13f2b0f1a1,0x2ffe2fe3d170d41a,0xf69503f303f04d1f,0x4690f54d1c03fb03,0xff13fe13fb13f70d,0xf690f223f123f023,0x1623f523f423f323,0x2f603f2f2f54ed2f,0x452723f19415145e,0x25823f2419212121,0x12a23f13923f2421,0x3f219141214b23f2,0x3f10e23f15d23fc2,0x304fd2f10033ff2,0xf14251419101d03f,0x3f233f4141415133,0x104f2f1422d14133,0xc0e2f433f1e03f1a,0x41414e13f14533f7,0x5733f12633f1a191,0x32d2742933f833f1,0xf13fc13f64d20236,0x3f25a33f26992416,0x30803f23208525b3,0xf0f023f548f2f542,0x2ff0f42124233f2f,0x5c33f264127a2525,0xd13f74d202642d27,0x5253f95c0f26123f,0x2f54505f2f2d01f2,0xd01f223f5252419e,0x90493e2f5333f252,0x5a1a013f506f2f54,0x54a71f323f4213f5,0x2292d33f5b33f651,0xf520752526412426,0x2d282525633f6423,0x1a2023021a2e01f5,0x5262124e01f523f2,0xf33f2e33f01026a2,0x1414143f1043f020,0x43f343f5243f2164,0xf596a80d25543f24,0xf1a203059062d4e2,0x1f623f1a80d6a113,90433787762386359,0x743f362194040403,0x43f2943f34843f30,0x2c43f670fb43f30a,0xb9e43f0d43f34325,0x5030670f43670f0,0x436c9053ff43f303,0x3f73253f630153f3,0x2453f03009060935,0x6a030303024a553f,0x853f753f059653f0,0x915984d06a0953f6,9752597]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 55 [0x360cb714253cbe97,0xa814792530cb8142,0x2530cb8142530cb1,0xb871092530cb7714,0x9142530cb812530c,0x4a8142530cb2984,0x1425aa3071425aa3,0x53071400d25304a8,0x2c0d5304a81400d2,0x4a8142c0d530714,0x4b14253074b14253,0x3604a714253035d7,0xa8147925304a8142,0x30a94a81425301a4,0xa871425304a81425,0x25304a7142b95304,0x4a714253084a8109,0x91425304a8125308,0xa3981425304a2984,0x425e4d3071425304,0x9d8142530e98a81,0x1d25307142530e9,0x7142530e930d814,0x30e925d814245d53,0xd8151e4253071425,0xd25307142530e935,0xe98142360e971458,0x5301ae9814792530,0x981d942530e98142,0x9530e98142530a9e,0x810942530e98142b,0x308e98142530c9e9,0x3607142302a61425,0x71423601a714792,0x142360a971d94236,1900164615]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1550 [0x2902912910690690,0x414c53fb43f04040,0x8cb3d090d4d53f01,0x4253f8ce3d0c43f,0x90d46984d453f069,0xf53f8c0e53fc53f,0x1751263f163f063f,0x1451553f53101310,0x363f102051941414,0x240463f140131310,0x121212101563f023,0x310353fe43f10412,0xf04104e53f104310,0x310863f12763f663,0xfd53f94d3672d34,0x9663f03252f53f1d,0x30f9505031d0f0b,0x3f0f906943f0f903,0x49a43f05a025206,0xf5a05a3090350095,0x2020205014140163,0x2020203204120323,0x2763f263f0202070,0x3fa63f963f343020,0x9412c63f43cf0fb6,0x34d63f8081818121,0x9073f43f63fe63f4,0x461273f8173f1681,0xf401473f8373f108,0x873f773f673f3573,0x73f3a73f973fcf0f,0x3f2623a4d39963fb,90435165708297671,0xf73f2f9e73f2321,0x3f54252083fa4df9,0x5283f239183f2417,0x3f5323a4d539383f,0x83f502f902583f48,0xa63f883f250783f6,0x209983f323f92767,0x42101414c71fa83f,0xac83f230b83f2f92,0x3f2764e83fd83f67,0x60627a609093f7f8,0x309293f63620193f,0x359059b63f30393f,0xf493f30983fc73f,0xf2593f3010141408,0x80f6a06a3693ff73,0x3993f893f59793f0,0x93f373fa93f59fa0,0xd93f30080fc93fb,0xf60a3ff93ffae93f,0xf3a3f2a3f683f1a3,0x4a5a3f36afa304a3,0x4d136a366a3f3410,0x3b0ffa818123b0fb,0x3fc63f90d4fac4d3,0x4d083fd73fc3d8e6,0x93f6914d83fa83f0,0xd4ab0fb4d1793f4,0x3fba3f8aa3f9a3f9,0x3fea3fab0fda3fca,0x73f1317510b3f8fa,0x4151893f51b3f131,0xf132b3f102051941,0x93f24f63f16133b3,0x3f4b3f2324191099,0xf83f283f1421205b,0x1030830808041910,0xa4093f383f14073f,0xf46b3f13373f131f,0x7b3f1914141419a3,0xab3f129b3ffa8b3f,0x7573f24312bb3f10,0x20410aa3f202f920,0x3f3436673f3020f9,0xf8252ec0fba3f8d9,0xf92ec0f3ec0f57b3,0x27a03cd0f5cd0f23,0x20410202039773f,0xf7a203020ca3f202,0x82d873fd63f20cb3,0x3f593f2626239039,0xf9030202535c4de9,0x8b3f0252da3fcb0f,0xeb3fdb3f5cb0f039,0x73f09092d973f490,0x293f09c83f483f5e,0x683f5f73f3091fa5,0x5a0c3f09fb3f351,0x101414d71fea3f5a,0x232020202db3f050,0xf232104123261c3f,0x3f2707a73f25a2c3,0xffa3f2f93ffa2658,0x29eb3f2fa9b3fe71,0x3f24c3f3c3f04103,0x883f3059b73f305c,0x2940300b3f30393f,0x519429429d42f469,0x3f42932906c3f296,0x1912a14298c3f57c,0x9129140309c3f514,0x1e42f42912912912,0x5a530511a15a5129,0x15f42f1521652951,0xf5abac3f180f2915,0xc3fabcc3f29abbc3,0x295a5180f29ec3fd,0xd3f1d3f0d3f5fc3f,0x51ea161293290292,0x52f15151291cb503,0xf629629692915150,0x764645d3f4d3f3d3,0xf36461960296d3f2,0x9d3f6298d3f067d3,0xd3f0ad3f51fa1329,0xf1302912913cd3fb,0xf836935129129152,0x3f2943252780fdd3,0x2962780f43780fed,0xa10e3f510293fd3f,0x13252f1293212916,0x3f5dc1e3f0295129,0x9064e3f043e3f02e,0x4d1ac3fd4dd3d146,0xfd4d84d13d3fd4d5,0xd41e3fd4db4d1dd3,0x69469c53fb13f4c1,0x8e3f7e3f6e3f5e3f,0x7c1299e3f5c2d141,0x1352fa91f4515129,0x153019414514ae3f,0x2bc3f16be3f12916,0x419ce3f142e3f21,0x1414141452f40a03,0x42913de3f132dc3f,0x14ee3f31552fb91f,0x50f3ffe3f3191414,0x3f101f3f12910e94,0x4192f3f1406d3fec,0x1401652f403f3f50,0x50d2d7c3f74f3f0,0x64dfc3f25f3f0129,0xf07a752f0c91f7a0,0x5e3f020c13f7a6f3,0x5e4de2d580503041,0xf3f594d39d3f0d3f,0x52fe4dd91f529537,0xe3f548f3fd53f358,0x4d451544f3f3e4d6,0xf3f312935353035e,0x3a0f70f2d8c3f709,0x3436274d2d3f1d3f,0xe91fa9501041af3f,0x3f30d13f3952f093,0xf3f5295053f71f7e,0xc4d0505003d5390b,0x69cf3f050410f905,0xe3f505a52f05f91f,0xf3fdf3f405fe3f08,0x50f104f004fff3fe,0x4f404f304f204fd,0xda0d4b60f604f45,0x4fa04f7904f804fa,0x1d04f75a0fc04fb0,0x169705d1f04f7f4d,0x314f5a0f214f715d,0xd4c60f514f4414f,0x35d814f714f25d1a,0xc14f0969b14fa14f,0xf09e14fa0d46945d,0x4224f124f024ff14,0xfb0db0d4d60f324f,0x824f724f8624f524,0xdf4db24fa24f924f,0x4ff80fd24fc24f35,0x34f8f80f4f24fe2,0x334f234f55d1f80f,0xb0d4e60f434f469,0x34f805d0534f825d,0x46965d734f069046,0x34f80934fb0d804f,0xf4d34fc34fb34f0a,0x524fe14f904f4df0,0x4ff34fe34f69934f,0x4f344f244f144f04,0x44f544f45d15d144,0xd55d1844f744f696,5103756267365]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 54 [0x1426020d67142606,0x9423607142b93607,0x36087142360c9710,0x297491423607142,0x970b142360714236,0xe0d4253071423603,0x3059d71e0d253061,0x3071253059d61425,0x792560d0734d1425,0x88109425360d0814,0x5360d081425360d0,0xb1425360d0849142,0x3d81425360d03980,0x53023d7147925302,0x81479253040d8142,0x2501a7147925301a,0x81d9479253081479,0x92530814792530a9,0xd77147925077147,0x792ec30714792502,0x30814792b9530814,0x92530c9810947925,0x3081479253088147,0x9253029849147925,0x71479b0d25308147,0x792530814b0d2530,0x81b5d4253071b5d4,0x5305c7147925305c,0x71479253084d8142,0x792530814253084d,0x9c8da1425307da14,0x425309c714792530,0x3980b1479253081,0x1cd4253071479253,1417844961393]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1595 [0xfe13f48c2fdf3f4c,0x4f4b44f699a3fe53,0xe44fd44fdf0f4cc4,0x4f154f69054ff44f,0x4f554f454f354f25,0x94954f854f754f65,0x4fc54fb54fa54f46,0xb3d099ef3f4b69d5,0x13f997f54fe54f99,0x5e3f990aa3f990f,0x4f25d74064f7404b,0xa54f7d44fe34f062,0x690cad0d00bc0d09,0x4f564f6975d364f0,0x9d0d0c0d7764f66,0x9ff3fda0964f864f,0xff53f8c023f9c2fb,0xdb904d84a64fba3,0xfb64fda5b6e3fb9e,0x724ff14fa04f8c64,0xfd64f84f4d84a34f,0x4fe0db54fe44ff34,0x1df0d8764f664f56,0xfe0d11dca01d11d0,0xe0df0d0b8274f174,0xe0d574f474f374f8,0xd769874f774f85d8,0xf7470b974f8cc9c3,0x4f35dc74fb74fa74,0x75bf0d84bc0d74d7,0xf0b6995de74f0969,0xc909123f8c7c9004,0x44f044f870b67e3f,0x4ff0d8c0d09c54ff,0x9750f7284f184f08,0x39e3d0384f8750f0,0x684f40ca584f484f,0x11d01d3905d0784f,0x884f06904bd0d05b,0xc2f39104fca69a5d,0xca3f39063f0223fa,0x39ca08e3f390da3f,0x924f824f024fb04f,0xf39054f144fb34f0,0x84f11d01dd0d0d54,0x84fa84f284f184f0,0x84fe84fd84fc84fb,0x23f490949204f1bf,0x94f0969ea3f163f3,0x91b5c54d194f490,0x4fe24f490949c04f,0xf0915d294f4969c3,0xfa84f174f864f394,0x4f594f0921d69b84,0x894fa5d794f85d69,0xf994fd9d3d721d69,0x445db94f7472ba94,0xdd94fc94f75d0969,0xb6921df94fe94f95,0x3f423fd97d9304f2,0xf24f72b669fa3f26,0xf7154f244f69d34f,0x9d84fc84f274f964,0xbc2f4a404f6c21d6,0x8480a4f0698c523f,0x24f314f86c04ab4d,0x81a4f0455d840691,0x2a4f069e84f0374f,0x1d693a4f095d85d8,0x4f5a4f5984d031d3,0xd08a4f7a4f406b6a,0xaa4f9a4f75d05965,0xfda4fa5dca4fba4f,0x31d690b4ffa4fea4,0x623fcc2f59504f6b,0x4f596b0690b3f590,0x4f0690034f224f41,0x69f84f384f574f47,0x361b4f36219431d,0xf3580f3580f2b4f2,0x4f361944b4f303b4,0x6b4f3580f5b4f61b,0x4067b4f04060304,0xf4068b4f04067b4f,0x69abb4fab4f099b4,0xf3cb4f0099a6099a,0xb4feb4f643090db4,0xc4f252761949b4ff,0xb4f1c4f7b4f23280,0xc4f28d0f26b9280a,0x92394c4f3c4f2092,0xb4f01b4f239b5d20,0xf26c4f623923902b,0x5b4f2b4f09497c4,0x94909490a098b4f,0xa9a02328b5d26c4f,0x9259209282804a34,0x25905909c4f8c4f5,0xfb5dcc4fbc4fac4f,0xf35900a592096dc4,0x4f0c4f599a0593b4,0x46141092097c4f2c,0x2d541002f4515119,0x19402d5717194570,0xfec4f50105313501,0xc4fae3f5e2f409e3,0xf191d4f0d4f5757f,0x2d3d4f2d4f54ed2,0x195d4f54d4f19414,0x158d4f7d4f6d4f14,0x2719414141246a0d,0xad4f649d4f617171,0x52764bd4f652140d,0x1941414831f141d2,0xd4f17ed4fdd4f194,0xc1311e4f00e4f15f,0xf1542e4f10131312,0x4f714e4f514193e4,0xe4f14db10131015e,0xe4f194141804f456,0xf109e4f31018e4f7,0x141414c5d904fae4,0x15be4f1719419414,0xf79179de4f10ce4f,0xf4f1fe4f0161ee4,0x22dfc4f5c5dc52f4,0xfc5dc2d1f4f15141,0xf4f43f4fc5d4c2f4,0x7f4f6f4f795f4f54,0xaf4f9f4f5618f4f6,0x961cf4f790bf4f10,0xf4f464ef4f1df4f7,0x57507575719479f,0x92f4fbd4fbd4f479,0x105f1005f7575741,0xf53e0f305f5205f7,0xf605f3e0f505f405,0x32d27146102f7705,0x5f5805f764b4f4f7,0xd02b05fa05f75790,0x258bb0fa04f507d5,0x5f5154547e4fdd4f,0xbb0f45bb0fda58d0,0x354535e05f0a05f5,0x5f05f71415750545,0x2d276202f757015f,0xf115f760b5f4f74,0x315f1507e5d020ca,0x4f57450535051642,0x4fed4f25394f0fb0,0x15f54f0fca53958e,0xd0fc04f5415f2501,0x5f09154545095492,0x50b05f52d0f1b551,0x54579715f579615f,0x3a7674915f5815f0,0x5762b76f4f575757,0x520f302f7699c520,0x5faf4f74d4f99714,0xc15f57b15f537000,0xf99507e15f07d15f,0x5f040723f9970d52,0xe4f0402c07d04ff1,0xd05f151e05f03041,0xf519141f5d105f15,0x75013d15fc15f0e4,0x3bb3152f5df4d135,0x38b2f5d43f5d1815,0x5f507141025f3035,0x4f2520f402f75712,0x3706d205fbf4f75d,0x90f425f325f225f7,0xf3034306dc93db30,0xf3706df04f730525,0x306d090fde4f79e4,0xf13090f615f2415f,0x15734e4f54119315,0x225f5050305f1515,0x90eb625f0390325f,0x5d05043d10fb0401,0xf515f15151015390,0xfce4f5191410c405,0x5f016d579425fe15,0x1b25fa25f925f582,0x515150c53d13dd1d,0x90c15d497c14c25f,0x6d0a179149149154,0x5d5d5d0c4e25f0c2,0x35f7936d3a59c79e,0x5f0131235f135f00,0x6d795535f435f333,0xf4f5757570767451,0x16d575751d505f7c,0x79635f5d99e3f579,0x705457951d230f67,0xfd97916d50537350,0xf551d062f602f2a1,0x751d214f72b3f363,0x1dee4f79ae4f2e4f,0xf3a1f79715f57575,0x20d4f6c0f162f702,0x86c0f314f414152d,0x6c605f8141479282,0x7790205757586c0f,0x161d61d790137310,0x935f5835f7641414,0xc35f070b35f7a35f,0x35f7e35f010d35f1,0xf802f4a1f7961d5f,0xf62d31d4f2e0f262,0x41d0c4f592e0f414,0xe0f705f6b7941d0a,0x5f3461d790305592,0x3221f145f28b3004,0x45f030fb04245f30,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 56 [0xa4253069a1425307,0x501b7142501a1b79,0x8142b95301b87142,0x1bc98109425301b,0x814253081b814253,0x1b298491425301b,0xb1425301b814253,0x2d1a81425301b398,0x4253092d71425309,0xebd7142362d01a71,0xcc425301a8142530,0x3071e71cc4253071,0x142511d301a81425,0x5301a8142511d307,0xd77b14253077b142,0x425301a814253002,0xa8142530a91a81d9,0x425301a871425301,0x1a81425301a88109,0x425301a849142530,0x71425301a3980b1,0x530710f7143bd253,0xd07c1e1425307142,0x42550d071d942550,0x98109425350d0871,0x350d081425350d0c,0x25350d0298491425,0xa9814253083d714,0xd94250a971d94253,0x2d30771d94253081,0xd942b953081d9427,0x53088109d9253071,0x81d92530871d942,0x2dc53071d942dc53,0xab71d942530ab814,0x91d9425308142530,32522116278660]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1461 [0x645f3a545f5445f4,0x945f845f3a79571d,0xf4350b45f3a45f05,0xaf45fe45fd45fc45,0x255f155f71d055f3,0x4f64555f455f355f,0xf2564655f61964fb,0x49a4690404794755,0x55f3a955f5855f19,0x5f3a6c55f56b55fa,0x99065ff55fe55fd5,0xc45f445f702f05f7,0x857165f5855f7990,0x50345f835b9265f7,0x2b989d45f5fb5b93,0x8585195b9365f5b9,0x95465f87c9805f75,0xc9a90e45f545f87c,0x9850f7565f8955f7,0x5045f25390398b23,0x75665f3950f45f50,0x5495565f85392395,0xa7953a645f50145f,0x65f49765f5495493,0x8767d97958865f52,0x5f57d96971d50275,0xa845f3a8794a57a5,0x8587583a24a04a34,0xa65f965f5985985,0xfc65f5b65f759059,0x30795985e65f7d65,0xa755f59945f3a590,0x4199d4f146145853,0x12126416f0ff65f2,0x2313201194612ba,0x6402be3f1075f201,0x5f29d4fce3f463f4,0x61194275f26f0f17,0x1f575f475f375f64,0x990675f209646408,0xd106401902c775f0,0x6d4f2060725d0663,0x875f202375f6280f,0x1241286714f27a0f,0xf83a75f209975f26,0x5f326d4f8280f814,0xf7a0fc75f8bb30b7,0xfd75f2034362280,0xf34f75f30e75f37a,0x85f36431903db085,0xf2360971835d6301,0x85f62475f60237d4,0x612396a14f124202,0x4039485f385f209,0xeb4b3f02462f585f,0x2397d4f2b14f040,0x5f4909060603685f,0x646dad4f8d4f09f6,0x9009285f875f575f,0x4141094960914160,0x46d562f49385f209,0x5b3f563f823f4909,0x3f885f49785f090a,0xf8d4f0946dc14fbe,0x85f4909655f49ad4,0x9c85fb85f0aa85f9,0xe85fd85f0946d0a7,0x85f0090a4090a60a,0x5f1d963090095f3f,0x906364619679619,0x745d60a2673d10a6,0x5f23241910a60a12,0x985f1eb13131068,0x109295f262614141,0x14010131bb10395f,0x46101a85f01b75f3,0x95f1462595f495f1,0x95f795f414141096,0xa10c75f14197918,0x14e14f10a791b85f,0x95f995f161761414,0xda825b25242b95fa,0xf20d85f4c4f23262,0x642124795f286f14,0x95f209c95f2e70f2,0x56d209264141c4fd,0xe85f26202ca2025,0x95f895f2396024f2,0x5c09175f5090a5ff,0x99a090d75f091b09,0x941094960914160,0x823f0f7956d2f95f,0x23232020a02326c,0x21242823f0f124f2,0xf1a5f01020a20926,0x14a5f385f3a5f2a5,0xa5f5a5f764141416,0x20968a5f56d7a5f6,0xd0f7941d275f3f1d,0xf3975f0596b675f7,0xf762f0a0485fe75,0xf755f41d59224f7d,0xa5f4092090a5fc95,0xf503735050750199,0xf60632040ba5faa5,0xda5f040090640ca5,0x204ea5f30406aa5f,0xa5f04aa09a5f4030,0xb5f2b5f1b5f0b5ff,0x804b5f87b025b93,0xc905b5f7303030b9,0xa5f5009549070807,0x70490496b5f090a,0x9b5f7d978b5f7b5f,0x69da5f07d9070d96,0x61194307fa5f0707,0xb23f4de3f30923f3,0xbb5f2ab5f34ee3f3,0xd10480804193441f,0xb5f03040414140b0,0x303040304db5f3c,0x41404524f1030203,0x5ffb5feb5f191419,0xf122c5fe91c5f10c,0x1e93124c5f1043c5,0x41934343405c5fe9,0x5f28c5f7c5f6c5f3,0xac5f37f0f37f0f9c,0xb204b2020410624f,0x24f8302020bc5f29,0x437b32dd4f87c0f7,0xf37c0f960feb5f83,0x5f960f239b3627c0,0x10dc5f343960f2cc,0x20824f20ec5f204,0x3902402020230ca2,0x1f3900d5ffc5f230,0xb5f29b862f902f5a,0xb924ffe3f39082da,0x39fb5f0239ed4f29,0x1d5f262626c5f9b0,0xd5f66d203d5f2d5f,0x4146e0fa24f6d5f5,0x7c5f26e0fcb5f271,0x7d5f28b29b236e0f,0x9d5f2098d5f23230,0x23fad5f646962f99,0xc6b24f0f3f99092c,0xf7cb5f27fd4f6472,0x20bd5f60646090c5,0x14dd5f209cd5f636,0x4fed5f206239b204,0xf239db5f23918bc2,0xf252fd5f3238b8c5,0xb241e5f53923f0e5,0x5050230238b3905e,0xf6a1f3903e5f2e5f,0x3fec2f28ba62fa02,0x20e4f52d24f8b5d2,0x1c5f5db5f239295f,0x5e5f4e5f5328b539,0x62fb02f7a1f6e5f2,0x14192d5bb5f8c0fb,0x40490498c0fe24f4,0x8c0f1b9c5f09141,0x5f092d5f1d5fcc5f,0x5ffd5f5095cd5f8d,0x5fe920204902024e,0x5ed5f3518e5f097e,0x2321041230913e5f,0xe9ae5f2323269e5f,0x2c5f0275f0ff24f2,0x63d5f25f0f2b27e9,62579402226]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 52 [0x253071d942530398,0x71d942530fa81c14,0x69d25307142530fa,0x5307142c8d530714,0x4250a981d754d142,0x1d8142b953081d81,0x253081d814253088,0x14253081d2984914,0xda9814253081d398,0x253052d714253052,0xa98142379d0a9714,0xd2530714d0d2530,0x71425371d0a9814d,0x14253071425371d0,0xa98142530eb7f1d,0x7714250a97714253,0x530a9814250a920d,0x81092530a9710942,0x30a987142530a9c9,0x9849142530a98125,0x2530db8142530a92,0x8a8142530db7714,0x871427a307714253,0x94253087142b9530,0x887142530c98710,0x8742530297714253,0x25a530771425a530,0x2d8da7142530814,0x1425309987142530,0xa253081425309977,0x308146a253077146,0x142530eb81c71425,0x30ca77142530ca87,5157]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1668 [0x5f2ce5fbe5f04103,0xb3030034f3aa30de,0x1306e5f3dd5f0306,0x6d0e93181276d55d,0xf362e966d376d437,0xfe5f2104143e9ee5,0x359ec234f303ed5f,0x5f3ec30ac5f35910,0xf5f300e5f9d5f5d,0xc0e92f5f1f5fde3f,0x5f5f5f4f5f63f5fe,0x9303e97f5f3e5f6f,0xfecc62fc02f8a1f5,0x334fece9e23f3fc2,0xfe9030395f3e4f59,0x6d5f0dc5f30ec5c5,0xf5f8f5f5324303e9,0xf5faf5f502023029,0x5f602364cf5f250b,0xf5f209ef5f6320df,0x6f006faa030404f,0x6f306faf5f206f61,0xf04aa3aa30506f40,0xc5f2990401903ea5,0x20bc5f202020990e,0xf54903239023909b,0xae949ef5f09498f5,0x606f0949af5f549a,0x6f706f0202049049,0xa06f242906f30280,0xa269f5f2d9492d96,0x59e930270d9006fa,0x90d06f2c06fb06f0,0x403590ff5fcf5f5,0x1ba1040808041934,0xba611940808010ba,0xba046ba033f1e06f,0xf3f40401f3f1f06f,0x6f0116f30016f432,0x401904416f316f21,0x16f0404616f516f0,0x108068516f0fb857,0xd62fb907b8080848,0x804033f54816f5fb,0x5f4e4f58fb534f85,0x8bb8453548595f49,0xfb0b16fa16f916f,0x6fc16f5038350508,0x8616f068fb820d1,0x6080807b80808141,0x2026e62fc9e16f24,0x64636c96db743f3f,0xf85e4f634f60f16f,0x4a009126f0609026,86681793716090415,0xf6e4f8734f1f3f04,0x326f0403226f0695,0xe9426f05906c16f,0x6f6626f526f04019,0xd0591591083d1072,0x419186d015915965,0x69226f026f916f0,0x14140934f1691031,0x26fa26f926f04140,0x6f04d26f10c26f1b,0x172f069a16f04c01,0xff26fe26f0104141,0x36f0236f1136f036,0x4b16f04190404043,0xf850da05b03436f0,0x3030430838305b5,0x716f7b3116f8372d,0x636f536f8680860,0xf7b272fb986d326f,0xf4f3fb90233f32d2,0x34795f7e4f87ba34,0xb0436ff26f926f84,0xf8936f836f0736f7,0x307b30834b5fa36,0x403083070800b06,0x26f609b216f07b04,0xf393d2f0372f3901,0x5f8e4f39b34f0333,0xb05c0e90316f5089,0x6f090c16f5009501,0xc34f41410472fb3,0xd81d836f01414049,0x41410602d36f0581,0xf281df36fe36f041,0x572f07502b060416,0x6f036fa26f07d34f,0xa1ba11942a181d93,0x2d141d02f401ba0b,0xf2a19141414b44fa,0x346f246f1146f046,0x6fba6119a2d4446f,0x13ba016ba433f154,0x646f1f4f42a40ba3,0x912a946f846f746f,0x46fb46fa46f14192,0x4a2d1672f9a1f40c,0xf3b191414141c44f,0x56ff46f1e46fd46,0x6f3f4f4450f4156f,0xf356f256f19469e2,0x56f656f69556f456,0x6fa56f956f1856f7,0xe56fd56f69c56fb5,0x66f166f066ff56f1,0x40772fe02faa1f42,0xf0e34fd2d646f991,0xf4f0404366f01d44,0xa904b256f07855f4,0xf666f566f0466f10,0x66fd5d2866f07766,0xfba1f7b66fa66f09,0x3f663f96d872ff02,0x4fe2d746fb91417b,0xfeb5f05e44f96df3,0xf141c66f4f26f926,0xf66f40808e66fd66,0x766f96dda356f96d,0xf276f2176f8991d0,0xa9576f476f525376,0x776f0676f308991d,0x6f976f876f89286d,0x76f312c76fb76fa7,0x41418f76f3e76f1d,0x104286f186f1086f,0x86f386f3a98991d0,0x86f686f312586f14,0x72f012fca1f886f7,0x44ff2d2846f7e0f9,0xf5f4f7e0ff44f090,0xf0b456f097070955,0x607a9986f91d07e0,0xfc86fb86fe5da86f,0xf302f86fe86f0d86,0xf089040101407096,0x396f0296f1069196,0xa72f112fda1f496f,0x144f03d2946f8b3f,0x6f039fb5f05054f0,0x96f596f986f0ca55,0x73966d796f052526,0x4a96f996f7896fd9,0x96f4c96fb96f7697,0x1fd9471de96f79cd,0x97990fb72f212fea,0x46f9b3f763f633fd,0x54f990f244fd46f0,0x5ffa5fa55f6f4f71,0x990f69036fa26f2c,0x96f176f866f7656f,0xf9cd96ff96f696f5,0xf3a6f2a6f1a6f0a6,0xffa1f6a6f5a6f4a6,0x14141eb0fc72f312,0xf09344fe46f2146f,0xf1b55f49aeb0f254,0xf0b5fb55f8f4f7f4,0x56feb0f097097136,0xf8a6f7a6f01856f7,0xaba6faa6f386f9a6,0xa86f276fa6d3a479,0xf1da6ff96f9a79a7,0x6f2fa6fa6d612ea6,0xb6f646d72fd20f0b,0x79a444f69a2733f1,0x369ab26f27be4f64,0x76f69a3b6f062b6f,0x1511b5f5354f19a3,0x79191410c956f10a,0xd15ea6f1da6fd96f,0xf105b6f4b6f13a36,0x179498b6f7b6f6b6,0x9a1411917916ee4f,0x791b85f0a109b6f1,0x1092b5fc55f454f1,0xb6fab6f16176a56f,73247351907333883,0xd3a4eb6ff76fdb6f,0xe72f412f0b1f9aa6,0x544ff46f5246f1ac,0xb5f19f4f51554fac,0xb56fac5ab3a236f3,0x6f3ac86f476fc56f,0x6f36d15a6d2a6f0a,0x6f0c6ffb6fbb6fab,0x5ab433f5ab2c6f1c,0x7936d5acab3a3c6f,0x3a05c6f3534c6f05,0x12f1b1fab3a4155f,0x833f5d2f5acf72f5,0xab644facab3f863f,0xfaba95f995fce4f5,0x5966fac3ac26f3c5,0x6f3ad86fb86f576f,0x40082f612f2b1f1a,0x44f056fdc346f101,0xaad55fdf4f654f07,0x6fe56fd56f0dc010,0x6f3a6fe86f7c6f6c,0xaafb6fcb6f4b6ffa,0x2f0182fdc08c6f10,0xf9c6f040933fdc6d,0x95ffe4fdc844fbb3,0x6ac6f4c5f040690b,0x10e55f754f1f86f0,0x1914176df56f1010,0x124a6fe9796f676f,0x6f10cc6fbc6f0c6f,0x5c5f1e981aa3128c,0x6fdc6f040190e910,0x31226f0d6ffc6fec,0x66f10f55f854f1,0xc6f10b6f5a6f776f,0xbc0aa14101d6f101,0x3d6ff76f2d6f386f,0x282f712f3b1f0aa1,0x944f156f2446f1bc,0x10065fef4f954fbc,0xf166fbc0808336f0,0xa6faa096fa66f266,0x3120aa2c6f5b6f26,0x6f3bc0aa381d6f10,0xf8bca44f83aa364d,0x6f3bcaad26f320f4,43702]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 52 [0x1e5307143cd25307,0x7102e425307142f,0x953020d81412e253,0x1094253020d8142b,0x20d8142530c920d8,0xb9530a2d81425308,0x308142530a2d7142,0x46c25307146c2b95,0x97142b9530810f81,0x2b95308714b9530c,0x46d751d14253071,0x10942b9530814253,0xb953071092b95307,0x749142b953081094,0x95302974914b9530,0xd0814253055d714b,0x2530bb8109425393,0x307142530bb71094,0x92530c971094270d,0x3087109425308810,0x4910942530810945,0x2530710942530298,0x109425303980b109,0x4253071092530397,0x710942530ba8c5d1,0x253032d7142530ba,0x30714255b30c9814,0x25349d0c9814255b,0x3077c142530c9814,0x14253081e77c1425,0x308c971425308c98,0xc98145308c97125,0x2530c93984914253,354399485265940]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1393 [0x77956d6f75d6f574,0x4196464790537350,0x4340a7d6f60a0636,0x99d6f368d6f31940,0xbd6f06ad6f04e93e,0xf99070704cd6f799,0x70707074dd6f7a54,0x387d6f285d6f5b90,0x9ed6f8b9384bd6f8,0x8b9436f85b54fb98,0x898087198b90fd6f,0xd6f7c93740e6f7c9,0x87c91e6f7c9a9866,0x3907087c54fc9a9,0xf039025390392e6f,0xf3908390390398d6,0x2f27070390395d54,0x1e54f06202023081,0xe6f141023e6f0699,0x7a07a341099912f4,0xa67a05f3f15e6f20,0xb0ff54f16f3f7a07,0xb0f1991020199124,0x707e6f3e6f6e6f24,0x7812f271990a12f,0x78e6f04764b7067,0x12c382fb12f5b1f1,0x4912f1419e6f7199,0x2c064f9919901990,0x6f7366f107106767,0x141672cae6f471dd,0xe6f0ce6fbe6f7473,0x66f10474107de6f8,0x99072c0990ee6f74,0xd030340307070670,0xf50d620d270604c0,0xf06078e6fd0d03e6,0x582f0d12f3c0f6b1,0xf3f040a33f3c0f09,0x165f905f09364f5,0x306906fe6f04466f,0xa9041f6f0f6f040,0x60775d093d623d27,0x5f28be6f0564f20,0x4b202f6f2702028a,0x2f270090303f6f26,0x64f656e6f782f6f1,0x7766f4f6f57ce6f6,0xf7f6f6f6f65f6f09,0x30308764f0350fe6,0x97e6f50090308f6f,0x964d209b33f4c0f0,0x5fb05f0949de6f00,0x905a9090097d5d26,0x22f4c0f7b1f2060,0x9f6f4c0f09882f0,0x90bf6faf6f09864f,0x122f27060606960a,0x343866f964f982f0,0x3030341a90f4222f,0x8f3f8f2f322f7f3f,0x9153152a90fa64f1,0x85b8da8352a90f1b,0x80cf6f8bb87b8325,0x937193c66fb93835,0x3f70fdf6f3f70f33,0x37b852da85b8ef6f,0x6f383583d76f8048,0x7f34f6fbbff6f8d6,0x3d40f107f3d40f00,0x3307f13222f1207f,0x4801fb8414407fbb,0x76f1507f80108301,0x31bba82f1313108e,0xf18bbd64fb913131,0x66f18381365f8d05,0x7f32f6fbb1fd6f8e,0xf3707f607fd40f00,0x36f3252907fda807,0x3da5f66f8ff6f347,0x1f23ca5f6f3da19,0x3a01fa07f3a01f5a,0xd07f3436c07fb07f,0xf63630991d8f0d6,0x252001d560802573,0x2030ca20007f2390,0x3080311d0304306,0xfcc5f3d0f174f503,0xe07f58607f549836,0x90505053d0f1b509,0x7f589352f07f5050,0x326206825208901,0x7f57936f26274f5,0x83525062b27176f7,0xf38982528f0f374f,0x3893605038f0f117,0x89508217f0389389,0x474f3a930317f20,0x306b30807f35903,0x517f417f594d0303,0x817f86d717f617f0,0x7f6a17f917f08956,0xb1f3d17fa9c17fb1,0xf5b82fc80f422f9,0xfc95f52c4f574fc8,0x7fc80f89107fdf6,0x98252fc85d83890a,0x93fc43fce17f3438,0x95ccd76f58389308,0x6f3cc774f5038908,0xf5876f207fef6fa3,0x5035cc50b07f5c70,0xf17f537f3f535389,0x6f227f127f54027f,0xfab1f303089cc4e7,0xc353535c82fcc522,0x30d95f53c4f874fc,0x7f89030cc976f890,0x1b6d622f3430301,0xb6dcb1f9f3f30343,0x974f1af3f361d82f,0xd1c91c931c912b6d,0x9c0f427f2327f3b6,0xb0f527fc07f37c93,0x860b086f8a74f731,0xb1f11b0f7370486f,0x9622f14627f722fd,0xb31313131dbe82fc,0x8386767c74fb74fd,0x4727f11e6f7186f1,0x70130701474167db,0x7db01827f7586f10,0x7f7a27f927fc07f3,0x73db7c27f31b0fb2,0x7f87c98a0fd27f36,0x737286f8d74f70e2,0x9d27f527f38a0f,0x9486f760930d07f3,0xf822feb1f30a9600,0xa9c33f309f82f380,0xf9f3f037f3f27f09,0x65f015f09e74f380,0x86f137f409a90304,0x380f337f09237f5,0xa96a9437f0d07f3,0xa9364537f3a93a93,0xf6f2a906a9895d63,0x7020202039927f3,0x202115f80084f202,0x327f7f6f637f6030,0x70307025437fa27f,0x184f65092f6922f2,0x6737f09986f7565f,0x3284f03038f6f03,0x949b27f09427f509,0x974d209609009500,0x9737f009e5d760,0xf07837f038930202,0x59c27f3a9a37f937,0x203030384f308930,0x5f90205252020210,137980563232]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 54 [0x1d3088142530f6d7,0x8142561d30714256,0x2530714253910f08,0x8814253080d79b14,0x9145308749142530,0x829714253082984,0x3970b12530871453,0x14253007d8125308,0x30d814253007d749,0x25399d0849142530,0x8da4914253084914,0x303c84914253089d,0x71425303c7491425,0x2c25308494253029,0x308142c253074914,0x53080d8c5d491425,0x914253012d849142,0x5d29814253012d74,0x4253095d71425309,0x3071425e2d302981,0x53e1e02981425e2d,0x7113d42530298142,0x2530298113d42530,0x1e714fc2530714fc,0x4253019d71425309,0x63d714256d53071,0x80b4253039714253,0x530ac7142530ac39,0x714253a30398142,0x5374d039814253a3,0x9714692530398142,0x4692530714695303,0x9530398146953061,0x714895303971428,92487827383814483]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := stepQ (nl := 1595) (nx := stop_x_7) (decH stop_P_8 1482 [0x1039a22fb37f1410,0xf3fc37f50f903f94,0x584f1f909e2ff90b,0xf1391020152fb0f,0x4f020203902052fb,0x10209b20ca020268,0x2f14d37fb22f0c1f,0x101202eb192f39a2,0x5f39315f12eb784f,0xb4e37f1391020166,0x42410418b23142e,0xeb0047ff37f296f1,0x3902020eb20147f2,0xf21c1f02023909b2,0x4cf3f02292f0c22,0x196f0252884fbf3f,0x40603247f04296f,0xe1d08904447f347f,0xb5da5d05a3d033d5,0xf05049147f5056d5,0x84f5695035069247,0x1d5ff95f56c4f0a,0xd5737f050547f539,0x53c1f690747f50a1,0xf05db3f492f0e22f,0x947f5847f2d5fb84,0x5252892a1da47f0,0x520c84f520702562,0x89089a1d06596f02,0xf24c1fa1d0605252,0xd84feb3f592f0f22,0xf25c1f03696f3d5f,0x84fc4d05692f0032,0x47f0690666d0252e,0xf56c1f08906c47fb,0x4ff84f05792f0132,0x9509509500a5f57c,0xd34d095a55a50950,0x4d109509509509c6,0x49232fd47f1415a3,0xa0531350145eac6d,0x6d094f1ea213f5ae,0xc6dea1491491509c,0x49e47f5ea509509,89879528609060105,0x944d194f5a34d55a,0x57f59f6f620f5154,0x90257f0949157f0,0x9357f5490949090a,0x4f57457f8847f094,0x6d091357f5490c29,0xf3a5af6f0c1b50c2,0x7f757f50657f5557,0x9549715f9c957f85,0x4979645f50a57f57,0xc57f5bf6f49b57f5,0xb095c09d57f50958,0xd094090e57f091,0x26d510900d091491,0xf57f947fb57f0949,0xf149232f167f067f,0x4367f00d7926d267,0x7f313467f014090a,0x49100d892f10a056,0x394f10a491491091,0x765f49515f10900d,0x7f0900d0a1491491,0x7696167f0a547fe0,0x2721d65260d630d2,0x1d6167f099c5781d,0x9667f500950969a,0x9767f009057f4a0f,0xc57f557f09706f04,0x7f50309009050090,0x32f4a0f8c1f09086,0xd33f4a0f09a92f04,0x15f09594f967f040,0x806f04a67f0865f8,0xfc694f5f07f03069,0x5fcb67f549f57f58,0x9352867f5050fc1b,0x5049c67f50017f50,0xf0794f535247f089,0xd67f5050067f5457,0x949f67f09e67f509,0x209b1d0900950690,0x6f7b5fb1d09157f,0x909a47f009657f89,0x77f3d67f0903520a,0x94f83a930a9b1d40,0x98b5f32915f8b1d8,0x26242a9747f3b1da,0x994f526752526516,0x177f1416525896f6,0x2011a29290f4532f,0xf11acb6cb1a02313,0x1a12d9152290fa94,0x7575745651a2290f,0x699c52062b7996f5,0x4277f632fac1f157,0x15d6db92fd9532f1,0x6767d6db94f16515,0x9d6d4377f1791717,0xd790137310701457,0x586d9795795757d6,0x7a96f576971d5027,0x26c94f5060682525,0x27b96f477f57e36f,0xfd94f8352506262b,0x77f34f36f3252980,0x360980f43980f895,0x320525289305089,0x2c96f02020e94f56,0x92f0732f2bc1f050,0x94f2c3f677f0402c,0x39e5f04777f0252f,0x3030303030306060,0xf0303014a120a4f0,0x6977f0401903877,0x81a4f031310d92f1,0xf0832f27117f0181,0x7f2a4f0a77f64e92,0x7f030606906064b7,0xf2cc1f0304d77fc7,0x523a4f02f92f0932,0x30261d831d03402,0x77fe77f059106a03,0xf287f59187f087ff,0x43f387f9d2f0a32,0x1417f5a4f06a487f,0x141059b32f587f14,0x7f143f1787f687f6,0xf1fa6a06afa29688,0x301591595b0f6a4,0x47f0517f305b0ffa,0xf987f05901590fab,0xffc1fc87fb87fa87,0xa2fa32f3d87fc32,0xf87f06be87f7a4f0,0x617f4a5f097fc35f,0xf14197fd32f0d1f1,0x1591e6d1a2f59b32,0xa4fe6d0e90159059,0xf1e9059101591598,0x35f16397fe6d4297,0xe959e96597f497fd,0x837f717f217f0e6d,0x590e959059e9c47f,0x90897f7797f697f0,0x17f0590a97f997f5,0xd697f987f0e77f58,0x2f2a2f06f6d07df6,0x43fd97f243f1cad,0x65f835fac4f09a4f,0xe97fc35f595a5fb,0x87ff77f01c089089,0xc1d1f0a907d797fa,0x1cf97f3a2f0e32f1,0xa7f1a7faa4f00a7f,0x2d1f0894a7f3a7f2,0xd2f54a2f10df32f5,0x45a7f51c343f51cb,0xf10d3c3f504143f5,0x935f5cc4fbc4fba4,0x6a7f7a5f6a5fc65f,0x8a7f7a7f4d35f54,0x95010d89b06fbe5f,0x937f890a37f937f8,0x10d042f1c3d1f893,0xc0aa7f1c9a7f5a2f,0x7fca4f10d894c3f1,0xf0ea7fda7fca7fba,0x7f8910d89c06fce5,0xd07b87f0087f20a3,0xf6a2f07df6d089f6,0x43fcd2ffa7f3c9d2,0x4a5f0b7f590da4f4,0x8a5fd65fa35fdc4f,0xa17f917f089917f0,0xd897fc87f187f03c,90902969162172679,0xf02b7f3c1b7f7a2f,0xf5b7f4b7f3b7fea4,0x2f6242f27a17f6b7,0x6543f23c7b7f648a,0x5f648b7ffa4f6a92,0x6a936a9020e65fb3,0xc5d1fa90b17f317f,0x3c69a2f390f342f3,0x90fa95c3f3c09b7f,0xf0bb7fab7f60b4f3,0xfa9390fa9d06fde5,186118935]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 430 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[1,0,5,7,22,39,73,34,54,107,108,109,110,91,92,40],[28,97,26,32,24,434,486,123,571,572,36,643,644,84,722,723],[737,738,739,781,102,801,33,104]]
def stop_d_9 : List (List Nat) := decS stop_W 27 [0x2530597142530f97,0x5303b71423019614,0xcb71425300a7142,0x971425304a714253,0x71423606142530e,0x479253071425360d,0x5301a71425301b71,0x3071425350d07142,0x14253081d71d9425,0x1425307142530a97,0x9530714253020d77,0xc97109425307142b,0x714253087142530,0x1425302974914253,0x25303970b1425307,20]
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := stepQ (nl := 430) (nx := stop_x_8) (decH stop_P_9 1178 [0x81f281f181f08060,0xf681f04581f481f3,0xfa81f981f881f781,0xf130fd81fc81fb81,0x191f091ff81fe81,0x491f391f291f0608,0x1f791f691f04591f,0x1fb91fa91f991f89,0x1f440fe91fd91fc9,0x682a1f1a1f0a1ff9,0x1f04a1f791f73a1f,0x1f8a1f7a1f6a1f5a,0x1fba1faa1fe20f9a,0x1ffa1fea1fda1fca,0x1f3b1f0c971b1f0b,0x1f30e90f0291f34b,0x1f8b1f7b1f6b1f5b,0x3cb1fbb1f4ab1f9b,0xeb1f0c97d30fdb1f,0xf0c1f03fb1f0e90f,0x3e90fd30f2c1f1c1,0xd30f5c1f4c1f3c1f,0x8c1f0c977c1f6c1f,0xf90f391fac1f9c1f,0xc1fdc1fcc1fbc1f0,0xd1f1d1f0d1ffc1fe,0xd1f4d1f3d1fc20f2,0xd1f07d1fc976d1f5,0x1fad1f9d1f0f90f8,0xfc20fdd1fcd1fbd,0x1f0e1ffd1fed1ff9,0x1f3e1f2e1fc20f1e,0x7e1f207d925e1f4e,0x25b1f10a0f0491f1,0x109e1f2cc1f18e1f,0x1fd974be1fae1f14,0xee1f00a0fde1f0ce,0xa0f100f1f12fe1f,0xf3f1f2f1f11f1f21,0x6f1f5f1f07d924f1,0xf8b1f21a0f0591f2,0xf9f1f0d1f8f1f7f1,0xf2cf1fbf1f420af1,0xfef1f0d97830fdf1,0x2f2002fff1f01a0,0x2f1a0f830f202f01,0xf602f502f402f230,0x902f2802f702f830,0x1fb02fa02f210f04,0x10fdb1fc02fe9069,0x2f6d1fe02fd02f2,0x12f112fbe1f012ff,0xe9681f7312fdf1f2,0x405ce1f7d1f74a1f,0x612f512f0e9412f0,0xf912fe95812f712f,0x12f65c12fb12fa12,0x1fde1f8d1feb1f0d,0xfe12f068412f04ef,0xf222f122f022ff12,0x622f522f4422f322,0xa22f922f822f722f,0xd22f0090c22fb22f,0x132f032ff22fe22f,0xf432f332f3232f04,0x732f632f930f532,0x1f195a1f891f781f,0xf932f832f9d1f0fb,0xfff1fee1f391fa32,0xf019e12f512f0b10,0x2f00a09f90af9232,0x2f042ff32fe32fd3,0x196242f19b10f14,0x642f542f442f342f,0x942f842f742fb10f,0xd42fc42fb42fa42f,0x152f052ff42fe42f,0x552f452f352f252f,0x852f752f0190652f,0x2fb52f05a52f952f,0x2ff52fe52fd52fc5,0x2f262f162fa20f06,0x562f0291f3462f36,0x762f09190af9662f,0xfa62f962f862f306,0xe62f4d62fc62fb62,0x6a1f01a072f3f62f,0x2ffe1fad1f0309,0xf9009f12f612f01a,0x2f272f172fb52f0a,0xf572f472f3091a37,0x2f0872f772f1a672,0xf04b72f029a72f97,0xf72fe72f1d72fc72,0x91f881f0182f082f,0xbd1f20c1f397a1f9,0x2f0690591f20282f,0x72fd32f039022f71,0x3a292a3a2ac72f1,0xf396682f3969582f,0xa82f982f882f2782,0xb62fc42fc82fb82f,0x2ff82f69e82fd82f,0x92f269192f269009,0xf592f04492f392f2,0x892f04792f039692,0x92f530fa92f2992f,0x491f1d92f2c92fb,0x29393a2af92fe92f,0x2f1a2f862f160a2f,0x104a2f3a2f052f2a,0x8a1f046a2f5a2f14,0x2f01cd1f01c1f29,0x2f029122f812f011,0x2f892f3a2a272fe3,0x2f12919a2f8a2f7a,0x2fda2fca2fba2faa,0xfa91f981f0fa2fea,0x1fdd1f02c1f4a9a1,0x1b2f0b2f5202f0f,0x2f4a222f691f2b2f,0xfc52f042ff32f032,0xf7a2f582fd72f372,0xf4a63b2f4a4058a2,0x57b2f6b2f5b2f4b2,0xbb2fab2f9b2f8b2f,0xdb2f072fcb2f252f,0x1c2f0c2ffb2feb2f,0x3c2f6a2f2c2f292f,0xc2f6c2f5c2f04c2f,0xf142f422f058c2f7,0xc2fac2f9c2f049a2,0xb91f79a81f5cc2fb,0xc2f795b1f1aa1f89,0xf791ed1f793ec2fd,0x522f89912f791302,0xf31d2f0d2ffc2f01,0x782f1d52f342f862,0xa3899c2f4b2f992f,0xf4d2f141596a1495,0x8d2f7d2f6d2f45d2,0xf3ad2f9d2f6a15a3,0x1f8c91f2b81f1bd2,0xf1f1ffd1f23c1fba,0x9900d1f20cd2f402,0x2f332f622f8a12f2,0xf2e72f472fe52f44,0xdd2fba2faa2f882,0x99fd2fed2f0c42f2,0xf860e2f8ac2f5b2f,0x8a7a28d2f7d2f6d2,0x2f4e2f999a598a9a,0x2f6e2f2997a4925e,0xe2f9e2f2998e2f7e,0xf20208b1f24be2fa,0x62f2ee2fde2f0ce2,0x7a2895a3490fe2fb,0x2f2f21f2f0f2f428,0xa1f49d91f2c81fa9,0x49b12f2a90e1f23c,0x72ff52f542f3722f,0xbc2f6b2fa9ca2f2f,0x4f2f3f2f7a25a349,0x2f2a936f2fa95f2f,0xf2f8f2fb9cc1f17f,0x52f1bf2faf2f019,0x96a189a8a590cf2f,0x81f4ef2fdf2f1418,0xc1fda1f59e91fb9d,0x2fb92f1f11e1fb94,0xf59c12fb91602f50,0xf062f642f432f822,0xa92fa82f982f1572,0xa159cc2f7b2fda2f,0xf2f4f2f3f2f9a8a6,0x3f103f003fff2f5,0x10fe81f403f303f2,0xc1fea1f840ff91ff,0x2f3f1f2e1ff10f5,0x3ff10f603f503f57,0x2f922f840f6d1f70,0x2f672f162f742f53,0xf5ea2fb92ff82f08,0xa03f252f903f0803,0x9d2f840fc03fb03f,0xff2f6f2f4e2fad2f,0xff03fe03faa5003f,0xfef2f113f9e2f013,0xfdb1f3aa313f213,0x613f03513f413f92,0xba0813f072f3713f,0x2fa13f913f5d2f34,0x81faa5c13fb13f2f,0x3fa1fba0a1f920ff,0x802f4f1f3e1f920f,0x262f842f3a22fba5,0xfa2fc92f092f182f,0x5e2fbd2f3ba8b2f5,0x2091faa5203f103f,0x6c1f0b1f760f1a1f,0xf1f20d13f254e1f2,0x2f632fb22f760f0d,94893862928396117,0x1760fe13f10292f2,0xf13f15303f16e2f2,0xa5023f12f2f9e2f2,0x3f223fdabe1f1cac,0xa2f1523f423f0132,0x23f5d2f1ea0623f6,0xf2fa23f923f823f7,0x23fd23fc23fb23fe,0xea2a1fda191fca5e,0xa15e1fda7c1f1b1f,0x732fc22fea5902fd,0x92f1872f462f652f,0xe2f7e2f1ea5d92f1,0xca5403f7f2f8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 27 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[34,148,39,385,386,387,388,389,390]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [21123846]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := stepQ (nl := 27) (nx := stop_x_9) (decH stop_P_10 36 [0xf02781f870651403,0xb81fa81f981f1881,0xf81fe81fd81fc81f,0x91f291f2191f091f,0x1f691f591f491f13,0xfa91f991f891f279,2961]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 18410996750100889838
def wit : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.and, [6,2]⟩, ⟨.or, [1,5]⟩, ⟨.or, [0,8]⟩, ⟨.or, [3,4]⟩, ⟨.not, [10]⟩, ⟨.or, [7,11]⟩, ⟨.and, [3,5]⟩, ⟨.or, [12,13]⟩, ⟨.not, [8]⟩, ⟨.and, [4,15]⟩, ⟨.or, [16,14]⟩, ⟨.and, [17,9]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 25) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130719__k13

theorem PEqualNP.Outside.V_meta_130719__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410996750100889838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410996750100889838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130719__k13.upper, PEqualNP.Outside.V_meta_130719__k13.lower⟩
