import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130101__k13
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
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 434041037028460038
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (15,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(15,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,16,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)
def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (240,3,[0,1],false) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(240,3,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_3 : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := decS s2_W 1 [8451]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)
def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)
def s4_T : Nat := 503847896420845310
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_1 : SliceProp true s4_R s4_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_2 : SliceProp true s4_R s4_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
theorem s4_s_3 : SliceProp true s4_R s4_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(65280,4,[0,1,2],false),(3855,4,[0,1,3],false),(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [268632096]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s4_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s4_P_4 : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := decS s4_W 1 [3293445]
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_4 1 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[2,3,0,4,1]]
def s4_d_5 : List (List Nat) := decS s4_W 1 [205060]
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decH s4_P_5 7 [16843826]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)
def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)
def s6_T : Nat := 10067950591721114552
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
theorem s6_s_1 : SliceProp true s6_R s6_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
theorem s6_s_2 : SliceProp true s6_R s6_T (4369,3,[2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(3855,3,[0,3,1],false),(61680,3,[3,1,0],true),(4369,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,7,8,9,11,15],[0,1,2,6,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,128,256,512,2048,32768]
def s6_QM : List Nat := [1,2,4,64,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P_5 : List (List Nat) := [[0,1,2]]
def s6_d_5 : List (List Nat) := decS s6_W 1 [205060]
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_5 5 [65794]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)
def s7_T : Nat := 2013139751509433328
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (34952,3,[2,3],false) := mkSlice (w := 3) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,4,[2,3,0],false),(65280,3,[2,1,0],true),(34952,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [0x210100010020000]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s7_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa00,0xf000f000f000f000,0xf000f000f000f00]]
def s7_P_4 : List (List Nat) := [[1,3,2]]
def s7_d_4 : List (List Nat) := decS s7_W 3 [0x1036521503521044,2]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_4 4 [8208]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[1,4,0,5,2,6]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [135220]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decH s7_P_5 7 [88277520]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)
def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(52428,3,[0,2,3],false),(43690,3,[1,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [16]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := decS s8_W 2 [69612929604]
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[0,2,1,3]]
def s8_d_4 : List (List Nat) := decS s8_W 1 [66100]
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decH s8_P_4 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)
def s9_T : Nat := 1736164148113840152
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16]
def s9_QM : List Nat := [1,2,4,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8],[0x3232323232323232,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc]]
def s9_P_2 : List (List Nat) := []
def s9_d_2 : List (List Nat) := decS s9_W 15 [0x1319213092130433,0x5930491323913292,0x2653017930691301,0x302a930299308923,410190521]
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_2 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 15 = s9_d_2.length := by decide +kernel
def s9_P_3 : List (List Nat) := [[9,14,0,1,2,3,4,5,6]]
def s9_d_3 : List (List Nat) := decS s9_W 12 [0x21c940421402134,0x214021e94021d94,0xa140216402154f9,0x184021741a021402,2]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 15) (nx := s9_x_2) (decH s9_P_3 17 [0x800f700f8765432,0xfc00fb00fa00f0,285]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 12 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s9_d_4 : List (List Nat) := decS s9_W 1 [531]
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 12) (nx := s9_x_3) (decH s9_P_4 12 [0xf900f876543210,721146]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)
def s10_T : Nat := 10068041043732389372
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (1431655765,6,[2,3,1,4],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
theorem s10_s_1 : SliceProp true s10_R s10_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s10_B s6_B s6_L (by decide +kernel)
theorem s10_s_2 : SliceProp true s10_R s10_T (858993459,6,[4,0,2,3],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
theorem s10_s_3 : SliceProp true s10_R s10_T (4042322160,5,[3,4,1,0],true) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
theorem s10_s_4 : SliceProp true s10_R s10_T (251662080,5,[1,4,0],true) := mkSlice (w := 8) s10_B s9_B s9_L (by decide +kernel)
theorem s10_s_5 : SliceProp true s10_R s10_T (5570645,3,[2,1,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_6 : SliceProp true s10_R s10_T (855651072,3,[2,0,4],true) := mkSlice (w := 8) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_7 : SliceProp true s10_R s10_T (84215045,3,[3,1,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_8 : SliceProp true s10_R s10_T (4026593280,3,[4,0,1],true) := mkSlice (w := 12) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_9 : SliceProp true s10_R s10_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_10 : SliceProp true s10_R s10_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_11 : SliceProp true s10_R s10_T (4278190080,3,[2,1,0],true) := mkSlice (w := 24) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_12 : SliceProp true s10_R s10_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s10_B s3_B s3_L (by decide +kernel)
theorem s10_s_13 : SliceProp true s10_R s10_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_14 : SliceProp true s10_R s10_T (286326784,3,[2,3],false) := mkSlice (w := 16) s10_B s0_B s0_L (by decide +kernel)
theorem s10_s_15 : SliceProp true s10_R s10_T (572653568,3,[2,3],false) := mkSlice (w := 17) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(1431655765,6,[2,3,1,4],false),(4294901760,6,[0,1,2,3],false),(858993459,6,[4,0,2,3],false),(4042322160,5,[3,4,1,0],true),(251662080,5,[1,4,0],true),(5570645,3,[2,1,4],false),(855651072,3,[2,0,4],true),(84215045,3,[3,1,4],false),(4026593280,3,[4,0,1],true),(16711680,3,[0,2,1],false),(13107,3,[2,3,0],false),(4278190080,3,[2,1,0],true),(4042260480,3,[3,1,0],true),(252641280,3,[0,3,1],false),(286326784,3,[2,3],false),(572653568,3,[2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_15
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 40 [0x300120201140020,0xc00d021214020213,0x2001400702111400,0x323120101100030,0x4001031220024009,0x1402031403102012,90124846685749762,0x321124021314021,0x1401001401011403,0x40000320120102,0x400603121300b00e,0x3221032403211032,0xa00501031400f0,8]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,8,10,11,12,14,15,19,20,21,23,24,25,27,31],[0,1,9,13,16,17,18,22,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,16384,32768,524288,1048576,2097152,8388608,16777216,33554432,134217728,2147483648]
def s10_QM : List Nat := [1,2,512,8192,65536,131072,262144,4194304,67108864,268435456,536870912,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 40 40 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0x3300330033003300,0xfcfcfcfcfcfcfcfc,0x5555000055550000,0xf0f00000f0f0000,0xf000f000f000f0,0xffccffccffccffcc,0xfff0fff0fff0fff0,0x3333000033330000,0xff000000ff000000,0xffffaaaaffffaaaa,0xbbbbaaaabbbbaaaa],[0x3030303030303030,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xfcfc0000fcfc0000,0xccfcccfcccfcccfc,0xf000f000f000f00,0x2222222222222222,0xf3f0f3f0f3f0f3f0,0x8888aaaa8888aaaa,0xffcc0000ffcc0000,0xfc00fc00fc00fc00,0xaaaa0000aaaa0000,0x3330333033303330,0x3300000033000000,0x4444444444444444,0xfcccfcccfcccfccc],[0xfc00fc00fc00fc,0x300030003000300,0xffffccccffffcccc,0xf000ff00f000ff00,0xffccccccffcccccc,0xaaaa0000aaaa,0xfff0f0f0fff0f0f0,0x303000003030000,0x7777000077770000,0xcfcfcccccfcfcccc,0xc0f0c0f0c0f0c0f0,0xccff0000ccff0000,0x8888888888888888,0x5500550055005500,0xcccc0000cccc0000,0xf0f00000f0f00000],[0x7700770077007700,0x3300ff003300ff00,0xbb00bb00bb00bb00,0xaa00aa00aa00aa00,0xff005500ff005500,0xff000000ff0000,0xbbaaaaaabbaaaaaa,0xfffcfffcfffcfffc,0xcfcf0000cfcf0000,0x88aaaaaa88aaaaaa,0xf3f0f0f0f3f0f0f0,0xff00aa00ff00aa00,0x3333222233332222,0xaaaaeeeeaaaaeeee,0xff000000ff00,0xff0f0000ff0f0000],[0xddccddccddccddcc,0xfff00000fff00000,0x1100110011001100,0xfcccffccfcccffcc,0xf4f4f4f4f4f4f4f4,0x5454545454545454,0x7777222277772222,0x5757000057570000,0xa8a8a8a8a8a8a8a8,0xf0f0c0c0f0f0c0c,0xfcfc0000fcfc,0xf0f0fff0f0f0fff0,0xf8f8f8f8f8f8f8f8,0xfcfcf0f0fcfcf0f0,0x3000300030003000,0xdddd0000dddd0000],[0xfcfcfc00fcfcfc,0x5544554455445544,0x2200220022002200,0xff003300ff003300,0x3000330030003300,0xfc00ff00fc00ff00,0xbbaabbaabbaabbaa,0xf0f0a0a0f0f0a0a,0xf0f0fafaf0f0fafa,0xeeeeaaaaeeeeaaaa,56075093029632,0xfafafafafafafafa,0x300ff000300ff00,0xeeee0000eeee0000,0xfff00000fff0000,0xab00ab00ab00ab00],[0xffcc0000ffcc,0xcccc0000cccc,0x7755000077550000,0x5555110055551100,0x88aa88aa88aa88aa,0x3330303033303030,0xddddccccddddcccc,0x5700570057005700,0xffffa8a8ffffa8a8,0xff000300ff000300,0xf0f0f3f0f0f0f3f0,0xffff3300ffff3300,0xff00cc00ff00cc00,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a,0xfffff0f0fffff0f0],[0xff0faa0aff0faa0a,0x4444eeee4444eeee,0xfffc0000fffc0000,0x30fcfc0030fcfc,0x1111000011110000,0xbbbb0000bbbb0000,0xeeeecccceeeecccc,0xfcfca8a8fcfca8a8,0xcccceeeecccceeee,0xfcf0fcf0fcf0fcf0,0xfcfcccccfcfccccc,0xf0000000f000000,0xf0f0fcfcf0f0fcfc,0xfff0aaa0fff0aaa0,0xeecceecceecceecc,0x54fc54fc54fc54fc],[0xa8fca8fca8fca8fc,0x3300220033002200,0xf3f00000f3f00000,0xfcfc00fcfcfc00fc,0xfc000000fc000000,0xccccffccccccffcc,0xbb00aa00bb00aa00,0x3030333030303330,0xffff8888ffff8888,0xffaaaaaaffaaaaaa,0xccffccccccffcccc,0xf300f300f300f300,0x5555444455554444,0xaaaa2222aaaa2222,0xfcfcaaaafcfcaaaa,0x7744554477445544],[0xb0b0a0a0b0b0a0a,0xcfcccccccfcccccc,0xf4f40000f4f40000,0xf0aafa00f0aafa,0x3330000033300000,0x3300110033001100,0xfcfc5454fcfc5454,0xfccc0000fccc0000,0xfcff0000fcff0000,0x5f5f00005f5f0000,0xfa00fa00fa00fa00,0xf500f500f500f500,0xff550000ff550000,0xff00f000ff00f000,0x5555550055555500,0xcc00cc00cc00cc00],[0x5500000055000000,0xbbb0bbb0bbb0bbb0,0x3000fcfc3000fcfc,0x3330fff03330fff0,0xf7f0f7f0f7f0f7f0,0x707000007070000,0x5444544454445444,0xfbf0fbf0fbf0fbf0,0xfff05550fff05550,0xcfcf8a8acfcf8a8a,0x3ff000003ff0000,0xff030000ff030000,0xccff88aaccff88aa,0xffcceeccffcceecc,0x3303000033030000,0xffccddccffccddcc],[0xaf00aa00af00aa00,0xffff88aaffff88aa,0xaaaa2200aaaa2200,0xc0f0f0f0c0f0f0f0,0xf3f0fff0f3f0fff0,0x7700000077000000,0xffffa0a0ffffa0a0,0x55ff000055ff0000,0xffff00aaffff00aa,0xf5f0f5f0f5f0f5f0,0xafafaaaaafafaaaa,0xaaaaaa00aaaaaa,0xaaaaaa00aaaaaa00,0x3f0f33003f0f3300,0xcccccc00cccccc,0x3030000030300000],[0x33000000330000,0xaa000000aa000000,0xcc000000cc000000,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0xf0f00000f0f0,0xffffff00ffffff00,0xfcccaa88fcccaa88,0xbbb8aaa8bbb8aaa8,0xbbbaaaaabbbaaaaa,0x888aaaaa888aaaaa,0x7744000077440000,0x80f080f080f080f0,0xf7f0f0f0f7f0f0f0],[0x7770777077707770,0x8f8f88888f8f8888,0x88f888f888f888f8,0xf400f400f400f4,0x40f040f040f040f0,0x4f4f44444f4f4444,0x44f444f444f444f4,0xfeccfeccfeccfecc,0xfdccfdccfdccfdcc,0x5f0f55005f0f5500,0xffaaaa00ffaaaa,0x3f0f00003f0f0000,0xf0f0aaaaf0f0aaaa,0x333000003330000,0xfff00f00fff00f0,0x5f0055005f005500],[0x300330003003300,0xcfc0cfc0cfc0cfc,0x2220222022202220,0x1110111011101110,0xfc00fcfcfc00fcfc,0xfcfff0f0fcfff0f0,0xbb88aa88bb88aa88,0x99aa99aa99aa99aa,0xccff3300ccff3300,0xccf0ccf0ccf0ccf0,0x33f033f033f033f0,0xffccfcccffccfccc,0xc0f000f0c0f000f0,0xccfc00f0ccfc00f0,0xbbb0aaa0bbb0aaa0,0xbb0baa0abb0baa0a],[0xcf00cc00cf00cc00,0xf800f800f800f800,0xf8f80000f8f80000,0x88ff000088ff0000,0xfe00fe00fe00fe00,0xfefe0000fefe0000,0xf400f400f400f400,0xbb000000bb000000,0x44ff000044ff0000,0xecececececececec,0x3232323232323232,0x3200320032003200,0xc8fac8fac8fac8fa,0xcececececececece,0x3100310031003100,0xf5f50000f5f50000],[0x3b0a3b0a3b0a3b0a,0xfaf0faf0faf0faf0,0xcceecceecceeccee,0xaaff0000aaff0000,0xffccaa88ffccaa88,0x3030baba3030baba,0xffcc5544ffcc5544,0x3300bbaa3300bbaa,0xa0a0aaaaa0a0aaaa,0x3333303033333030,0xababaaaaababaaaa,0x3333330033333300,0xf3000000f3000000,0xcff00000cff0000,0xfcf00000fcf00000,0x33ff000033ff0000],[0xaa880000aa880000,0xffeeaaaaffeeaaaa,9757796331596458,0x5544000055440000,0xf0f0fffcf0f0fffc,0xf2f0f2f0f2f0f2f0,0xf1f0f1f0f1f0f1f0,0xf8faf8faf8faf8fa,0xf0f03000f0f0300,0x3300300033003000,0xccffc0f0ccffc0f0,0xf0f000f0f0f000f0,0xccccfcfcccccfcfc,0xfc00f000fc00f000,0xf000fc00f000fc00,0x3f0033003f003300],[0xfcf0f0f0fcf0f0f0,0xf0fcfcfcf0fcfcfc,0xfefefefefefefefe,0xc0c0c0c0c0c0c0c,0xbabababababababa,0xfcccaaaafcccaaaa,0x7774555477745554,0x330003003300030,0xcffcccfccffcccfc,0x7770707077707070,0xf4f4f400f4f4f4,0xfbf0f0f0fbf0f0f0,0xbbb0b0b0bbb0b0b0,0xfecc0000fecc0000,0x51f051f051f051f0,0xa2f0a2f0a2f0a2f0],[0xfc00a800fc00a800,0xff03aa02ff03aa02,0xfc54fc00fc54fc,0xf3f0a2a0f3f0a2a0,0x3f0f2a0a3f0f2a0a,0x3330222033302220,0x3303220233032202,0xfccca888fccca888,0x3330111033301110,0xccfceefeccfceefe,0xfc005400fc005400,0xfca8fc00fca8fc,0xfcaafe00fcaafe,0xf3f05150f3f05150,0xc0f0eafac0f0eafa,0xfccc5444fccc5444],[0xf0fcfc00f0fcfc,0x300ffcc0300ffcc,0xccfcfcfcccfcfcfc,0xffffa800ffffa800,0x57ff000057ff0000,0xfcff3030fcff3030,0xf0fcf000f0fcf0,0x3322222233222222,0xddf0ddf0ddf0ddf0,0x22f022f022f022f0,0xeef0eef0eef0eef0,0x11f011f011f011f0,0x3f003f003f003f0,0xf0f3f000f0f3f0,0xf3f000f0f3f000f0,0xccf0fff0ccf0fff0],[0x33f000f033f000f0,0xfff0ccf0fff0ccf0,0xf033f000f033f0,0xc0f0ccf0c0f0ccf0,0xd1f0d1f0d1f0d1f0,0xe2f0e2f0e2f0e2f0,0xc3f0c3f0c3f0c3f0,0xc0f0f3f0c0f0f3f0,0xf3f0c0f0f3f0c0f0,0xeeeceeeceeeceeec,0xccccfffcccccfffc,0x8b8baaaa8b8baaaa,0xb8b8aaaab8b8aaaa,0x88bbaaaa88bbaaaa,0xbb88aaaabb88aaaa,0x4f4f00004f4f0000],[0xb000a000b000a00,0xf400f500f400f500,0xfbf0faf0fbf0faf0,0xff440000ff440000,0xbbb0aaa0bbb0aaa,0xffffa888ffffa888,0x5777000057770000,0xff000f00ff000f0,0xbbabaaaabbabaaaa,0x88a8aaaa88a8aaaa,0xcfffccfccfffccfc,0x55aaaaaa55aaaaaa,0x33cccccc33cccccc,0xf800f800f800f8,0x7000700070007000,0x700070007000700],[0x7070000070700000,0x77000000770000,0xf888f888f888f888,0xf8f88888f8f88888,0xff888888ff888888,0x88ff888888ff8888,0xf100f100f100f100,0xf200f200f200f200,0xb000b000b000b000,0xb000b000b000b00,0xf444f444f444f444,0xf4f44444f4f44444,0xff444444ff444444,0x44ff444444ff4444,0xb3a0b3a0b3a0b3a0,0x1300130013001300],[0xfa000000fa000000,0x5ff000005ff0000,0xfa00ff00fa00ff00,0xfafafa00fafafa,0xf5000000f5000000,0xaff00000aff0000,0xff0a0a0aff0a0a0a,0x7350735073507350,0x2300230023002300,0x3230323032303230,0xfaf00000faf00000,0xaf0faa00af0faa00,0xfca8fca8fca8fca8,0xfc54fc54fc54fc54,0x3130313031303130,0xf5f00000f5f00000],[0xfa00f000fa00f000,0xfff0aaa0fff0aaa,0xcfcfcececfcfcece,0xf000f500f000f500,0x3030323230303232,0xf000fa00f000fa00,0xf000faaaf000faaa,0xf500f000f500f000,0xfc0cfc0cfc0cfc0c,0xfcfc0c0cfcfc0c0c,0xfefe0000fefe,0xfd00fd00fd00fd00,0xa800a800a800a800,0x5400540054005400,0xfc000000fc00,0xaaa8aaa8aaa8aaa8],[0x5554555455545554,0xfffc0000fffc,0xff00fc00ff00fc00,0xa8a8aaaaa8a8aaaa,0xfffcfcfcfffcfcfc,0xfcfcfc00fcfcfc00,0xfcfcfffcfcfcfffc,0xff0c0c0cff0c0c0c,0x3030ff303030ff30,0xcf0fcc00cf0fcc00,0xccffcc00ccffcc00,0xb0a0b0a0b0a0b0a,0xcfff0000cfff0000,0xa2a0a2a0a2a0a2a0,0x5150515051505150,0xf3f00000f3f0],[0xc0f00000c0f0000,0x300000003000000,0xf0f0c0f0f0f0c0f0,0xf3f03300f3f03300,0x3300f3f03300f3f0,0x3300030033000300,0xfc00f000fc00f0,0x3000f0003000f000,0x3000f0003000f00,0xfcccf000fcccf000,0xfff0ccc0fff0ccc,0xfff0ccc0fff0ccc0,0xff0fcc0cff0fcc0c,0xf000f300f000f300,0xf000fc00f000fc,0xf0003000f0003000],[0xfff0f3f0fff0f3f0,0xf0c0f000f0c0f0,0xf0003000f000300,0xf000fcccf000fccc,0xfff03330fff03330,0xf0ccfc00f0ccfc,0xff00ccccff00cccc,0xb0b0a0a0b0b0a0a0,0xbb00aa00bb00aa,0xf300f000f300f000,0xfcf0fff0fcf0fff0,0xa888a888a888a888,0xfccc0000fccc,0xcfffcccccfffcccc,56281251459888,0xcccf0000cccf0000],[0xfffcccccfffccccc,0xeefeeefeeefeeefe,0x2202220222022202,0xccfc0000ccfc0000,0xffffccfcffffccfc,0xffcfccccffcfcccc,0xfaf0f0f0faf0f0f0,0xf0fafafaf0fafafa,0xf5f0f0f0f5f0f0f0,0x4444554444445544,0xfcfcccfcfcfcccfc,0x7070707070707070,0xff88ff88ff88ff88,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee00,0xf2f2f2f2f2f2f2f2],[0xdd00dd00dd00dd00,0xb0b0b0b0b0b0b0b0,0xff44ff44ff44ff44,0x500050005000500,0xfafa0000fafa0000,0x505000005050000,0xdcdcdcdcdcdcdcdc,0xafaf0000afaf0000,0x3322332233223322,0xffaa0000ffaa0000,0xfafaf0f0fafaf0f0,0x5500ff005500ff00,0xf5f5f0f0f5f5f0f0,0xaa00ff00aa00ff00,0xeaeaeaeaeaeaeaea,0xffc0ffc0ffc0ffc0],[0x3f003f003f003f00,0x3f3f00003f3f0000,0x202020202020202,0xfffffcfcfffffcfc,0xaeaeaeaeaeaeaeae,0xff0cff0cff0cff0c,0xf3f30000f3f30000,0x8a8a8a8a8a8a8a8a,0xffff3030ffff3030,0xeeaaeeaaeeaaeeaa,0x30f030f030f030f0,0xaaeeaaeeaaeeaaee,0xf0fcf0fcf0fcf0fc,0xf030f030f030f030,0xff330000ff330000,0x3030f0f03030f0f0],[0xffccff00ffccff00,0xf0f03030f0f03030,0xff00ffccff00ffcc,0xf3f3f0f0f3f3f0f0,0xcc00ff00cc00ff00,0xfaaafaaafaaafaaa,0x5550555055505550,0xaafaaafaaafaaafa,0xfafaaaaafafaaaaa,0x5555505055555050,0xaaaafafaaaaafafa,0xc0c0ccccc0c0cccc,0xaaaaffaaaaaaffaa,0xaaffaaaaaaffaaaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc]]
def s10_P_3 : List (List Nat) := []
def s10_d_3 : List (List Nat) := decS s10_W 4 [0x2908d01459ac13a4,0x2618d54ac173a4]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[35,40,42,37,41,38,43,39,28]]
def s10_d_4 : List (List Nat) := decS s10_W 77 [0xd340fa5292c40fa5,0xa4dc572d340fa543,0xc80952930dc85236,0x982d5da340dc530d,0x78529aa89075234b,0xa592d689155389b9,0x93b95a855929aa05,0x85d152bb4b95a55,0x7cec43647cec52aa,0xd0109547c91d5436,0x4015354d017a5354,96152979373374685,0x95308d40155929ac,0xbba9017a5bba9010,0x29ac0175aa0173a5,0x6a9f979530bb9175,0x2966955269969553,0x6695c95266950952,0xe969552669550d52,0x1b6955266958a526,0xbb915524b9695526,0x6b9695236693a520,0xa90f95236f93a523,0x13953a90f9095293,0xa523628d3a53a9b9,0x2b90131d523638d3,0xa615a2d52615a2d5,0xeb66955261a69550,0xa913955266957a52,0x91395526b96955eb,0x18d56139595d5a9b,0xf952360ddd52360,0xd53a90f97a5eb3a9,0x4064d48d52013ab0,0x1d54194064d48d53,0xa5d526a46955ba4a,0x5229c0d06952aa01,0xb96974d523b969ea,0x96985229aa069523,0x13a52013aedd523b,0xdd0152ac13a42ac0,10927]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 4) (nx := s10_x_3) (decH s10_P_4 24 [0x506850224413103,9415122229457014]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 77 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[35,29,37,38,28,33,39,32,30,34,6,5,24,3,23,102],[79,76,78,81,85,4,94,44,45,48,49,17,51,52,69,70],[71,72,73,74,80,82,83,84,88,92,36,106,8]]
def s10_d_5_0 : List (List Nat) := decS s10_W 250 [0x29017b8626a417b5,0x4017b62017b80962,0x862b5d6b017b62da,0x158d7b862b5d017b,0xfa6268d4017b620,0x5929340fa6593499,0xfac9659340fa096,0xfa8632c40fa55934,0xa6301fa809629301,0x301fac5d6da3401f,0xfa6301fac5d09629,0x234990dc6368d401,0x40dc096229340dc6,0xdc852340dcc9623,0x6a43b634940dc534,0xb65929303b865923,0x3d3403b62292c403,0x8096272d3403b624,0x59da3403b659303b,0x30188d6230178d86,0xed6230198d86229,0x623499082d623401,0x82d09622934082d,0x2a6234082dc96234,0x29389078623489b9,0x907809623489b976,0x8907634aa8907638,0x156269989156da34,0x6268915096229689,0x891550d6268915c9,0x158a626e98915626,0x15626891b1562689,0x62368913a62489b9,0x61a8915623689b91,0x9157a62eb6891562,0x90162689b9156268,0x626a48915692d368,0xb91b2d623441db91,0x186229aa89016234,0x2348984d162389b9,0x1809629360d0186,0x96da3460d016360d,0x29307d986236a47d,0x3407d96307d98096,0x3ad962366a1d96da,0xa621961a1d962361,0xa361d9521961d98,0xa61d9521966a1d96,0xd9692d3601d96190,0xa4d5dd96190a414a,0x8d62394d01096236,0xbc011ed62394d01a,0x1809622909b18623,0xb162da409b16209b,0x5d09b1862e5d6b09,0x9b16209b1b8d862e,0x234b9c2d1622ed40,0xc405a65929305a86,0xa6243d3405a62292,0x2d3405a659234b95,0xac9659305a809627,0x5934aa05a622c405,0x9905a659da3405a6,0xa62bb405a0962bb4,0x405aa4d62f5d3405,0xd186234b95aca623,0x6229301c8d623085,0x1d8d86229aa015a,0x3ed1623b915a8623,0x40152e8d41552340,0xd552f8d415534ed,0x2e9453d1562453dd,0x63d8a6231a0163d6,0xfc624015ed562301,0x162367cfc523647c,0x2367c18a62361a7c,0x947c156247cb1d55,0xec4b634009d752e,0x8a6231a0173d6364,0x5360ec4b5230173d,0x4016ed564091d4b5,0x2a796234d2db9162,0xa623612a3a636a91,0x9012a096293a9012,0xa7a6eb3a9012a63a,0xc623606d153a9012,0x23613c0962369913,0xc3601659360151d6,0xa096272d36016596,0x23e2d0109659301e,0x936aa01659360b15,0xe2d4016354d40155,0xc7a62361a13c6349,0x659360116d623613,0x26d360162367ed01,0xea7a628ed3601659,0x623e2d017a659301,0x654d0155936c0d01,0x119d63496e2d0163,0xd5236019ed634960,0x219436d152194183,0x40183d6190a413c5,96362474686145065,0x56243d40156598c4,0x272d40156596c401,0x5e0d096590158096,0x4015659ba4155201,0x83d6246d415559da,0x659e9015862e9401,0xed401565993d4015,0xed565940129d562a,0xd65901b15862401b,0x91c40156201b15e0,92840853223069797,0xd6593401b4d65934,0x34b9139659340156,0x1ced6236a413c659,0x3c623401ded62340,0x623eed4016234b91,0x2c4013a6593013a8,0xaa015592930b0162,0xd6593b901865929,0x93484d01623b901e,0xc4016246d401c965,0x96593401c1d6593a,0x3401fed62401c4d0,0xfd016234b9f2d162,0x562f0d0150962340,0xf0db90162f0d01b1,74699425897780771,0x163bba940162bb6,0x6236012fd62361fd,0xbb6017a62bb61a01,0x6d41553bb6a90162,0x4016266d49901626,0x962bb4b90162bb6a,0x3601a4d623d4d010,0x17a63a90109ca62,0xa6236013fd623d4d,0xf5d401563a9017ac,0xb1c4d624015a4d62,0x15624fd401562401,0x6236fd40162405fd,0xa4d1d163e4d401ca,0x3a6234d1d13a6236,0x753017ea09623617,961660749832369]
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 77) (nx := s10_x_4) (decH s10_P_5 246 [0x920f820f27a10f2,0xb20f2820f02a20f,0xff9e9020f930e93,0x20f820fe9b20f2e2,0x1f20fe20ff9a20f9,0x10100a1a1a0af20f,0xf7230f010101410,0xf231a0a5010f123,0x2a1040e20ff9e9b2,0x2a013012a0101301,0x3a04a4a503a52190,0x630f530ff20f530f,0x4a4293a630f42602,0x830f1730f016106,0x30f010930f102a01,0xe00f1830f01e00f7,0x700f1904930f0171,0x19011901320a30f3,0x9019119b30f3a30f,0x80782190b30f1901,0x5808190c30f28232,0xf83a2028198d30f0,0x84a2982d30f82e30,0xfe30f1242193829,0x40f040f6290919f3,0x6291802140f140f0,0x40fa30f0829530f0,0x131c30f140fb30f0,51472]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := decS s10_W 250 [0xc0d01763017ea7a6,0x1758626a4175636,0xa417550175809629,0x9017586da401756b,0xc40175601b17586e,0x17396301700d0961,0x17630173a8634b9,0x752930b0176229aa,0x863b90178629aa01,0x30b017096301759d,0x69d78634076d786,0x17c1d63ac4017634,0x96269901e1d6340,0xf1d3617952601e1d,0x601096f1d3699016,0x1ec6361ec795f1d3,0x163601ec09636990,0x61d10962699061d,0x2613a5526fb15526,0x2b1579626154a796,0x6979526a91579626,0x39796236f9795236,0x95621960b1536a91,0x5626991395623646,0x2613950962296139,0x266a155261395c96,0x9015096229a90156,0x1b0d62015ea0962a,96303340234089312,0x70d62ba6415626aa,0x626139550d624015,0xa9e9015626e91395,0xb139562613958a62,0x5ea62a901b156261,0x8624b913956201b1,0x5642b139562b9015,0x66a9413956264695,0x6015b0d62601579d,0x3a901096260b1552,0x606962369906969a,0xc962360690962293,0x6231a40696236069,0x36990f962340698a,0xf9096229360f962,0xf962360f9c96236,0x3a63a940f9536a94,0x293a901396236139,88111985139979158,99706532318241705,0x23a9013a6202d699,0x3aa9d623613a99d6,0x1623613ab4d62361,0x23b901ea623a9b90,0x60110d6236017fd6,0x109620131d0956c3,0x234961c1d6202d60,0xa01e1d62360170d6,99747824215417441,0x1d36017a6f1d361a,0x1ec7a6361a01ec6f,0x7a6261a061d16360,0xa62680d5426061d1,0x2196a91562196154,0x1d60a615420a6155,0x1960170d62196013,0x1a2d623601a2d62,0xd62196018fd60a36,0xa601a2d6219601a2,0x195d62ba36156190,0x1395623669552360,0x7a62eb613956261a,0x636a913956261395,0x92d601552eba9015,0x15ea7a62a90157a6,0xd01562601531d620,0x570d62ba615526c0,0x95626b9d01562601,0x62a9b9015626b913,0x69fd01562b9015ea,97211560355927378,0x6a91395526695426,0x1a06969a3a9017a6,0x97a62eb360696236,0x962360698a623606,0x2eb360f962361a0f,0x60f98a62360f97a6,0x90139636a90f9523,0x163a901397a6eb3a,0x1a01bfd6afd361a0,0xa016231a0170d636,0x202d61a01623a3d1,0x1d7a526d360110d6,0xd6202d6017a62013,0x3db3d01623018a70,0x6952e9fb015623a,0x1d562013a58634fb,0x9621c0157962401c,0x1579b0d62c9d0157,0x697952fb013a5620,0x57962ba157953fb0,0x2cfd015796201c1d,0xa41552303d01dfd6,0x94f955219469552b,0x194155ba0a415521,0xdb55194191d5586d,0x6d5521940c552194,0x552194a1d5521949,0x52340d9d521912d1,0x5234064d50a34069,0x50a340db50a340f9,0x21940d9d50a3400c,0x94064d5190a40695,0x1efd5190a40f9521,0xc5190a40db5190a4,0x62340e9d5190a400,0x401500e624ffd015,0xe015634091d9c52,0xdb62401520e6241,0x5523e9400c623e94,0x56201530e526ae91,0x2401540e62bae941,0xe401562e94c3d156,0xf9623e940696250,0x9622940db5623e94,0x229400c56240db50,0x4f9d0152400c5096,0xe0156340a1d4a53,0xdb6240170e56246,0x55231c400c6231c4,0x22dba41554940a1d,0xe40156212d015096,0xb1552401590e6280,0x9642bc3d155ba42,0x249906956201500d,0x695096229406956,0xf956240695c9624,0x956240f950962294,0x26a41d5d5626a413,0xd0158626ae4d4156,38002324492810]
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 77) (nx := s10_x_4) (decH s10_P_5 443 [0xc9240f02302f10f1,0xc92340fc920a8028,0x40f1a440fc92240f,0x4f10f340f021294,0x34710e00f180294,0x5035910344930403,0x9a8a7a6a5605a5a1,0x4034049a8a7a36a,0x3030403406a00f59,0xd40f893040b40faa,0x9b40faa479049904,0x94590640995d40f8,0xa9ba07a6a5030794,0x5a09eadaca09a58a,0x904a9dacabaeada0,0xf650f03919eab9b,0xa239629fab939375,0x39301040101939f,0x10130950f3030303,0xa50f631010101734,0x3390a50f950f3390,0xf0a9504a50f950f,0xb3b50f89d50f0bb5,0xb9d50f403d901340,0x404034230f70d9d9,0xf0340306a00ffa0,0xf439060f7f50f420,0xf04160f301b79060,0xd97f50f890baa160,0xb0260fb50f50060f,0xf0895d50fa903ba0,0x9560f03460fca360,0xf560f460f5a0300,0xa19396560fb9d946,0xb04940695042639f,0x9307590505069691,0x1380709009050324,0x8017109109050717,0x505021009760f050,0x9009009860f050,0x4210109109150508,0xfd00f070201d00f,0x2b0d00f03960f096,0x22b9a58a09957a6a,0x49262346046900f0,431250]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := decS s10_W 135 [0x11ad5862290b0156,0x4d15520b01509620,0x4015622ad4155248,0xa0e1562ac41552ac,0x156240e9d55220d0,0x524c0e015624b0e0,0x20d0e1554091d59c,0x40db5624069550d6,0xe1562e9400c562e9,0x562f0e40156240e0,0xe94069562e9401e1,0xe901562e940f9562,0x1562e901b0d5213d,0x2e9411e1562e90b0,0x1bdb562406958a6,0x1b1562401b0c5624,0x6201b1500d6212d0,0x401bf9562401b695,0xa4db5520b01b1562,0xddb5621c40db562b,0xc562ba40c55240a6,0x240a6d0c5621c400,0xf9d01552ba1c4156,0x1d01640a1d54a54,0x1623401db9168c34,0x29018b866c3401d0,0xa418b52018b80962,0x18b62da4018b62b,0x2b6d018b862b6d6b,0x4018b6203ad18b86,0x5b162301a5d8621c,0x229aa05b1622930b,0xb95b186234ad0186,0x4c1623b90100d623,0xc56c3404c168c340,0xe56c3404c58c3404,0x96234031e5234021,0x93069ea623c0d406,0x41e523069ea09622,0x1e5231c406962340,0x6234b96939623405,0x405ad1622940d3d1,0x9691623406ad1623,0x1e63406961e5234b,0x381e406962340697,0xd096229306974d62,0x391e406962306974,0xdc962294069d3d62,0xa1e34069524069d3,0xa40696234069b1e6,0x3a62340695ad6236,0x6229306986234069,0x4b906962340696ad,0x698096234b969523,0x696234aa0696230,0x622930f9ea62da34,0x1c40f96230f9ea09,0xf96234b9f939623,0x862340f93a6236a4,0x234b90f9622930f9,0xa340f96230f98096,0x139622930b13962d,0x3b9139ea6229c0d0,0x13986229aa013962,0x1626a401e1d623b9,0xa401d1e6c1e36a40,0x31d626a4061d1636,0x202d6a401626a401,0x28d3a623f4d013a6,0xd6234038d3a62340,0x30b013a623013ae3,0x29ac0152aa013a52,0x90f1e62aa01e1e52,0x16234b9002e6234b,0x6230bb915230bb90,0x34022e52312eb901,0xa340db6234132e52,0x1e3d62da3400c62d,2325200]
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 77) (nx := s10_x_4) (decH s10_P_5 186 [0x1b6016037920492,0x2b427930f0176262,0x9262405b40f0aa30,0x40f0998950694924,0x960f72017323279d,0x929b60fb60f1b232,0xf09c60f009305075,0x60f5303bd60f0c60,0xba02b505e60f050d,0x60f50995a90f60f5,0xf0070f070f99a9e,0xca0323bea5da25f6,0xfb942c60f009209,0x23b070f42f60f0d6,0x910f39210f123b20,0xf09750f15650f039,0x70f6696959069a00,0x70f270f240fd30f1,0xf62340fe30f62693,0x52962470f370f270,0x59440f2979591090,1414777]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := ((s10_d_5_0 ++ s10_d_5_1) ++ s10_d_5_2)
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append s10_l_5_0 s10_l_5_1) s10_l_5_2)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 635 = s10_d_5.length := by decide +kernel
def s10_P_6 : List (List Nat) := [[35,38,29,28,37,32,10,30,39,13,6,5,24,3,36,4],[33,23,26,7,8,17,1,18,12,21,34,2,31,9,25,20],[14,471,11,324,337,385,209,391,92,94,96,115,341,349,353,354],[376,460,16,190,22,287,325,326,328,329,340,402,472,473,48,49],[50,51,66,70,81,83,86,87,88,89,90,95,98,102,104,112],[113,116,118,136,141,178,179,192,212,213,218,220,233,234,235,252],[286,288,292,293,294,295,323,327,330,331,333,334,335,336,342,344],[346,352,360,367,374,375,377,384,400,401,403,404,412,416,419,425],[461,467,474,526,535,539,587,646]]
def s10_d_6_0 : List (List Nat) := decS s10_W 241 [0xd010962330d99016,0x162330d6b0162330,0x239ad4016238ad40,0xad016234930d4017,0x330d0142e62330d8,0xd0162330d9ad0162,0x2330d01cb6234930,0x401aad623401c6d6,0x17b62499017b623,0xc9624017b0962294,0x6234017b8724017b,0x4017bcb62494017b,0x17b624017b52e62,0x624017b62e62b5d4,0x17bc6d6240158d7b,0x7b62401aad7b6240,0x1624017b86246b01,0xd2934016f3d34990,0x1c96f3d3401096f3,0xa759340fa5f3d340,0x93401fa72349901f,0xac9723401fa09722,0x6346b01fa623401f,0x349401fa63401fa8,0x1fa72e63401facb6,0x6d63401fac5d6340,0x401fa82e63401fac,0x9901fa6340fa4b53,0xfa096293401fa634,0xdc53401fac963401,0x7592349903b72340,0x3b097592293403b,0x5923403bc9759234,0x49403b6593403b86,0x4016232c403b6593,0xd6236a413b62392e,0x293013b872340178,0x3b80972340198d62,0x8d623a2e40162301,0x72b2e34016234018,0x401c2e62da34013b,0x8902a7234082d523,0x229348902a723499,0x2ac972348902a097,0x2349989077234890,0x9070972293489077,0x862348907c972348,0x6349489076348907,0x3648915723689179,0x9989017264891562,0x972293689017236,0x368901c972368901,0x18a7231a4890172,0x1552368915623489,0x172361a890172689,0x689017a72eb36890,0x915623689018a723,0x160a348901621948,0xe9489017190a4890,96586158858917667,0x2489015097229489,0x1550d72489015c97,0x72e9489015724890,0x901b15724890158a,0x401523bad4016248,0x1723d2e40163cad,0x3441d0172349941d,0x9723441d01097229,0xb41d01623441d01c,0x695349441d016346,0x72349901b2d72340,0xb2d0972293401b2d,0x23401b2dc9723401,95093614258458647,0x723489013a723489,0x3489017229389018,0x91623489b901728c,0x26c348901723489b,82145765845205143,0x7234aa8901723489,0xe2e40162da348901,0x172349960d01723,0x60d010972293460d,0x8623460d01c97234,0x49460d0163460d01,0x7d972349907d973,0x723407d909722934,0x407d98623407d9c9,0x179d96349407d963,0x1d97219641d96236,0x2293601d97236990,0x1d9c9723601d9097,0xd95219361d962360,0x72361a01d9721961,0x1d97a72eb3601d9,0xd9623601d98a7236,0x60a3401d96219415,0x9401d97190a401d9,0x972294015d9723e,0xe94015d9724015d9,0x1d972401b15d972,0xd7236a41d96236a4,88622227209181521,0xd97229301d987234,0x34b901d9728c3401,0x9809726c3401d972,0x62da3401d972301d,0x3bc0109623bc9901,0xad401623bc6b0162,0x40172394d401623d,0x23bcdad0162349bc,0x94d01623bc01a8d6,0xcb62349bc01623bc,0x62340ead1623bc01,0x49909b1623401fad,0x9b1096229409b162,0xb1872409b1c96240,0xb6249409b1623409,0x409bf2e162409b1c,0x103e62e5d409b162,0x62409b1b8d62409b,0x9b1fad62409bead1,0xb186246b09b16240,0x7234990c2d172409,0x2d1097229340c2d1,0x2340c2d1c972340c,0x405a7592349905a7,0x923405a097592293,0x5a865923405ac975,0x659349405a659340,0x3bb405a6232c405a,0xaca72349905aca72,0x405a09ca72293405,99699340731000611,0x7234085d162313e4,0x401d8d62293015a8,0xa8097234b915a623,0xd62323e401623015,0x34aa015a723401c8,0x4015a7233e340162,0x1552340143e62da3,0x155d6d36015240bd,0xd55360105d5d6d40,0xe624053e15640105,0x623611bd52401563,593583361]
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 1555 [0x6510165b98018994,0x9899b90364a06b9,0x9471b9611931b960,0xb96510165b980189,0x4b96101b9195106,0x6301009363201801,0x20f499b949901009,0xf4a459a535095998,0x56510145b9501920,0x43095f94f9a20fb9,0xf920f3645451f93,0xa01b9b20f12040a2,0x943095820f994014,0xfc20f459a5b9599b,0x94f9095f94101d20,0xfb9510145b95f9b,0x50091b9f20f120e2,0xc20fb94510910910,0xe20fd20f10451010,0x9505429095994210,0x947295745b971952,0xc6c5c04294f9095f,0xa105c4104430f8c7,0x530f7a9a6c023161,0x97c6b91012010101,0x6108c410101630fb,0x21045120107a020,0xf102041630f530f,0x201517a20104b973,0x210451207a02107a,0x30f1201930f830f0,0x20517a201410b9a,0xc7a9949901045c7a,0x59a5051830f7a9a6,0x97c7a52505107a50,0x7af941017a5930fb,0xfb30f07af94f948c,0xff30fe30fd30fc30,0x6c1140fb30f5c040,0x1440f0340f9cc30f,0x8c4acd30f7c540f0,0xac9cf30f0140e30f,0xf430f04740f040f,0x94341044a9942434,0x44a99140f820f4e,0x840f4a50159a4505,0xf840f920f746940f,0x101054a05b99c530,0x629a40fa40f4a5b9,0x314a0ac630fa20f7,0x940f010293101019,0xb20f361010471429,0xa0740f730fb40f70,0xe40fd40fc40f0104,0xf02d40fc40ff40f,0x51029f40fe40f205,0x1cc512250f01bc02,0xccbc02450f121190,0x20201550f020f00f,0xecdcd92d920302d9,0xab50f10d32000dfc,0x90202020bd9d50ff,0x1b03220dec020dcd,0x2000d202d9fc203,0xf203021bd9205202,0x2020fa360f30d160,0x9020460ffa30d10d,0xd30d020203160fd,0x60f2031b560f0322,0x2d925fa202d9203,0x1072d902d90d92d9,0xc40d032d9072d902,0x30b032d9ec0203d,0x40d2000d302d9fc2,0x92032d9b50f10d20,0x60d50f200bfa202d,0x19b0329b20262060,0x2012029b120760f2,0x27907909b13209b,0x207950d020230793,0x1202440dd9402790,0xc0960fd920d0d925,0x52520bd91b57171b,0xbd91b232250f050f,0x7171a60f50d760f0,0xf1202b60fcca60f,0x62550f960f020245,0x201c60f231202060,0x60f2040212d60f10,0xfb30fe60f40d60fc,99308080020393824,0x42e30f070dd30f12,0x40f70d60d0f30f2,0x920c96b962270f14,0x90c90202c903202c,0xc9032c92b020c90c,0x9202c902c920280d,0xb90dc9570f02020c,0x202020770f2c902,0x20970f290dc9870f,0xdc902032570f2b0,0x920302c9202a70f8,0x2c902c920c9490dc,0xc92770fc901072c9,0x970fc90202c9072,0x3032c9032c9b70f,0x92b04020320c9032,0xfc70fb9c9b9994c,0xc9129204c942bf6,0x260dc60f74c980d2,0x717072c952d91707,0xfe60f706270dd60f,0x5208018990202270,0x476e90d70f651016,0x1931d70f19009899,0x8990202171e96101,0xe70f651016520801,0x70f6101e70f19510,0x304363201801501f,0x9599e94994210096,74326888414512416,0x80fe956510145205,0x51f9343095f94041,0x124180f080f36454,0x959942e901e9280f,0xf45e9505299e9430,0x95f94101480f380,0x510145202f9e94f9,0x680f120580fe95e9,0x51050910910101e9,0x45101010380fe94,0x107901580f480f01,0xf10320316302790,0xfa0d791079067978,0xf01b80fa80f01980,0xe80f7901b0d79c80,0x90fb0da0d0f80f10,0x90fe80f980f01010,0x40f190fc40f290f1,0x90fe40f490f390fd,0x999e904f40f590f2,0x150545e90e91018e,0x90f6790f690fe950,0x90a0d690f080f308,0x90fe9510105e905e,0xf52780f5e95d959,0x990fa90fe9590fb8,0xb0d180fd9629a90f,0x90f0293101931e90,0xff80f0243648297,0x80f3602a01730789,0x32e90090fb90f702,0x3432323232303032,0x306060606023232,1542]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := decS s10_W 204 [0x403bd16234012bd6,0x52bd6215d4015623,99712767414903809,0x62373e401623e8d4,0x393e40162340183e,0x64bd1523401a3e62,0x5d016234015bd623,0x15623f8d40162362,0x623b3e4016225d40,0x925d401623401c3e,0x7bd63496bd401624,0xd624017bd5623401,0x2d3e34016240155b,98866308528881238,0x3d15523453d15624,96303200093495877,0x862314e401628bd4,0x49401e6d63401e6d,0x940ab76340ab7863,0x63d623640163d734,0x623640abcc723401,0x360163d62340abcc,0xa01ab72360abcc62,0xd523601ab8a72361,0x340d0dab6240ab80,0x1ab57240d0dab562,0xb6234024e162e940,0x3634e016204d340a,0x6d360152369bd152,0x5d36015f6d40155f,0x644e01635d401553,0x367c1523647c1623,0x247c1552347c1562,0x7d401562340154e6,0xabd162364e401620,0x4b634074b8634940,0x23640173d7349407,0x40fc4b72340173d6,0xc4b62360173d6236,0x72361a014b72360f,0xb1d4b56236014b8a,0x9d62e94014b57240,0x3499d2d017234010,0x109722934d2d0172,0x4d2d01c97234d2d0,0x17862374e401623,0x12a7963494017634,0x2a723699012a7236,0x36012a0972293601,84005119333157234,0xa73a94012a636a94,0xb36012a72361a012,0xa8a7236012a7a72e,0x636a9012a6236012,0xa34012a6219412a5,84004409100544608,0x72294012a5723e94,0x4012a5724012a509,0x2a72401b12a572e9,0x34012a3a7236a401,84005064285530226,0x723012a8097234b9,0x23617962da34012a,0x699017236413c659,0x8659236010975923,0x6593401ea6593601,0x3496401723e2d401,0x613c5232c6401759,0x17a7592361a01723,0x6593601ea6592360,0x93496016236e2d01,0x34fb016232c60165,0x1798623406d01659,0x96230179e0d65930,0x6d01796593fb017,0x1796593490179623,0xc6592194156232c0,0x9194940162193413,0xa340162192c40165,0x13c52bbd34016590,0xd65919401862194,0x9190a4016219401e,92994604979454309,99699322867046708,0x592294015723436d,0x4015875924015097,0x156234015e0d7593,0x5722c40156594940,0x2401b157592e9401,0x583d65940154a659,0x5862436d01562401,0x9724015e0d659401,0x3401397593499013,0x7593401390975929,0x9013c759340139c9,0x9722934013c72349,0x4013cc97234013c0,0x51d659236a401723,0x72340184e6593401,0x293018659234013a,0x340162292c401659,0x17243d34016598c,0x596c3401659234b9,0x3018096272d34016,0x23d62301e0d09659,0x622c401c96593401,0x934aa01659340b01,0x94e0163439d01865,0x4016234a4e016234,0xd659da3401659ba3,0x46d3401634940119,0xf2d01723401c4d62,0x22934f2d01723499,0x1c97234f2d01097,0x23f0d01796234f2d,0xf0d401623401b4e6,0x15623f0d40157219,0x23f0d010962f0d40,0xbb64017234c4e016,35]
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 1428 [0x34b9504a5b90b904,0x3c90f04030c90f40,0x323049504904032,0xf080c90fd9040d9,0x6200a0601804b9d9,0x3262d92d92426232,0xe90fc9242c926262,0x82469232e90f4232,0x52e9426920926242,0x3e90f24230324524,0x30300aa924924230,0x90f2d94d92403030,0x2c9262d90a0f403f,0x1216a2505432c926,0x2926920906921042,0x6924242426920242,0x320e962e92e92e92,0xf1a0f2e920302060,0xf8062e90603202a0,0x32a0f632020231a0,0xf45f90f04242020,0x30242a923a0f50a,0x2323030323232503,0x4a0f032323232323,0x35a0f040c9030c9,0x90c9407a0fc96a0f,0x9a0f4038a0f0c94c,0x5430d9060d9060c9,0xf02900904169052,0x90403040690204aa,0xa0f04a04a04a0306,0x23204a04aba0f064,0xf02da0fca0f04a0,0xf04aea0f230265a,0x3202ca0f8260996a,0x24043da0f6f97a0f,0xf509a0f5fa0f8a0f,0x20203aa0f00a00b0,0x202310f2031b0f03,0x402690204212060,0xd026a062b926904,0xb0fd0d020320203c,0xd66a05b0f202034,0x5b0f4b0f0202610c,0x6b0fd0d020320202,0x106a207b0f202021,0xf6b0fc0d0202620,0x6a06a26a026a247b,0x626a020316a2020,0x205202030203202,0x20214b9402020203,0x51b0f69046ad0d0,0x906a6906a2050f02,0xa91908b0f2a90296,0x7ab0f9b0f1923030,0xf0803bb0f09b0f99,0xabab0f5db0f03cb0,0xf19e0d02906fb0f,0x940292197029021c,0xb0f190ab1902c0f1,0xa9023c0f1901934f,0x1936a9023c0f192a,0xf194c0f02301974,0xf6c0f04c0f9905c,0xf59c0f038c0f087c,0x19206bc0fac0f5c0,0x2dc0fcc0f19e0d0,0x1903190ac0f19019,0xfbc0f1901937c0f0,0xc0f1902a0a902ec0,0x7c0f0a9023fc0f0e,0xa90a9294020d0f19,0xa90a90a90a908b0f,0xa90292080a907029,0x8b0f0290a929a902,0x900a0a90a90a90a9,0x72d0fda0920a90a,0x4027bb0270da70a9,0x27a9da4027a972a0,0xda2a907a9027a90,0xa9020aa93d0f0bb,0xa07072a9802a90a9,0xda70727a93d0f02,0x40419720737a907,0xd0f50f0dda090363,0x1d5f0d095400962,0xf037d0f06d0f493,0xbd0f311d9d0f038d,0x45411d01da919204,0x40404bd0f49a9643,0x40190409dd0f021d,0x5fd0f0934930ed0f,0x2e0f01e0f4930e0f,0x5e0f4e0f033e0f05,0x7e0f21d04246e0f3,0x3493ed0f0404009,0x2d0f5009fd0fda04,0x28e0f04009493009,0x454305e0f0e0fa9,0x99a31d0406e0f498,0xabb9ce0f51d041d1,0xbb9b0fde0f080794,0xf07190ee0ff0d879,0x47ab0f6790f0ffe0,0x2140fbb193479bb0,0xf31d0de0f9909290,0xbb0f1431d29281f0,0x8092982920a909a9,0x95ee0f41d20809a9,0xf0f33f0f632f0f71,0xd9c190705f0f7194,0x340f2f0f01d769a0,0xff0d7a91970980f,0xfa919121719a93f,0xf440f7a9141d76d,0x907d0fa91970a9a8,0xfa902b80f7ee0f1,0xe0f0551d00f0f5ce,0xb0f1217f0f36f0ff,0xf7a9151d78d0fa9c,0x9db0f70a9c80f540,0xf297fe0f2909d0fa,0xb0dac294ab2976f0,0x82977f0f0611d769,0x9119478f0f4bd0f7,0xe80f429019a94a91,0x2902a949f0fa919,0xf4294f0f040e0d29,0x4a91c0faf0f29f80,0xa19010295f0fa940,0x429629340608e0f0,0x40229429804a9648,0xf740f22a7197021d,0xf7dd0fa919769090,0xafc0f0140719bf0,0x6739f0f7ed0f4024,0x461d090363720370,0xf0fdf0f30361a438,0x61d36b903ff0f0e,0x4340600a07064043,0x629800a802296060,0x1f498434001f4985,0x6b978201f2545410,0x40a64840a001f829,0x301f6360a0462980,88096027983903]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := decS s10_W 216 [0x3bb0179623bb6016,0xbb4016266d340162,0x990162bb40156219,99848025586150324,0x7236179ca623d4d4,74813460719403466,0xd0163a9401ca6236,0x72361a01ca7236d4,0xa901ca6236017aca,0xbd79623401cbd636,0xa62dbd340162301c,0xa3401ca6219415c,0x401ca6219dbd4016,0xca723401ebd6190a,0x401509ca72294015,0x15c4d62401ebd562,0xca72e94015ca7240,0x234d4e0162401b15,0xd34016236a401ca7,0x4d6234013aca72f5,0x234b901ca723401a,0x1d01723499d1d017,0x34d1d0109722934d,0x4016234d1d01c972,0x1772361779623e4e,0x7229360177236990,0x36017c9723601709,0x31a4017736017862,0x17ea62340178a72,0xa017734964017734,0x7a72eb3601772361,0x62360178a7236017,0x63496017636017ea,0x63017798634fb017,0x490177963fb01779,0x4940176219417563,0x4017860a34017619,0x40177190a4017619,0x1757340174a623e9,0x9722940175724990,0x240175c972401750,0x4940175634017587,0x40175724017550d7,0x17572401758a72e9,0x586401754a62401b,0x779a349901774017,0x340170979a293401,0xd69a34017c979a,0x97332d4017634017,0x3401739734990173,0x9c97340173909729,0x6236a40177340173,0x340173a73401751d,0x3017862293017872,0xb901778c34017629,0x780976c340176234,0x23d6301780962301,0x77345d4017634017,0x34017d786234aa01,0x40b0176340fbd786,0xaa017634aa017873,0x940762da34017734,0x634940727d604d34,0xa34940177ba34017,0xd40176da340176d,0x1e1d7320d017532,0xec6f1d3640162364,0xc72361fc79636401,0x601fc0972369901f,0xc7962364061d1723,0x72369901cc72361c,0xa401cc723601cc09,0xb016234061d16231,0x617962615795236f,0x7972361397969a23,0x23a901796236a901,0x6a91796230179ea6,0x18623617910d623,0x162196a940172196,0x219401ea6219a940,0x64014a72360158a7,0x1395723642b01723,96306880629318500,0x5c96260150962296,96584812596766209,0x8a621a40156261a4,0xa723a94015724015,0x249640157234015e,0x6e901562601550d6,0x601b156260158a62,0xb90156264b901572,0xb01572640154a724,96306503611721282,0x401572601586266b,0x5ea62a94015626a9,0x979a236990172401,0xa3a940169a236010,0x406962332d640179,88227245054321206,0x7229360139723699,88323160079939849,0x8a7231a401397236,0x6a94013972340139,0x66a0163a94013963,0x151d62360189d623,0xd7236a9990172360,0x36013a6236990110,0x293a901623613a52,0x36b901628c360162,0xc36016236f4e0162,0x1096236a90109726,0x236010910d723a90,0x613d0162301ea096,0x5d601623610cd523,0xb01623605e016234,0xaa0162360b152360,0x17236b3d4017236,0x62361a01623a91a4,0xb3d40162303d1a01,0xd40162340116d623,0x163496a9401723f4,2321040]
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 1807 [0x1f701f6601f00a02,0xa00a20a01f901f80,0x673c01f7b01f4020,0x1f400a4070a02370,0x29190f40934930b0,0x474c01f301fd01f,0x90fb97e01fb96429,0x907661d729401f72,0xa319b91934f01f1,0x11f301f381901929,77110958052472832,0x1f1902501f2c0f19,0x11f193601f019011,0x80311f801f601f82,0xf190411f901f211f,0x190190192a01fdc0,0xa02900a00a0411f,0x7090a40370a020a0,0x370a02020270a070,0x5405630707270a07,0x50611f511f303490,0x453054043001f61d,0x403493b01f04203,0x811f503490711f09,0x4101f0a0911f711f,0xfa11f8090a40a848,0xf9ab11f042904d01,0xf190511f0a197390,0xa192036df0f57df0,0x90fb970a07ff0f20,0xef0f611f0a011f74,0xe01f3201f50ff0f5,0x202c11f00a02590f,0x262a92020230d11f,0x693a026926069069,0x2013a71d0231202,0x81d12123a692cb12,0x2069069020121f10,0xb3a0240121212120,0xd023120203a6920c,0x2221f1202013a71,0x21f1081d12123a69,0x20221f3a03a0203,0x2069023a0690203,0x202693a069121269,0x6906902020269069,0x269040202020302,0x6926906902020269,0x269069121269202,0x2606902023169069,0x1d202023a04213a0,0x1d120201a1d02319,0x6902693a0246902b,0x1fc1d10242b1da1d,0x1921f025191d0282,0x21f1203020469020,0x24042b21fc1d142a,0x120a21f921f69021,0x2420c21f12013a02,0x51043a040c21f3a0,0x4cb5d21f2010213a,0x69f60f202099c11f,0x914296912121091d,0x5d11f01020206916,0xa72f21fe21f6971d,0x970690131f4031f3,0xe21fa1d60dbc6926,0x50d5691216916917,0xd21f6920250f202,0x21216916917231f1,0x29231f692331f697,0xd6970dcc74cb431f,0x241414143a124b1,0x102f21f10290203a,0x29121293a531f029,0xa1020293a631f241,0x29431f031f4081d3,0x24450f2293a69021,0x6940469121f731f4,0x217142470172131f,0x50f271703ac1d420,0x821f693a269270f5,0x269069024831f3a,0x1f4a0e964a469402,0xb31f2904a4a31f93,0x21974d31f19c31f0,0xaf31f2e31fb9ba0f,0x24a02b947a4041f3,0x32024a26e31fb31f,0x3620f31fc31f931f,0x41fd31fa31f32020,0x4241f141fe924a60,0x1f3020e960e920e9,0x32e96241f3202814,0x30610e940e90204,0x1d320aa30130d1d3,0xe1d020eb2db3202d,0x890689190629049,0x290cfb0590590603,0x9e1d395a01f1d059,0x931310139060f1d1,0x3903908159312013,0x939193919c0d0202,0x2d105a602905a602,0x1010390180302300,0x8120139313903902,0x9363632039959802,0x41f5902939639015,0x99942d32d22d12dc,0x9ba399020399dc34,0x2ec53103512d9939,0x1f4903022daa5303,0x3103995352050125,0xf91c351f32d535fc,0xd301049f932023,0x152d3b5142df93f9,0x39943435036751f3,0x6f93430953409304,0x51f251f039013539,0x5964340459014313,0x134932a62d301c49,0x9320349301951f49,0x9939910d31035ba9,0x3aa5052b50f5372d,0xc51f4901493b51f5,0xf9fa495310132023,0x53d50f520354bf93,0xdf51fe51f5310399,0x2050b35399349382,0xd206b3101305b535,0x3012adb349349362,0x2d30931349361feb,0x5b59e51f4bb51f7,0x561f0303461f361f,0x761f510303661f53,0xe1d01306b3092d10,0xfc51f391010561f3,0x8101204310135f51,0x3961f10103082d49,0x71368901961f1906,0xf461fc41f0fb7901,0xfd61fc61fb61fa61,0x1f00cb90a2d79e61,0xa4371f271f171f07,0xfa61f571f0471f41,0xfb61f12d59103071,0x3c2db2d22d031171,0x2d63271fc61f7b10,0xd371fd61f590d2d3,0xd103010104e61f42,0x561ff1d6471f4a2,0x9d2dc2d10161571f,0x18ba399302022b9,0x2a71f65310163208,0xf803813bb0f18120,0x2680b71f3819a71,0x5380d20d50130535,0x1f6c71f36b2d19aa,0x95f71faa3e71f5d7,0xf3671d19d0d3651,0x19c71f251f39194b,0x1190202391939c2d,0x537b5352051b3613,0x202cae2d34931010,0xb0f1202801639930,0x103381f1281f013c,0x39039039e2d61910,0x961f351f111f5b0f,0x81f396481f419d2d,0xa86381f0581f3902,0x1c8cbab39642960c,0x3060306060303030,0x52d002d806103630,0x202689603b3192d,0x2981681de0d02026,0x121f1c0f02021016,0x3916386751f33b8,0x3020248016390703,90926743459731609,0x2810918120143901,0x606063943914120,272177457]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := decS s10_W 170 [86085314797015062,0x15c6349a94016234,0x1723a940163a940,0x9640110d72302d64,0x40b01623401cd534,0x6401723c0d401623,0xd72da34960172ba3,0x340170d623640170,0x1e1d623a3d40162,0x1ec5f1d36015236,0xc7a72361a01fc736,0x523bad601623601f,0x6360115e53cad601,0x36061d162325e601,0xcc7a72361a01cc72,0xd5236042d523601,0xa016219615523608,0x172196018a621961,0x1949601621936a90,0xa3601520a360162,0x196042d5360171d5,0x66a0162196080d52,0x1ea62196a9016219,0x152190a601621960,0x71960171d5190a60,0x236014a62360154a,0x236139562362b016,0x61a01562361a0157,0x60157a62eb601562,98700012402251122,96303240086647350,96306229327307926,96306229192042169,0x901562613955262b,0x1a01726015ea626a,0x69a236017a79a236,0x332d60169a36a901,0x72360f9523606952,0x36013972361a0139,0x8a723601397a72eb,0x36a9013962360139,0x145e72361a0135e7,0x361ab3d0172361a0,96237106367365474,0x172360116d62361a,0x1a0110d7236a91a0,0x5c7234961a017236,0x5236065e52361a01,0x2eb3a9016236075e,0x2d36015292d36016,0x6d36016360185e59,0x17a6236a9017a722,0x236017a10d723a90,0xf4d60162301ea7a6,0x31d623496018a723,0xc63496a901623601,0x2395e601636a9015,0x60110d62302d6016,0xa5e523601cd5349,0x6016236c0d016236,0x72b5e34960172ba3,0x170d6234960170d,0x55d5236037d5236,0x5e01623612cd5236,0xd01623d5e015236c,99706175445153443,0x1623614d01623496,0x233cd4016236b9d0,0x24d4016234014cd6,0xd6224d3cd4016249,0x5e34016224d4014c,0x4fb01624fb01562e,0x3a5634fb013969a3,0x8a62e90157962401,0x240154a797201579,0x157986242b015797,0x979623017900d620,0x962340f979623406,0x2fb015796230b017,0x1397969a3fb01796,0x96230154a7973fb0,0x232b0179623014a7,0x13a5796249015796,0x1579620154a79620,0x952332d0179622b0,0x96230f9795230697,0x62301f5e52ba3017,0x3d5cd016235cd401,0x4a6234903d016230,0x1562342b01623401,0x4a62e94015624940,0x586242b015624015,0x163494016cd62401,0xba3465d1623406e0,0x4080d5524042d552,2]
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 1447 [0x193942103919510,0x201481f394391909,0x9011960193139161,0xf6365a0119313903,0x65a17471581fb71,0x8459642960890606,0x1713662d89096864,0x92025a1031681f30,0x1951f5aea75a073,0x24a203024a239039,0xa81fb31f981f881f,0xfe31fea0f2b81f19,0x81f8032d81f3ac81,0x8202036c81fa81f8,0x6060d81fb81f981f,0x262626060606060,0x3f81fe81f0e90232,0x26f81f3202e81f82,0x2030f2d30302323,0x2d3030202503d032,0x23d13d3802cba30f,0x189930202570f99,0x849390df91083208,0x391931591f312c02,0x1691f8130302101,0x1791f6113d30303,0x30202770f2a10301,0xf813123d32a30202,0x3032320230303891,0x93030f2d30303032,0x1ba89930202870f9,0x9991f812c0390280,0x180802802d120103,0x1a91f8113d30302,0x20202970f2a1031,0xb91f8123d32a302,0x2003d533d2030323,0x1f31390159010361,0x1f0507b5903010d9,0xa1f43df91f0303e9,0x5654934932a1f4b1,0x3ba899020299160f,0x230d531013f91f99,0xd4943daa53030323,0x9535205034a1f153,0x1a1f535360f31039,0xe2d613536a1f5a1f,0xd7a1f312a1f2c301,0x2d203b31015a1f53,0xa1f498ca68a1f315,0xd13010305333d506,0x30501aa1f4912a63,0x495303051ba1f491,0x13ca1f535205460f,0x63d120ea1fda1f10,0xadb01003d1fa1f49,0x490b1feb13105012,0x4b43d72d03011b1f,0x1f032b1f0b1fca1f,0xa1f53d661f532c3b,0x1013b1fe1d03101d,0x4981092d120761f5,0x1f1010301490ea1f,0x14b1f1901910634b,0x1fe91ffb01361890,0x1f7b1f6b1f5b1f2b,0xbb1fab1f9b1f0c8b,0x9b1f5b1fdb1fcb1f,0x1f6b1ff91f590103,0xeb1fb2d43d0231ab,0x3bb1f7b1f7b10301,0xf105930fb1f1a1f6,0x61db1f04bcb1f8b1,0xf03b1f2a1ff1d101,0xf881f1a0ffb1feb1,0xca0f299381c1f0c1,0x839192c1f080e81f,0xf139119ea1391202,0xc0f1812084c1f3c1,0xf813198393018186,0xf81602c1f80164c1,0x19060303623233c1,0xf19c71f53d396b0f,0x1191202391939eb1,0x136a70f560f13613,0x230303614a1f3119,0xc1f1ea0138c0f120,0x9039e2d619101035,0x5a1f411f7b0f3903,0x6c1f3919fb1f4b1f,0xc1f07c1f390ea396,0xac0f3988960ca865,0x11912026a1f8221f,86009404480263702,0x19032028c1f6101,0x9197a1f591f39101,0x131013912016c1f3,0x190106190391613,0xfea19105a0606039,0x1905a08107c1f4c1,0xc0f0202626206060,0x8a1f8593b8321fc,0x3d33d18901868018,0x60ea681f12a01366,0x5a30303013202103,0x8c1f2c1faa1f691f,0x303030303030301,0x190606023030303,0xc1f019393c1f1931,85602091552314265,0x1801ba1f30202313,0x3010301080095903,0x1451308901800936,0x91010d1d3013ac1f,0x35910591bc1f0108,0x98baa35013535025,0x35013052ac1f3534,0x73d3493531013202,0x9db31ec1f8920101,0xd1f5103fc1feb10,0x9079080890308b30,0x790fb79bc1f07907,0x601a00cb901a0b90,0xd1d031d1f0891089,0x890293010d1f5131,0x12d1f05905901010,81082768008224784,72922914043803905,0xd1f3aa53535383d1,0xdb134d1f10135021,0x3eb0105983d12010,0x9fb0891891055d1f,0x8918901a0c2d1f07,0x90302a02a183d890,0x1010391931019313,0x936120096d1f19,0x5052538a14009039,0x13498a1201014934,0x9304509493050404,0x890890100901034,0xf2d303023278a4]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := decS s10_W 194 [0x4014a621940154a7,0x415621942b016219,0x562194139569a219,0x1d50a4015520a401,0x621941590d640157,0x94159c62194d0d15,0x54a621941b1d5621,0x622d219415621941,0x942b15621941511d,0x401621932d401621,0x6962ba340169a0a3,0x6219340f96219340,0x19ba40160a340139,0x4015c521920d0152,0x40160a34017cd60a,0xa34019cd68cd0a3,0xa340160a3401acd6,0x80d50a34014a6ba0,0x21940100d624042d,0x9406959a190a4016,0x40139621940f9521,0x1d521940b016190a,0x90a4017cd60a4017,0x9cd68cd190a40161,0xa401acd6190a401,0x14a619ba0a401619,0x5219bcd015190a40,0xd4015719bcd0171d,0x72340d0d90d623cc,0x1590d723e940190d,0x2401590d09722940,0xb1d9c623dcd40157,0xc723e94019c72340,97320622317896025,96303942111156004,0xa7340191d5686d34,0xe999015623e94014,0x9015872e9015c962,0x1572393d4015723e,0xe940155c7249e940,0xd401623e94013972,0x962290158a62393,0x562340db5620158a,0x62ba34015723400c,0x231c401572ba3415,0xb014a622d34014a6,0x9722940154a7342,0x2340db4a6240154a,0x23400c4a62340db5,0xc4014a72ba3414a6,0x1d56234096d56231,0x6234015fcd72340a,0x4c3d15622d494015,96303005808285475,0xd6232d401562312d,0x401511d7342b0111,0x56240150911d7229,0x42b0155c64942b01,0x2b013969a342b016,0x2b016242b018b634,0x157342b015c63494,0xa240150979a22940,0x695623401500d79,0x139572340f956234,0x7229401395724990,0x1395c97240139509,0xa415526a40156240,0xd01562401551d626,96302444266791946,0x15624011ad5628c4,0x3d62015809626c40,0x6234010dd6240152,0x45d401562341dd01,0x1b0d62340147d62,0x15872340b0157234,0x15624aa015624aa0,0x552ba4941562ba40,0x724941557d62ba41,0xda401562da494015,0x37d552416e01562,0xd015624055d5524,0x4015624c3d155232,96020406310609421,0x1562414d015622dd,0x40d0d590d62ccd40,0x90d72e9401590d72,0x2401526e62401b15,0xb1d59c62dcd40156,0x9c72e940159c7240,0x2ecd401562401b15,0x40191d5586d40155,95997682747572566,0xa6240139550d72e9,0xe940154a72e90158,0x6e572e9401511d72,0x940156e572e94014,0x39579a2e9401572e,0x62e96b01562e9401,0x993d401572e90158,0x566e7293d401562e,0x62401576e62e9401,0xf4d401562401586e,0x3958a7201b158a62,0xd72401b154a72401,83832686042092817,0x39579a2401b15724,0xa6201b15862401b1,0xa6240db55240db54,0xa62400c552400c54,0x1c40154a72ba4154,0x6d154a721c401562,0x4a642b0154a6240a,0x24096d5522d4015]
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 1458 [0x20155903d0210720,0x3915352140210591,0x7598a78908909010,0x305902594c3c050,0x232a8a113d30101,0x3d32a30202322a35,0x420c92030393d2a2,0x50e90504c92c92c9,0xa2454d90d9402d94,0x1f4525cd1fbd1f24,0x5940925059ed1fdd,0xe1ffd1f05095594,0x7408a71e1f8945a,0x7140254395202527,0x18918a4010789071,0x903c7902e1f7902a,0x4e1f1a3e1f07907,0xe1f5e1f01a01a4c4,0x710210590595e1f3,0x30303027891718a,0x7a9070106a206a23,0x10690269021200a2,0x23789193d7172069,0x5917e1f216e1f01,0x171021802892031,0x1f0793c8e1f01071,0xfbe1f01a4cae1f9e,0x591023159be1f9e1,0x9089089002d89102,0x26a21206a2303018,0xa9ce1f02a070706a,0x9102690727270a27,0x293d891707206906,0x591ee1f21de1f01,0x30302591590b70f1,0x1f43483643023030,0xf40f1fd94c9d90fe,0xfe1f4348364d91f1,0x1f3f1fc90c92f1f2,0x4540404580e9544f,0xf1f420954bd1f505,0xcd1ffa0f52545422,0x354296f1f5f1f454,0x3098f1f57f1f3545,0x305958903430934,0x9bf1faf1f549f1f5,0xf1fdf1f3cf1f5034,0x431591190202596e,0x4094358f1f450903,0xdd1f40795f1f4045,0x1f424002fff1f090,0x2f092ed1f42b96f,0x2a708933d10202f1,0x36473747409042a0,0x402f0302f0904348,0x2f47102fff1f101,0x247202f002f602f5,0x2f107900979702f1,0xf702f1410109b980,0xfd1f505454043802,0x2f0519529500954,0x902f095090e1f54,0x4902f00958543453,0x590590404090a02f,0x4b02f49483189640,0x9401e1f402964043,0x13498a14070b02f4,0x2f349590302f090,0x1054b02f59d02f4c,0x2a1009f02f043a3d,0x931091091050105,0x2f59103014930090,0x90012f4989643401,0x91fc41f0a2ddf1f7,0x2f212f112f03c79e,0xb94ef1f1a412f31,0x2f0612f512f404c4,0x212f12db3d010411,0x5922d031493512f,0x2d1c3612f312f5b1,0x5342d4412f593013,0xa399302029940d43,0x34101399b3d0999b,0x94812f843097f1f,0x209809912fba391d,0x3052023431093120,0x2fc3d449a12f3101,0xa1d01da12f3049c1,0x6d0f12025050308b,0xd12f35014350253,0xf30938d0f1202505,0x1d31ce12f096bd12,0x4143f12f1404b1d1,0x4030390390590590,0x505a02950230022f,0x893b409290459429,0x152d896891c3d894,0x308631e12fc12f43,0x222f122f4096404,0x62d01073043751f4,0x912a02a183d8963d,0x899f1f417412a134,0x202a3da02f090371,0xd10171c1d21d0720,0x5431748a7412a93,0x349821fdd0f02025,0x303030303173d490,0x1f40300934302964,0x1543493f02f059bf,0x103030322f494305,0xf2422f423034803,0xf4c9522f0a0f05f9,0x32348040404d9622,0x22f058a0f0422f40,0x4c9522f622f9a0f7,0x25454bd1f2030358,0x9325454cd1f722f,0x537f1f5431090202,0x10b3d1034509822f,0xa22f509372d4922f,0xf1fc22f49f1fb22f,0x503e22f4d22f349b,0x32ff22f30149352,0xf343059b51f03149,0x232f449049309132,0x921f0e0f3049332f,0x30595049430498b,0x2f490491e0f12025,0x1491205491349343,0x414149f12f124045,0x4490914120209391,0x93015454094822f3,0x2f632f4b4532f105,0xf59c22f489d22f73,0xf31202531054832,0xfa32f932f310313e,0xe51f05b82d310b32,0xe0f349382dc32f09,0x32fd32f126ba21f5,0xf09dd1f0404f32fe,0x42f042f10632fa22,0xf09ed1f2424242f1,0x42fd32f42732fb22,0x914a3d1089342f0,0x459342f142fe32f1,0x9b21f7e0f0202303,0x2f10173d490ec1f4,0xa3d148949242ff3,0x5442f09a02f04105,0x5454fd1f542f0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := decS s10_W 222 [0x4015fcd6240a1d55,0x2d0155212d401562,0x1511d6296e015521,0x9569a42b015642b0,0x62c9d4015642b013,0x524069552401500d,0x62a6e40156240f95,0x13d401562401579d,0xdd0156240150dd62,0xc6e62401b6e56241,0x587243dd15524015,0x240147d56240147d,0x15b0d624015b0d87,0x1d017240b0156240,0x293401d017234990,0x1c9723401d010972,0x49401d01623401d0,74698844534276451,0x62340d6b0162340d,0x940d4017234dd401,0xe62340d4dd016234,0x940d0162340d01d6,0x8b62340d01cb6234,0x62294018b6249901,0x4018bc9624018b09,0x4018b6234018b872,0xe6e624018bcb6249,0x2b6d4018b624018b,0xad18b624018bf6e6,0x8b624018b4a62403,0x1624018b86246b01,0x23401a5d62307e40,0x405b16229305b187,0x5b162344ad0168c3,0x976c3405b16234b9,0x13d45b162305b180,0x5b172340b5b1623,0x172ba345b16234aa,0x34945b162da3405b,0xb16da349405b17ba,0x4990134d723414d5,0x97229340134d723,86936834516456269,0x7e69a236a4017234,0x9a234013a7234011,0x34b9017227e34016,0xd096237e340169a2,0x723447e016230100,0x3404c172349904c1,0xc9723404c1097229,0x349404c1623404c1,0x93404c62349904c6,0x4cc9623404c09622,0x44d6349404c52340,0x22934044d6234990,0x44dc96234044d096,0x962333d990162340,0x345dd0162333d010,0x57e62333d5dd0162,0xa0d4990162333d01,74698799759753570,0x62a0d401c962a0d4,0xd40162a0d467e01,0x2a0d40187e6277ea,0x7e0162a0d40197e6,0x1d62b7e34016234a,0x23401c7e68c34018,0x4940166c340181d6,0xa623406967d63d7e,0x2340694a6234069e,0x6939723406977d6,0x2293406939723499,0x39c9723406939097,0x72340d3d16234069,0x3406917234990691,0xc972340691097229,0x34069e7e62340691,0x9d3d623406974d62,0x6234069f7e623406,0x2934069623499069,0x69c962340690962,0x69862346b0696234,0xcb62349406962340,0x2340f967d6234069,0x40f94a62340f9ea6,0x93972340f977d623,0x9340f9397234990f,0xc972340f93909722,0x34990f962340f939,0xf9096229340f962,0xf962340f9c96234,0xf962340f9862346b,0x62340f9cb6234940,0x8e40162313d4139,88227235560134179,0x2930139ea723c0d4,0x1396230139ea0972,0x6231c4013972ba34,0x318e01523414d139,0x4013972340149d62,0x3a723401b4d6236a,0x2930139872340139,0x9013972340156d62,0x97234b91396234b,0x34aa013972301398,0x128e72da34013972,0x36a401d5d7236a40,0x4d401726a4018a62,0xe723e4d4016236ae,0x448e016236a40138,0x9d7234013a99d723,0x3013a8a6234013aa,0x58e7234013ab4d72,0x23468e016234013a,0x2930b01623013a86,0x8e34016229aa0152,0x8e723488eb901727,0x34a8e016234b9019,0x56d7b8e234b90172,0x623b90186234b901,0x30159d862c8e3401,0x84d016230b010962,0xd18722ad34016234,0x7234076d16234076,0x47ad0162340169d8,0xdd86234016dd8723,99706755266789398,0x2494aa0162320daa,0x87d62349d8e4017,0xda340187d7204d34,0x27d62349e8e40172,0x49f8e4017234075d,0x172da340175d723,0x497dd01623497dd4,35]
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 1684 [0x542f05095090e1f0,0x4832f49480580453,0x832f4941e1f0313,0x50442f09f02f0403,0xf361f10105052a10,0xfc1f4902020980b1,0x32f4980430913030,0x532ff22f922f3c09,0xf44c2b1f461fa32f,0x135052130b32f032,0x661f134309343410,0x93022f04030132f3,0x9493009504904034,0x4941030303030350,0x815030350214953,0x9340222f122f4493,0x61f409232f494890,0xf332f1431890d1f7,0x32020292d4910c32,0x842f203742f642f0,0x5208018990202720,0x9436390639651016,0x202139139610989,0x9651016520801899,0x9018015013961063,0x525350959943949,0x14520501942f3945,0xf94f9a42f3956510,0xf3645451f9343095,0x42fd3d140a42f942,0x430959940390139c,0x42f4505253959939,0xf9095f94101e42fd,0x51014520395f9394,0x52fd3d120f42f39,0x10d42f3945109139,0x10f42fe42f104510,0x502839839990202,0xf6152f3955950545,0x52f942f30352f252,0x5202131391642f1,0x42f452f391390539,0x552f395055953957,0x3452f0131391842f,0x30a42f329630552f,0x3829252f06101391,0x71d3d091352f0436,0x20357159c42f396,0x1092902020202303,0x1071291891201890,0x9189170726371930,0x72652f310515958,0xf78297652f298917,0x804896484012fc21,0x2052020302029629,0x852f20202752f03,0x2027052072020202,0x2950520929095990,0x72952050952f7195,0x5f92027295a52f70,0x207202020919f909,0x9942095091712a05,0x9719529505429095,0xf9095f947295745b,0x2082989902024294,0x2024298994365765,0x4365765208298990,0x195a505460902999,0x9019f94765745207,0x54290959945a4f90,0x2957452071952950,0x204294f9095f947,0x7075a50528095a99,0x20215a61952f752f,0x852f75a757055a05,0x1f00f1015a1a52f,0x179bc1f0791b52f,0xf01d52f79101c52f,0x2f1062f01f52fe52,0x791262f010107916,0x2f791a010143e1f0,0x9b9362f1010101e5,0x63009204101f52f7,0x2803020209462f03,0x202562f462f83020,0x420263762f662f03,0x62f0790790793430,0x79962f0790790798,0xc62fb62f0790a62f,0x790962fd62f79079,0x9079079f62fe62f0,0xf079079079072f07,0x12fa61f79272f172,0x72fe62fb62f79101,0xf790212f79b61f03,0x72f079101572f472,0x10790872f772f796,0x2f312fc61fc62f79,0x1a2d790790962f97,0x412fd61ff62f790,0xf0a72f7910179079,0x79b72f101972f572,0xc52fb90179010101,0xa101b52f011a01a0,0xd72fc72f0571f141,73387896523088628,0x1795e1f01a1062f,72341024015022337,0x101d72fb979f72f1,0xa4071f1a0082f479,0x12f1a171f9a1a101,0x9101282f182f1a05,0x271fb9101a0382fb,0x1a41a4482f612f1a,0x1a01a41a371f4101,0xf282f0141a1011a0,73387282342614146,73747925713293338,97193885813254401,0xc2d0782fe3d3782f,0xd293882fc72fe52f,0x2f1071d72ff52fd2,0x2601010106e72f16,0x272f5931d1812101,0x210121b3d590082f,0x2f472f51041d1591,0x982fe3d59b2d6318,0x5912101282f572f2,0xa590382f772f51d1,0x762f362f5155b7bc,0x2f590f72f50d872f,0xb597bd21fce0f588,0xa82f0a82f5905055,0xa72f482f972f2936,0x2fb72f982f034104,0x82fb82fe98403158,0x4a84324b984d82fc,0x812fe980c70fe82f,0x8912f39838340830,0x120281f82f303913,0x983914139010b11f,0x90202800929092f3,0x9d71f25d90098912,0x192f636d9e71f05c,0x5163392f292f7535,0x202719503659f71f,0x92f0492f65105391,0x1f2f0f08b692f365,0x896031f4f0f8b3e2,0x9e3d252f592fc12f,0x60f4089060c3d892,0xf21f5f0f743890f9,0xf3c3d4792f84131f,0x92f3982f7352f692,0x902d9b9589170728,0x951053901202c95d,0x92f652f891505958,0x2f2951559caa92f9,0xf3cad92fcac92fb9,0xb231f6f0fa90fa60,0x170726ba82f552f6,0x31f2908293829789,0x6c92fb92f290933,0x929e12f896431f29,0x4168f0f1201b60f8,0xf40891891891f12f,0x531f29a903789022,0x31f06290a0a90a96,0x9364545098914296,0x8401294910451294,0x98731faf0f080202,0x2f590222f122f845,0x4329648415918179,0x92f4031613412936,0x6a12e92f4037690e,0x939614313961]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := decS s10_W 16 [0x97d172ba3497d16,0x23498dd40172da34,0x4a57d623498dd016,0xc6234940db62341,0x23491c4017234940,0x1c1d72da34014a7,0xe523401c1d623494,0x623401e3d6234009,0x1e3d52320d01e3d,150757971235]
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 635) (nx := s10_x_5) (decH s10_P_6 89 [0x9c42f36f92f1d3d4,0xf92f171710371715,0x2f1209790a2f1009,0x1a2f0a2f3909b91a,0x20217681f1059391,0x6831fbf0f1591596,0x6089060790173d59,0x9629060434060890,0x30302a2f89296062,2]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := ((((((s10_d_6_0 ++ s10_d_6_1) ++ s10_d_6_2) ++ s10_d_6_3) ++ s10_d_6_4) ++ s10_d_6_5) ++ s10_d_6_6)
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_6_0 s10_l_6_1) s10_l_6_2) s10_l_6_3) s10_l_6_4) s10_l_6_5) s10_l_6_6)
def s10_x_6 := toC16 s10_d_6
theorem s10_n_6 : 1263 = s10_d_6.length := by decide +kernel
def s10_P_7 : List (List Nat) := [[35,28,29,10,38,37,32,30,0,13,5,6,4,36,15,1],[8,26,12,17,20,2,27,24,39,7,23,18,11,21,9,859],[3,25,637,863,619,872,156,361,362,705,709,819,860,861,865,889],[120,135,186,198,363,375,389,413,493,504,526,546,614,615,616,626],[643,646,669,678,685,730,831,840,874,875,893,1015,128,157,158,159],[160,170,394,424,461,533,534,552,585,625,627,639,654,666,684,694],[700,747,845,862,864,902,909,948,954,992,1031,1062]]
def s10_d_7_0 : List (List Nat) := decS s10_W 68 [0x330d0152330d4016,0x39e4015230129e52,0x24017b5234017b62,0x23401fa6f3d34015,0x23403b4b63401fa5,0x99013b75923403b6,0x9722934013b7234,0x34013bc97234013b,0x13b872346b013b72,0xb723494013b72340,0x348902a6234013bc,0x6489017234890762,0x9017972368901623,0x172389017962348,0x2194890162193489,0x4890156234890157,92858307983966562,0x19c623459e016234,0x2d623441d0162340,0x234998901723401b,0x9010972293489017,0x172348901c972348,0x348901872346b890,0x1cb723494890172,99699904793949321,0x623479e0162369e4,0x23407d9623460d01,0x3601d96236401d97,0x79d962340179d972,0x962193401d972301,0x234015d97219401d,0x49901d9724015d96,0x90972293401d9723,0x23401d9c9723401d,0x1d9872346b01d97,0xcb72349401d97234,0x523bc401623401d9,0x1523089e1523bc01,2727488]
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 1131 [0xa20f920f820f38d9,0xf30c20f31b20f30,0x20f3e20f8d9f90d2,0x230f2130f30030ff,0x8d91801d918d9181,0x60330f5016353615,0x30f530f5a8d9430f,0xf930f09830f730f6,0xc30f8d9b30f60a30,0x40ff30fe30fd30f,0x40f2240f8d9140f2,0x640f540f440f8d93,0xf03010d9059740f,0x940f0d9840f02133,0xd40fc40fb40fa40f,0x840f050ff40fe40f,0xf350f250f150f0d9,0xf650f8550fd98450,72630787359438672,0xfa50f840f05a550f,0xfe50fd50fc50fb50,0xf5895160f060ff50,0xf55a820f795a0260,0xf940f5440f19530,0x360f589b50f58965,0xf65a363a5a405a89,0x540f7460f65a0630,0x63a63a750fa40f6,0xa04560f5a63ac50f,0x5a62606261660f65,0x730f6920f5a67940,0x79850fb40f6640f7,0xa0760f5a679d50f6,0x9954045a99525355,0xf5740f29830f55a3,0x99e50f599950fc40,0xa20f7910860f405a,0x40f0590240f5a05a,0x3960f4045a05a02d,0x30f0101030456420,0x50f0e40f259340f9,0xfd20f04760f560ff,0x330f50a60f401130,0xf02f40f059a30f51,0xf45a0579b60f4060,0x6230f5a05a201c60,0xf060050f259b30f,0x70ff60fe60f02d6,0xf370f270f028170f,0x2770f670f570f470,0x20a70f970f27b690,0xc70fb70f01202020,0xd69f70fe70fd70f,0x202280f180f7b023,0x80f480f380f02020,0x69069202692680f5,0x207b20690692027b,0x26908b6902020269,0x80f2690690692069,0xf069020202028b08,0xda80f69202692980,0x28b69180f970f030,0xfc80fb80f0202020,0xf80f208b2e80fd80,0xa70f290f190f090f,0xf01390f3020280f,0x23590f2693205949,0x6902103026920123,0x90f690f020202020,0x90fa90f990f890f7,0x50d40d2020202dab,0x20289589570d60d,0x691a0f05270fe60f,0x2f920f90b80fb70f,0xf06940d19690f69,0xf020263a63a692a,0xf69c70f3a370ff6,0x6926923a0f690c8,0xa0f6950d7790f069,0x6a0f69206905a0f4,0xf06926906907a0f,0x470f070f6796798a,0x890fd80f69d70f79,0xd692029a0f6960d7,0x9569080d69069230,0x70f5570f170f9959,0x70d29990fe80f69e,0x9059a90f06920269,0xf6980d2026906906,0xa0f01203670f2ba0,0x2020770f2699a0f4,0xf69059b90f012020,0x920269069080dca0,0x202020206906926,0x90210301da0f3069,0xa0fea0f20202020a,0xb0f2b0f1b0f0b0ff,0xf5b0f4b0f0a50f3,0x29b0f8b0f7b0f6b,0x9b7902012020202,0xfdb0fcb0f0bb0fa9,0x202025a95fb0feb0,0xf1c0f0c0f9b02020,0x25c0f4c0f3c0f2c0,0xa907920a9202020,0x202020202a909b79,0x20a920a92a92a99b,0x90a90ab500c0fa90,0xf0202020207c0f2a,0x8c0f2a9ab1c0fbb0,0xfa9202020201020,0xfac0f50ab507959c,0xf5ab202020202bc0,0x505156950dc0fcc0,0xf5895ea0f195a92,0xfa9050fc0fec0f4b,0x3a6a90d0f0a95cb0,0xf73a0a90a93aa969,0xdb0f5b0f3a63afa0,0xd0f1d0fa90ac0fa9,0xf792a90a903d0f2,0x9697965d0f0a904d,0xb0f796790b0f779a,0x26d0fbc0fa9eb0f6,0x5a905a95a95250a9,0xf59951b0f295a969,0x9202a95a9fb0f7b0,0xa95202790a90a90a,0x2b0f059012032795,0x2796d0f2d0f8b0f,0xf3b0f0595020202,0x920a905797d0f59b,0x202032032a90a92a,0xad0f9d0f8d0f380,0xd0f30cd0f31bd0f3,0xed0f80202032f90d,0x21e0f300e0ffd0f3,0x8012181801212e0f,1]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := decS s10_W 64 [0x62409b1523409b16,0x340ab5a62340c2d1,0x3405a623404b5a62,0x15a723405aca6592,0x22934015a7234990,0x15ac97234015a097,0x872346b015a72340,0x3494015a7234015a,0xbd016234015acb72,0x5d6d6d340152340,0x7d6340105d523401,0x62401a7d5623601a,0x21d0179623621d01,0xd4016234011bd623,0x62321d4015721921,0xd15d4017221d4015,0x9e62315d40162321,0x623b9e401623401a,0x921d401723401c9e,0x40162344bd016234,0x162325d40162321d,0x2360152d6236bd40,95373987965129430,0xd623401552d72194,0x4940152d72401552,0xe9e16234d9e01623,0xd5623601b7d62340,0x623453d0162401b7,0x234014b6238bd401,0x340ab7623401e6d6,0x601ab6236401ab72,0x1ab62301ab79623,0xb5623401ab572194,0xb723401ab872401a,0xc7d360162349401a,0x1f9e62c7d401562,35932568904244]
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 854 [0x6158020202020202,0xe0f603e0f5016353,0x7e0f6e0f5e0f2a84,0x60ae0f9e0f098e0f,0xe0f802020202be0f,0xf0ffe0fee0fde0fc,0x3f0f22f0f81f0f00,0xf0f213e0f03010da,0x217f0f6f0f5f0f4,0xa02a0202a01022a2,0xf0faf0f9f0f8f0fd,0x60fef0fdf0fcf0fb,0x1f101f001fff0fd,0x1ff9896989301f2,0xf5898d0f2a891894,0x958954f0f19895e0,0x89001f8f0f2a2028,0xf62a366962a402a,0x65f0f7501f62a06e,0x1f9f0f060626263a,0x1f62a04601f2a610,0xa0801f6260626170,0xf69d0f2a6696402,0xfaf0f67966f0f77e,0x93992a0901f2a201,0x969994042a992029,0xf29998e0f5992a39,0xfbf0f2a9959957f0,74874491333350145,0x202f0f2a0ad0f2a,0x4203b01f4042a02a,0xe0f2101030c01f2a,0x1f601fcf0f03f0f9,0xf4011e0fdd0f0490,0xae0f5013e0f40d01,0x1f4df0f020590c90,0x1f01f4046042ae0,0x2be0f62e0f2a02a2,0x912182011f121260,0x121210211f111f1d,0x102411f311f1d912,0x11f2121311f111f2,0x1f218011f21611f5,0x1711f03021411f21,0x101230301811f380,0x711f301911f02010,0x5101012101010a90,0x10101a11f06911f0,0xc11f017a10b11f10,0x901f90790201d11f,0xe11ff90811f1010f,0xf5010b11f1911f50,72391854683393809,0x9301f11f030b9201,0x1f40120103121f03,0x32101010221f70f1,0x421f26921232321f,0x2521f1d901303269,0x21f1421f50621ff9,0x921f092821f52127,0x1f2323902121a21f,0x1283321fb21f2182,0x32121232123521f2,0x2c21f52101212121,0x12721f51202421f5,0x120e21fd21f21212,0xf52f21f52021217a,0xb21f259a21f51821,72340718551716129,0x31f031f010101201,0xf231f2d920101011,0x3d92692012123331,0x1312531f1431f321,0x10d90210130631f3,0x731f239212023212,0xf931f2392021831f,0x31fb31f232123a31,0x12121e31fd31f20c,0x1041f20f31f23212,0x1212241f1141f212,81981722103779842,0x31f212441f508521,0x1f20828212120182,0x1f331f215641f154,0x12324741f2192153,0x1f21731f25920132,0x1f25920595212193,0x91a31f252841f583,0x10103941f1010100,0x1010101018010102]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := decS s10_W 62 [0x6d340152349bd016,0xd34015235d34016f,0x5d7d623601d7d635,0x14b72347c0162401,0x2307d40162307d40,0x40abd162340175d6,0x74b623402a4b623,0x14b62364014b7234,0x4b623014b7962360,0x6234014b57219401,0x234014b8724014b5,0xd2d01623494014b7,0x2ae6231ae4016234,0x12a7234017623401,0x797236012a623640,0x23012a796234012a,0x4012a621934012a7,0x2a56234012a57219,0xa723499012a72401,0x4012a09722934012,0x12a7234012ac9723,0x7234012a872346b0,84103234428600618,0x6016592364017234,0x9659234017975923,0x9219340175923017,0x3401575921940165,88213346525210002,0x9017234013c65934,0x5922934017592349,0x401c975923401097,0xe0d6593401865923,0x1659349401623401,0x6234f2d016232c40,0x23bb401623f0d401]
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 1151 [0xf1d9128212a41f12,0x1d9121210c41fb41,0x41f212e41fd41f12,0x1fb41f2f41f1318a,0xc41f2120212121d4,0x51f051f01021e41f,0x210103351f251f1,85586054095048873,0x310551f1451f3013,0x9021030130651f31,0x51f0b90102030103,0x3902010b90d9027,0x8051f951f851f039,0x1b51fa51f0301030,72340173049582064,0x1f02d51f0308151f,0x61f1f51f0101e5,0x10d9102101010101,0x251f01d950285010,0x61f0280801050218,0x51f351f015261f11,72906649463001109,0x950101851f010213,0xf05d95751f059025,0xf020202020091951,0x3761f661f561f461,0x20b90210301861f0,0x20faea2390202020,0xf0bb790201202020,0x5f61fe61fd61fc61,0x2020171f2071f5b9,0xf371f271fbb02020,0x79202671f571f471,0x90bb7902b9202b90,0xb9020202b9bb202b,0x9cb502020b920b92,0x202020871f2b90b,0xb9020971f2b9cb02,0x202020202795a71f,0x2c71fb71f50cb50,0x202e71fd71f5cb02,0xb925051589461f50,0xf71f5195e60f395,0xf3ab940b95c61fb9,0x3a0b90b93ab96561,0xa0b93ab93af60f39,0x90b71fb9d61f3a73,0xb90b904181f081fb,0xb9079281f2790792,0xf3979b96661f7940,0xe61f79779b979070,0x250b92381fc71fb9,0x99761f5404b95b95,0x61f5295170f395b9,0x20b901202b95b9f,0x45b94202024b90b9,0x1f181f02ea012032,0xfa01502020202438,0x20b90579481f402,0xdb19024020b92b92,0x81f29781f681f080,0x70930301981f2908,0x3030b81f90d29029,0x8db021d81f0c81f,0xf0091f29f81fe81f,0x91f391f03291f191,0x1591f1900a292014,0xa0db190691f190,0xa891f0301791f19,0x91f01991f00adb20,0xeb09021c91fb91fa,0xf7f91f00ae91f080,0x2a1f71a1f00a00a1,0xa3a1f08eb02170,0x1f6a1f5a1f014a1f,0xd0919291972017a,0x7aa1f0609a1f090a,0xa1fca1fba1f090eb,0xf090fa1fea1f091d,0xb1f09eb2010100b1,0x1f4b1f03b1f2b1f1,0xd0d97b1f016b1f5b,0xb1f9b1f8b1fa0d90,0x19a1f0301dabb1fa,0xa1fe91fe81f681f0,0xb1feb1fdb1fcb1f3,0x19502028f0fb50ff,0x9781f0a00c1f1939,0x9cb1f19898b1f0,0x1f190a01911c1f19,0x729f0fc50f50a2c,0x70ba1f0a2973973a,0xadb1f769b1f3c1f,0x15c1f7370a4c1f29,0x170707c1f706c1f7,0xc1f700a078c1f207,0xfd50fac1f70a0719,0xf0a881f739779af0,0xaeb1f76ab1f7ca1,0x202cc1f70abc1f19,0xa3290b0d290a290a,0x9295bf0fe50f0a00,0xf2999bb1f090a293,0x20251ec1f090afb1,0xd29090d29fc1f19,0x2591d1f0d1f190ab,0xa0202020cf0ff50f,0x791f19981f29059e,0x6b1fda1f4a1f0a0,0x320359bc1f4c1f0a,0x2593d1f30a302d1f,0x1ff90891f3020203,0xcc1f307b1fea1f5a,0x52020df0f060f259,0x391fc81f059fa052,0xa0d54d1f70b91f0a,0x559c90fa1f5f91f7,0xd1f590ab0d55d1f7,0x2020ef0f160f216,0x91fd81f059050502,0xf507d1f70c91f0a4,0x1500b1f50a1f79a1,0xec1f5c1f0a351737,0x8d1f2101030d9059,0xcd1fbd1fad1f9d1f,0xf90ed1f30dd1f3d9,0x1f301e1f0e1ffd1f,0xfd959313e1f302e,0xf4a5e1f4e1f059ff,0x78d1f507e1f706e1,0x17371509e1f58e1f,0x59be1fae1f4a35]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_3 : List (List Nat) := decS s10_W 63 [0x3601ca6236401ca7,0x79ca62340179ca72,0xa62193401ca72301,0x234015ca7219401c,0x49901ca724015ca6,0x9ca72293401ca723,0x23401c9ca7234010,0x3ae4016234d1d016,0x40177234014ae623,0x177972360176236,0x4017723017796234,0x1757219401762193,0x4017624017562340,0x90177340173969a3,0x972293401772349,0x7234017c97234017,0x2d3401762346b017,0x3401786234017876,0x4940176234940177,0x4017cb7340175c63,0x17952345ae01623,0x17ae526ae401523,0x1fc7234018ae624,0xcc6236401cc72364,0x7952360179623401,96582846215758689,0x6401726401562364,99701790590081571,0x962293601623699,99701523057096193,0xd662d2360162366b,0x17236018623601e7,0x6231a40162361a40,36962698]
theorem s10_l_7_3 : LevelN true s10_T 7 s10_d_7_3 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 1361 [0x1f1ce1f290301030,0xf29ee1f0fb19024e,0x1f0300f1f2975fe1,0x92f1ffb05e1f211f,0x5f1f1904f1f3f1f2,0x29204a0dd1f19010,0x16f1f04a0fb1904a,0x4a04afb26e1f04a0,0x7f1f74a08e1f74a0,0xd1f09f1f74a0c502,0x4a0c0af1f24a01f,0x8d1f50cf1f5bf1f,0x209e1f0901010e1f,0xf1f0900c50192957,0x1f002fff1f0ef1fd,0x2f102f090c2011e,0x302f505899d1f502,0x9001f519ae1f54a0,0x94a5ee1f4a0402f1,0xa3a4a376ad1f3a51,0xa297101f3a502f74,0xf707602f4a0df1f4,0xf196bd1f79170702,0x802f79be1f74a2e1,0xafe1f7201f7974a0,0xcd1f5354a37ef1f4,0xf5294a54a5294a99,0x2020204a54a29301,0x2fb02fa02f902f20,0x92012321d02f23c0,0x3902102020202023,0xf112f012ff02f01c,0x412f312f0f10f212,0x2fd0d0f10f0c0d39,0x812f1c0202020271,0xc12fb12fa12f912f,0xf03903903902d12f,0x3901c39023902e12,0x391c0239f12f0390,0x39122f0202022f0,0x902c390202390239,0x422f039322f03903,0x22f0392c02020202,0xd722f390202622f5,0x2020202e0d050c0,0x22fa22f922f02c39,0x2e22f05d22fc22fb,0x32f032ff22f2c020,0x432f202332f232f1,0x32f732f632f532f0,0xdd0d08a32f932f8,0xfd32fc32fb32f02e,0x3940d902f8919e32,0xf270f5390f902f92,0xf0195195392024b0,0x32f922ff02f39f32,0x739042f4390b32f5,0x3903903950da02f6,0x395b0f370f3a2392,0x73a73a0390202392,0x42f390a22f39012f,0x42f242fc32f632f1,0x392390390442f43,0x39039542f2390392,0xdb02f67642f4390,0x9396b0f470f79396,0xfb22f39112f77977,0x842f742fd32f732,0xd4c0d3920239239,0x70dc02f99294050f,0x295397b0f570f539,0x32fc22f39212f295,0x90203921020e32f8,0x39020439ea03905,0xb42f394202a42fea,0x2f242f4590210230,0x2f02102121404074,0xde42f4d9d42f2c4,0x52ff42f39f0d40d,0x670f202012021059,0xf020931f20208b0f,0x12f39312ff10f851,0x432fd22f522f390f,0x20202020842f342f,0x439152f459020210,0x20c90c9059404040,0x70f2392021012420,0xf2252f520209b0f7,0x12f0951fa31f5352,0x452f4122f39d12f7,0x2fe22f5322f39e0d,0xf039f0d539652f55,0x2390202fa852f752,72691065737460000,0x2181801218012181,0x52f1203210101801,0x1f2303b52fa52f29,0x2f3d52f2c52f79c5,0x2f10230255a352e5,0x62f2a0d31f3030f5,0x362f0262f3162f00,0x3462f02a028032a3,0x2f10120102ae31f0,0x1810102029b7b856,0xa62f962f15c4c83c,0x62f3c52f181ba30,0x2f3c62f1cfbdbbb1,0x2020201bb0f81d6,0x2fe62f1010181801,0x202101df90072ff6,0xf472f11d016c361,0x1801202020201897,0x772f672f1572f818,0x72fa72f0972f872f,0xe72f9a097ac72f1b,0x82f120210082f21d,0x7a482f17c282f7a1,0x82f0782f8c582f9a,0x18020202028a70f8,0xf7a0a82f1982f83c,0x1d7a0d82fc82fb82,0x92f29f82f04c1903,0x192f29709303010,0x2f010292f3030101,0x1d03010301492f39,0x982f572f05c49011,0x892f792f692f592f,0x2f0b92f41d49992f,0x2101cb0fb70f89c9,0xfc61f1162f3d52f1,0xf109cf02fee1f781,0x2f1592ff82f89672,0xa2f0a2f3f92f10e9,81414098628179473,0x772f1012f29d61f,0x692f2963a2f2a2f1,0x105a2f14a2f38313,0x2f107a2f10ac1210,0x3e52feb0fd70f68a,0xe1f881fe61f1262f,0x2f092f6872f112ff,0x2f3aa2f9a2f13179,0x1313131313151dba,0x13fb0fe70f991313,0x9972f1212f29f61f,0x202021313892f299,0x310a82f10bc10103,0x8303ea2f01014041,72351365539180291,0x8302b2f1b2f32021,0x81f0123213b2f313,0xa72fe62f101312f9,0x21310403130b82f,0x3b72f131362f3502,0x2f291f9131313131,0xf53095b2f31f94b,0x9505250525189f7,0x989c72f61d1412f,0xb2f53187b2f1992f,0x23039b2f09050f98,0x9930d5ab2f303131,0xd09999a13c0d2951,321]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_4 : List (List Nat) := decS s10_W 66 [0x3a94016236a94017,0x1ea623640110d72,0x15c7234964017234,99701523912734272,0x6236019ae6239dd6,0x52193601623601cc,0x1552360156219601,88217813122114144,0x360162361a016236,0x18a6236017a62eb,0x36016236a9016236,0xea62360110d6aae2,99699960628524545,0xb6236015c6f7d236,0x62340bae1623601c,0x4015236015236401,95193849497267374,0xd723dae4016224d4,0x40bdd162349401ad,96710995416716835,0x97979a2340179724,0x62d2301796234013,0xbdd179623017986,0x17962301eae79623,0x523fb01796fae230,0x5230157962190179,0x69a2301796201579,0x3490179623013979,0xbe0162301795c62,0xd0152303d4016234,96302929704985347,0x4016cd6240155234,0x5d17234065d18723,0x6234042d52349406,0x234080d52340180d]
theorem s10_l_7_4 : LevelN true s10_T 7 s10_d_7_4 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 1363 [0x29071f0320202032,0xfe9010c62f962f30,0x31b92f29c82ff62,0xf032939a2f290a2f,0x3293e95b2f2914b2,0x202020203229bb2f,0xfe971d30f1f171f0,0x72fe90140140a62,0x92f192f4d82fe72f,0xf4a2fe908db2f31c,0xf29e98b2f4303aa2,0x40c2f0fb2f43eb2,0x1902c2ff90b29103,0xba2f291a2f0d62f,0x2f0323c2f3297093,0x6c2f3491b3d9234c,0xa3d0d90d0202320b,0xd3031d21d01df90b,0x202020201404051,0x2f0101712fc81f02,0xc2f1c9082f111d7c,0x8b2f4b2f40134138,0x1343ac2f79c2f373,0x593c2f0fb2f4bb2f,0x2f29030103010104,0xc2f291010101bc,0x2fdc2fcc2f212021,0xfc2fc52fe51f23ec,0xf3711f030320d2f3,0x1f23d2f2d2f011d2,0x2323234d2f21332,0x2f041f035d2f0102,0xc0f807d2f36d2f06,0x108d2f1201202020,0x2f1018cc18109d2f,0xf90dd2f39ccd2fbd,0xe2ffd2f10ed2f1,0xf202021c0f811e2f,0xe2fcc813e2f012e2,0xf6e2f05e2fcd2f14,0x120219e2f8e2f7e2,0xf681dae2f0ac636c,0x2020202180f8ce2,0x2fee2fde2f8cc181,0xf7c6c1f2f0f2f1fe,0x5f2f4f2f3f2f02f2,0xf182fcc82026f2f1,0x2f08f2f7f2f7c0f2,0x2f3c802028280f9f,0xf2f4ccf2f0bf2faf,0x3bc0ff2fef2f29d,81134132301725759,0xf2fde2f5c0181d03,0x3f503f403f303fa,0xf2c0f380f89703f6,0xf0903f2f90f92803,0x51f141f6d2ff9fc2,0x12f2f1ff81f271ff,0xfbd2f18919cf9898,0x3fdf2f89fe2fee2,0x3f0f9b03fa03f313,0xfe03f313d03ff9c0,0x80f6113f1013ff03,0xf10213f12133c0f4,0x2f1912f29371f313,0x3f2963a2f2a2f0f,0x13f513f1413f3134,0xd10ac12101713f06,0xc0f580f6813f1061,0xf471f17d2f30d2f4,0x61f2fa12f3f1f091,0xf913f131503fef2f,0x3031c13fb13f3a13,0xf99d13f3061d312,0x61f1241f35c0f68,0x2f1991b12f29571f,0x13603f29997c6ccd,0x203202021e13f29,0x140bc44f1f671f02,0xd2f0c62fa62f962f,0xf2fbf2f2f2f5e2fd,0x914129b03f4703ff,0x3f413fe03f3f13f2,0x3f0023f430a13f91,0x3f0303ea2f030412,0x62f323f0171d0122,0x23f230b13f3f03fd,0x2f3623f23523f034,0x271d723f312b2f1b,0xba3c12f191f02023,0xcf2f3f2f6e2ff90,0x20202024040c13f3,0xf401d12f391f0120,0xf2fed2f181d40823,0xb03f4c90c905f2f4,0xf34b23fa23f3923f,0x3f0023f4e13f1013,0xd23fc23f01010442,0x13f23f01e23f0801,0x33f133f0033f3010,0x123f291113f012b2,0x3f1310433f120210,0x6f2f10102022b53,0x2690202032014041,0xb313018180103203,0x161d810120321300,0x218012102b3071d3,0x633f501801202021,0x3210833f733f090,0x933f301313180202,0x33f03049301a33f0,0x3f40b33f402b1016,0x4101410833f10163,72622812037124112,0xf13401b4e12f591f,0xe33fd33f0c33f562,0x3f10181209adc101,0x3f143f043f1202c3,0x183c18020343f224,0x3f1901a290443f10,0x1a04c1901b1901d3,0x4901a543f030119,0x33f0490490490303,0xba4901743f643fe,0x210101304905c49,0xf012401310baec42,0x1214443f1f12f791,0x2121212120101010,0x21010562f1010101,0xec4022f991f01020,0x3fa43f4943f1ba40,0x2181018012181b4,0x2e43f691dc43f012,0xf053f10f43f10101,0x20943f213c820143,0xf01a4c253f0153f1,0xa0101353fec01a43,0x3f453fb43f0495cb,72622928001834325,0xd40653f4122fb91f,75594486977393041,0x202101010753f101,0x1032032690202020,0x32130853f3130180,0x953f317b2f80120,0x2180121810a53f3,0x8012123b606a5012,0x9aa1d1202104b101,97673466734564010,0x3f4263f049016a03,0x10105b1013010336,0x4b6a505940a53f10,0x91450463f263f459,0x1012563f8d2f1d90,0x41f1010341f10102,288501439590659]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_5 : List (List Nat) := decS s10_W 66 [0x7219415521940156,0x34013979a2193401,0x15c6219494016219,95149760605985088,0x42d6340171d50a34,0x62194042d5219401,0x94080d521940180d,88217812639684129,0x8662d21940162194,0x52190a4016219401,0x1940171d6190a401,0x2be161940171d52,0xbe015233be015234,0xe340162194015234,0x15723401590d725b,0x2340d0d162340d0d,0x1b1d572340159c7,0x401623e940157234,0x4a72340158a723e9,0x57234014a6234015,0x401511d722d23401,0x2b0162342b015723,0x39579a2340157234,0x1562499015623401,0xc962401509622940,0x762d234015724015,0x2349401572340158,0x7d24015624940156,96200821759630463,0x1590d624015cb624,0x59c6240d0d156240,0xd62401b1d562401,0xa62e940156240155,0xa62401b156240158,0x622d240156240154,0x242b01562401511d]
theorem s10_l_7_5 : LevelN true s10_T 7 s10_d_7_5 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 1484 [0x963f60ca763f1202,0x3f10563f121ab8b8,0x3f100dfc8cc18066,0xf63f1e63f0d63fc6,0x73f8273f173f073f,0xcb1673f573f473f3,0x71a0fc09022c0ceb,0x6b7873f01a0773f,0x49049b73fa73f017,0x9000d49026a490ca,0x2021c73f24904904,0xed2f1322ff91f010,0xc904b1ca4010d40,0xe73f1075901014c9,0x2021f73f21010210,0x22f9f1f1a1f871f0,0x406b40c63ffd2f14,0xc73f0c9873f0c96a,0xf880fc91f73f0101,0x283f183f083f17c0,0x3fc9d63f0e2f383f,0xf1259f73f1583f48,0x1d1012012e63f1e2,0x2e2f12c1d121012c,0xc1d101021012563f,0xf3e2f10c1d101010,0x3f0101afc0210663,0xf983f0110d883f78,0xd021ca01d01a83,0x210101010b83f249,0xf0121001dc83f420,0x105be62f1522f4a1,0x1f971f0102021210,0x7e2f1622fbf1f6a,0xc90c63f1ca4010d4,72541651022152688,0xf18c0f980fc91d1d,0xf193f093ff83fe83,0x3f1393f293fc98e2,0x10210493f10d1dd6,0xd1d593f101d1d010,0x210120e63f9e2f12,0x1018012180121801,0x5201693f231f2010,0x52795893fa92793f,0xa93f993f092f63f,0x541f50656562793f,0x65073f6020865010,0x2a02080301441f05,0xf5021b93f251f020,0x73f5069d93f50c93,0xf520f93fe93f0901,0x2010a3f265652c93,0x161f092a3f1a3f28,0x3f6893f2565273f6,0x626293a3f61351d9,0xa3f151261f6641f0,0x3f061866a3f5a3f4,0xfa80f9a3f8a3f67a,0x2f29a71f103239c0,0x13aa3f296a1d1372,0x9615130ba3f3183,0x516c50913515c72f,0xa3f5209da3fca3f1,0xb3f1b3f0b3ffa3fe,0x94953a3f4956012,0xc43fae2f5e1d3b3f,0xb3f09650373f763f,0x28b3f7b3f026b3f5,0xb3f16bf1d4d99b3f,0x2023be1d4049343b,0x981d11de0da0d050,0xc90aa5ca49091d4,0x29619604040490c9,0x3fcb3f03b63b3f06,0xf09109609473f6db,0x6a5160860fb3feb3,0x912c3f1c3f0c3f0,0x3f09019295053c3f,0xf5c3f090573f504c,0x1d096096e90606c3,0x73f606202024c3fe,0x9609586160096096,0x20202028c3f7c3f0,0xe2f472fe90140620,0xb1d963f6e43fe90c,0x9343091ac3f9c3f4,0x6ae1d48bc3f6140e,0x704dc3f0cc3f40e9,0x6a9c3f090192919,0x3fec3f090fc70101,73117458083385852,0xdaa3f490496a0501,0xd3f1d3fac3f06041,0x572f010aa521d012,0x3f3d3f000d49de2f,0x1818156d3f5d3f4d,0x189b80f5094a3f9a,0x7d3f1922f0951210,0x3f0989672f108d3f,0x3f6993f9d3f1013d,0x65b3fad3fca3f1e9,81535452050316351,0xa22fdf1fba1fb71f,0x3fec3f6dc10772f1,0xd3f10cd3fbd3f14d,0xfed3f10108c1210d,0xb3fda3f1f93f6a93,0xf1bc0fd80f6c3f66,0xfb22fef1fca1fc71,0xd3f15d3ffc3f6872,0x2d9a101012109af,0x9e80f5095a3f1510,0x99972f1c22f09519,0x1e3f091016d3f09,0x3f091010102e3f09,0x644e3f619354103e,0x1d6e3f205e3f5193,0x28e3f7e3f02d142,0x1f012404136a3f12,0xd3f101a72fd22fda,0x86a51510410fd3fb,0x14f2f5cc3f095950,0x16158501b3f0b3f5,0x8aa5158a3f151090,0x27c3f4fb3f04059,0x2fe22ffa1f020202,0xe3f40f43f15f2f08,0xa4ce3f0be3fae3f9,0xee3fde3f14c90c9a,0x3ffe3f01014002d4,0x3f06a508011f3f0f,95895637285996556,0xa080101010dc3f09,0x3f15f3f4f3f3f3fa,0x18c3f0159a3f106f,0x416024b1020d120,0x31f20146f2f10124,0x9f63f9f3f218f3f3,0x209f3f2bf3faf3f0,0xcf3f0106565073f0,0xef3f01df3f351f02,0x20004fff3f09173f,0x4f26565273fef3f,0x109a1304f204f211,0x404f108d3f7d3f12,0x189f80f509504f15,0x989182f1f22f095,0xf1ff3f6af3f1604f,0x4f6804f112d7a504,0x4f17a1cc0f090f90,0xd71f0b04f26062a0,0xf7a1032f102f1b1f,0x4fdc606043f1282,0x4f112d9a7ad04fc,0x4f014ff04f7a17ae,0x5251314f6214f011,0x4fa1d12d7a125050,0xa15514f090500941,0x190f509614f112d7,0x7a1132f09517a199,0x1714f0999143f17c,0xa1d004f6bf3f7a09,0x1914f6814f614f1,0x71f1dc0f290f6121,0x8c232f202f2b1fe,0xb14f6482fa14f101,0xfe14f02d14f1c14f,0x24f4124f024f2f14,0x4f324f1be3f9e3f2,0x22d41524f414f442,0x4fca373f763f5b1d,0x222d4724f0814f80,0xf782f332f3b1f020,0xc90c9153f243f8f2,0xf0609609473f0404,0x1924f824fb1d724,0x4fb24f3f3faaa24f,0x4f5573f0d24f1c2,0x673f60e24f2914f9,0x222d46096090963f,0x20d40202020e24f,0xf343f9f2f882f414,0x4f091034ff24f253,0xaa22d4109314f413,64]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_6 : List (List Nat) := decS s10_W 70 [0x240139569a240156,0x2d240156246b0156,0x40158624015e7d66,0xd401623401d0162,0x16be52340d015234,0x18b627be4015230,0x40139624018b5234,0x5b172349905b1723,0x23405b1097229340,0xb05b1723405b1c97,0xb1723405b1872346,0x349405b162349405,0x5b1cb73405b15c6,0x90172340134d6234,0x9a229340179a2349,0x401c979a23401097,99699320669248035,0xc523404c162332d4,99699334837318660,0x152333d0152333d4,0x1629be4015238be0,0x72a0d401523a0d40,0x181d7234990181d,0x234010981d722934,0x181d623401c981d7,0x1623406939634940,0x3962340695234069,0x7d72340f952340f9,0x3abe401623401396,0x394a72340139ea72,0x234013977d723401,0x99013972340bbe16,0x972293401397234,0x340139c972340139,0x139872346b013972,0xb723494013972340,0x3cbe40162340139c,0x40151d6236a40162,88491118196155939,2375923819060]
theorem s10_l_7_6 : LevelN true s10_T 7 s10_d_7_6 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 1440 [0x4f0b14fc04f09fc0,0x1aa234f0120daaf2,0x714fd04f604f00d0,0x434f334f034fc14f,0x202af2f982f31d01,0x404e04f634f534f1,0xa82f10734f101202,0x834f017a10105b10,0xb34fa34f5b01934f,0x414f40101018c34f,0xf34f314fe34fd34f,0x31d144f4202044f,0xd14f1f04f7a12021,0xa432f6b1f0202404,0x201014443f1b82f7,0xf344f244f0202020,0x32032644f544f444,0xf844f744f3802020,0xf300b31a44f30944,0x4f80202032f90b44,0x44f30db2fd44f3c4,0x1218012181f44f2e,0x163536158202180,0x8020202023b606a5,0x4f254f154f054fe9,0x4f60554f454f0935,0x4f854f754f820265,0xbc3f2b54fa54f95,0xd9dad54f0c54f802,0x44f5049016a03010,0x9e54ff9890202892,0x54f589744fe98918,0x940e989198949890,0xe93606263a344f6e,0x649f54f6e90154f6,0x606164f4064fe967,0x64f6061264f6e920,0x444f6464f460e903,0x49254f6844fe9679,0xe999202564fe9676,0x9544f5404e999399,0x94999354f599e939,0xe90100b40e999299,0x664f4c54fe90944f,0x4f40341404e90e90,0x101030864fe94076,0x64f064fd54f454f4,72590099993265157,0x964f4554f5016a4,0x4060404e9a64f4c9,0x6202020202644fc9,0xf4b64fc9e9c91c90,0xe9010c90e94e9c64,0x90e90d64f4013b40,0x204654f6f44fe90c,0xff64fe64f0202020,0x32f190202174f074,0xf1a0274fe64f1955,0x1091949198909f82,0x72191a374f41a019,0xa29f64f73a632f70,0x74976474f70ec3f1,0x70574f7371a291a,0x7171a07674f20717,0xf779732f774f71a0,0x976fc3f1a092f074,0x202874f71a191a74,0x291a01a3291a291a,0x9091a174f295832f,0xb3203291a2949299,0x23259974f31a301,0xf90543f3932f5902,0x4f30234f0d3f783f,0xf595020202025987,0x3f1a003f292f0a32,0x5773f76a406b4035,0x417371459c903c3f,0x20202020202591a3,0x74fb74fa74f02020,0x2020202e74fd74fc,0x4f184f084ff74f80,0xf484f8d9384f5928,0x3259784f684f584,0x84f884f380202032,0x20325931a84f3599,0x259c84f3b84f8020,0x2020202180121801,0x8a35163615802020,0x94ff84fe84fd84f,0xf194f80202020259,0xf1959494f394f294,0x1989484f5f74fa74,0x98a884f198a0594f,0x8a091989020d84f0,0x6584f3a084fb74f6,0x694f78a0e84f68a3,0x6060794f78a76062,0x184fc74f6160894f,0x4f7984f8a6684f79,0xa76994f708a620f8,0x4fd74f293298a378,0x4f098a399784f528,0x92999298a992009,0x91a94f384fe74fc9,0x474c90620720202c,0x4fc94fb94f0d908a,0x4f0a4ff94fe94fd9,72622751640866586,0x5a4f4a4f013a4f03,0x9a4f8a4f7a4f6a4f,0x103f392fba4faa4f,0x983fa73f453f643f,0xda4fca4f334f1d3f,0x1b4f0b4ffa4fea4f,0x4f4b4fda3b4f2b4f,0x4f8b4f7b4f6b4f5b,0x92f0d9bb4fab4f9b,0x73f553f743f203f4,0xb4f434f2d3fa83fb,0xc4ffb4feb4fdb4fc,0x343c4f2c4f1c4f0,0x94fe33f0494c4f42,0xc4f030490494b4fb,0x49406c4f42014015,0x4fc94f0c92f47c4f,0x9c4f8c4f0404045b,0x49bc4fac4f42014,0x46b4fd94f0ac3f4,0xc4f4206a40c90404,0x7b4fe94fc73f049c,0x496a010dc4f3049,0x40dca4f4a4ff94f5,0xf904919cb4f8b4f,0xb1f020289ec4f494,0xf592f49fc4fb32f8,0x94049198919893d3,0xdda4f5a4f0a4f3a4,0xc4f497db4f9b4f50,0x604900d4f4944938,0x692fc32f9b1f0202,0x6761d4f4904d3f49,0xf449049042d4f497,0x5d4f4d4f492023d4,0xf6a4f1a4f7940490,0x97eb4fab4f60dea4,0x32fab1f651d9c4f4,0x976765d3f49792fd,0x920249049346d4f4,0x7a4f2a4f540441d4,0x9fb4fbb4f70dfa4f,0x92fe32fbb1f99492,0x9299929996d3f498,0x403010c4f0b4f04,0x344904904c4f4049,0xd4f49406c4f40140,90129288738328327,0x4f2b4f046d4f2d4f,0x90140106a404012c,0x4498d4f40ac4f40c,0xcc4f406a4049040,0x40493c4f3b4f049,0xf1a0f360f890101,0x90f929d4f1fc0fec,0xc1ff71f10ad4f2f,0x3f7d3f9cf32f402f,0x89c1fc4f274f898d,0xf9dd4fcd4fbd4f1,0x19241ec4ff9ed4f,0xec4ffd4f40421904,0xf19410d0f2a0f410,0xd3ff92f1042f41c1,0x620e4f101010149,0xf18dc2e4f1261e4f,0x4f64e4f060d4f3e4,0xf081f11d0f3a0f5e,0xf2a2f142f602f3c1,0xf11d4f474f6dc3a2,0x5938e4f17e4f36e4,0x1f2d0f4a0f560f1,0x2f242f4c1f7181f6,0x7064f6e4fbd3f134,16854351]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_7 : List (List Nat) := decS s10_W 48 [0x340ebe1628c34016,0x6c34016234b90162,0x40123d6230180962,0xd401623fbe401623,0x10ce623401862313,99699320870544192,0x623401ce162345d4,0x4017d1872343dd01,0xfbd87234017d1623,0x162340b018723401,0x23402ce1872340b0,0x34aa016234aa0187,0x187d72349401872,0x204d349401723494,0x40127d7204d34016,0x7234940175d72349,0x49401723494097d1,0x57d72ba340162ba3,0x3494014a72349401,0x340162da34940172,0xd5234940123d72da,0x52340155d6234037,0x234012cd6234055d,0x4c3d01623403ce16,0xd0152320d401623,0x94016232dd015232,0xd01623404ce16234,144404]
theorem s10_l_7_7 : LevelN true s10_T 7 s10_d_7_7 := levelStep_fast (nl := 1263) (nx := s10_x_6) (decH s10_P_7 935 [0x27072413d0f5a0f4,0x2f1442f46c1f7404,0xf409e4f404cd3f5a,0x10101794f164f0d4,0xf4d0f7a0f6a0f610,0x62be4f0ae4f2801,0x42f802f8c1f281f1,0x4f674f364f68cac5,0xf688c18ac15d4f4d,0x4fee4f060de4fce4,0x5d0f8a0f4fe4f13d,0x49c1f74042707241,0x404ed3f8a2f1642f,0x4f464f3d4f400f4f,0x19310fe4f1f4f199,0x1951d32f4f193193,0x1f6d0f9a0f760f1,0x2f742fbc1f7381f9,0x6d4f7564ffd3f184,0x80d51303f4f32303,0x2d13f0d4b0d29414,0x1010202101010140,0x14c4f664f4734fbc,0x20313400b41018bc,0x5b13ea5912101b3,0x390232020230591,0xea2f3011e3f0301,0xa42f590102021249,0xe3f504f4f70fa2f1,0x10121259103e3f11,0x23010180c34f1010,0xf3c42f0190190a30,0x3019301059015f4,0x523200a016f4f032,0x25927f4f1232194a,0x3202193d42f21921,0x3434190202191a40,0x320202193191414,0xf303e42ffc1f0202,0x3f1a0ec192b2f1b2,0xf764f0144f6e3fc8,0x1a8f4f41ec1a36c4,0x4f7e4f1a015e3f19,0x196301b4040402f,0x3af4f9f4f010103,0x3119319353195193,0x1319f9f42f192021,0xba0f519314137e3f,0xf19510525052c01f,0x4ff90052fb42f0d1,0xe3f3b2f15e3f50bf,0xcf4f17d4f19864f8,0x202df4f8e4f13159,0x14590202df4f1414,0xf201ef4f24159134,0x79005f42ff4f5831,0x5252f050ff4f5009,0xa841f01059725057,76665784983159552,0x352f2205f5212597,0x751f021305f07575,0xf00939405f4205f5,0x4554f6a51605f505,0xe9805f40705f263f,0xf1d705f470747209,0x704747b64f4ae3f5,0x2072020245941701,0xf7c2f452f4d1f020,0xd7463f0653f1a823,0x3f1b3f9e3f0b3f10,0x90964fc9f1d6a4be,0x43417371aac4f0c,0x483f407010d17594,0x1a05f905f014c901,0x5f405901059716b7,0x5f57474c9ce3f5b0,0x3f401e05f4d05fc0,0x9f05fb05ff1d45cc,0x72405f7005f09054,0x7805f18c2f552f70,0x4f015f70de3ff05f,0xa0fb60f7175341c6,0x1f03231e01f7d0fc,0x3652f152f5d1f748,0xa64f115f303ee3f1,0x4f5145131318d4f7,0x3f1d9091341451df,0x10101210100f3fc2,0x8010101f3fd23f10,0x202020210e23f101,0xc3f215f0d9039020,0xa01010033f33f3f0,0x2f59103203249596,0x4f3f1315f3013175,0x52f5901203215910,0x515f415f033f308,0x4f05f3f2f3fe73f1,0x3f615f10125931cf,0x1fa595020212106f,0xc904b16a406b402b,0x2021010101010159,0xd64f420d433f1010,0x6a403b4820d1cc4f,257]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (((((((s10_d_7_0 ++ s10_d_7_1) ++ s10_d_7_2) ++ s10_d_7_3) ++ s10_d_7_4) ++ s10_d_7_5) ++ s10_d_7_6) ++ s10_d_7_7)
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s10_l_7_0 s10_l_7_1) s10_l_7_2) s10_l_7_3) s10_l_7_4) s10_l_7_5) s10_l_7_6) s10_l_7_7)
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 507 = s10_d_7.length := by decide +kernel
def s10_P_8 : List (List Nat) := [[28,35,0,15,27,29,10,279,280,363,364]]
def s10_d_8 : List (List Nat) := decS s10_W 44 [0x23489016234013b6,0x234015a623401d96,0x21d401623401a7d6,0x1b7d62340152d623,0x401623401ab62340,0xb623401d7d62c7d3,0x16234012a6234014,0x7623401ca6592340,0x1623405ce1623401,0x1add623601523640,0x1795234017962340,0x4016234065d16230,0x16ce621940152193,0x4015523401562340,0xa23401623405b162,0x4013962340181d69,0x9340162349901623,0x401c962340109622,0x2340162346b01623,0x18623401e7d662d,0x3401623494016234,0x1cb6234015c6f7d2,9024]
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 507) (nx := s10_x_7) (decH s10_P_8 1447 [0x2a20f0920f820f24,0xf3d20fc20f2b20f0,0xf424030ff20f2e20,0x430f330f2230f130,0x30f1730f630f530f,0x1524124a30f930f8,0x54c30fb30f151515,0x40ff30fe30fd30f,0x440f340f240f140f,0xf501640f5540f10,0x3940f840f1050174,0xfc40fb40fa40f131,0xf050ff40fe40fd40,0x450f350f4250f150,0x42650f43550f4040,0x50f950f850f1750f,0x50fd50fc50fb50fa,0x60f160f060ff50fe,0x60f560f460f360f2,0xf860f350f2760f6,0xf2b60f02a60f096,0x1524e60f23d60fc6,0xf070f151f60f515,0xf470f370f2270f17,0x870f5770f670f570,0x302b70f4a70f970f,0x50e70fd70f4c70f,0x46040105080ff70f,0x21280f0180f61040,0x480f0380f12540f1,0x80f61041680f580f,0x3a80f980f10880f7,0x80f40c80fb80f131,0xf43f80f40e80f42d,0x290f0190f6040090,0x5590f490f390f05,0x790fe80f05690f65,0xf010401890f0302,0xf42b90f401a90f99,0xfe90f43d90f40c90,0xf0a0f5f90f40f60,0xa0f3a0f052a0f01a,0x7a0f6a0f5055a0f4,0xf8a0f01d90f04010,0x3ba0f01aa0f029a0,0xf4da0f302ca0f40,0xb0f0b0f050fa0fea,0x2840f2b0f121051,0x140980f14b0f3b0f,0x130f6b0f13135b0f,0xb0f104041410070f,0xf0ab0f9b0f8b0f7,0xeb0fdb0fcb0f01bb,0xc0f400c0ffb0f101,0xf3c0f40402c0f421,0xf54137b0fb30f4c0,0xf8c0f7c0f6c0f5c0,0xfcc0fbc0fac0f9c0,0xf0d0ffc0fec0fdc0,0xf4d0f3d0f2d0f1d0,0x341515151170f230,0xd0f6d0f5d0f14c0f,0xd0fad0f9d0f8d0f7,0xed0f32dd0f3cd0fb,0x2e0f1e0f0e0ffd0f,0xf5e0f4e0f303e0f,0x308e0f327e0f406e,0xe0f13270f49e0f30,0xe0fde0fce0fbe0fa,0xf0f1f0f0f0ffe0fe,0x2135f0f4f0f3f0f2,0xf0f5012a40f6f0f1,0x1055b0f105b80f17,0x750fc30f548f0f50,0x48b0f151f90f5151,0xbf0faf0f9f0f1343,0xff0fef0fdf0fcf0f,0x301f201f101f001f,0x701f601f501f401f,0xb01fa01f901f801f,0x1f0e01fd01fc01f,0xf111f011f021024f,0x30f2020311f23211,0xf180f6f70f0850fd,0xf64411f990f0190,0xa0f611f511f454,0xae0f5d0f5c0f9b0f,0x911f028702029f0f,0x11fc11f2b11fa11f,0x1f021ff11fe11f0d,0x421f0321f6221f12,0xf60721f621f521f6,0xb21f3a21f921f821,0xf2e21f0d21fc21f6,0xf031ff21f950fe30,0xf8a0f1a0f231f131,0xf6d0f6c0fab0f0b0,0x31f8011f7af0fbe0,0x31f631f531f431f3,0x31fa31f931f831f7,0x31fe31fd31fc31fb,0x41f241f141f041ff,0xf641f24541f441f3,0x41f941f2841f0741,0x202105160b41f23a,0xf04d41f01c41f610,0xff30f2e41f03641,0xf7c0f290f280f0a5,0xf0287bf0fce0f7d0,0x51f0151f051f2f41,0xf87551f451f351f2,0x40f2751f651f741,0xc0fbb0f02a0fb50f,0xf02cf0fde0f8d0f8,0xb51f2a51f951f851,0x1f2e51f0d51fc51f,0x61f2105151024f5,0x1f361f2261f0161f,0x661f1020561f2346,0xf0c50f140f20761f,0x61f861f04cb0f3a0,0xe0f9d0f9c0fa61f9,0xf190902331fdf0fe,0x61f0e61fd61f2361,0x1f3271f171f071ff,0x80f0d50f240f2037,0x71f571f471f390f4,0xe0fad0fac0f771f6,0xf02431f911fef0ff,0x871f219461f09851,0x71fb71fa71f0971f,0x81ff71fe71fd71fc,0x381f281f181f0240,0x581f010210481f23,0x40f881f781f681f4,0x1fb81fa81f0981f8,0xfe81fd81f2821fc8,0x291f191f091f3f81,0xf580f0e50f340f2,0xf9a0f5a0f4a0f49,0xfbc0feb0fdb0f1b,0x1fa11fff0f0f0fbd,0x2190902951f0253,0x1f591f0491f391f2,0x1f991f891f791f69,0x1fd91fc91fb91fa9,0x1f1a1f0a1ff91fe9,0x1f19094a1f3a1f2a,0x1f7a1f6a1f5a1f38,0x1fba1faa1f9a1f8a,0xf080ff50f440f2ca,0xfcc0fa90f590f680,0xfb11f001f1f0fcd0,0xfda1fa51ff41f631,0xf1b1f0b1ffa1fea1,0x5151515243b1f2b1,0x26b1f05b1f4b1f21,0x1f9b1f8b1f27b1f0,0xdb1fcb1fbb1f23ab,0xc1f0c1f5fb1feb1f,0x1514c1f3c1f2c1f1,0x25c1f34101f31515,0xb51f051f731fc11f,0xda1f391f871fd61f,0xc1f7c1f6c1fab1f3,0xbc1fac1f309c1f8,0xf2ec1f4dc1fcc1f2,0x1f021d1f00d1ffc1,0x151534d1f3d1f22d,0x1f6d1f5d1f321515,0xd1f1419d1f8d1f7d,0xd1fa40fcd1fbd1fa,0xe1f10fd1f3ed1f4d,0x1f2e1f0c21f1e1f0,0x1524e1f13e1f01e8,0x1f201fdd0f151515,0x1fc51f151f831fd1,0x32ea1f491f971fe6,0x1f7e1f6e1f5e1f32,0x1fbe1fae1f9e1f8e,0xf060fb40f330fce,0xd0fdc0f04de1f037,0xf02ee1f301f2f0ff,0xf6c1fbb1f591fe11,0x30ffe1f035e1f5d1,0xf04470f160fc40f4,0xf3f0f0e0fec0f0f1,0xf1f02691ff11f401,0xe1f6d1f7c1fcb1f1,0x44f1f033f1f2f1f6,0x30f6f1f03025f1f0,0xc0f570f260fd40f5,0x21f501f4f0f1e0ff,0xd1f8c1fdb1f791f0,0x2980f047f1f7e1f7,0xf630f038f1f821f0,0xf0d0f670f360fe40,0xf121f601f5f0f2e0,0xf8d1f9c1feb1f891,0xf460ff40f730f8e1,0x1f31d0f049f1f770,0xa1f221f02af1f070,0x3bf1f09e1f3fb1ff,0x1f34801f31051650,0xf01251f0321f61cf,0x1f3210b1f991fa71,0xf1f0ef1fbf1f30df,0x1f0105302002f04f,0xf102f463011b1f42,0xf264302fb80f6202,0x602fc21f6502f402,0x802f702f08f1f632,0x870f560f050f830f,0xf32d0ffb0f6a0f06,0x21f60a01f901f3e0,0x1fb71f661f351f05,0xae1f30c1f2b1fa9,0x902f3037f1f2f1f,0x970f660f150f930f,0x2f4a02f690fc80f,0xb0fe02fd02fc02fb,0xf33d0f0c0f07a0f5,0xd21f0c01fb01f5e0,0xf02fd51fc41f141f,0x12f212f112f012f2,0x1ff61f0761fe81f3,0xf32c1f1c1fc91fb9,0x512f412f0be1f9d1,0x30902f38f1f612f,0x12f812f712f04105,0xa12f021d91f241f9,0xf32c12f34b12f303,0x22f3f12f0e12fd12,0x1f1d01f310515150,0x71f01e51f0341fe2,0x303c1f3f91fe91f0,0xf02222f04122f030,0xf760f250fa30f022,0x41f0e01f34d0fa70,0x30ce1f34c1f0a1f4]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
theorem s10_n_8 : 44 = s10_d_8.length := by decide +kernel
def s10_P_9 : List (List Nat) := [[40,41,42,43,44,45,46,47,48]]
def s10_d_9 : List (List Nat) := decS s10_W 1 [2310165]
theorem s10_l_9 : LevelN true s10_T 9 s10_d_9 := levelStep_fast (nl := 44) (nx := s10_x_8) (decH s10_P_9 44 [0x30f130f876543210,0x30f530f430f330f2,0x30f930f830f730f6,0x30fd30fc30fb30fa,0x40f140f040ff30fe,0x40f540f440f340f2,0x40f940f840f740f6,0x40fd40fc40fb40fa,0x50f150f050ff40fe,217330]) s10_cfg s10_l_8 s10_n_8 rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 10 := lowSearch s10_B s10_l_9 (by decide +kernel)
def stop_T : Nat := 17303662270203360716
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,0,8),(4,8,24),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[2,3,1,5,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[2,3,1,5,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,8,10,12,13,14,15,18,19,22,23,28,29,30,31,32,33,34,37,40,42,44,45,46,47,49,53,60,61,62,63],[0,1,4,5,9,11,16,17,20,21,24,25,26,27,35,36,38,39,41,43,48,50,51,52,54,55,56,57,58,59])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,256,1024,4096,8192,16384,32768,262144,524288,4194304,8388608,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,137438953472,1099511627776,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,9007199254740992,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,16,32,512,2048,65536,131072,1048576,2097152,16777216,33554432,67108864,134217728,34359738368,68719476736,274877906944,549755813888,2199023255552,8796093022208,281474976710656,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]]
def stop_P_10 : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [88285446]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_10 1 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 17303662270203360716
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6,1]⟩, ⟨.or, [7,3]⟩, ⟨.or, [0,2]⟩, ⟨.and, [2,3]⟩, ⟨.or, [9,4]⟩, ⟨.and, [8,11]⟩, ⟨.or, [3,5]⟩, ⟨.or, [1,13]⟩, ⟨.and, [12,13]⟩, ⟨.not, [15]⟩, ⟨.or, [10,16]⟩, ⟨.and, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 37) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130101__k13

theorem PEqualNP.Outside.V_meta_130101__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17303662270203360716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17303662270203360716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130101__k13.upper, PEqualNP.Outside.V_meta_130101__k13.lower⟩
