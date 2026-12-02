import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129264__k13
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
def w1 : Nat := 18446462603027742720
def w2 : Nat := 18446744069414584320
def w3 : Nat := 18374966859414961920
def w4 : Nat := 17361641481138401520
def w5 : Nat := 12297829382473034410
def w6 : Nat := 9838263505978427528
def w7 : Nat := 2459565876494606882
def w8 : Nat := 17216961135462248174
def w9 : Nat := 4919131752989213764
def w10 : Nat := 8574984534393648896
def w11 : Nat := 868082074056920076
def w12 : Nat := 7378697629483820646
def w13 : Nat := 723401728380766730
def w14 : Nat := 1085102592318504960
def w15 : Nat := 723578337436019370
def w16 : Nat := 17578393774649966592
def w17 : Nat := 18413248040372076424
def w18 : Nat := 17940362863843014904
def w19 : Nat := 264913582878960
def w20 : Nat := 11719107999768421026
def w21 : Nat := 17361376567555522560
def w22 : Nat := 1085086035472220160
def w23 : Nat := 11574427654092267680
def w24 : Nat := 868294004923223244
def w25 : Nat := 17361641477096079360
def w26 : Nat := 187647121205930
def w27 : Nat := 13889313184910721216
def w28 : Nat := 14178673876263027908
def w29 : Nat := 723401731075648170
def w30 : Nat := 18229723555195321596
def w31 : Nat := 12249977906276641280
def w32 : Nat := 225176545447116
def w33 : Nat := 47851476196393130
def w34 : Nat := 14699973487531969536
def w35 : Nat := 17506321826814554866
def w36 : Nat := 578862669948815496
def w37 : Nat := 17940239237504338056
def w38 : Nat := 1085367505901322240
def w39 : Nat := 48038393173158570
def w40 : Nat := 280375465148160
def w41 : Nat := 12297641735351828480
def w42 : Nat := 18446687779573189836
def w43 : Nat := 18374686483949813760
def w44 : Nat := 14902110926454845166
def w45 : Nat := 14757395255531667456
def w46 : Nat := 18446727516610621680
def w47 : Nat := 578721382704613384
def w48 : Nat := 18446612720724707464
def w49 : Nat := 12297829379609722880
def w50 : Nat := 3674993371882992384
def w51 : Nat := 144715667487203874
def w52 : Nat := 12297679264776069666
def w53 : Nat := 18442521884633399280
def w54 : Nat := 18446744071411103488
def w55 : Nat := 12153149036796881064
def w56 : Nat := 17577817561837401072
def w57 : Nat := 14178532589018825796
def w58 : Nat := 3689348813882916864
def w59 : Nat := 3472328296227680304
def w60 : Nat := 2497847057451721386
def w61 : Nat := 18085043209519168250
def w62 : Nat := 17294086455919964160
def w63 : Nat := 18229670572478745804
def w64 : Nat := 18446462598732840960
def w65 : Nat := 281470681743360
def w66 : Nat := 2459565878785256106
def w67 : Nat := 14757170082422194176
def w68 : Nat := 3038287259199220266
def w69 : Nat := 1080880403494997760
def w70 : Nat := 9871759537017454592
def w71 : Nat := 1013009672410427118
def w72 : Nat := 8608480565726806016
def w73 : Nat := 14902075604643794638
def w74 : Nat := 8608349214746279936
def w75 : Nat := 18446475848706886668
def w76 : Nat := 18446742978492890880
def w77 : Nat := 67555025218437360
def w78 : Nat := 17365863666171248640
def w79 : Nat := 1081144286285725440
def w80 : Nat := 1080880407521591040
def w81 : Nat := 72057589742960640
def w82 : Nat := 18374686483949879040
def w83 : Nat := 8102099357864587376
def w84 : Nat := 18374966855136706560
def w85 : Nat := 4340410370284600380
def w86 : Nat := 3689292520605548544
def w87 : Nat := 5787213827046133840
def w88 : Nat := 17868022686844715008
def w89 : Nat := 7349986743765984768
def w90 : Nat := 17940362861956597896
def w91 : Nat := 1012762419733073422
def w92 : Nat := 9847833801217706154
def w93 : Nat := 12297791853048793224
def w94 : Nat := 14757245141270676548
def w95 : Nat := 18226345803934399728
def w96 : Nat := 17361517854799724672
def w97 : Nat := 16348879061405328098
def w98 : Nat := 17506054705618485248
def w99 : Nat := 9982943851654580874
def w100 : Nat := 17506092235042726434
def w101 : Nat := 14757432788391882478
def w102 : Nat := 4957412933946328268
def w103 : Nat := 4919131755279862988
def w104 : Nat := 868082077290777804
def w105 : Nat := 57646071807790284
def w106 : Nat := 5497853135693827148
def w107 : Nat := 18422818335611355050
def w108 : Nat := 6124988953138320640
def w109 : Nat := 1085094865924982792
def w110 : Nat := 3327647950551526958
def w111 : Nat := 17216923606038006988
def w112 : Nat := 18229710309516177648
def w113 : Nat := 14178673874107122756
def w114 : Nat := 12587190073825341102
def w115 : Nat := 9838263506551089834
def w116 : Nat := 12153113714985830536
def w117 : Nat := 2459715994191571626
def w118 : Nat := 18446650250148948650
def w119 : Nat := 17866052336102733808
def w120 : Nat := 18442240478376099840
def w121 : Nat := 17361588498421825728
def w122 : Nat := 1085099281151364108
def w123 : Nat := 14718964544429114436
def w124 : Nat := 11718966712524218914
def w125 : Nat := 11574427654260697770
def w126 : Nat := 3689517697150995660
def w127 : Nat := 4919281870686178508
def w128 : Nat := 18229723554993205488
def w129 : Nat := 3674993375305596672
def w130 : Nat := 18442505391958978800
def w131 : Nat := 18446727516357980400
def w132 : Nat := 14468034567615334600
def w133 : Nat := 768438411859724970
def w134 : Nat := 12297642465496268970
def w135 : Nat := 28710885717835878
def w136 : Nat := 1012762423505907438
def w137 : Nat := 17651002169526338628
def w138 : Nat := 11719107997612515874
def w139 : Nat := 18384294162584445474
def w140 : Nat := 17072280789786094828
def w141 : Nat := 8391460049216894068
def w142 : Nat := 13310591802206107832
def w143 : Nat := 8608424273594762308
def w144 : Nat := 13527556026583976072
def w145 : Nat := 17216961134889585868
def w146 : Nat := 67253750442421998
def w147 : Nat := 578721384860518536
def w148 : Nat := 17650807902529930308
def w149 : Nat := 18432332555757604044
def w150 : Nat := 38430714538526856
def w151 : Nat := 150117696964744
def w152 : Nat := 9838301035402668714
def w153 : Nat := 70369817935872250
def w154 : Nat := 16638239750601729638
def w155 : Nat := 9404222468949967490
def w156 : Nat := 2893606913523066920
def w157 : Nat := 14323248256506029670
def w158 : Nat := 14844126059036732928
def w159 : Nat := 17577549349719638016
def w160 : Nat := 268212117763056
def w161 : Nat := 18413117198488340616
def w162 : Nat := 14767002937602273006
def w163 : Nat := 144680346215129634
def w164 : Nat := 14902075605182770926
def w165 : Nat := 9607678634631714
def w166 : Nat := 12587260717447442158
def w167 : Nat := 9838263503687778304
def w168 : Nat := 17207390840222969548
def w169 : Nat := 18082228416801733360
def w170 : Nat := 18085032171453214960
def w171 : Nat := 18085043209350738160
def w172 : Nat := 13902824189954408688
def w173 : Nat := 14771750698387243008
def w174 : Nat := 17578658688232845552
def w175 : Nat := 17578661999602102512
def w176 : Nat := 11577242446809702570
def w177 : Nat := 12297818344407081120
def w178 : Nat := 12297652773417781770
def w179 : Nat := 187649984473770
def w180 : Nat := 12297641735351872170
def w181 : Nat := 922126094231669964
def w182 : Nat := 13892690936171643084
def w183 : Nat := 14757382013288497344
def w184 : Nat := 14757183328101338124
def w185 : Nat := 13889313185112837324
def w186 : Nat := 14757170958595522764
def w187 : Nat := 225179981368524
def w188 : Nat := 14757170082422246604
def w189 : Nat := 15046755950319947984
def w190 : Nat := 18446500132451983906
def w191 : Nat := 18084767257870336000
def w192 : Nat := 9857404096456984780
def w193 : Nat := 14757320200119158920
def w194 : Nat := 9838263507123752140
def w195 : Nat := 6148914689804861440
def w196 : Nat := 57421771435671756
def w197 : Nat := 11596945995831746800
def w198 : Nat := 18062524867779689130
def w199 : Nat := 18420003542893920160
def w200 : Nat := 17721934948970067440
def w201 : Nat := 281105609588650
def w202 : Nat := 17316604797659443280
def w203 : Nat := 12252792698994076170
def w204 : Nat := 272610164275184
def w205 : Nat := 17940097950260135944
def w206 : Nat := 17866052333939488512
def w207 : Nat := 17865779725938458624
def w208 : Nat := 8608499332443244680
def w209 : Nat := 18446744071125886464
def w210 : Nat := 11096757327359901696
def w211 : Nat := 7378697627765833728
def w212 : Nat := 11068046441648750592
def w213 : Nat := 18442520853841248000
def w214 : Nat := 18442521884617670400
def w215 : Nat := 1009068000533343744
def w216 : Nat := 1013009672174567424
def w217 : Nat := 3469668078
def w218 : Nat := 14902110922985177088
def w219 : Nat := 8680820740569200760
def w220 : Nat := 9291067801709084912
def w221 : Nat := 8608472841084956784
def w222 : Nat := 9871608910517829632
def w223 : Nat := 17940362863708270832
def w224 : Nat := 17868022690887037168
def w225 : Nat := 9838387132317104376
def w226 : Nat := 10344644715727063176
def w227 : Nat := 8608630683423735808
def w228 : Nat := 16638239752757634790
def w229 : Nat := 14142644529479861316
def w230 : Nat := 5495601301519879236
def w231 : Nat := 4919140583441976396
def w232 : Nat := 4919273040233415876
def w233 : Nat := 5497853135559083076
def w234 : Nat := 4919281286570626116
def w235 : Nat := 14757245138980062276
def w236 : Nat := 4919281870686143556
def w237 : Nat := 18393901841219077188
def w238 : Nat := 12442509728149187756
def w239 : Nat := 14612714913291487946
def w240 : Nat := 18422255239628914568
def w241 : Nat := 6269141524643084032
def w242 : Nat := 289431334974407748
def w243 : Nat := 12288221703838402696
def w244 : Nat := 12153149036257904776
def w245 : Nat := 9259542123273814144
def w246 : Nat := 9799982325021313024
def w247 : Nat := 17940354033390252272
def w248 : Nat := 9838113388281462784
def w249 : Nat := 17149969068787297792
def w250 : Nat := 17216961131453612032
def w251 : Nat := 262705969688302
def w252 : Nat := 15924971278159633664
def w253 : Nat := 267121196069618
def w254 : Nat := 15987178193492639744
def w255 : Nat := 15986934255957377024
def w256 : Nat := 17506321823311208994
def w257 : Nat := 17651002172490708212
def w258 : Nat := 18229723554386857164
def w259 : Nat := 10127624197330734220
def w260 : Nat := 18084954904991541930
def w261 : Nat := 12259398667934507554
def w262 : Nat := 17361652519204354810
def w263 : Nat := 278159262022908
def w264 : Nat := 3689348595698578176
def w265 : Nat := 12731870419501494448
def w266 : Nat := 16927600444109941482
def w267 : Nat := 12288259087233755784
def w268 : Nat := 1084258154755919628
def w269 : Nat := 18432388630850633676
def w270 : Nat := 18384537154654240546
def w271 : Nat := 6845575888801652480
def w272 : Nat := 18014673391583296000
def w273 : Nat := 6872316011595390720
def w274 : Nat := 6172840429334713770
def w275 : Nat := 18446649520004508160
def w276 : Nat := 186916976765440
def w277 : Nat := 18446463333172183210
def w278 : Nat := 730144440490
def w279 : Nat := 18446556061516125440
def w280 : Nat := 18374873400926579200
def w281 : Nat := 71776849222369450
def w282 : Nat := 18374967589559402410
def w283 : Nat := 18374779942438196480
def w284 : Nat := 12297828652328593920
def w285 : Nat := 17361640450346250240
def w286 : Nat := 45036683478958240
def w287 : Nat := 18377781652132396810
def w288 : Nat := 18397485201154441040
def w289 : Nat := 17339123139398922400
def w290 : Nat := 18398611856975790080
def w291 : Nat := 12295014589755599520
def w292 : Nat := 4203355644554990
def w293 : Nat := 17868022688841234176
def w294 : Nat := 17216961133164914176
def w295 : Nat := 506382313673132040
def w296 : Nat := 1012868385166225006
def w297 : Nat := 17726438617317963264
def w298 : Nat := 69243900848898294
def w299 : Nat := 17795410981744410624
def w300 : Nat := 271536422450934
def w301 : Nat := 17795682514023481344
def w302 : Nat := 4143380214
def w303 : Nat := 18415499874546024336
def w304 : Nat := 7998514985862983424
def w305 : Nat := 18374798634135873024
def w306 : Nat := 71776557164593254
def w307 : Nat := 17361648103977973494
def w308 : Nat := 17361535515705249936
def w309 : Nat := 18012693102421733616
def w310 : Nat := 6944815540605087984
def w311 : Nat := 18418032530861719296
def w312 : Nat := 7350154969045073664
def w313 : Nat := 18446744071991525376
def w314 : Nat := 7378866510174879744
def w315 : Nat := 17361641478713008224
def w316 : Nat := 1085102592419563014
def w317 : Nat := 18374966856848008704
def w318 : Nat := 71777214284562534
def w319 : Nat := 18446462600450801664
def w320 : Nat := 281470681769574
def w321 : Nat := 18418033187981688576
def w322 : Nat := 7349986746332937984
def w323 : Nat := 281406257299440
def w324 : Nat := 18446744069666246400
def w325 : Nat := 17795523570017134182
def w326 : Nat := 434147002461611622
def w327 : Nat := 18446744073456844800
def w328 : Nat := 18446744073692774400
def w329 : Nat := 7378697629477135872
def w330 : Nat := 11068046444215703808
def w331 : Nat := 17361641481122672640
def w332 : Nat := 1085102592570167040
def w333 : Nat := 18446462603011031040
def w334 : Nat := 281470681808640
def w335 : Nat := 17361641481138339840
def w336 : Nat := 1085102592571146240
def w337 : Nat := 18374967954631622400
def w338 : Nat := 9869789184413698296
def w339 : Nat := 5063847420476417638
def w340 : Nat := 4928739431623845478
def w341 : Nat := 16638098465513432678
def w342 : Nat := 18446744070270235392
def w343 : Nat := 14323354220322252390
def w344 : Nat := 14728572223063746150
def w345 : Nat := 9153705917098262280
def w346 : Nat := 1083396670215487368
def w347 : Nat := 17865910567822194432
def w348 : Nat := 8575135163191686912
def w349 : Nat := 18446744071705233544
def w350 : Nat := 6944656592455360608
def w351 : Nat := 17795682518166861558
def w352 : Nat := 434041037028460038
def w353 : Nat := 10416984888683040912
def w354 : Nat := 18403677745132797798
def w355 : Nat := 11024980115648977152
def w356 : Nat := 7378585041211097088
def w357 : Nat := 18446575191300466278
def w358 : Nat := 112588272723558
def w359 : Nat := 11067877561816645632
def w360 : Nat := 18446744071132571238
def w361 : Nat := 1717986918
def w362 : Nat := 18446744073456906480
def w363 : Nat := 4042322160
def w364 : Nat := 71776119077928960
def w365 : Nat := 18446744073692839680
def w366 : Nat := 4278255360
def w367 : Nat := 71777214277877760
def w368 : Nat := 18446744073709486080
def w369 : Nat := 4294901760
def w370 : Nat := 18444773237771009928
def w371 : Nat := 504534000266671872
def w372 : Nat := 8391407066500318276
def w373 : Nat := 10342797506245099400
def w374 : Nat := 504410856843409152
def w375 : Nat := 16348629601114783744
def w376 : Nat := 3941671877083374
def w377 : Nat := 235859694
def w378 : Nat := 1008821713686818304
def w379 : Nat := 67253750426763264
def w380 : Nat := 2863311530
def w381 : Nat := 3327859881417830126
def w382 : Nat := 18446744072850558156
def w383 : Nat := 13744632839234567870
def w384 : Nat := 1446803456761533460
def w385 : Nat := 10272304543006887566
def w386 : Nat := 2459678464767330440
def w387 : Nat := 13527668614856699630
def w388 : Nat := 1229839232383665220
def w389 : Nat := 9838150917705703970
def w390 : Nat := 18377219243344723848
def w391 : Nat := 17798356573395908352
def w392 : Nat := 57984867418112238
def w393 : Nat := 6269106340807866112
def w394 : Nat := 9151454082924314368
def w395 : Nat := 17798497310884296448
def w396 : Nat := 18446471433480505352
def w397 : Nat := 17867750050775891968
def w398 : Nat := 17938111029669066992
def w399 : Nat := 18446593444911478528
def w400 : Nat := 8102240645108789488
def w401 : Nat := 8575134067975061248
def w402 : Nat := 18374817325833549568
def w403 : Nat := 17868014964358770928
def w404 : Nat := 8574984536675385088
def w405 : Nat := 13513256877861419912
def w406 : Nat := 13527612319861344392
def w407 : Nat := 17908837185407744136
def w408 : Nat := 10342674360942759816
def w409 : Nat := 9838394347862163336
def w410 : Nat := 18446612718720419976
def w411 : Nat := 9838394858963241096
def w412 : Nat := 2459791053040053998
def w413 : Nat := 17216735958916801058
def w414 : Nat := 18298404497500732912
def w415 : Nat := 18302049378547658992
def w416 : Nat := 18302063727814439152
def w417 : Nat := 2449995584963149568
def w418 : Nat := 17447774138291909154
def w419 : Nat := 3396328892856938274
def w420 : Nat := 15987163847729205456
def w421 : Nat := 2459795468266435314
def w422 : Nat := 3399988123170644514
def w423 : Nat := 2459808868564401954
def w424 : Nat := 18446500128729735714
def w425 : Nat := 2459809817752117794
def w426 : Nat := 3963228146148325120
def w427 : Nat := 3673304496252531450
def w428 : Nat := 14482108531202509050
def w429 : Nat := 4251462920413657856
def w430 : Nat := 14846905667382070794
def w431 : Nat := 4254277713131092746
def w432 : Nat := 17653254006664656124
def w433 : Nat := 6123863036051346684
def w434 : Nat := 12541590431802895884
def w435 : Nat := 17941488780929988860
def w436 : Nat := 12176793295623334140
def w437 : Nat := 6704836252929907980
def w438 : Nat := 1012760212119882764
def w439 : Nat := 3689423872731381760
def w440 : Nat := 3689330053465746090
def w441 : Nat := 14757320200978148010
def w442 : Nat := 3689498931579846656
def w443 : Nat := 14757432784955943594
def w444 : Nat := 3689498931579890346
def w445 : Nat := 1012762419699387404
def w446 : Nat := 18446537661876260044
def w447 : Nat := 6148895929387699404
def w448 : Nat := 12297904438458240204
def w449 : Nat := 18446612720724724940
def w450 : Nat := 12297791854480444620
def w451 : Nat := 6149064807501843660
def w452 : Nat := 12105860519143974912
def w453 : Nat := 6269106340270987008
def w454 : Nat := 11673508357745975808
def w455 : Nat := 6701458501668986112
def w456 : Nat := 17508573660988502778
def w457 : Nat := 146932179850101258
def w458 : Nat := 17940925822386501882
def w459 : Nat := 579284341248100362
def w460 : Nat := 12297791850185490432
def w461 : Nat := 6148952219229093888
def w462 : Nat := 12297679261912793088
def w463 : Nat := 6149064807501791232
def w464 : Nat := 18446500132452018858
def w465 : Nat := 37529424276138
def w466 : Nat := 18446612720724716202
def w467 : Nat := 150117696973482
def w468 : Nat := 12144141700101089416
def w469 : Nat := 11683078652985254434
def w470 : Nat := 9982380893111093896
def w471 : Nat := 3036035425025272354
def w472 : Nat := 6076556857492915268
def w473 : Nat := 2459574706947369514
def w474 : Nat := 9838265713591618186
def w475 : Nat := 9838298827789478056
def w476 : Nat := 2459707163738808994
def w477 : Nat := 12587190074903293678
def w478 : Nat := 9982943851620894856
def w479 : Nat := 3038287259064476194
def w480 : Nat := 12317044739742297838
def w481 : Nat := 9838300889373780616
def w482 : Nat := 2459715410076019234
def w483 : Nat := 12297791852476139656
def w484 : Nat := 1085099281100835852
def w485 : Nat := 12297679262485455394
def w486 : Nat := 9838301035402659976
def w487 : Nat := 2459715994191536674
def w488 : Nat := 16204198715729174752
def w489 : Nat := 17216698429492559872
def w490 : Nat := 144680345676153346
def w491 : Nat := 3617008641903833650
def w492 : Nat := 275951648832250
def w493 : Nat := 15914838024376868060
def w494 : Nat := 15982393049595305420
def w495 : Nat := 12321755117702348800
def w496 : Nat := 3689330050029789730
def w497 : Nat := 17361553176610775200
def w498 : Nat := 1085097073538173450
def w499 : Nat := 15987159432502824140
def w500 : Nat := 9838338564826909900
def w501 : Nat := 17723336826295808240
def w502 : Nat := 15987178196928613580
def w503 : Nat := 17723342345244569840
def w504 : Nat := 12249977907702726400
def w505 : Nat := 6076574518398440532
def w506 : Nat := 18216212550151634124
def w507 : Nat := 14973571339666640844
def w508 : Nat := 3689345503322124336
def w509 : Nat := 14757448241684217084
def w510 : Nat := 14974415777431342284
def w511 : Nat := 14757451334060670924
def w512 : Nat := 18446687778714209484
def w513 : Nat := 14757451553103989964
def w514 : Nat := 6148820867675914240

def s0_T : Nat := 12948046500200494
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 4095 4 12 4096 68736258049 281474976710655 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12316407014408104684
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s1_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 182961526633267850
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,8,128,512]
def s4_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9870352142957185274
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s5_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 211109453807616750
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512]
def s6_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 713557276788986
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (723401728380766730,3,[4,3,1],true) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,4,[0,2,4,3],false),(12297829382473034410,4,[4,3,2,1],true),(723401728380766730,3,[4,3,1],true),(14355442858917939,3,[0,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false),(71777214294589695,4,[0,2,1,4],false)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,11,15,17],[0,2,9,13,14,16,19,21,22,25,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,2048,32768,131072]
def s7_QM : List Nat := [1,4,512,8192,16384,65536,524288,2097152,4194304,33554432,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 7 7 2047 8 11 2048 (ofL [36046397799139329,131136]) (ofL [1152921504606846975,268435455]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,4,1,6,2,3,5,7,8,11,9,10,12,13,14,15],[16,17,18]]
def s7_d_4 : List (List Nat) := [[w26,w7,w4,w3,w1],[w7,w5,w3,w53,w1],[w5,w0,w262,w3,w1],[w263,w5,w0,w4,w3],[w5,w0,w53,w1,w76],[w264,w5,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 6 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w6,w5,w4,w3,w1],[w7,w5,w0,w4,w3,w1],[w7,w5,w4,w3,w1],[w33,w5,w0,w4,w3,w1],[w26,w5,w0,w4,w3,w1],[w5,w0,w4,w30,w3,w1],[w5,w0,w4,w3,w1,w42],[w5,w0,w4,w3,w53,w1],[w5,w0,w3,w53,w1],[w77,w5,w0,w3,w1],[w5,w0,w4,w3,w1,w46],[w5,w0,w4,w3,w1,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 6) (nx := s7_x_4) (decHints s7_P 43 [8223577683303456800,10455195644356871496,656121830901493267]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 12 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 12) (nx := s7_x_5) (decHints s7_P 44 [7064779078542983792,193707904402653842,3897497371701623574,25467]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 1880844493789993498
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16]
def s8_QM : List Nat := [1,4,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w5,w265],[w266,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w5,w8,w4],[w9,w5,w4],[w5,w27,w4],[w59,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 2893606913523066920
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,32]
def s9_QM : List Nat := [1,2,4,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,3,2]]
def s9_d_1 : List (List Nat) := [[w6,w23],[w13,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w6,w5,w4],[w13,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [4896]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 200413241481364168
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,512]
def s10_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s10_d_3 : List (List Nat) := [[w60,w0,w4,w3],[w5,w0,w95,w3],[w267,w0,w4,w3],[w268,w5,w0,w3],[w196,w50,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 5 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w5,w34,w0,w4,w3],[w5,w0,w4,w3,w269],[w196,w5,w0,w4,w3],[w50,w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 5) (nx := s10_x_3) (decHints s10_P 10 [439445885728]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 13 [16236657661324563936,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 434041037028460038
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4]
def s11_QM : List Nat := [1,8,16,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w61,w30],[w13,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w5,w4,w30],[w13,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12306]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 2437239322224808
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,19,27),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,5,11,19],[1,2,4,9,21,27])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,32,2048,524288]
def s12_QM : List Nat := [2,4,16,512,2097152,134217728]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 63 4 6 64 266305 16777215 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_4 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 13599952493558414524
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,128]
def s13_QM : List Nat := [1,2,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1]]
def s13_d_1 : List (List Nat) := [[w106,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w6,w0,w4],[w9,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 497092393899001574
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s11_B s11_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[3,1,2],true),(14757395258967641292,3,[3,0,2],true),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(2,[]),(2,[(3,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,32,64,128,512,1024]
def s14_QM : List Nat := [1,8,16,256,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[4,0,1,6,7,3,2,5,8,10,11]]
def s14_d_2 : List (List Nat) := [[w68,w0,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w68,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 1) (nx := s14_x_2) (decHints s14_P 1 [3]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w6,w5,w0,w4,w3],[w23,w5,w0,w4,w3],[w13,w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 7 [117793825]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 18 [189874525965652499,1374]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 11443888823248936
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,5,11,13,15,19,21],[1,2,4,7,9,14,17,18,23,27,29,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,2048,8192,32768,524288,2097152]
def s15_QM : List Nat := [2,4,16,128,512,16384,131072,262144,8388608,134217728,536870912,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_6 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [135136]) s15_cfg (LevelN_nil true s15_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 13209532699176448
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,18,22),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,6,[0,3,1,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[9,10,13,18,19,21],[1,2,3,8,20,22,23,25,26,29])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [512,1024,8192,262144,524288,2097152]
def s16_QM : List Nat := [2,4,8,256,1048576,4194304,8388608,33554432,67108864,536870912]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [126944]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 3058016715464
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,6,9],[1,2,4,8,11,13,14,19,22,25])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,512]
def s17_QM : List Nat := [2,4,16,256,2048,8192,16384,524288,4194304,33554432]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 3 10 1024 1049601 1073741823 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [135136]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 205479868372746970
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(71777214294589695,4,[1,0,2],false),(12297829382473034410,3,[3,2,1],true)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,1)]),(2,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,6,7,9],[0,2,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,64,128,512]
def s18_QM : List Nat := [1,4,32,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,2,5,4,1,6]]
def s18_d_3 : List (List Nat) := [[w7,w5,w4,w270],[w13,w7,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w7,w5,w4,w3],[w23,w5,w0,w4,w3],[w13,w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 9 [14263931904]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 14 [1576292933885247968,30]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 169450521589580378
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,3,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(3,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,64,512]
def s19_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,0,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s19_d_2 : List (List Nat) := [[w197,w5,w34],[w34,w4,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 2 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w5,w0,w4,w199],[w271,w5,w0,w4],[w5,w0,w4,w272],[w153,w5,w0,w4],[w13,w87,w0,w3],[w5,w0,w200,w3],[w197,w5,w0,w3],[w0,w4,w198,w3],[w133,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 2) (nx := s19_x_2) (decHints s19_P 2 [50]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 9 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w23,w5,w0,w4,w3],[w5,w0,w4,w61,w3],[w13,w5,w0,w4,w3],[w87,w5,w0,w4,w3],[w31,w5,w0,w4,w3],[w5,w0,w4,w3,w107],[w33,w5,w0,w4,w3],[w108,w5,w0,w4,w3],[w5,w0,w62,w4,w3],[w5,w0,w4,w3,w53],[w77,w5,w0,w4,w3],[w69,w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 9) (nx := s19_x_3) (decHints s19_P 42 [1170957963763921409,4289398454306741003,8893203058935923113,16]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 12 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 12) (nx := s19_x_4) (decHints s19_P 22 [1155603515509314016,11792784430560]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 11259170869739560
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s11_B s11_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32]
def s20_QM : List Nat := [1,2,4,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 16383 2 14 16384 16385 268435455 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2784]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 192277095952096
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[5,6,9,10,15],[1,4,8,14,21,26])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,512,1024,32768]
def s21_QM : List Nat := [2,16,256,16384,2097152,67108864]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 5 6 64 17043521 1073741823 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12460524401540771052
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,256,512,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 4117593737568494
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,4,[4,3,2,0],true),(3689348814741910323,4,[0,2,3,4],false),(281470681808895,4,[0,2,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,6,13,15,17,18],[0,4,9,10,12,14,16,22,25,29])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,64,8192,32768,131072,262144]
def s23_QM : List Nat := [1,16,512,1024,4096,16384,65536,4194304,33554432,536870912]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3]]
def s23_d_4 : List (List Nat) := [[w19,w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 6 [3280912]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 52918103087775932
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,128]
def s24_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2016]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 10371948205204082672
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s13_B s13_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,64,128,256,512,1024,2048,32768]
def s25_QM : List Nat := [1,2,4,8,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2784]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 3049675888973226
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (281470681808895,5,[1,2,0,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceD := [(217020518514230019,4,[0,4,3],false),(868082074056920076,4,[0,4,3],false),(12297829382473034410,4,[4,3,2,1],true),(264913582878960,4,[1,0,3],false),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(17361641481138401520,5,[1,0,3,4],false),(281470681808895,5,[1,2,0,3],false),(9838263505978427528,3,[4,3,2],true),(3472328296227680304,4,[0,3,4],false),(225176545447116,4,[2,0,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(2,0,2),(2,0,1)]),(5,[]),(5,[(0,0,2),(1,4,3)]),(4,[]),(6,[]),(7,[]),(8,[]),(5,[(1,0,2),(2,4,3)]),(5,[(2,0,2),(3,0,2)]),(0,[(3,1,2)]),(9,[]),(4,[(2,0,1)]),(5,[(2,0,2)]),(5,[(0,0,2)]),(4,[(0,0,2)]),(5,[(1,0,2)]),(4,[(2,0,2)]),(5,[(3,0,2)]),(10,[]),(5,[(1,0,3)]),(5,[(2,0,3)]),(5,[(1,2,3)]),(5,[(2,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,5,7,10,12,15,17,19],[2,4,6,9,11,13,16,18,21,23,24,25,26,27,28,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,128,1024,4096,32768,131072,524288]
def s26_QM : List Nat := [4,16,64,512,2048,8192,65536,262144,2097152,8388608,16777216,33554432,67108864,134217728,268435456,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 27 27 65535 8 16 65536 (ofL [281479271743489,4503668347895824]) (ofL [1152921504606846975,1152921504606846975,255]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,5,9,8,3,7,1,22,10,16,17,29,28,34,18],[20,27,11,36,58,30,31,14,32,33,19,44,21,24,25,26],[13,15,35,37,38,39,40,45,46,47,48,49,55,4,6,12],[41,42,43,50,23,51,52,53,54,56,57,59]]
def s26_d_4 : List (List Nat) := [[w273,w5,w0,w3,w1],[w274,w0,w4,w3,w1],[w26,w40,w33,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w23,w31,w5,w0,w3,w1],[w33,w23,w5,w0,w3,w1],[w26,w23,w5,w0,w3,w1],[w23,w5,w0,w3,w1,w76],[w40,w23,w5,w0,w3,w1],[w13,w31,w5,w0,w3,w1],[w33,w13,w5,w0,w3,w1],[w33,w31,w0,w4,w3,w1],[w5,w0,w4,w3,w1,w275],[w276,w5,w0,w4,w3,w1],[w31,w0,w4,w3,w107,w1],[w31,w5,w0,w4,w1,w76],[w40,w31,w5,w0,w4,w1],[w26,w0,w4,w3,w107,w1],[w201,w5,w0,w4,w3,w1],[w201,w5,w0,w4,w3],[w5,w0,w4,w3,w1,w277],[w278,w5,w0,w4,w3,w1],[w33,w108,w0,w4,w3,w1],[w33,w0,w4,w3,w1,w118],[w26,w33,w0,w4,w3,w1],[w33,w5,w0,w4,w1,w76],[w40,w33,w5,w0,w4,w1],[w5,w0,w4,w3,w1,w279],[w5,w0,w4,w280,w3,w1],[w281,w5,w0,w4,w3,w1],[w5,w0,w4,w3,w282,w1],[w5,w0,w4,w283,w3,w1],[w26,w40,w5,w0,w4,w3],[w284,w5,w0,w4,w3,w1],[w5,w0,w285,w3,w1,w76],[w40,w5,w0,w4,w3,w76],[w134,w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 88 [506380837546166128,13124621964984256279,4474743475499389234,5560542726821755259,7072448099215159731,8088572800220276273,643573188]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 33 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w23,w5,w0,w3,w1],[w13,w5,w0,w3,w1],[w31,w5,w0,w4,w3,w1],[w5,w0,w4,w3,w107,w1],[w33,w5,w0,w4,w3,w1],[w108,w5,w0,w4,w3,w1],[w5,w0,w4,w3,w1,w118],[w26,w5,w0,w4,w3,w1],[w5,w0,w4,w3,w1,w76],[w40,w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 33) (nx := s26_x_5) (decHints s26_P 368 [1346975441386079300,5764730699173403413,8632008383761071019,8984749778162004076,4259938827020299376,1172064441397813434,2141097343880756273,13021226712739953548,13529624222759569856,18128701703047478175,15065439167318081552,3055241212584474325,6603135210488873986,13469383354578889515,6998893849269197733,797138526704640358,10504959269627173075,3545419301086826953,9666450085354767667,15067588960630932790,4622496838241694011,13271037027426339588,3208026470240493137,18202523541253731128,4333369099042210285,6053981186553307746,1085802483516289844,3676133729545364672,2103421568771474331,3718624420470213765]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 10 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 10) (nx := s26_x_6) (decHints s26_P 42 [12803781313467408866,2751175162626685882,302871482153969198,59472948]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 1071873066799206112
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,64,128,512,1024,2048]
def s27_QM : List Nat := [1,2,4,8,16,256,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [736]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 12601264037412515552
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [32,64,128,512,1024,2048,8192,32768]
def s28_QM : List Nat := [1,2,4,8,16,256,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 9989136395632937632
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s13_B s13_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[5,7,9,11,15],[0,1,2,3,4,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,128,512,2048,32768]
def s29_QM : List Nat := [1,2,4,8,16,64,256,1024,4096,8192,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2016]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 9870476413540956672
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,25,27),(2,8,12),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s5_B s5_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(1229782938247303441,4,[2,3,4],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[9,12,14,17,22,27,31],[1,4,8,16,18,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [512,4096,16384,131072,4194304,134217728,2147483648]
def s30_QM : List Nat := [2,16,256,65536,262144,33554432,67108864,268435456,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 7 7 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,3,5,1,4,2,7,6]]
def s30_d_5 : List (List Nat) := [[w5,w0,w4,w43,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 5 [267568]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 1) (nx := s30_x_5) (decHints s30_P 24 [16167396070564835808,1253880825569334]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 7318461065330714
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16]
def s31_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 8191 3 13 8192 67117057 549755813887 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2016]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 571965880182769648
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s32_B s8_B s8_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,128,256,512,1024]
def s32_QM : List Nat := [1,2,4,8,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w5,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2784]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 7593613850245722
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (71777214294589695,5,[1,4,0,2],false) := mkSlice (w := 0) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (17361641481138401520,4,[4,0,1,3],true) := mkSlice (w := 4) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (225176545447116,4,[3,0,2],false) := mkSlice (w := 2) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (3472328296227680304,3,[4,0,3],true) := mkSlice (w := 4) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(71776119077928960,4,[0,1,2],false),(14757395258967641292,6,[0,3,2,4],false),(3689348814741910323,6,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(56294136361779,4,[3,0,2],false),(9838263505978427528,3,[4,2,3],true),(71777214294589695,5,[1,4,0,2],false),(2459565876494606882,3,[4,2,3],true),(17361641481138401520,4,[4,0,1,3],true),(225176545447116,4,[3,0,2],false),(57421771435671756,4,[0,4,2],false),(3472328296227680304,3,[4,0,3],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[(2,0,1),(2,0,2)]),(9,[]),(9,[(3,0,1)]),(4,[(3,0,2)]),(10,[]),(1,[(0,0,2)]),(2,[(0,0,1)]),(1,[(2,0,2)]),(11,[]),(2,[(2,0,2)]),(1,[(2,0,1)]),(2,[(2,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,6,9,11,12,14,15,17,19,20],[2,5,7,8,10,16,21,22,25,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8,64,512,2048,4096,16384,32768,131072,524288,1048576]
def s33_QM : List Nat := [4,32,128,256,1024,65536,2097152,4194304,33554432,134217728,268435456,536870912,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 21 21 8191 10 13 8192 (ofL [4504149450301441,144132782409646112]) (ofL [1152921504606846975,1152921504606846975,1023]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[6,2,8,7,1,3,4,0,13,5,14,22,21,23,15,17],[24,16,28,18,20,25,26,27,29,31,32,36,9,10,11,12],[30,33,34,35,19,37,38]]
def s33_d_4 : List (List Nat) := [[w33,w77,w0,w61,w1],[w13,w0,w202,w3,w1],[w87,w203,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [7]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 3 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w5,w0,w4,w3,w199,w1],[w286,w5,w0,w4,w3,w1],[w33,w0,w4,w61,w3,w1],[w77,w5,w0,w61,w3,w1],[w153,w5,w0,w4,w3,w1],[w153,w5,w0,w4,w1],[w5,w0,w4,w3,w287,w1],[w13,w0,w4,w3,w107,w1],[w33,w13,w0,w4,w3,w1],[w5,w0,w4,w3,w288,w1],[w87,w5,w0,w3,w53,w1],[w77,w87,w5,w0,w3,w1],[w5,w0,w289,w4,w3,w1],[w5,w0,w202,w4,w3,w1],[w33,w5,w0,w4,w3,w290],[w33,w77,w5,w0,w4,w1],[w291,w5,w0,w4,w3,w1],[w203,w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 3) (nx := s33_x_4) (decHints s33_P 59 [1657807355882312724,792995489082061716,792985562912135452,1448897674900548673,2818368]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 18 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w23,w5,w0,w4,w3,w1],[w5,w0,w4,w61,w3,w1],[w13,w5,w0,w4,w3,w1],[w87,w5,w0,w4,w3,w1],[w5,w0,w4,w3,w107,w1],[w33,w5,w0,w4,w3,w1],[w5,w0,w4,w3,w53,w1],[w77,w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 18) (nx := s33_x_5) (decHints s33_P 307 [1946453424652722466,4265510536173936651,3616991054147566506,10608583245280911915,2358666992378294818,1316249671178724710,5434548795441087009,5425547973553234722,13880960755573138027,11038940832174792757,216308243498973491,4697615330342827776,1154704238194093191,251113110160229448,15792869927704417654,8073195499726241840,2498630436229483528,609257071339112483,6157940361838723104,1461489657861845174,1132015082978804224,535930590919695116,7]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 8 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 8) (nx := s33_x_6) (decHints s33_P 39 [12707798100254725137,1446010491197852602,362070692932027486,6]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 2289767325115016
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s34_B s19_B s19_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[3,7,9,13,19],[1,2,5,11,12,17,18,23,25,27,29])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,128,512,8192,524288]
def s34_QM : List Nat := [2,4,32,2048,4096,131072,262144,8388608,33554432,134217728,536870912]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6 : List (List Nat) := [[w5,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [151520]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 290173101595977216
def s35_R : List Nat := [0,1,2,3,4,5]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,26,30),(3,1,9),(4,9,25),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,7,[5,2,3,1,4],false) := mkSlice (w := 1) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (1085086035472220160,6,[5,1,3,0],false) := mkSlice (w := 16) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (64424509455,4,[5,0,1],false) := mkSlice (w := 0) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (4222124651642880,4,[5,0,1],false) := mkSlice (w := 16) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (3689348814741910323,5,[0,5,3,2,4],false) := mkSlice (w := 0) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (71777214294589695,7,[5,0,1,2,4],false) := mkSlice (w := 0) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (1085102592571150095,7,[5,3,4,1,0],false) := mkSlice (w := 0) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (18446462603027742720,7,[5,1,3,0,2],false) := mkSlice (w := 16) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (18374966855136706560,6,[1,2,0,4],false) := mkSlice (w := 40) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (71777214277877760,6,[0,1,2,4],false) := mkSlice (w := 32) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (263882790727680,4,[5,0,1],false) := mkSlice (w := 12) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (4278255360,6,[1,2,0,4],false) := mkSlice (w := 8) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (17361641481138401520,6,[5,3,0,1,4],false) := mkSlice (w := 4) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (1080880403243335680,4,[1,4,0],false) := mkSlice (w := 40) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (251662080,4,[1,4,0],false) := mkSlice (w := 8) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_16 : SliceProp true s35_R s35_T (14757395258967641292,6,[5,3,2,0,4],false) := mkSlice (w := 2) s35_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_17 : SliceProp true s35_R s35_T (18374966859414961920,8,[1,5,2,0,4],false) := mkSlice (w := 8) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_18 : SliceProp true s35_R s35_T (281470681808895,7,[5,2,3,0,1],false) := mkSlice (w := 0) s35_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_19 : SliceProp true s35_R s35_T (1085086035219578880,4,[1,3,0],false) := mkSlice (w := 48) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_20 : SliceProp true s35_R s35_T (18446744069414584320,8,[1,3,0,2,4],false) := mkSlice (w := 32) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_21 : SliceProp true s35_R s35_T (4294967295,7,[3,1,2,0,4],false) := mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_22 : SliceProp true s35_R s35_T (61680,4,[3,0,1],false) := mkSlice (w := 4) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_23 : SliceProp true s35_R s35_T (1095216660480,4,[2,0,1],false) := mkSlice (w := 32) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_24 : SliceProp true s35_R s35_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_25 : SliceProp true s35_R s35_T (71776119061217280,4,[0,1,2],false) := mkSlice (w := 48) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_26 : SliceProp true s35_R s35_T (280375465082880,4,[2,0,1],false) := mkSlice (w := 40) s35_B s13_B s13_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,7,[5,2,3,1,4],false),(1085086035472220160,6,[5,1,3,0],false),(4026593280,4,[0,1,4],false),(64424509455,4,[5,0,1],false),(4222124651642880,4,[5,0,1],false),(3689348814741910323,5,[0,5,3,2,4],false),(71777214294589695,7,[5,0,1,2,4],false),(1085102592571150095,7,[5,3,4,1,0],false),(18446462603027742720,7,[5,1,3,0,2],false),(18374966855136706560,6,[1,2,0,4],false),(71777214277877760,6,[0,1,2,4],false),(263882790727680,4,[5,0,1],false),(4278255360,6,[1,2,0,4],false),(17361641481138401520,6,[5,3,0,1,4],false),(1080880403243335680,4,[1,4,0],false),(251662080,4,[1,4,0],false),(14757395258967641292,6,[5,3,2,0,4],false),(18374966859414961920,8,[1,5,2,0,4],false),(281470681808895,7,[5,2,3,0,1],false),(1085086035219578880,4,[1,3,0],false),(18446744069414584320,8,[1,3,0,2,4],false),(4294967295,7,[3,1,2,0,4],false),(61680,4,[3,0,1],false),(1095216660480,4,[2,0,1],false),(3855,4,[3,0,1],false),(71776119061217280,4,[0,1,2],false),(280375465082880,4,[2,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_26
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3),(1,5,0)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(1,3,4),(0,5,1)]),(8,[]),(9,[]),(0,[(2,2,3),(1,1,3)]),(10,[]),(11,[]),(1,[(0,1,3)]),(12,[(0,0,2)]),(1,[(0,1,3),(3,4,0)]),(13,[]),(14,[]),(15,[]),(0,[]),(15,[(0,1,2)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(16,[(1,1,3)]),(0,[(1,2,3),(1,3,4)]),(17,[]),(1,[(0,1,3),(1,4,2)]),(6,[(2,1,2)]),(9,[(0,0,2)]),(0,[(2,2,3),(2,0,3)]),(12,[]),(0,[(3,1,3),(2,2,3)]),(16,[]),(0,[(3,1,3),(3,5,4)]),(18,[(0,3,4),(1,3,4)]),(0,[(0,1,4),(1,5,3)]),(19,[]),(16,[(0,2,4)]),(16,[(2,2,4)]),(18,[]),(7,[(3,3,4)]),(1,[(1,1,3)]),(0,[(0,1,4),(3,5,2)]),(17,[(1,0,3),(2,5,4)]),(20,[]),(0,[(0,1,4),(3,5,0)]),(21,[]),(20,[(1,0,2),(2,5,3)]),(21,[(3,1,3),(2,1,3)]),(0,[(0,0,1),(3,5,2)]),(0,[(0,2,4),(3,5,0)]),(7,[(3,3,4),(2,3,4)]),(1,[(3,1,3),(2,1,3)]),(1,[(3,1,3)]),(7,[(1,3,4)]),(0,[(0,1,4),(3,5,3)]),(0,[(0,0,1),(3,5,3)]),(12,[(3,0,2),(2,0,2)]),(0,[(0,2,4),(3,5,3)]),(6,[(0,1,2),(1,1,2)]),(0,[(0,1,4)]),(22,[]),(23,[]),(1,[(1,1,3),(2,4,2)]),(24,[]),(1,[(1,1,3),(0,4,0)]),(18,[(0,3,4)]),(8,[(0,1,3)]),(7,[(0,3,4)]),(0,[(0,1,3)]),(17,[(3,0,3)]),(8,[(3,1,3)]),(18,[(2,3,4)]),(20,[(3,0,2)]),(21,[(3,1,3)]),(17,[(0,0,3)]),(16,[(2,1,3)]),(10,[(2,0,1)]),(0,[(2,1,3)]),(17,[(3,0,3),(0,0,3)]),(20,[(3,0,2),(0,0,2)]),(0,[(1,3,4)]),(0,[(2,0,3)]),(6,[(0,1,2)]),(0,[(0,1,3),(3,5,2)]),(20,[(0,0,2),(1,5,3)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(3,1,3),(3,5,2)]),(0,[(3,1,3),(1,5,4)]),(21,[(0,1,3)]),(0,[(3,1,3),(3,5,0)]),(20,[(0,0,2),(2,5,3)]),(0,[(0,2,3)]),(8,[(0,1,3),(1,5,2)]),(17,[(1,0,4),(0,5,3)]),(17,[(0,0,3),(1,5,4)]),(12,[(0,0,2),(1,4,3)]),(17,[(2,0,4),(3,5,3)]),(17,[(2,3,4),(0,5,0)]),(0,[(2,3,4),(1,2,3)]),(17,[(1,0,3),(0,0,3)]),(17,[(2,0,3),(1,0,4)]),(0,[(2,2,3),(3,5,0)]),(6,[(3,1,2)]),(20,[(1,0,2),(0,0,2)]),(10,[(0,0,1)]),(0,[(2,2,3),(0,0,3)]),(10,[(3,0,1)]),(25,[]),(10,[(2,1,2)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(3,5,1)]),(0,[(0,3,4),(3,5,2)]),(0,[(0,3,4),(3,5,0)]),(20,[(0,0,2)]),(8,[(2,1,3)]),(0,[(1,3,4),(2,5,1)]),(0,[(2,3,4)]),(0,[(2,3,4),(3,5,2)]),(0,[(0,0,3)]),(0,[(0,0,3),(3,5,2)]),(0,[(3,1,4)]),(0,[(1,1,2)]),(0,[(3,3,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(10,[(1,0,2)]),(0,[(2,0,1)]),(17,[(2,0,2),(0,0,3)]),(0,[(0,0,1)]),(17,[(2,0,3)]),(0,[(2,2,3),(1,5,1)]),(0,[(2,2,3),(3,5,1)]),(17,[(0,0,3),(0,0,2)]),(10,[(1,1,2)]),(0,[(0,1,2)]),(0,[(3,1,2),(3,5,0)]),(18,[(3,3,4)]),(0,[(0,0,1),(1,5,3)]),(10,[(0,0,2)]),(0,[(0,2,4),(1,5,3)]),(0,[(0,2,4)]),(17,[(2,3,4),(0,0,3)]),(0,[(2,2,4)]),(26,[]),(0,[(2,0,4)]),(0,[(2,0,4),(3,5,2)]),(18,[(1,3,4)]),(8,[(1,1,3)]),(20,[(2,0,3),(3,5,4)]),(17,[(1,0,3)]),(12,[(1,0,2)]),(17,[(2,0,2),(1,0,3)]),(20,[(1,0,2)]),(17,[(2,0,4),(1,0,3)]),(12,[(2,0,3)]),(6,[(1,1,2)]),(21,[(1,1,3)]),(21,[(1,1,3),(2,5,4)]),(10,[(1,0,1)]),(21,[(2,1,3)]),(20,[(2,0,3),(1,0,2)]),(10,[(0,1,2)]),(12,[(0,0,3)]),(17,[(3,0,3),(1,5,2)]),(17,[(3,0,3),(1,5,4)]),(16,[(3,0,1)]),(8,[(3,1,3),(2,1,3)]),(20,[(3,0,2),(2,0,2)]),(17,[(3,0,3),(2,0,3)]),(0,[(3,2,3)]),(12,[(3,0,2)]),(17,[(2,0,2),(3,0,3)]),(0,[(3,1,2)]),(20,[(3,0,2),(1,5,3)]),(0,[(0,0,4)]),(7,[(2,3,4)]),(1,[(2,1,3)]),(20,[(2,0,3),(2,0,2)]),(17,[(2,0,2),(2,0,3)]),(20,[(2,0,2)]),(12,[(2,0,2)]),(20,[(1,2,3),(0,5,0)]),(20,[(2,2,3),(3,5,0)]),(20,[(1,0,3),(0,5,2)]),(20,[(2,0,3),(3,5,2)]),(17,[(2,3,4)]),(17,[(1,0,4)]),(17,[(2,0,4)]),(0,[(0,0,2)]),(17,[(0,0,2),(1,0,3)]),(20,[(2,0,3)]),(9,[(1,0,2)]),(17,[(3,0,3),(3,5,2)]),(20,[(2,2,3),(3,0,2)]),(17,[(3,0,3),(0,0,2)]),(9,[(3,0,2)]),(17,[(2,0,3),(0,0,2)]),(20,[(2,0,2),(1,0,3)]),(17,[(2,0,4),(2,0,3)]),(9,[(2,0,2)]),(20,[(1,2,3)]),(20,[(2,2,3),(1,5,0)]),(20,[(2,2,3)]),(20,[(1,0,3)]),(17,[(1,3,4),(0,5,0)]),(17,[(1,3,4)]),(17,[(2,3,4),(1,5,0)]),(17,[(2,3,4),(3,5,0)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,0,1)]),(17,[(2,0,2)]),(17,[(0,0,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[9,10,13,14,26,33,34,37,38,39,41,42,45,46,47,49,50,58],[1,5,6,7,8,11,12,15,17,18,24,25,27,28,29,30,32,35,36,40,43,44,48,51,52,53,54,55,56,57,59,62,63])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [512,1024,8192,16384,67108864,8589934592,17179869184,137438953472,274877906944,549755813888,2199023255552,4398046511104,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,288230376151711744]
def s35_QM : List Nat := [2,32,64,128,256,2048,4096,32768,131072,262144,16777216,33554432,134217728,268435456,536870912,1073741824,4294967296,34359738368,68719476736,1099511627776,8796093022208,17592186044416,281474976710656,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,576460752303423488,4611686018427387904,9223372036854775808]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 217 217 8589934591 18 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,2097152]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[7,33,1,3,13,17,20,9,6,40,5,47,26,45,31,19],[12,2,65,18,4,37,41,69,76,84,55,117,71,28,73,74],[63,68,61,67,153,72,132,159,133,105,156,15,183,130,14,22],[75,91,54,150,118,179,151,140,88,128,124,70,127,144,42,34],[120,160,163,39,56,107,23,138,146,148,176,178,10,112,180,192],[94,122,87,154,43,51,139,46,50,79,82,110,149,174,83,219],[52,59,62,123,126,184,226,29,239,248,57,217,218,80,102,223],[224,225,247,284,36,227,228,230,235,244,245,246,249,81,221,222],[229,232,234,236,238,240,241,242,243,251,270,285,296,77,97,220],[231,233,237,250,252,255,256,257,263,274,294,38,96,104,106,171],[8,254,258,268,282,286,295,302,309,316,321,324,95,99,172,574],[265,266,267,271,272,273,280,298,299,300,303,305,306,310,311,312],[313,322,325,326,327,328,329,331,78,364,374,382,391,392,396,397],[401,406,431,432,462,469,191,11,24,253,259,260,261,264,269,275],[276,278,283,287,288,289,290,291,292,293,301,304,307,308,53,319],[330,109,119,359,362,363,369,378,385,386,394,398,399,400,402,404],[408,409,422,423,141,143,425,433,442,466,475]]
def s35_d_4 : List (List Nat) := [[w292,w11,w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 1 = s35_d_4.length := rfl
def s35_d_5_0 : List (List Nat) := [[w5,w0,w119,w18,w1,w54],[w204,w10,w5,w0,w18,w2],[w10,w5,w0,w205,w1,w2],[w5,w0,w206,w18,w1,w2],[w20,w0,w37,w3,w1,w2],[w5,w28,w37,w3,w1,w2],[w10,w5,w0,w4,w293,w1],[w10,w5,w8,w4,w88,w1],[w10,w5,w0,w21,w88,w1],[w22,w10,w5,w0,w88,w1],[w5,w0,w88,w37,w3,w1],[w12,w70,w0,w4,w3,w1],[w12,w0,w4,w3,w1,w54],[w6,w5,w0,w4,w207,w54],[w12,w10,w0,w4,w1,w54],[w10,w6,w0,w294,w4,w1],[w12,w10,w70,w0,w4,w1],[w295,w208,w5,w0,w3,w2],[w12,w0,w96,w3,w1,w2],[w109,w12,w0,w3,w1,w2],[w296,w6,w0,w3,w1,w2],[w12,w0,w4,w297,w1,w2],[w298,w12,w0,w4,w1,w2],[w12,w0,w4,w299,w3,w2],[w300,w12,w0,w4,w3,w2],[w12,w0,w4,w301,w3,w1],[w302,w12,w0,w4,w3,w1],[w12,w0,w4,w303,w1,w2],[w12,w304,w0,w4,w1,w2],[w12,w0,w4,w3,w1,w209],[w12,w210,w0,w4,w3,w1],[w135,w89,w0,w4,w1,w2],[w89,w12,w0,w4,w1,w209],[w89,w12,w210,w0,w4,w1],[w89,w211,w0,w4,w1,w2],[w89,w212,w0,w4,w1,w2],[w12,w0,w4,w305,w1,w2],[w306,w12,w0,w4,w1,w2],[w12,w0,w307,w3,w1,w2],[w12,w0,w308,w3,w1,w2],[w12,w0,w309,w3,w1,w2],[w310,w12,w0,w3,w1,w2],[w12,w0,w4,w311,w1,w2],[w312,w12,w0,w4,w1,w2],[w12,w0,w4,w3,w1,w313],[w12,w314,w0,w4,w3,w1],[w12,w0,w315,w3,w1,w2],[w316,w12,w0,w3,w1,w2],[w12,w0,w4,w317,w1,w2],[w318,w12,w0,w4,w1,w2],[w12,w0,w4,w3,w319,w2],[w320,w12,w0,w4,w3,w2],[w12,w0,w4,w321,w1,w2],[w322,w12,w0,w4,w1,w2],[w12,w0,w4,w3,w120,w2],[w323,w12,w0,w4,w3,w2],[w12,w0,w4,w3,w1,w324],[w12,w0,w4,w78,w3,w1],[w0,w4,w325,w3,w1,w2],[w326,w0,w4,w3,w1,w2],[w12,w0,w4,w213,w1,w2],[w79,w12,w0,w4,w1,w2],[w12,w0,w4,w3,w1,w327],[w38,w12,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 1) (nx := s35_x_4) (decHints s35_P 1 [223]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w12,w0,w4,w214,w1,w2],[w80,w12,w0,w4,w1,w2],[w12,w0,w4,w3,w1,w328],[w81,w12,w0,w4,w3,w1],[w329,w0,w4,w3,w1,w2],[w330,w0,w4,w3,w1,w2],[w12,w0,w331,w3,w1,w2],[w332,w12,w0,w3,w1,w2],[w12,w0,w4,w3,w333,w2],[w334,w12,w0,w4,w3,w2],[w12,w0,w335,w3,w1,w2],[w336,w12,w0,w3,w1,w2],[w12,w0,w4,w337,w1,w2],[w12,w0,w4,w82,w1,w2],[w6,w8,w25,w16,w3,w2],[w14,w6,w8,w16,w3,w2],[w11,w6,w8,w3,w120,w2],[w11,w338,w8,w3,w1,w2],[w11,w8,w37,w3,w1,w2],[w11,w71,w6,w3,w1,w2],[w11,w6,w8,w213,w1,w2],[w11,w38,w6,w8,w3,w1],[w11,w8,w90,w3,w1,w2],[w11,w6,w8,w214,w1,w2],[w15,w339,w4,w3,w1,w2],[w39,w340,w4,w3,w1,w2],[w110,w5,w0,w3,w120,w2],[w5,w0,w97,w3,w120,w2],[w29,w0,w8,w16,w3,w2],[w136,w5,w0,w16,w3,w2],[w15,w341,w4,w3,w1,w2],[w215,w216,w5,w0,w4,w1],[w29,w154,w4,w3,w1,w2],[w29,w7,w0,w98,w3,w2],[w7,w9,w27,w3,w120,w2],[w29,w7,w0,w16,w3,w2],[w7,w154,w4,w3,w1,w2],[w9,w20,w4,w3,w1,w342],[w5,w0,w16,w137,w3,w2],[w138,w154,w4,w3,w1,w2],[w155,w5,w0,w16,w3,w2],[w99,w20,w0,w16,w3,w2],[w156,w5,w0,w16,w3,w2],[w5,w157,w4,w3,w1,w2],[w15,w157,w4,w3,w1,w2],[w157,w0,w4,w3,w1,w2],[w15,w91,w0,w158,w1,w2],[w217,w15,w91,w0,w3,w1],[w15,w0,w158,w218,w4,w1],[w5,w343,w4,w3,w1,w2],[w5,w344,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 1) (nx := s35_x_4) (decHints s35_P 3 [7020607]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (s35_d_5_0 ++ s35_d_5_1)
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append s35_l_5_0 s35_l_5_1)
def s35_x_5 := toC16 s35_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_5 : 115 = s35_d_5.length := by decide +kernel
def s35_d_6_0 : List (List Nat) := [[w10,w5,w0,w4,w35,w1,w2],[w13,w7,w10,w0,w4,w1,w2],[w7,w10,w0,w4,w18,w1,w2],[w7,w6,w70,w0,w4,w3,w1],[w7,w10,w6,w0,w4,w1,w54],[w7,w10,w6,w70,w0,w4,w1],[w7,w10,w72,w0,w4,w1,w2],[w7,w6,w0,w96,w3,w1,w2],[w109,w7,w6,w0,w3,w1,w2],[w7,w6,w0,w4,w78,w3,w1],[w6,w0,w4,w100,w3,w1,w2],[w7,w0,w4,w37,w3,w1,w2],[w79,w7,w6,w0,w4,w1,w2],[w38,w7,w6,w0,w4,w3,w1],[w7,w0,w4,w90,w3,w1,w2],[w80,w7,w6,w0,w4,w1,w2],[w6,w0,w4,w3,w139,w1,w2],[w81,w7,w6,w0,w4,w3,w1],[w7,w6,w0,w4,w82,w1,w2],[w68,w5,w0,w18,w3,w1,w2],[w219,w5,w0,w18,w3,w1,w2],[w219,w5,w0,w3,w1,w2],[w10,w5,w0,w4,w18,w1,w2],[w10,w5,w0,w119,w18,w1,w2],[w10,w220,w5,w0,w18,w1,w2],[w10,w5,w0,w4,w18,w1,w54],[w10,w70,w5,w0,w4,w18,w1],[w10,w0,w8,w4,w18,w1,w2],[w10,w23,w5,w0,w18,w1,w2],[w13,w10,w5,w0,w18,w1,w2],[w10,w55,w5,w0,w4,w1,w2],[w10,w5,w0,w18,w1,w46,w2],[w19,w10,w5,w0,w18,w1,w2],[w10,w5,w0,w25,w18,w1,w2],[w14,w10,w5,w0,w18,w1,w2],[w12,w0,w4,w18,w3,w1,w2],[w6,w5,w0,w205,w3,w1,w2],[w10,w20,w5,w0,w4,w1,w2],[w6,w20,w0,w21,w3,w1,w2],[w22,w6,w20,w0,w3,w1,w2],[w6,w5,w28,w21,w3,w1,w2],[w22,w6,w5,w28,w3,w1,w2],[w10,w5,w0,w4,w88,w1],[w6,w5,w0,w21,w88,w3,w1],[w22,w6,w5,w0,w88,w3,w1],[w10,w345,w5,w0,w4,w1,w2],[w47,w10,w5,w0,w4,w1,w54],[w47,w10,w70,w5,w0,w4,w1],[w47,w10,w5,w0,w21,w1,w2],[w47,w22,w10,w5,w0,w1,w2],[w47,w5,w0,w37,w3,w1,w2],[w12,w83,w0,w4,w3,w1,w2],[w6,w5,w0,w96,w17,w1,w2],[w109,w6,w5,w0,w17,w1,w2],[w41,w5,w0,w4,w17,w48,w2],[w12,w0,w4,w17,w1,w2],[w6,w5,w140,w4,w17,w1,w2],[w6,w5,w73,w4,w17,w1,w2],[w6,w5,w111,w4,w17,w1,w2],[w6,w5,w101,w4,w17,w1,w2],[w141,w5,w0,w4,w17,w1,w2],[w5,w142,w0,w4,w17,w1,w2],[w143,w5,w0,w4,w17,w1,w2],[w6,w5,w0,w121,w17,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 115) (nx := s35_x_5) (decHints s35_P 95 [16178995777434696115,1292602448053270658,12997180662076115624,4968402376556031813,3414848551936644159,17582349771505705979,15399136139978014989,15399131210093017264,11197067650856073648,4396726225191541579,17642025668104645183,1003914041883312]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w122,w6,w5,w0,w17,w1,w2],[w5,w144,w0,w4,w17,w1,w2],[w5,w0,w4,w37,w17,w1,w2],[w15,w6,w0,w4,w17,w1,w2],[w6,w5,w4,w63,w17,w1,w2],[w346,w6,w5,w0,w4,w1,w2],[w221,w5,w0,w4,w17,w1,w2],[w6,w70,w0,w8,w4,w3,w1],[w12,w10,w0,w4,w3,w1,w2],[w6,w92,w5,w0,w4,w1,w54],[w6,w5,w0,w4,w119,w1,w54],[w10,w6,w5,w0,w4,w207,w2],[w204,w10,w6,w5,w0,w4,w2],[w6,w222,w5,w0,w4,w1,w54],[w10,w6,w0,w8,w4,w1,w54],[w10,w6,w70,w0,w8,w4,w1],[w10,w6,w5,w0,w96,w1,w2],[w109,w10,w6,w5,w0,w1,w2],[w10,w5,w0,w4,w223,w1,w2],[w10,w5,w0,w4,w224,w1,w2],[w10,w72,w0,w8,w4,w1,w2],[w12,w10,w0,w4,w1,w2],[w10,w6,w5,w140,w4,w1,w2],[w10,w6,w5,w73,w4,w1,w2],[w10,w6,w5,w111,w4,w1,w2],[w10,w6,w5,w101,w4,w1,w2],[w10,w6,w5,w145,w4,w1,w2],[w141,w10,w5,w0,w4,w1,w2],[w10,w5,w142,w0,w4,w1,w2],[w10,w143,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w121,w1,w2],[w122,w10,w6,w5,w0,w1,w2],[w10,w5,w144,w0,w4,w1,w2],[w6,w5,w0,w4,w347,w1,w2],[w10,w5,w0,w4,w37,w1,w2],[w15,w10,w6,w0,w4,w1,w2],[w10,w6,w5,w4,w63,w1,w2],[w38,w10,w6,w5,w0,w4,w1],[w10,w225,w5,w0,w4,w1,w2],[w6,w5,w0,w4,w206,w1,w2],[w10,w5,w0,w4,w90,w1,w2],[w10,w226,w5,w0,w4,w1,w2],[w348,w6,w5,w0,w4,w1,w2],[w13,w11,w10,w5,w0,w1,w2],[w227,w5,w0,w4,w3,w48],[w208,w5,w0,w4,w3,w2],[w12,w0,w4,w3,w1,w48,w2],[w6,w0,w8,w96,w3,w1,w2],[w109,w6,w0,w8,w3,w1,w2],[w6,w41,w5,w0,w96,w3,w2],[w12,w74,w0,w4,w3,w1,w2],[w12,w72,w0,w4,w3,w1,w2],[w89,w12,w6,w0,w4,w1,w2],[w135,w12,w6,w0,w4,w1,w2],[w12,w0,w4,w3,w17,w1,w2],[w12,w0,w4,w3,w1,w2,w349],[w350,w12,w0,w4,w3,w1,w2],[w12,w0,w4,w351,w3,w1,w2],[w352,w12,w0,w4,w3,w1,w2],[w12,w353,w0,w4,w3,w1,w2],[w89,w12,w0,w4,w3,w1,w2],[w89,w12,w0,w4,w1,w2],[w12,w0,w4,w3,w354,w1,w2],[w135,w12,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 115) (nx := s35_x_5) (decHints s35_P 124 [17530291559626509811,12967183900664377613,4594501481145824591,4561090119329718064,17294068007980473137,1102718127515782997,16216886981490071035,12978872865711659844,6571230444331416393,962426415087098637,1004321266901840717,4577061570073279745,6265440627044873725,10733949378960349967,18253024398407957807,3450592114558058467,10808163592433545470,3807779599]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w135,w12,w0,w4,w1,w2],[w12,w355,w0,w4,w3,w1,w2],[w356,w12,w0,w4,w3,w1,w2],[w12,w0,w4,w3,w1,w357,w2],[w358,w12,w0,w4,w3,w1,w2],[w12,w359,w0,w4,w3,w1,w2],[w211,w12,w0,w4,w3,w1,w2],[w12,w0,w4,w3,w1,w2,w360],[w361,w12,w0,w4,w3,w1,w2],[w12,w212,w0,w4,w3,w1,w2],[w12,w0,w62,w4,w3,w1,w2],[w12,w0,w4,w3,w53,w1,w2],[w77,w12,w0,w4,w3,w1,w2],[w69,w12,w0,w4,w3,w1,w2],[w12,w0,w21,w4,w3,w1,w2],[w12,w0,w4,w3,w1,w46,w2],[w19,w12,w0,w4,w3,w1,w2],[w22,w12,w0,w4,w3,w1,w2],[w12,w0,w25,w4,w3,w1,w2],[w12,w0,w4,w3,w1,w2,w362],[w363,w12,w0,w4,w3,w1,w2],[w14,w12,w0,w4,w3,w1,w2],[w12,w0,w4,w43,w3,w1,w2],[w12,w0,w4,w3,w1,w76,w2],[w40,w12,w0,w4,w3,w1,w2],[w364,w12,w0,w4,w3,w1,w2],[w12,w0,w4,w84,w3,w1,w2],[w12,w0,w4,w3,w1,w2,w365],[w366,w12,w0,w4,w3,w1,w2],[w367,w12,w0,w4,w3,w1,w2],[w12,w0,w4,w3,w64,w1,w2],[w12,w0,w4,w3,w1,w2,w368],[w369,w12,w0,w4,w3,w1,w2],[w65,w12,w0,w4,w3,w1,w2],[w6,w8,w4,w16,w3,w2],[w11,w6,w8,w3,w53,w1,w2],[w77,w11,w6,w8,w3,w1,w2],[w11,w6,w8,w21,w3,w1,w2],[w11,w22,w6,w8,w3,w1,w2],[w11,w6,w8,w25,w3,w1,w2],[w11,w14,w6,w8,w3,w1,w2],[w6,w8,w4,w95,w3,w1,w2],[w6,w8,w4,w112,w3,w1,w2],[w6,w0,w8,w4,w78,w3,w1],[w0,w8,w4,w37,w3,w1,w2],[w71,w6,w0,w4,w3,w1,w2],[w79,w6,w0,w8,w4,w1,w2],[w38,w6,w0,w8,w4,w3,w1],[w0,w8,w4,w90,w3,w1,w2],[w80,w6,w0,w8,w4,w1,w2],[w146,w6,w0,w4,w3,w1,w2],[w81,w6,w0,w8,w4,w3,w1],[w6,w0,w8,w4,w82,w1,w2],[w6,w23,w5,w0,w16,w3,w2],[w13,w6,w5,w0,w16,w3,w2],[w13,w5,w0,w37,w3,w1,w2],[w13,w24,w6,w5,w3,w1,w2],[w19,w6,w5,w111,w4,w3,w2],[w33,w6,w101,w4,w3,w1,w2],[w6,w49,w101,w4,w3,w1,w2],[w6,w5,w0,w25,w16,w3,w2],[w14,w6,w5,w0,w16,w3,w2],[w11,w5,w0,w37,w3,w1,w2],[w15,w11,w6,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 115) (nx := s35_x_5) (decHints s35_P 140 [16858340166282305071,14265832828199900783,134856134891272047,17689905129050531062,5709149666327101287,18329553698449519023,17775515443446263626,8039239733634625821,8000075295144737305,12371294690778739114,1130227494376426225,8024923031362211316,15563454677829883387,18410634997040610943,12635690430301822731,18122321018023307253,5719435125427503046,4398115798846075715,17778719571897557824,15561010063301620918,2310208]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w11,w38,w6,w5,w0,w3,w1],[w11,w5,w0,w90,w3,w1,w2],[w6,w5,w0,w159,w56,w3,w2],[w160,w6,w5,w0,w56,w3,w2],[w51,w0,w4,w37,w3,w1,w2],[w14,w5,w0,w37,w3,w1,w2],[w5,w0,w4,w37,w370,w1,w2],[w371,w5,w0,w4,w37,w1,w2],[w15,w6,w44,w4,w3,w1,w2],[w15,w6,w57,w4,w3,w1,w2],[w372,w6,w5,w4,w3,w1,w2],[w24,w14,w6,w5,w3,w1,w2],[w6,w373,w5,w0,w4,w1,w2],[w19,w5,w0,w4,w3,w161,w2],[w19,w39,w6,w0,w4,w3,w2],[w374,w5,w0,w4,w90,w1,w2],[w39,w6,w162,w4,w3,w1,w2],[w39,w6,w123,w4,w3,w1,w2],[w110,w5,w0,w3,w53,w1,w2],[w14,w110,w5,w0,w3,w1,w2],[w5,w0,w97,w4,w16,w3,w2],[w5,w0,w375,w97,w4,w3,w2],[w5,w0,w97,w3,w53,w1,w2],[w14,w5,w0,w97,w3,w1,w2],[w5,w0,w8,w25,w16,w3,w2],[w14,w5,w0,w8,w16,w3,w2],[w15,w11,w0,w8,w3,w1,w2],[w11,w71,w5,w0,w3,w1,w2],[w11,w38,w5,w0,w8,w3,w1],[w29,w11,w0,w8,w3,w1,w2],[w11,w136,w5,w0,w3,w1,w2],[w36,w15,w8,w4,w3,w1,w2],[w51,w15,w8,w4,w3,w1,w2],[w24,w14,w5,w8,w3,w1,w2],[w51,w71,w5,w4,w3,w1,w2],[w215,w71,w5,w0,w4,w1,w2],[w376,w71,w5,w0,w4,w1,w2],[w216,w71,w5,w0,w4,w3,w1],[w377,w71,w5,w0,w4,w3,w1],[w71,w14,w5,w0,w3,w1,w2],[w19,w146,w5,w0,w4,w3,w2],[w147,w29,w8,w4,w3,w1,w2],[w163,w29,w8,w4,w3,w1,w2],[w378,w136,w5,w0,w4,w1,w2],[w379,w146,w5,w0,w4,w3,w1],[w7,w23,w5,w0,w98,w3,w2],[w13,w7,w5,w0,w98,w3,w2],[w15,w7,w0,w35,w3,w1,w2],[w38,w7,w5,w0,w35,w3,w1],[w29,w7,w0,w35,w3,w1,w2],[w7,w5,w0,w25,w98,w3,w2],[w14,w7,w5,w0,w98,w3,w2],[w7,w9,w27,w3,w53,w1,w2],[w14,w7,w9,w27,w3,w1,w2],[w7,w9,w0,w4,w78,w3,w1],[w9,w0,w4,w100,w3,w1,w2],[w7,w0,w4,w148,w3,w1,w2],[w79,w7,w9,w0,w4,w1,w2],[w38,w7,w9,w0,w4,w3,w1],[w7,w0,w4,w137,w3,w1,w2],[w80,w7,w9,w0,w4,w1,w2],[w9,w0,w4,w3,w139,w1,w2],[w81,w7,w9,w0,w4,w3,w1],[w7,w9,w0,w4,w82,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 115) (nx := s35_x_5) (decHints s35_P 166 [17529475364306235956,5021666451249181958,4611695859054904500,13767942883184187427,18117753890735094049,13090674677979345622,4880683098362287610,16714182042317441827,18136616083548490683,10034082591091765974,10516804189161202499,13983100993193414555,5257588303186698043,220105428933812027,400586561880661851,4263602429497520351,2160093805129300511,501218860841688995,10879099089994839215,16119871]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_4 : List (List Nat) := [[w7,w23,w5,w0,w16,w3,w2],[w5,w28,w228,w4,w3,w1,w2],[w7,w31,w28,w4,w3,w1,w2],[w380,w7,w28,w4,w3,w1,w2],[w7,w5,w28,w21,w3,w1,w2],[w22,w7,w5,w28,w3,w1,w2],[w13,w7,w5,w0,w16,w3,w2],[w13,w5,w0,w100,w3,w1,w2],[w13,w24,w7,w5,w3,w1,w2],[w110,w5,w0,w4,w16,w3,w2],[w7,w5,w0,w25,w16,w3,w2],[w14,w7,w5,w0,w16,w3,w2],[w15,w11,w7,w0,w3,w1,w2],[w11,w38,w7,w5,w0,w3,w1],[w29,w11,w7,w0,w3,w1,w2],[w7,w5,w229,w4,w3,w1,w2],[w7,w230,w5,w4,w3,w1,w2],[w36,w0,w4,w100,w3,w1,w2],[w14,w5,w0,w100,w3,w1,w2],[w7,w5,w57,w4,w3,w1,w2],[w15,w7,w44,w4,w3,w1,w2],[w15,w7,w57,w4,w3,w1,w2],[w7,w381,w5,w4,w3,w1,w2],[w24,w14,w7,w5,w3,w1,w2],[w7,w231,w5,w4,w3,w1,w2],[w7,w232,w5,w4,w3,w1,w2],[w7,w5,w113,w4,w3,w1,w2],[w29,w7,w164,w4,w3,w1,w2],[w29,w7,w113,w4,w3,w1,w2],[w7,w113,w4,w3,w1,w2],[w7,w233,w5,w4,w3,w1,w2],[w7,w5,w123,w4,w3,w1,w2],[w7,w234,w5,w4,w3,w1,w2],[w7,w5,w235,w4,w3,w1,w2],[w7,w236,w5,w4,w3,w1,w2],[w20,w0,w228,w4,w3,w1,w2],[w50,w9,w20,w4,w3,w1,w2],[w9,w20,w4,w3,w1,w2,w382],[w9,w20,w0,w21,w3,w1,w2],[w22,w9,w20,w0,w3,w1,w2],[w9,w5,w0,w25,w16,w3,w2],[w14,w9,w5,w0,w16,w3,w2],[w11,w5,w0,w148,w3,w1,w2],[w15,w11,w9,w0,w3,w1,w2],[w11,w38,w9,w5,w0,w3,w1],[w11,w5,w0,w137,w3,w1,w2],[w9,w5,w0,w159,w56,w3,w2],[w160,w9,w5,w0,w56,w3,w2],[w66,w9,w4,w3,w1,w42,w2],[w58,w9,w52,w4,w3,w1,w2],[w36,w5,w4,w148,w3,w1,w2],[w36,w15,w9,w4,w3,w1,w2],[w51,w15,w9,w4,w3,w1,w2],[w24,w14,w9,w5,w3,w1,w2],[w19,w5,w0,w4,w3,w237,w2],[w19,w39,w9,w0,w4,w3,w2],[w19,w9,w5,w4,w3,w149,w2],[w9,w138,w4,w3,w1,w2],[w150,w39,w9,w4,w3,w1,w2],[w165,w39,w9,w4,w3,w1,w2],[w20,w5,w238,w0,w3,w1,w2],[w23,w20,w5,w0,w16,w3,w2],[w5,w28,w239,w0,w3,w1,w2],[w36,w13,w24,w5,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_4 : LevelN true s35_T 6 s35_d_6_4 := levelStep_fast (nl := 115) (nx := s35_x_5) (decHints s35_P 71 [9017622419820139535,17654126409447892725,17667532480136671376,16085720079201853272,17667434623380879920,25528787209806621,2633208234069245739,1005357504772824995,1800367687544659875,64168773]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_5 : List (List Nat) := [[w13,w24,w124,w5,w3,w1,w2],[w156,w85,w5,w0,w3,w1,w2],[w85,w5,w383,w0,w3,w1,w2],[w384,w85,w5,w0,w3,w1,w2],[w85,w155,w5,w0,w3,w1,w2],[w60,w55,w0,w4,w3,w1,w2],[w85,w5,w114,w0,w3,w1,w2],[w11,w99,w114,w0,w3,w1,w2],[w11,w385,w5,w0,w3,w1,w2],[w59,w20,w5,w0,w16,w3,w2],[w85,w20,w5,w0,w3,w1,w2],[w11,w155,w5,w0,w3,w1,w2],[w11,w99,w20,w0,w3,w1,w2],[w92,w20,w0,w4,w3,w1,w2],[w85,w5,w0,w16,w3,w2],[w11,w99,w5,w0,w16,w3,w2],[w29,w5,w0,w16,w3,w2],[w125,w5,w0,w16,w3,w2],[w11,w156,w5,w0,w3,w1,w2],[w36,w15,w11,w0,w3,w1,w2],[w15,w11,w0,w44,w3,w1,w2],[w51,w15,w11,w0,w3,w1,w2],[w15,w11,w57,w0,w3,w1,w2],[w386,w126,w5,w0,w4,w3,w2],[w126,w5,w387,w0,w4,w3,w2],[w388,w126,w5,w0,w4,w3,w2],[w126,w389,w5,w0,w4,w3,w2],[w66,w93,w0,w4,w3,w1,w2],[w115,w52,w0,w4,w3,w1,w2],[w36,w5,w44,w4,w3,w1,w2],[w51,w5,w57,w4,w3,w1,w2],[w51,w36,w0,w4,w3,w1,w2],[w36,w15,w57,w4,w3,w1,w2],[w36,w15,w0,w4,w390,w1,w2],[w36,w15,w0,w4,w391,w1,w2],[w36,w15,w44,w4,w3,w1,w2],[w36,w0,w44,w4,w3,w1,w2],[w51,w15,w44,w4,w3,w1,w2],[w57,w0,w44,w4,w3,w1,w2],[w15,w91,w0,w44,w3,w1,w2],[w15,w0,w158,w44,w4,w1,w2],[w392,w15,w0,w44,w4,w1,w2],[w15,w0,w218,w44,w4,w3,w1],[w217,w15,w0,w44,w4,w3,w1],[w51,w15,w0,w35,w3,w1,w2],[w51,w15,w57,w4,w3,w1,w2],[w51,w57,w0,w4,w3,w1,w2],[w116,w5,w0,w4,w240,w1,w2],[w241,w116,w5,w0,w4,w1,w2],[w116,w5,w4,w63,w240,w1,w2],[w241,w116,w5,w4,w63,w1,w2],[w36,w24,w14,w5,w3,w1,w2],[w24,w14,w5,w166,w3,w1,w2],[w242,w24,w14,w5,w3,w1,w2],[w24,w14,w124,w5,w3,w1,w2],[w19,w243,w5,w0,w4,w3,w2],[w147,w5,w164,w4,w3,w1,w2],[w163,w5,w113,w4,w3,w1,w2],[w393,w244,w5,w0,w4,w1,w2],[w150,w5,w162,w4,w3,w1,w2],[w165,w5,w123,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_5 : LevelN true s35_T 6 s35_d_6_5 := levelStep_fast (nl := 115) (nx := s35_x_5) (decHints s35_P 148 [17514271283673726243,2157706425927110646,2778711034599272244,2789614099948303698,17302344568890807090,5414245648309695517,17329599694529428363,17553699499840569351,17853475701333200760,13328882041677844338,10037120652504511324,16103548150386477963,6668525554049004096,1982800963462295723,5414245442435367987,13799299266535263115,3535792955415541]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := ((s35_d_6_0 ++ (s35_d_6_1 ++ s35_d_6_2)) ++ (s35_d_6_3 ++ (s35_d_6_4 ++ s35_d_6_5)))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append s35_l_6_0 (LevelN_append s35_l_6_1 s35_l_6_2)) (LevelN_append s35_l_6_3 (LevelN_append s35_l_6_4 s35_l_6_5)))
def s35_x_6 := toC16 s35_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_6 : 381 = s35_d_6.length := by decide +kernel
def s35_d_7_0 : List (List Nat) := [[w6,w5,w0,w4,w35,w3,w1,w2],[w7,w5,w0,w4,w18,w3,w1,w2],[w47,w7,w5,w0,w4,w3,w1,w2],[w7,w6,w5,w0,w4,w17,w1,w2],[w7,w10,w6,w5,w0,w4,w1,w2],[w7,w10,w5,w0,w4,w1,w2],[w7,w6,w23,w0,w4,w3,w1,w2],[w13,w7,w6,w0,w4,w3,w1,w2],[w7,w6,w31,w0,w4,w3,w1,w2],[w7,w6,w41,w0,w4,w3,w1,w2],[w26,w7,w6,w0,w4,w3,w1,w2],[w7,w6,w49,w0,w4,w3,w1,w2],[w7,w6,w0,w4,w18,w3,w1,w2],[w7,w83,w6,w0,w4,w3,w1,w2],[w7,w6,w0,w4,w17,w1,w2],[w7,w10,w6,w0,w4,w3,w1,w2],[w7,w10,w6,w0,w4,w1,w2],[w7,w6,w0,w4,w3,w1,w48,w2],[w7,w74,w6,w0,w4,w3,w1,w2],[w7,w72,w6,w0,w4,w3,w1,w2],[w7,w6,w0,w62,w4,w3,w1,w2],[w69,w7,w6,w0,w4,w3,w1,w2],[w7,w6,w0,w21,w4,w3,w1,w2],[w7,w6,w0,w4,w3,w1,w46,w2],[w19,w7,w6,w0,w4,w3,w1,w2],[w22,w7,w6,w0,w4,w3,w1,w2],[w7,w6,w0,w25,w4,w3,w1,w2],[w14,w7,w6,w0,w4,w3,w1,w2],[w7,w6,w0,w4,w43,w3,w1,w2],[w40,w7,w6,w0,w4,w3,w1,w2],[w7,w6,w0,w4,w84,w3,w1,w2],[w7,w6,w0,w4,w3,w64,w1,w2],[w65,w7,w6,w0,w4,w3,w1,w2],[w68,w6,w5,w0,w4,w3,w1,w2],[w68,w6,w0,w4,w3,w1,w2],[w106,w6,w5,w4,w3,w1,w2],[w394,w6,w5,w0,w4,w1,w2],[w245,w5,w0,w18,w3,w1,w2],[w246,w5,w0,w4,w18,w3,w1,w2],[w6,w5,w0,w4,w18,w17,w1,w2],[w10,w6,w5,w0,w4,w18,w1,w2],[w10,w5,w0,w4,w18,w3,w1,w2],[w10,w5,w0,w4,w18,w1,w2],[w6,w0,w8,w4,w18,w3,w1,w2],[w6,w23,w5,w0,w18,w3,w1,w2],[w13,w6,w5,w0,w18,w3,w1,w2],[w6,w55,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w18,w3,w1,w46,w2],[w19,w6,w5,w0,w18,w3,w1,w2],[w6,w5,w0,w25,w18,w3,w1,w2],[w14,w6,w5,w0,w18,w3,w1,w2],[w6,w5,w0,w4,w18,w3,w1,w2],[w23,w5,w0,w18,w3,w1,w2],[w55,w5,w0,w4,w3,w1,w2],[w5,w27,w0,w18,w3,w1,w2],[w6,w20,w5,w0,w4,w3,w1,w2],[w6,w20,w0,w4,w3,w1,w2],[w6,w5,w28,w4,w3,w1,w2],[w6,w5,w0,w4,w395,w1,w2],[w6,w5,w0,w4,w3,w396,w2],[w6,w5,w0,w4,w397,w3,w2],[w6,w5,w0,w4,w88,w3,w1],[w47,w83,w5,w0,w3,w1,w2],[w47,w10,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 664 [14468394616829774773,13961175343512472406,14632108284233108162,13304993196575207666,6846583371874340285,962463057734906674,17383698457014443564,6962875779321449944,11607649399905300799,11662341827333693722,12750176653275054837,2590800298031444458,5707461660215446060,18383540020737931940,1964681245847076691,12966325053828559439,882464688001251866,3126890396473305856,1953283447453015835,18041531346160074539,440051629164900484,4225232560577732623,7040819313967149603,4225232560863209120,13423968098323051043,768913683824478849,5430034154247097035,6893507237413998815,12913709892546237687,17595367134681813748,16130629086683048649,5738985448341419600,14554877278220245899,17316327358592122431,18060458883962762099,11212624208539504610,12555919147742376147,4641704538057759329,4639116583253438543,1509847852390919727,7281749260518208573,3404821257685476715,30235763865724253,13260093051215631206,804784287201722801,6509198468011087121,381490149267827524,6245888391721497957,7412268188889146651,5887717708272739834,8054114720416421286,4734594055263628455,13093572374175627402,6497193162276408822,11212736312080738901,5827494827900225396,6141401131670874794,7724698400580078739,12276001849264004188,12020306093765122635,17652405033787697675,12658119166021730573,3362986695820188400,5423542639612633634,5827391128302300600,1725]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w47,w10,w5,w0,w4,w1,w2],[w47,w6,w5,w0,w21,w3,w1,w2],[w47,w22,w6,w5,w0,w3,w1,w2],[w20,w5,w0,w4,w3,w1,w2],[w5,w28,w0,w4,w3,w1,w2],[w6,w99,w5,w0,w4,w3,w1,w2],[w83,w6,w5,w0,w4,w17,w1,w2],[w83,w10,w6,w5,w0,w4,w1,w2],[w83,w6,w0,w8,w4,w3,w1,w2],[w13,w83,w6,w5,w0,w3,w1,w2],[w14,w83,w6,w5,w0,w3,w1,w2],[w60,w6,w5,w0,w4,w3,w1,w2],[w60,w6,w0,w4,w3,w1,w2],[w102,w6,w5,w4,w3,w1,w2],[w6,w5,w0,w4,w398,w3,w1,w2],[w10,w6,w5,w0,w4,w1,w2],[w6,w5,w0,w4,w17,w1,w48,w2],[w5,w0,w4,w17,w1,w48,w2],[w151,w5,w0,w4,w17,w1,w2],[w74,w6,w5,w0,w4,w17,w1,w2],[w6,w0,w8,w4,w17,w1,w2],[w6,w23,w5,w0,w4,w17,w1,w2],[w13,w6,w5,w0,w4,w17,w1,w2],[w6,w41,w5,w0,w4,w17,w1,w2],[w26,w6,w5,w0,w4,w17,w1,w2],[w6,w5,w0,w4,w30,w17,w1,w2],[w59,w6,w5,w0,w4,w17,w1,w2],[w6,w5,w0,w4,w17,w1,w42,w2],[w86,w6,w5,w0,w4,w17,w1,w2],[w6,w5,w0,w21,w4,w17,w1,w2],[w6,w5,w0,w4,w17,w1,w46,w2],[w19,w6,w5,w0,w4,w17,w1,w2],[w22,w6,w5,w0,w4,w17,w1,w2],[w6,w5,w0,w4,w119,w3,w1,w2],[w6,w70,w5,w0,w4,w3,w1],[w10,w6,w0,w8,w4,w3,w1,w2],[w10,w6,w92,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w4,w119,w1,w2],[w10,w220,w6,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w4,w1,w399,w2],[w10,w6,w222,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w4,w1,w54],[w10,w6,w70,w5,w0,w4,w1],[w10,w6,w5,w0,w4,w1,w48,w2],[w10,w74,w6,w5,w0,w4,w1,w2],[w10,w167,w5,w0,w4,w1,w2],[w10,w72,w6,w5,w0,w4,w1,w2],[w10,w72,w5,w0,w4,w1,w2],[w10,w6,w0,w8,w4,w1,w2],[w10,w6,w23,w5,w0,w4,w1,w2],[w13,w10,w6,w5,w0,w4,w1,w2],[w10,w6,w41,w5,w0,w4,w1,w2],[w26,w10,w6,w5,w0,w4,w1,w2],[w10,w6,w49,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w4,w30,w1,w2],[w59,w10,w6,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w4,w1,w42,w2],[w86,w10,w6,w5,w0,w4,w1,w2],[w58,w10,w6,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w21,w4,w1,w2],[w10,w6,w5,w0,w4,w1,w46,w2],[w19,w10,w6,w5,w0,w4,w1,w2],[w22,w10,w6,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w25,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 748 [18062362480715243002,16553722850102191058,1005059000508550560,18041145776276154882,17602177353668009925,7815710588902063447,459461066960916911,835269853839885648,6944643352307116843,9345453039295987962,6076775552240031609,15200674260676987669,5429664019288007499,9663375379784262131,17897787099344018598,7040965333492590161,11212708152177485480,16941325430145373011,11183472718049889003,18062333975285441435,18396987825340518669,17401776988982579469,1005609669614892054,4950664456648622001,11654948258968453503,2238838433447808506,11868186486408979377,17374670990435705055,11831905809931909905,12752562446237634334,16937996392200842655,5379535784518108341,12750617755073688651,18035496522498053876,1725905254349753008,16084236469825248756,1287950290235897696,5425283893168412409,6882620698654727988,3797675516856621984,3797735926932370506,3768286593575829887,823187486213779509,17016555167288089435,10281968297968055987,12621055066940087096,17991659446734898681,14824635954855362474,12516411903774600626,5738671369784122099,4159552791274118971,18353183578695923188,18355598661438742466,5737866023171517386,6900908723977188035,17705262084632720189,1005234788962983840,18353207377046146816,17493193771399712160,13381094648621296678,6856436103225962297,11190459439653297059,18018234641658163107,4159552796165909208,17704699802753560794,18282604075982839619,6605108688536276384,4159552753326045787,1005498964047355818,1126164728789274081,18117715552665596122,18063445279173683733,16488346370142690042,12645895819475809091,5698166924793503546,10320477502001401136,13015841876066651552,6618304453088525113,2734458797880885005,10324769941939834223,5625241380892860229,3723124351851704799,15212594870317856127,12915812794235855098,12904207814514391481,17561363660897104697,4062030221240108061,3419]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_2 : List (List Nat) := [[w14,w10,w6,w5,w0,w4,w1,w2],[w10,w6,w5,w0,w4,w64,w1,w2],[w65,w10,w6,w5,w0,w4,w1,w2],[w13,w10,w5,w0,w4,w1,w2],[w10,w5,w0,w4,w30,w1,w2],[w11,w10,w5,w0,w4,w1,w2],[w117,w6,w5,w0,w4,w3,w1,w2],[w117,w6,w0,w4,w3,w1,w2],[w127,w6,w5,w4,w3,w1,w2],[w6,w5,w0,w4,w247,w3,w1,w2],[w6,w5,w0,w247,w3,w1,w2],[w400,w6,w5,w0,w3,w1,w2],[w401,w6,w5,w0,w4,w1,w2],[w227,w6,w5,w0,w4,w3,w1],[w248,w5,w0,w4,w3,w48,w2],[w167,w5,w0,w4,w3,w1,w48,w2],[w72,w5,w0,w4,w3,w1,w48,w2],[w6,w0,w8,w4,w3,w1,w48,w2],[w6,w41,w5,w0,w4,w3,w48,w2],[w6,w93,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w96,w3,w1,w2],[w109,w6,w5,w0,w3,w1,w2],[w6,w5,w0,w4,w3,w64,w48,w2],[w6,w52,w5,w0,w4,w3,w1,w2],[w6,w52,w0,w4,w3,w1,w2],[w6,w5,w94,w4,w3,w1,w2],[w6,w5,w0,w4,w402,w1,w2],[w151,w74,w5,w0,w4,w3,w2],[w151,w72,w5,w0,w4,w3,w1,w2],[w6,w152,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w403,w3,w1,w2],[w74,w6,w0,w8,w4,w3,w1,w2],[w26,w74,w6,w5,w0,w4,w3,w2],[w19,w74,w6,w5,w0,w4,w3,w2],[w65,w74,w6,w5,w0,w4,w3,w2],[w66,w6,w5,w0,w4,w3,w1,w2],[w66,w6,w0,w4,w3,w1,w2],[w103,w6,w5,w4,w3,w1,w2],[w6,w5,w0,w4,w223,w3,w1,w2],[w404,w6,w5,w0,w4,w1,w2],[w6,w5,w0,w4,w224,w3,w1,w2],[w72,w6,w0,w8,w4,w3,w1,w2],[w12,w6,w0,w4,w3,w1,w2],[w12,w0,w4,w3,w1,w2],[w11,w6,w8,w4,w3,w1,w2],[w6,w34,w8,w4,w3,w1,w2],[w6,w67,w8,w4,w3,w1,w2],[w6,w0,w8,w62,w4,w3,w1,w2],[w69,w6,w0,w8,w4,w3,w1,w2],[w6,w0,w8,w21,w4,w3,w1,w2],[w6,w0,w8,w4,w3,w1,w46,w2],[w19,w6,w0,w8,w4,w3,w1,w2],[w22,w6,w0,w8,w4,w3,w1,w2],[w6,w0,w8,w25,w4,w3,w1,w2],[w14,w6,w0,w8,w4,w3,w1,w2],[w6,w0,w8,w4,w43,w3,w1,w2],[w40,w6,w0,w8,w4,w3,w1,w2],[w6,w0,w8,w4,w84,w3,w1,w2],[w6,w0,w8,w4,w3,w64,w1,w2],[w65,w6,w0,w8,w4,w3,w1,w2],[w6,w5,w140,w4,w3,w1,w2],[w11,w6,w23,w5,w0,w3,w1,w2],[w13,w6,w5,w73,w4,w3,w1,w2],[w6,w5,w73,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_2 : LevelN true s35_T 7 s35_d_7_2 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 890 [3725573052215159034,12916850645184737327,6573482724478536126,11700112113468127245,15217898117217313613,9453195454282142708,5581082123708871555,15124112171731309151,18036257021846992304,11665338131942093670,4179918736700824411,10844492939937853567,7040984538153759910,12293318773454545401,4916992251086878361,6140578625002030154,3842602084490835251,14319662072309499043,291232141914060229,12192269230932671396,16090107524096303650,11856431606089294448,8906353943198804524,840663985639086939,3694142069499759452,12074023784347132858,3074482907592391066,18062399849066275498,11184116583256499725,8264308482862963834,17348059351145466636,9797488147870870168,12785465750041110939,12726423761096480281,2440685239332441276,17634047427213734713,18211630482934370134,4425953375159020635,5714957552848651839,13165278769243258692,13791143077617253050,17760396731769818615,13216465092818213671,12278590470743828081,12008701803699599020,16980868837197138538,17705262257401276955,14622039733408161696,13239073526860384504,1387524350570378695,12434181986658485078,14389919207728118426,13429934386688308341,13117760991910484211,7740468016220932961,6968988710342364074,7740383371013961243,13063655046915951530,1991638697873779540,12946209207865292968,6582867622888683190,13054533123162255115,8047866692176966580,18043359774560608062,10952545247682820757,14482055754610814890,1919030549264276986,17460982512081823258,16092801778661143837,2159566041508607569,5899633177236987797,17662552941218045436,1324585051508203999,7052432635936759774,16106594071537393141,7052611705139624289,512846728423415293,2158193849688521663,17830278660099268423,1902432164828383005,3606814487917492753,2158879118071656927,18406738386039726023,17413908645359323165,7376354271591209707,1007297244859394586,8005888541407568323,16108239392439016947,17740257209287288193,3022881932141619229,1123118116950794719,16117256556023378344,13777620125649840513,1942773264940408319,13808381650208824822,3745331817955663355,17510028470007887007,1254455571457736615,4634432053576514742,17677035292681983251,4670406629]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_3 : List (List Nat) := [[w13,w6,w5,w28,w4,w3,w1,w2],[w13,w6,w5,w27,w0,w3,w1,w2],[w13,w11,w6,w5,w0,w3,w1,w2],[w13,w6,w5,w0,w21,w3,w1,w2],[w13,w22,w6,w5,w0,w3,w1,w2],[w6,w5,w168,w4,w3,w1,w2],[w6,w5,w0,w4,w169,w3,w1,w2],[w6,w5,w111,w4,w3,w1,w2],[w6,w5,w0,w4,w170,w3,w1,w2],[w32,w6,w41,w5,w0,w4,w3,w2],[w19,w6,w41,w5,w0,w4,w3,w2],[w6,w5,w101,w4,w3,w1,w2],[w26,w6,w49,w0,w4,w3,w1,w2],[w26,w6,w5,w67,w0,w4,w3,w2],[w6,w5,w145,w4,w3,w1,w2],[w6,w5,w0,w4,w171,w3,w1,w2],[w14,w6,w5,w27,w0,w3,w1,w2],[w141,w6,w5,w0,w4,w3,w1,w2],[w141,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w75,w2],[w6,w5,w0,w4,w16,w3,w2],[w11,w6,w5,w0,w21,w3,w1,w2],[w11,w22,w6,w5,w0,w3,w1,w2],[w11,w6,w5,w0,w25,w3,w1,w2],[w11,w14,w6,w5,w0,w3,w1,w2],[w6,w5,w142,w0,w4,w3,w1,w2],[w5,w142,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w95,w3,w1,w2],[w6,w5,w405,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w56,w3,w1,w2],[w6,w5,w0,w56,w3,w1,w2],[w6,w5,w172,w0,w3,w1,w2],[w6,w5,w0,w173,w4,w3,w1],[w6,w5,w0,w4,w112,w3,w1,w2],[w143,w6,w5,w0,w4,w3,w1,w2],[w143,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w121,w3,w1,w2],[w122,w6,w5,w0,w3,w1,w2],[w6,w5,w144,w0,w4,w3,w1,w2],[w5,w144,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w174,w3,w1,w2],[w19,w86,w6,w5,w0,w4,w3,w2],[w6,w5,w0,w4,w128,w3,w1,w2],[w129,w6,w5,w0,w4,w1,w2],[w6,w5,w406,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w175,w3,w1,w2],[w6,w5,w0,w4,w407,w3,w1,w2],[w133,w6,w5,w0,w4,w3,w1,w2],[w6,w408,w5,w0,w4,w3,w1,w2],[w6,w176,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w78,w3,w1],[w6,w5,w0,w4,w37,w3,w1,w2],[w5,w0,w4,w37,w3,w1,w2],[w36,w5,w0,w4,w3,w1,w2],[w15,w6,w5,w0,w4,w3,w1,w2],[w15,w6,w0,w4,w3,w1,w2],[w6,w5,w4,w63,w3,w1,w2],[w24,w6,w5,w4,w3,w1,w2],[w79,w6,w5,w0,w4,w1,w2],[w38,w6,w5,w0,w4,w3,w1],[w14,w6,w5,w0,w21,w3,w1,w2],[w221,w6,w5,w0,w4,w3,w1,w2],[w6,w177,w5,w0,w4,w3,w1,w2],[w6,w225,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_3 : LevelN true s35_T 7 s35_d_7_3 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 1057 [460282373626724693,422502685082017813,4424719715082763359,18245319210425476511,13382603226801589521,4519941745662817897,14469345283109139765,17601275656603365654,17924855822185896200,8746288668267980092,14930598897546119542,8182859043148209875,10511281631234756967,14110086798473873091,8176668489267857334,966984275139322697,2166461039928979903,10022776311072863563,17659140899526099029,9252089083166327083,12876548595227564827,3050443461913878032,7730275495451052594,7830258166459509675,11136436873065646700,7758483259992065187,14919575279828444175,6846995311921965249,716955525498926794,17316741835311224271,13569617385274561205,13309052418906231263,3265131174062202356,2143702487446107807,437136159700642544,10914897772205658208,4835549957579287307,6027538951629302776,17372293346100596789,4864133352723146765,6578415150448569156,10511234464407964507,14628006849153670651,13008662882857049860,6582937959048735556,1328299622425235787,15579840841040747275,1412893575325213616,4860002330261745425,10336075542448053747,1981677322304583570,1203220522556954651,5525940309561457950,8301041160060370736,6264807572810451767,1429543590734973899,10323456586947853297,7758483260055984948,7014630676670181649,13260093083155011479,804784287201722801,11615950365054045201,5416516126348944541,9981025964055912251,7740344855429901115,17344969310419524403,13071345031768091266,12974695563366454532,5443743111895385262,14641098502323878635,6582867604001305074,11184846564960032779,2284156799671202715,8645989067898402523,13598075276987693808,4590282383371271869,10511138519390158009,12711288863650057229,9173921273771980300,2159732336327702727,8617779319693777913,5812664567942262969,12068125870202267653,2209313632845237145,13242774382737756176,17370843216923525388,9507947913322179101,10097672730303722564,1251152649625580729,4901591035108328512,10037276900186070516,7639804887640198027,5345847574709036704,10037285666059139652,18209136061690104715,10284046310638635549,10395450096861533428,11498240384928364834,10019278803313841393,4669601675592305419,3738865036097016580,3025327794027635673,6041797495896538175,16081565043574038411,8589361707999098017,342062538362667601]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_4 : List (List Nat) := [[w6,w178,w5,w0,w4,w3,w1,w2],[w19,w6,w5,w0,w4,w43,w3,w2],[w22,w14,w6,w5,w0,w3,w1,w2],[w6,w5,w0,w4,w90,w3,w1,w2],[w5,w0,w4,w90,w3,w1,w2],[w147,w5,w0,w4,w3,w1,w2],[w29,w6,w5,w0,w4,w3,w1,w2],[w80,w6,w5,w0,w4,w1,w2],[w6,w226,w5,w0,w4,w3,w1,w2],[w6,w125,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w161,w1,w2],[w5,w0,w4,w3,w161,w1,w2],[w150,w5,w0,w4,w3,w1,w2],[w39,w6,w5,w0,w4,w3,w1,w2],[w39,w6,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w130,w1,w2],[w81,w6,w5,w0,w4,w3,w1],[w6,w409,w5,w0,w4,w3,w1,w2],[w6,w134,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w1,w410,w2],[w179,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w1,w131,w2],[w6,w411,w5,w0,w4,w3,w1,w2],[w6,w180,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w82,w1,w2],[w110,w5,w0,w4,w3,w1,w2],[w91,w5,w27,w0,w3,w1,w2],[w14,w5,w27,w0,w8,w3,w1,w2],[w11,w5,w0,w97,w4,w3,w1,w2],[w5,w0,w97,w4,w3,w1,w2],[w11,w5,w0,w8,w4,w3,w75,w2],[w5,w0,w8,w4,w3,w75,w2],[w11,w5,w0,w8,w4,w16,w3,w2],[w5,w0,w8,w4,w16,w3,w2],[w11,w5,w34,w8,w4,w3,w1,w2],[w11,w5,w0,w249,w4,w1,w2],[w11,w5,w0,w8,w21,w3,w1,w2],[w11,w22,w5,w0,w8,w3,w1,w2],[w11,w5,w0,w8,w25,w3,w1,w2],[w11,w14,w5,w0,w8,w3,w1,w2],[w5,w0,w8,w4,w95,w3,w1,w2],[w91,w5,w34,w0,w3,w1,w2],[w412,w5,w0,w4,w3,w1,w2],[w5,w0,w8,w4,w112,w3,w1,w2],[w5,w0,w413,w4,w3,w1,w2],[w32,w5,w45,w8,w4,w3,w1,w2],[w32,w91,w5,w0,w3,w1,w2],[w32,w5,w0,w250,w4,w3,w1],[w5,w0,w8,w4,w128,w3,w1,w2],[w129,w5,w0,w8,w4,w1,w2],[w251,w5,w45,w0,w4,w3,w2],[w181,w5,w0,w8,w4,w3,w1,w2],[w5,w182,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w4,w78,w3,w1],[w15,w0,w8,w4,w3,w1,w2],[w24,w5,w0,w8,w4,w3,w1,w2],[w24,w5,w8,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_4 : LevelN true s35_T 7 s35_d_7_4 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 1152 [2660960213313785860,10039966991134267343,15850120717354229556,11310051146153447403,12709275323196965121,11664057069266611026,11579514064018577544,12117827211552860859,13374133411859009051,12318172572640029600,74993105634581690,831815388994669729,12950359679343769788,4904082580424687294,15127790940295733808,7563989900490768319,9286206151329516427,1625433739032054302,605848602619653370,1960738987462673669,2011878674432900792,1120282687342058359,1016590881683811498,12876548561939052682,2375730270791426800,12258218819259471896,16940586833276891663,4782464430266435992,15398006896681243960,4917590078373822134,13382878310845582723,5233736161628397465,995570499734489835,4296727685967687727,16101306771303668403,4258001503508611984,4602953768931669915,12742975015491924685,13092161441397387491,12767656516212945077,7016626249722629822,3101739316497463302,16073629576106937131,11664317747780631457,5427775732116967436,16453074471890149391,3764061370062071477,781970435509630130,6979940627728376656,1953295950118195552,835268023784447480,13248389126162164523,2614820253032352251,12297096006710831979,6161193817442095020,1095579839856083186,7740422167740642376,18148335220904431531,17776888833069931037,4682461442925889805,17566528751859202730,6057150338669841728,4681810949971741989,7740351798132667443,16126535626357215147,15451239790635762353,4157837516154831165,4455047348715265822,18148309546202706401,4849002340754251529,6565680431420361507,7720088914881566673,12816971989408267179,10037154967260622870,13054560898521993439,10037156117871582200,5448005900041535167,2262248907000333659,4688782338779321413,382936155621496497,12734340364475937208,16073817806840312498,13164747596081996673,7451013116495229210,8759925350508875793,1008736715288918385,17673350582783913945,7714980902342714960,17587980500141799215,7282064613398823248,12733848440933142774,4268261318013138612,13236449804577312991,9286146886757716247,4291025044499022777,12119130299821061048,3711801924403243055,12914123843525160811,795836358565004025,13234795855698472795,12370088512336585210,3394040635272702753,11212558927885635056,214679280537317137,3658528949786643131,2160354923225232517,17495112278909591368,1095882274433081265,818348577187213494,2270856240504211660,6986098539989939003,14819571623005380556,559486354279152508,4934893198419196992,13022097997514250179,15832022653347547316,5415933969868503720,17946769271448205963,3528808970714778928,3715733869861011707,2526283652334391540,10056811422928146322,59323927435]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_5 : List (List Nat) := [[w71,w5,w0,w4,w3,w1,w2],[w79,w5,w0,w8,w4,w1,w2],[w38,w5,w0,w8,w4,w3,w1],[w14,w5,w0,w8,w21,w3,w1,w2],[w5,w183,w0,w8,w4,w3,w1,w2],[w5,w184,w0,w8,w4,w3,w1,w2],[w19,w5,w0,w8,w4,w43,w3,w2],[w22,w14,w5,w0,w8,w3,w1,w2],[w29,w0,w8,w4,w3,w1,w2],[w104,w5,w0,w8,w4,w3,w1,w2],[w104,w5,w8,w4,w3,w1,w2],[w136,w5,w0,w4,w3,w1,w2],[w80,w5,w0,w8,w4,w1,w2],[w5,w185,w0,w8,w4,w3,w1,w2],[w105,w5,w0,w8,w4,w3,w1,w2],[w105,w5,w8,w4,w3,w1,w2],[w146,w5,w0,w4,w3,w1,w2],[w5,w0,w8,w4,w3,w130,w1,w2],[w81,w5,w0,w8,w4,w3,w1],[w5,w186,w0,w8,w4,w3,w1,w2],[w187,w5,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w4,w3,w1,w131,w2],[w5,w188,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w4,w82,w1,w2],[w5,w0,w252,w4,w35,w3,w1,w2],[w7,w23,w5,w0,w35,w3,w1,w2],[w13,w7,w5,w0,w35,w3,w1,w2],[w7,w20,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w21,w35,w3,w1,w2],[w22,w7,w5,w0,w35,w3,w1,w2],[w7,w5,w0,w25,w35,w3,w1,w2],[w14,w7,w5,w0,w35,w3,w1,w2],[w7,w5,w0,w4,w98,w35,w3,w2],[w7,w5,w0,w4,w98,w3,w2],[w253,w7,w5,w0,w4,w35,w3,w2],[w253,w7,w5,w0,w4,w3,w2],[w23,w5,w0,w35,w3,w1,w2],[w7,w68,w5,w0,w4,w3,w1,w2],[w13,w7,w5,w0,w189,w3,w1,w2],[w14,w7,w5,w0,w189,w3,w1,w2],[w7,w5,w0,w4,w414,w3,w1,w2],[w5,w0,w254,w4,w3,w1,w190,w2],[w7,w41,w5,w0,w4,w3,w190,w2],[w7,w52,w5,w0,w4,w3,w1,w2],[w7,w117,w5,w0,w4,w3,w1,w2],[w26,w7,w5,w0,w255,w4,w3,w2],[w7,w5,w0,w4,w415,w3,w1,w2],[w7,w5,w0,w4,w416,w3,w1,w2],[w417,w7,w5,w0,w4,w1,w2],[w7,w9,w27,w4,w3,w1,w2],[w32,w7,w9,w4,w3,w1,w2],[w7,w9,w45,w4,w3,w1,w2],[w7,w9,w0,w62,w4,w3,w1,w2],[w69,w7,w9,w0,w4,w3,w1,w2],[w7,w9,w0,w21,w4,w3,w1,w2],[w7,w9,w0,w4,w3,w1,w46,w2],[w19,w7,w9,w0,w4,w3,w1,w2],[w22,w7,w9,w0,w4,w3,w1,w2],[w7,w9,w0,w25,w4,w3,w1,w2],[w14,w7,w9,w0,w4,w3,w1,w2],[w7,w9,w0,w4,w43,w3,w1,w2],[w40,w7,w9,w0,w4,w3,w1,w2],[w7,w9,w0,w4,w84,w3,w1,w2],[w7,w9,w0,w4,w3,w64,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_5 : LevelN true s35_T 7 s35_d_7_5 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 914 [16073364320414990587,16070646420682578865,1953395785051180209,13741009779726719192,804785315954995376,2161644154210344828,17361298359554608971,5208637832327662621,10518472601114724639,17582329549666459628,10530277025054213265,6583015764816869663,819919782175308619,11511755609402444683,2286634527589646834,13975796623202975676,12950135067635740740,17931400984976264499,873118734537504048,12664861984094364483,15833155917958042284,9292184648735273995,18197721470927239490,2159674698797462821,1061847832205326892,13838372747295308987,12734985864515337227,6987369117173988288,802550264680332138,12623514932809497227,17879276162366050234,17343562341118178034,5336188383465785869,7115599523336291855,17417817527063111356,819929424229768065,18139580155296463915,12902807993199342047,14438813221605040383,14757235508312030092,2300444394773019935,13029463482021575613,1094976207327141638,818348714626166966,13453443244829789021,13238816299655809200,3434666460670026485,15640430364399644486,9669055748234647768,1985173007203666022,2375397623041470991,17487671647767829367,18123011614577469965,14756286903818882336,2495239993681907196,13386304146548077701,13411538319662866672,18023187980198109429,4188244242623098017,2250542849433673539,13411609299139146680,1006330783864625593,840928153571187562,12733459771663012523,826326666861259944,17010923927938084779,3405322815894896943,4287976294194506561,1096481198493071419,818347894287413430,2054142923543792844,1543641748251941299,2151514047392903265,8794951231424943105,16069142612158300639,1250806487095048897,502929058645679600,4340506135113240460,501788269545210937,16099275686438564879,13970091405924878273,12442398241415295948,11179432623883077647,17874623831116323652,13479649172140384128,6139340741352824389,240117194741053093,809655866899772699,7679084955031619371,2265751662671341372,5427594338502116178,13375936274104026040,13381099076176347902,17987622151588088633,1270474252926594946,3521721080982082026,17563848284791643633,11607236024520515410,1880845073609994463,1921363561191255713,11616505210593036017,10085356030178227311,3432131945051509215,2158473184905463541,10817067556630814525,16117243695756613647,1918313492479894737,16138119272695471610,13798217769015121617,2840527610781179]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_6 : List (List Nat) := [[w65,w7,w9,w0,w4,w3,w1,w2],[w7,w106,w5,w0,w4,w3,w1,w2],[w7,w106,w5,w4,w3,w1,w2],[w11,w7,w23,w5,w0,w3,w1,w2],[w13,w7,w5,w73,w4,w3,w1,w2],[w13,w7,w5,w28,w4,w3,w1,w2],[w7,w5,w28,w0,w4,w3,w1,w2],[w7,w5,w28,w4,w3,w1,w2],[w13,w7,w31,w0,w4,w3,w1,w2],[w13,w7,w5,w27,w0,w3,w1,w2],[w13,w11,w7,w5,w0,w3,w1,w2],[w13,w7,w5,w0,w21,w3,w1,w2],[w13,w22,w7,w5,w0,w3,w1,w2],[w7,w102,w5,w0,w4,w3,w1,w2],[w7,w102,w5,w4,w3,w1,w2],[w7,w5,w0,w4,w169,w3,w1,w2],[w7,w127,w5,w0,w4,w3,w1,w2],[w7,w127,w5,w4,w3,w1,w2],[w7,w5,w0,w4,w170,w3,w1,w2],[w32,w7,w41,w5,w0,w4,w3,w2],[w19,w7,w41,w5,w0,w4,w3,w2],[w7,w5,w94,w0,w4,w3,w1,w2],[w7,w5,w94,w4,w3,w1,w2],[w26,w7,w5,w67,w0,w4,w3,w2],[w7,w103,w5,w0,w4,w3,w1,w2],[w7,w103,w5,w4,w3,w1,w2],[w7,w5,w0,w4,w171,w3,w1,w2],[w14,w7,w5,w27,w0,w3,w1,w2],[w11,w110,w5,w0,w4,w3,w1,w2],[w11,w7,w5,w0,w4,w3,w75,w2],[w7,w5,w0,w4,w3,w75,w2],[w11,w7,w5,w0,w4,w16,w3,w2],[w7,w5,w0,w4,w16,w3,w2],[w11,w7,w5,w0,w21,w3,w1,w2],[w11,w22,w7,w5,w0,w3,w1,w2],[w11,w7,w5,w0,w25,w3,w1,w2],[w11,w14,w7,w5,w0,w3,w1,w2],[w7,w5,w0,w4,w95,w3,w1,w2],[w7,w5,w0,w4,w112,w3,w1,w2],[w7,w5,w0,w4,w128,w3,w1,w2],[w7,w129,w5,w0,w4,w1,w2],[w7,w5,w0,w4,w418,w3,w1,w2],[w133,w7,w5,w0,w4,w3,w1,w2],[w181,w7,w5,w0,w4,w3,w1,w2],[w7,w419,w5,w0,w4,w3,w1,w2],[w7,w176,w5,w0,w4,w3,w1,w2],[w7,w5,w182,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w78,w3,w1],[w7,w5,w0,w4,w100,w3,w1,w2],[w5,w0,w4,w100,w3,w1,w2],[w15,w7,w5,w0,w4,w3,w1,w2],[w15,w7,w0,w4,w3,w1,w2],[w24,w7,w5,w0,w4,w3,w1,w2],[w24,w7,w5,w4,w3,w1,w2],[w79,w7,w5,w0,w4,w1,w2],[w38,w7,w5,w0,w4,w3,w1],[w14,w7,w5,w0,w21,w3,w1,w2],[w7,w5,w0,w420,w4,w3,w1,w2],[w7,w177,w5,w0,w4,w3,w1,w2],[w7,w5,w183,w0,w4,w3,w1,w2],[w7,w421,w5,w0,w4,w3,w1,w2],[w7,w178,w5,w0,w4,w3,w1,w2],[w7,w5,w184,w0,w4,w3,w1,w2],[w19,w7,w5,w0,w4,w43,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_6 : LevelN true s35_T 7 s35_d_7_6 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 618 [71142306944876314,12836156185391402918,15122807138276501688,17678035978177811721,15123049197451694418,18226084541031163226,15122807120614977551,14923872336323878396,1085462072454612303,2161114153274383856,5792158945772711950,14204254620685881823,16129912999375309484,2282265295359008160,11033338226044545634,2401047781522963323,8751708973937325623,8923055462313687055,7358637652550710887,12733565909202854394,1534367726504703584,3323079346198542495,15568849707016975616,13165278672781989163,14602092725884336826,1128805556071299786,12917512451852150996,18032681256050408118,2157756178206006557,17451741918246592318,1648845203663052317,17366972940177003279,18204076495744237085,5775080715776773661,9490131473488196901,11183400408016498602,11728148266296062875,2157510099005012015,11393527939025402766,14749850334527278863,12950113215501251923,2283882666304058243,10446731745427201531,18032198208656495552,16275933243352092560,4326518742633352112,4358746370791661693,1953308665632739408,3110592712902546376,345596424417313035,18017436510319246460,17328862556770524701,10611659448818895901,2160519151720118562,9055096159808977758,14399880132902779708,15173686267176290979,16121562353812345383,5192401862339576289,306521379089764168,17676429918198272553,12735493358571036561,1133816166217199800,12948694157924876767,18167452710978332979,13246149602450291997,17428698711493566296,17428670485160057072,7541292737040625,1124430133381422868,8]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_7 : List (List Nat) := [[w22,w14,w7,w5,w0,w3,w1,w2],[w7,w5,w0,w4,w256,w3,w1,w2],[w5,w0,w4,w256,w3,w1,w2],[w29,w7,w5,w0,w4,w3,w1,w2],[w29,w7,w0,w4,w3,w1,w2],[w104,w7,w5,w0,w4,w3,w1,w2],[w80,w7,w5,w0,w4,w1,w2],[w7,w422,w5,w0,w4,w3,w1,w2],[w7,w125,w5,w0,w4,w3,w1,w2],[w7,w5,w185,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w139,w1,w2],[w5,w0,w4,w3,w139,w1,w2],[w39,w7,w5,w0,w4,w3,w1,w2],[w105,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w130,w1,w2],[w81,w7,w5,w0,w4,w3,w1],[w7,w423,w5,w0,w4,w3,w1,w2],[w7,w134,w5,w0,w4,w3,w1,w2],[w7,w5,w186,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w1,w424,w2],[w179,w7,w5,w0,w4,w3,w1,w2],[w187,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w1,w131,w2],[w7,w425,w5,w0,w4,w3,w1,w2],[w7,w180,w5,w0,w4,w3,w1,w2],[w7,w5,w188,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w82,w1,w2],[w5,w27,w0,w257,w3,w1,w2],[w68,w9,w0,w4,w3,w1,w2],[w14,w9,w5,w27,w0,w3,w1,w2],[w9,w5,w34,w4,w30,w3,w1,w2],[w9,w20,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w3,w75,w2],[w9,w5,w0,w4,w16,w3,w2],[w11,w50,w9,w5,w4,w3,w1,w2],[w11,w9,w5,w0,w21,w3,w1,w2],[w11,w22,w9,w5,w0,w3,w1,w2],[w11,w9,w5,w0,w25,w3,w1,w2],[w11,w14,w9,w5,w0,w3,w1,w2],[w60,w9,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w95,w3,w1,w2],[w9,w5,w0,w4,w56,w3,w1,w2],[w9,w5,w0,w56,w3,w1,w2],[w9,w5,w172,w0,w3,w1,w2],[w9,w5,w0,w173,w4,w3,w1],[w117,w9,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w112,w3,w1,w2],[w9,w5,w45,w4,w3,w1,w42,w2],[w9,w5,w0,w121,w3,w1,w2],[w122,w9,w5,w0,w3,w1,w2],[w9,w52,w0,w4,w3,w1,w2],[w32,w58,w9,w5,w4,w3,w1,w2],[w9,w5,w0,w4,w174,w3,w1,w2],[w19,w86,w9,w5,w0,w4,w3,w2],[w66,w9,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w128,w3,w1,w2],[w129,w9,w5,w0,w4,w1,w2],[w9,w5,w0,w4,w175,w3,w1,w2],[w9,w5,w0,w4,w78,w3,w1],[w5,w0,w4,w148,w3,w1,w2],[w15,w9,w0,w4,w3,w1,w2],[w9,w5,w4,w63,w3,w1,w2],[w24,w9,w5,w4,w3,w1,w2],[w79,w9,w5,w0,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_7 : LevelN true s35_T 7 s35_d_7_7 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 837 [17508413097974125132,13054633910465183535,10914897772213549906,1572232216940587787,13548715282660266144,16091112953365639356,14685037473107518961,795767192934276875,6711198917790392251,3182984473574337275,2523213141538289231,15129366908393687858,6390802145690123551,11965832541520130379,7130939174993196639,5793995864720986591,800364317097703504,10312664298921077547,3841893381223616491,5705037473585498908,12950158194304482999,2279374807679744387,17428671657706069498,2157518525740137673,8581386239818604463,18355897740419789148,8323694139774520338,1368319179800382263,28759017482219823,13063626699940584021,10055168195484608175,5305008709174501293,12023883496319557114,2160104933148304687,13663924430523202287,7730275053218386602,11360981931562609579,10532324524310452893,7758483260002507469,18072172296686276522,15992809157658873901,18005375776678678010,1004654757977010221,2306651494210002795,433153774764933205,2318776359698763249,7780681571684369803,15912172973418814294,4936883287215698201,17633199703751105336,207007450502621197,17314880492778753528,13020788572721084429,1932573620865119669,7723873152898508529,17553794638420869995,17774174926017728806,2761459572027336225,1258208509042862903,8589283888529937775,15123464632757957811,1377992793870113498,13164997197805222897,12303166853512346298,207020035778700919,7396616397258031706,12178541580892466090,9491418864189240431,7740344898379639867,11580361787385289523,12823074495008506618,13092161295472074700,17553794638420869301,9001693998978371249,6975239944882216718,3312974566112026541,8617667692000051376,3312344408773537977,4903496137348870592,13310587405935526960,4540824767131679444,10055213684163363609,11577076830948638539,11836762723396947882,5447563494032687872,3601992463344700299,18127538825298370477,13022477800530819359,18077113615796975029,107]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_8 : List (List Nat) := [[w38,w9,w5,w0,w4,w3,w1],[w14,w9,w5,w0,w21,w3,w1,w2],[w19,w9,w5,w0,w4,w43,w3,w2],[w22,w14,w9,w5,w0,w3,w1,w2],[w5,w0,w4,w137,w3,w1,w2],[w9,w5,w4,w258,w3,w1,w2],[w104,w9,w5,w4,w3,w1,w2],[w80,w9,w5,w0,w4,w1,w2],[w5,w0,w4,w3,w237,w1,w2],[w39,w9,w0,w4,w3,w1,w2],[w9,w5,w4,w3,w149,w1,w2],[w105,w9,w5,w4,w3,w1,w2],[w9,w5,w0,w4,w3,w130,w1,w2],[w81,w9,w5,w0,w4,w3,w1],[w9,w5,w0,w4,w3,w1,w131,w2],[w9,w5,w0,w4,w82,w1,w2],[w106,w20,w5,w0,w4,w3,w1,w2],[w11,w5,w238,w0,w3,w1,w2],[w11,w23,w20,w5,w0,w3,w1,w2],[w11,w23,w5,w0,w16,w3,w2],[w23,w5,w0,w16,w3,w2],[w426,w5,w132,w0,w4,w3,w1,w2],[w50,w5,w132,w0,w4,w3,w1,w2],[w5,w132,w0,w25,w3,w1,w2],[w14,w5,w132,w0,w3,w1,w2],[w427,w5,w0,w4,w3,w1,w2],[w5,w428,w0,w4,w3,w1,w2],[w5,w0,w25,w191,w3,w2],[w14,w5,w0,w191,w3,w2],[w5,w28,w0,w73,w4,w3,w1,w2],[w13,w5,w27,w0,w73,w3,w1,w2],[w31,w5,w0,w73,w4,w3,w1,w2],[w13,w5,w27,w28,w0,w3,w1,w2],[w68,w5,w28,w0,w4,w3,w1,w2],[w31,w5,w28,w0,w4,w3,w1,w2],[w429,w5,w28,w0,w4,w3,w1,w2],[w50,w5,w28,w0,w4,w3,w1,w2],[w5,w28,w0,w21,w3,w1,w2],[w22,w5,w28,w0,w3,w1,w2],[w13,w5,w0,w168,w4,w3,w1,w2],[w13,w102,w5,w0,w4,w3,w1,w2],[w13,w5,w239,w0,w3,w1,w2],[w13,w5,w0,w16,w3,w2],[w5,w0,w430,w4,w3,w1,w2],[w13,w60,w5,w0,w4,w3,w1,w2],[w431,w5,w0,w4,w3,w1,w2],[w13,w92,w5,w0,w4,w3,w1,w2],[w13,w24,w5,w0,w3,w1,w2],[w13,w24,w5,w3,w1,w2],[w14,w259,w5,w0,w3,w1,w2],[w102,w5,w0,w4,w432,w3,w1,w2],[w102,w5,w0,w4,w30,w3,w1,w2],[w433,w5,w0,w4,w3,w1,w2],[w55,w31,w5,w0,w4,w3,w1,w2],[w5,w434,w0,w4,w3,w1,w2],[w20,w31,w5,w0,w4,w3,w1,w2],[w192,w5,w0,w4,w435,w3,w1,w2],[w192,w5,w0,w4,w30,w3,w1,w2],[w436,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_8 : LevelN true s35_T 7 s35_d_7_8 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 1013 [13979098612044106507,10532006050478178507,207074585889270815,3256714982375685333,11457965719442817759,10026452105032635103,6944758142338988997,13529570434600853421,12806040493926787938,3389850608404494721,802232060475437306,12295003592063569675,12835276230100909871,8139606374204756144,18427920352706003896,6560392408171858897,7523450029757893467,10305044970285861514,1979081263489857563,3310726045105859339,4966099234658840881,17035973979313904008,1931931105595245585,17038821569257786641,4957520013484927144,6560579408129857928,2291384426058177291,11211776399130246842,7307039676385327515,9386678861892948723,13093565776495393595,7984539993090429680,2441040255871856805,5413964470274446622,6202265262043898443,2172444620650140245,2337177352598271285,7777194417943880498,16375362924908179663,12818157300438513333,18209491034679261110,12745129033334496013,13068257253625169593,3142120503250368182,6148210930777746219,3700651940203266155,1974295723356990251,835269853839885648,3689647696497027883,1981676538673869238,3509063531770648603,16337966679231513652,7736676057111797300,16513906380828697118,4837468820437017129,7724873152590670644,379220753842889502,16076591574305619537,13882908867195967250,5886689584509442697,18074428024969813933,16124557931049626381,3599578225485041105,6072033122796745847,2159316593297989189,12473587006065563117,361596368011462812,2307168068652889374,1089016509666043490,4841901986657672692,3765911172056771380,9242304816458440299,6932239744639910784,3101739316497463302,13044817079776381739,1953295615483990449,16375284725657991064,4913524891216851777,5927335271404332032,2634871734432495007,13309458799119319838,2171654418273813688,10446397858158785252,13021083151638270687,5426314334914787512,2171918309154065291,23925696410357323,16297732289954208603,576603372626576689,12734340916540309589,13266227377680200370,612547013329165185,835269853839885648,13273307889214892843,3688540158918623665,13260093188687901109,804784287201722801,3425091]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_9 : List (List Nat) := [[w437,w5,w0,w4,w3,w1,w2],[w438,w5,w0,w3,w1,w2],[w19,w5,w0,w111,w4,w3,w2],[w127,w52,w5,w0,w4,w3,w1,w2],[w439,w5,w193,w0,w4,w3,w1,w2],[w58,w5,w193,w0,w4,w3,w1,w2],[w440,w5,w0,w4,w3,w1,w2],[w5,w441,w0,w4,w3,w1,w2],[w49,w5,w0,w101,w4,w3,w1,w2],[w117,w5,w94,w0,w4,w3,w1,w2],[w49,w5,w94,w0,w4,w3,w1,w2],[w442,w5,w94,w0,w4,w3,w1,w2],[w58,w5,w94,w0,w4,w3,w1,w2],[w26,w5,w0,w145,w4,w3,w1,w2],[w26,w103,w5,w0,w4,w3,w1,w2],[w5,w0,w443,w4,w3,w1,w2],[w26,w66,w5,w0,w4,w3,w1,w2],[w444,w5,w0,w4,w3,w1,w2],[w26,w115,w5,w0,w4,w3,w1,w2],[w445,w5,w0,w3,w1,w2],[w103,w5,w0,w4,w3,w1,w446,w2],[w103,w5,w0,w4,w3,w1,w42,w2],[w447,w5,w0,w4,w3,w1,w2],[w93,w49,w5,w0,w4,w3,w1,w2],[w5,w448,w0,w4,w3,w1,w2],[w52,w49,w5,w0,w4,w3,w1,w2],[w194,w5,w0,w4,w3,w1,w449,w2],[w194,w5,w0,w4,w3,w1,w42,w2],[w450,w5,w0,w4,w3,w1,w2],[w451,w5,w0,w4,w3,w1,w2],[w47,w68,w5,w0,w4,w3,w1,w2],[w55,w5,w27,w0,w3,w1,w2],[w85,w5,w0,w3,w1,w2],[w11,w55,w5,w0,w3,w1,w2],[w452,w55,w5,w0,w4,w3,w1,w2],[w453,w55,w5,w0,w4,w3,w1,w2],[w55,w5,w34,w0,w4,w3,w1,w2],[w60,w5,w0,w4,w30,w3,w1,w2],[w5,w114,w0,w4,w3,w75,w2],[w5,w114,w0,w4,w16,w3,w2],[w11,w59,w5,w114,w0,w3,w1,w2],[w20,w5,w0,w4,w3,w75,w2],[w20,w5,w0,w4,w16,w3,w2],[w11,w59,w20,w5,w0,w3,w1,w2],[w454,w20,w5,w0,w4,w3,w1,w2],[w455,w20,w5,w0,w4,w3,w1,w2],[w20,w5,w34,w0,w4,w3,w1,w2],[w50,w20,w5,w0,w4,w3,w1,w2],[w20,w5,w0,w21,w3,w1,w2],[w22,w20,w5,w0,w3,w1,w2],[w11,w59,w5,w0,w16,w3,w2],[w5,w0,w25,w16,w3,w2],[w14,w5,w0,w16,w3,w2],[w11,w85,w5,w0,w3,w1,w2],[w11,w99,w5,w0,w3,w1,w2],[w11,w60,w5,w0,w4,w3,w1,w2],[w11,w92,w5,w0,w4,w3,w1,w2],[w15,w11,w5,w0,w3,w1,w2],[w15,w11,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_9 : LevelN true s35_T 7 s35_d_7_9 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 983 [13260092675305091509,804784287201722801,4842569295731877171,3761682414886087476,14959062623997604916,4014873183914524915,804917044907816261,3132019394671782827,826141708306089296,8911352056081230603,8264870213318654219,826141708306089296,12757478914413767435,14367240059064480208,12875995895288277658,3079567904924676274,10428500172688025492,8895373612191480587,8578092515553792171,13221296418975320843,3110713055975668080,13218267332897428743,10923211999872725168,13165347602072350693,13238744219920503990,52231967947798196,12733770407444447317,13239096054180393648,8266122968035406512,13260093260232764283,3110592111499248049,13198690462053858059,13022077734887076018,6125099524423363446,12731877841329396608,13239096067182604978,6127440912423005047,12731877841329396608,3617719053270954674,3765023293117385611,3311642284867761331,1360018015719186337,13309458383884197389,13020436711797036216,16293480164737988792,16507193468190471217,12975174767764324353,9549526428217476161,4747126021627071307,6147974323346560587,3083789560796352426,3995876232320590607,6155105971882761835,4363183494193543845,4868999372695814386,17378816378145762100,6130012551656633103,8301333840722054098,6148614525984598855,6148018303809079506,18059969638350529170,4765616908687204653,3311028493675156804,4734728925533302818,5218487853989252021,13279859777007110592,14631627520851443156,4613196686729261931,16115555898624563012,6072115930715148273,5437815441305247301,2512767799797702475,16079738660599291735,10511237849937160226,16289570377688927477,16293578554192571889,6621234704872578615,7634202381858823982,3603688178452705759,4909523818521047876,4847049890816279603,16095604343574901812,16079308773869486882,16118996545351407394,16090036704255018018,3310184068400673058,4923842326716088402,14266026077759163170,17641926074982218161,19161533063586349,2306375496224621585,16095335050767195380,10055213185847538690,2512940619683603019,2541225508761382397,4913427517924920094,5421809777219218979,2171918309154065291]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_10 : List (List Nat) := [[w11,w5,w63,w3,w1,w2],[w11,w38,w5,w0,w3,w1],[w29,w11,w5,w0,w3,w1,w2],[w11,w125,w5,w0,w3,w1,w2],[w60,w5,w0,w4,w456,w3,w1,w2],[w457,w60,w5,w0,w4,w3,w1,w2],[w92,w5,w0,w4,w458,w3,w1,w2],[w459,w92,w5,w0,w4,w3,w1,w2],[w5,w0,w159,w56,w3,w2],[w160,w5,w0,w56,w3,w2],[w93,w5,w67,w0,w4,w3,w2],[w126,w5,w0,w4,w3,w2],[w460,w93,w5,w0,w4,w3,w1,w2],[w461,w93,w5,w0,w4,w3,w1,w2],[w93,w5,w45,w0,w4,w3,w1,w2],[w66,w5,w0,w4,w3,w1,w42,w2],[w462,w52,w5,w0,w4,w3,w1,w2],[w463,w52,w5,w0,w4,w3,w1,w2],[w52,w5,w45,w0,w4,w3,w1,w2],[w58,w52,w5,w0,w4,w3,w1,w2],[w32,w152,w5,w0,w4,w3,w2],[w32,w66,w5,w0,w4,w3,w1,w2],[w32,w115,w5,w0,w4,w3,w1,w2],[w19,w152,w5,w0,w4,w3,w2],[w66,w5,w0,w4,w3,w1,w464,w2],[w465,w66,w5,w0,w4,w3,w1,w2],[w115,w5,w0,w4,w3,w1,w466,w2],[w467,w115,w5,w0,w4,w3,w1,w2],[w5,w229,w0,w4,w3,w1,w2],[w468,w5,w0,w4,w3,w1,w2],[w469,w5,w0,w4,w3,w1,w2],[w230,w5,w0,w4,w3,w1,w2],[w470,w5,w0,w4,w3,w1,w2],[w471,w5,w0,w4,w3,w1,w2],[w14,w0,w260,w3,w1,w2],[w36,w15,w5,w0,w4,w3,w1,w2],[w15,w5,w0,w44,w4,w3,w1,w2],[w51,w15,w5,w0,w4,w3,w1,w2],[w15,w5,w57,w0,w4,w3,w1,w2],[w5,w57,w0,w4,w3,w1,w2],[w36,w15,w0,w4,w3,w1,w2],[w15,w0,w44,w4,w3,w1,w2],[w51,w15,w0,w4,w3,w1,w2],[w15,w57,w0,w4,w3,w1,w2],[w116,w5,w0,w4,w3,w1,w2],[w116,w5,w4,w63,w3,w1,w2],[w472,w5,w4,w63,w3,w1,w2],[w24,w5,w166,w0,w4,w3,w1,w2],[w24,w124,w5,w0,w4,w3,w1,w2],[w124,w5,w0,w4,w3,w1,w2],[w24,w14,w5,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_10 : LevelN true s35_T 7 s35_d_7_10 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 996 [3333475388297839076,10055213185847538145,4836340300599386443,2541208867883311683,13165348497986466862,2159140799718373044,3765941871757614939,13555311846449492450,2469117189205769323,7719733172635462485,9087690866924072434,6392133354003319586,11686265255426872021,4921109482064580949,3472366800616501331,8050498739308706011,16516175614443456240,2185182479137840689,3339950545667797475,6788390898208284243,9236311156278989279,2175772013805580773,14371887199629418091,17449039632532084936,16078745608606647085,13236998710809752370,12917504478442666682,6784075933335337655,8010509194147611459,1204085906948012465,12365502427345846047,3312682159259999383,13455263334508404547,18161797988637733552,11180179662753696588,5993716125417561099,10513312493823798139,8897738753716097849,8486936305702767915,10677525999864983388,9293194543691495198,5434573274307080675,13221326834026133431,7351080626732533255,12875995257956408192,9247304008573665458,3101739316715512244,382812978855086891,3110592712835969464,5785801186934565387,3101739316497463301,7531726797629164331,8759132808728282448,2182857184057691031,8755474554506217064,13178845374538517399,3594664151519282232,4770511702680544068,16303948872708043234,16115624252403923731,18020646895552952497,558582752859855389,17367229988494021684,11659869985716532013,3034854130004210399,16116800459595768287,9345453039301602529,3665660901736552313,17511192502805068728,15651050139995644717,5443597731422282275,17884603168344257247,14064174438061675309,18221338551931187935,15145042272619066157,3310220510858838267,11012220436031484692,13020824475655147305,16090107523971807412,6065769235173128242,13340386967297963076,17617944500699183284,16297959391043216429,3665810447467208699,10605404564115172863,5445460203883741387,6998350690037500811,3312403368852258817,8617788807276534660,1819191537896173753,11830379085929136158,5445460201487332420,135552127384390539,13340386967323668548,13160329086712199348,10679161423772952795,18087523343585031346,7570281214676996283,10960384356132064182,17946739729457265015,2717271476361513616,8524187956892226,3310411669904335327,16479307525808923872,545]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_11 : List (List Nat) := [[w36,w24,w5,w4,w3,w1,w2],[w24,w5,w166,w4,w3,w1,w2],[w242,w24,w5,w4,w3,w1,w2],[w24,w124,w5,w4,w3,w1,w2],[w24,w14,w5,w3,w1,w2],[w231,w5,w0,w4,w3,w1,w2],[w473,w5,w0,w4,w3,w1,w2],[w474,w5,w0,w4,w3,w1,w2],[w232,w5,w0,w4,w3,w1,w2],[w475,w5,w0,w4,w3,w1,w2],[w476,w5,w0,w4,w3,w1,w2],[w19,w39,w5,w0,w4,w3,w2],[w19,w5,w0,w4,w3,w149,w2],[w147,w29,w5,w0,w4,w3,w1,w2],[w29,w5,w0,w164,w4,w3,w1,w2],[w163,w29,w5,w0,w4,w3,w1,w2],[w29,w5,w113,w0,w4,w3,w1,w2],[w5,w113,w0,w4,w3,w1,w2],[w244,w5,w0,w4,w3,w1,w2],[w104,w5,w477,w0,w4,w3,w1,w2],[w104,w138,w5,w0,w4,w3,w1,w2],[w138,w5,w0,w4,w3,w1,w2],[w233,w5,w0,w4,w3,w1,w2],[w478,w5,w0,w4,w3,w1,w2],[w479,w5,w0,w4,w3,w1,w2],[w150,w39,w5,w0,w4,w3,w1,w2],[w39,w5,w0,w162,w4,w3,w1,w2],[w165,w39,w5,w0,w4,w3,w1,w2],[w39,w5,w123,w0,w4,w3,w1,w2],[w5,w123,w0,w4,w3,w1,w2],[w243,w5,w0,w4,w3,w1,w2],[w105,w5,w480,w0,w4,w3,w1,w2],[w105,w261,w5,w0,w4,w3,w1,w2],[w261,w5,w0,w4,w3,w1,w2],[w234,w5,w0,w4,w3,w1,w2],[w481,w5,w0,w4,w3,w1,w2],[w482,w5,w0,w4,w3,w1,w2],[w5,w235,w0,w4,w3,w1,w2],[w483,w5,w0,w4,w3,w1,w2],[w484,w5,w0,w3,w1,w2],[w485,w5,w0,w4,w3,w1,w2],[w236,w5,w0,w4,w3,w1,w2],[w486,w5,w0,w4,w3,w1,w2],[w487,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_11 : LevelN true s35_T 7 s35_d_7_11 := levelStep_fast (nl := 381) (nx := s35_x_6) (decHints s35_P 1048 [4198562323776649898,13310587407941380755,14416831420652130212,18055206626620388312,18134462091037227920,10444974514637429007,15223452018930675780,13022456917846337944,16139576752326375604,46237354388270402,10037285116170548291,1129746621197339531,18428240253697522905,12266817546682956432,2869524396442321984,1360011545627282322,17430324936164496329,16133070330919896109,4748118017408515906,4827860871592250158,4836340315963146804,9247300946352136771,12876548595227564827,5797934949670707104,3101739316497463301,5793729261888736043,3101739316497463301,6936676336300788523,3101739316497463302,6994622587300612907,8617667691904566784,6926044816915738809,10914897772205658118,2175771513979611915,10157716505635123689,3718059266308838111,9291017149284743183,7762819580335591907,11624598828869628848,18131796861860831179,809300687782736351,13485235172454218379,13595563729500750303,6962747571573825008,767566729343786922,12734340916540309606,8140871168133477042,9247304680986383889,8617782278926244621,1859723934542508217,12948811005586814625,17505679359982856368,9345453034727062374,17508318781389903737,2519724074404392751,382959397634444125,3110592712835969464,12370134232752585227,5791823416825417355,3101739316497463301,10055150022041865003,9345453034727761419,10063868597346473849,18033870827170147118,17923475582224380205,16980179978375676704,3312982547173289457,11999430685013112917,1953295966134661599,6994286701845247896,1655078706006165633,12875995257970036251,373227894083555506,10703029513936091663,9991953525277162395,1981677331085157935,11579514064018577435,6126100998376322607,12875995257956408192,10439095764207509682,382920893350350323,12734340920029092680,16084902886845231794,13260093216064947088,804784287201722801,12618517024239994026,8755474554506226603,1273299384119528343,9345453034733351094,12326645935123437433,4842569295731877291,3330941113458182964,13141709023717110836,13364317661438170368,14251472222705332912,13364317661438170373,14252751388520133296,10439203563937161493,12734340918329532851,533243098098086578,12734340916540309589,6347066225330]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := (((s35_d_7_0 ++ (s35_d_7_1 ++ s35_d_7_2)) ++ (s35_d_7_3 ++ (s35_d_7_4 ++ s35_d_7_5))) ++ ((s35_d_7_6 ++ (s35_d_7_7 ++ s35_d_7_8)) ++ (s35_d_7_9 ++ (s35_d_7_10 ++ s35_d_7_11))))
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append (LevelN_append (LevelN_append s35_l_7_0 (LevelN_append s35_l_7_1 s35_l_7_2)) (LevelN_append s35_l_7_3 (LevelN_append s35_l_7_4 s35_l_7_5))) (LevelN_append (LevelN_append s35_l_7_6 (LevelN_append s35_l_7_7 s35_l_7_8)) (LevelN_append s35_l_7_9 (LevelN_append s35_l_7_10 s35_l_7_11))))
def s35_x_7 := toC16 s35_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_7 : 718 = s35_d_7.length := by decide +kernel
def s35_d_8_0 : List (List Nat) := [[w7,w6,w5,w0,w4,w3,w1,w2],[w7,w6,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w1,w2],[w245,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w18,w3,w1,w2],[w5,w0,w4,w18,w3,w1,w2],[w47,w6,w5,w0,w4,w3,w1,w2],[w47,w5,w0,w4,w3,w1,w2],[w83,w6,w5,w0,w4,w3,w1,w2],[w246,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w17,w1,w2],[w10,w6,w5,w0,w4,w3,w1,w2],[w10,w6,w5,w0,w4,w1,w2],[w10,w5,w0,w4,w1,w2],[w248,w6,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_0 : LevelN true s35_T 8 s35_d_8_0 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 958 [16941892858946721382,13143312481261459137,2037301363170284539,12442386137346166542,4896510508268281148,12895534124168008694,12818974031356535798,18038317725362775649,7347147413785934531,9582011816900982010,17964616961957952993,5752500043327885266,356417637690844402,17455711303576580671,2189137886428942306,1950535281259139329,3103175381489914241,16001359733492224689,2183186696122342940,17897205594264985116,15842443905902553828,912201492677520298,12278779312730777306,12907935806438220544,15905211955094796468,14674732485049275635,6892178751092008559,4417925092862805067,13137245738158699581,1943056213909402102,7019605586219499999,13222401335081237153,15620390923345444286,1438653270495117510,5791434706212837151,16539457667540598869,5901604352663291234,13050121301282608270,13045618977271273553,9196538035757722450,13450123081861998585,12640665493200088509,868256093547580069,6133520267092127146,9197551837830315194,1006190182502833659,8861236520679815893,6161457578973347669,8455887104989535003,3110673474865420119,11830918428354761397,6791961631864537573,14672241486991793771,12277118965542639727,10145322208673389515,16283815858286628043,8150948779810401823,2464376845123685107,18063905071593731251,14645049283359678403,16932883283139407819,18283149574437560234,14586491559926483477,12311675502331902626,17353976550579090312,1126398394805955153,13307937111484902859,10528840509929422260,3403495259705945215,18090743155492786684,18090860056785432496,17432795409880387526,12749931402707537675,15826141266176957487,12407326193412451770,17622366481358445325,6835071990570618200,2007438911076052749,11753828461413512801,16973199948695391211,18100494040566729963,4287276157626035300,13381280654192130186,18333957327811185977,12518577443749711204,16995437017051163627,16941168353187982299,13469100647494183899,2161363607573700094,13154910052566428420,17752966475504656638,12655051128167520836,11171165284721037791,6602550349531773370,13327511232473265594,10326010627824677711,15943269680964039900,16115245125904637428,11624317992881336129,17533040745829781983,16097305382583485725,16114154411296421713,16114154411833293137,4968826494932388689,11212612618973139789,16509630337088873907,6565740169383353139,440789065661917790,16079572481859510186,15828540934955115361,12289379322974415579,4370288100655107084,14570169834176529322,8889081450451340278,11182623]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_1 : List (List Nat) := [[w6,w5,w0,w4,w3,w1,w48,w2],[w151,w6,w5,w0,w4,w3,w1,w2],[w74,w6,w5,w0,w4,w3,w1,w2],[w167,w6,w5,w0,w4,w3,w1,w2],[w72,w6,w5,w0,w4,w3,w1,w2],[w6,w0,w8,w4,w3,w1,w2],[w6,w23,w5,w0,w4,w3,w1,w2],[w13,w6,w5,w0,w4,w3,w1,w2],[w6,w31,w5,w0,w4,w3,w1,w2],[w6,w41,w5,w0,w4,w3,w1,w2],[w26,w6,w5,w0,w4,w3,w1,w2],[w6,w49,w5,w0,w4,w3,w1,w2],[w6,w5,w27,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w30,w3,w1,w2],[w11,w6,w5,w0,w4,w3,w1,w2],[w59,w6,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_1 : LevelN true s35_T 8 s35_d_8_1 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1112 [4412735024143189839,6901752545767455154,8830422844444444659,13454611499704698567,17820633770577239546,7684855003983036401,15428759257541235041,13744530725002922860,7884947656239070909,17325875161272683532,12446328288096266939,14571148099271376314,11804685231801896102,11217015266516904370,13422730160197053083,7830252387441703610,18209761314164053868,16995419424591476509,17567767459028307114,4922011300927188882,2159135639153620879,2159809703177911111,12209785859632611207,13450969917025941706,11505244721860698018,15842443906004410272,12162653180296948650,11868874755323320844,2159397470895924154,795916727889672838,3101867905854907935,7916198628939581025,7812774398214794187,12911594688171977356,17357911799784453812,16111097666788593048,13891929242157430129,14326847087851811568,16077400766532737696,12655308073999491969,12362353467781758890,13809003651703744959,16073725430697386350,8063235612631504513,17978896601657059824,933546094154080251,17527777691824485231,4555095526062899033,11875771161570254323,6010982769712896,13059019565565371455,3700820123057074188,12018783093277798947,7592977374474269131,14751202749097819318,7369004336757656760,6508788563403566262,18044992009572230896,16571677562765408541,7812774398214794086,7378373302102551948,17510200914078604784,2577499294625187063,6050135624068582194,2160199359266712758,13297679572579508153,7203649557406790077,16937505878201087590,4277112581048087432,12588098748299323099,7407273467323400031,7857669655675759851,13118261919769425510,12069241941623946686,3622062222843941239,13804443536437035199,8911404835028105082,12160011592599905900,14667126802534719967,868223201847270379,10116991757325854317,10927766921239765471,7829064413445857167,12858304318419901937,7979742741677917148,2767079301525325510,16090711516571972164,8205408398164573505,11814744724147255705,17754997435818982758,13433179324701628957,12766345546494427312,13165909256164339888,6621450272590845364,3101866869140454235,17396743506257210638,9952388587081617804,7821885982355737453,17753425799440403564,15042241378050791965,11530998070166724886,5425201522113731082,5443597729687352228,1157264917663804010,15825959885450759073,1646642532847496890,12960441328287554251,16070338905577209084,4918369754346887841,12907946903844372959,15417826063383312564,2211729018142266902,5840067905510228443,7379887550171734106,13464532646855940090,16108437752260250286,6488175332700237217,5899498101855488597,2149546025607701054,12362908098368995807,9286202589345336081,2076029649873935859,12030910361100267999,10094468830357201169,382839087111672001,3688538114188647411,2238593273385235234,13308190]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_2 : List (List Nat) := [[w6,w5,w34,w0,w4,w3,w1,w2],[w50,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w67,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w1,w42,w2],[w32,w6,w5,w0,w4,w3,w1,w2],[w86,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w45,w0,w4,w3,w1,w2],[w58,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w62,w4,w3,w1,w2],[w69,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w21,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w1,w46,w2],[w19,w6,w5,w0,w4,w3,w1,w2],[w22,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w25,w4,w3,w1,w2],[w14,w6,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_2 : LevelN true s35_T 8 s35_d_8_2 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1143 [7039612318143515153,9947919036153309832,11796534582383975224,17388951125345629862,2160226832805357597,912201492450818635,12816981593459201754,7718591288733736389,11640430633009263071,7859076070711760577,13273307758454223327,12942108621393682877,16995262410387731891,11101913882558312721,2612838309671106409,11071949777513235619,5899551042452564859,1269753545912082351,12446503489352038602,7788652353361459931,3166914829380161818,11075219127041461748,8920256411001026935,7966852283524426667,13169600501472547169,12816984853387009820,8145910915824426686,7379897484702214522,13420070119254990330,1646642499902167980,4200626218472843937,12370116701373049243,15475109251450736507,2161641917878704803,2026040466880225548,15063443572782734513,5579733731537776918,13238744053720407876,7787032920859327162,13117591126079037324,13447942783783117490,13406718723616061108,3143714552529008053,14347895183393208846,14328784276883447290,15828687744539798176,14586214445738601179,1644026760168055064,17370678870270132703,7790859960034880541,13165342443062302913,3827480119049827510,3101708745621330779,13970462031523941163,16069034562396386800,382806841356470209,12907941667501358520,8499031097872856499,1880930976267025423,10145322208403905499,14684847345561767115,13279879578705766413,12402339904187157390,7848608444236669210,7920439818321628395,995030658105197023,2560554833989566549,2161463093771320114,940931041134727064,14680943050351172365,2160809462087067591,57140294734101212,16088056951631877877,13373658408424780881,14785313143256561844,16126260096354970807,11806411350048727249,12820900115499580593,15789281146802150908,13316215912214022926,5556868942965820604,17571016730682813643,6136981397800201380,5899509093834425301,8824640963998094133,5443597729708973559,16073622290383630607,13172098317991831505,13672574145551451852,17584875119959268540,7407095654285348125,13668685152973869535,17784926913958821565,13061942986553539508,3914155035462676492,10037285295834492051,16135751998391536523,1065994244009149345,2581295508875239276,1271095265278990537,13600516547351594698,18247676354541701324,10317840732890611197,13364312285051307077,15874988574638651572,14751434192459789279,14181078749500853430,2160809530806542811,17294046788373494493,4255157281904571751,12907938536594988814,18140693598283411648,8057466866442784524,13891528745289436092,2161372339273252016,14631293094988663566,7857878711050029837,831791670255204875,2159026152399375213,15842514551189871150,4543229928084901099,12634100532660851918,10745009146690908172,804784285501578075,18144737013959610157,922108702067854796,27934]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_3 : List (List Nat) := [[w6,w5,w0,w4,w43,w3,w1,w2],[w40,w6,w5,w0,w4,w3,w1,w2],[w6,w5,w0,w4,w84,w3,w1,w2],[w6,w5,w0,w4,w3,w64,w1,w2],[w65,w6,w5,w0,w4,w3,w1,w2],[w5,w27,w0,w8,w4,w3,w1,w2],[w11,w5,w0,w8,w4,w3,w1,w2],[w5,w34,w0,w8,w4,w3,w1,w2],[w5,w67,w0,w8,w4,w3,w1,w2],[w32,w5,w0,w8,w4,w3,w1,w2],[w5,w45,w0,w8,w4,w3,w1,w2],[w5,w0,w488,w3,w1,w2],[w91,w5,w0,w4,w3,w1,w2],[w91,w5,w0,w3,w1,w2],[w5,w0,w249,w4,w1,w2],[w5,w0,w489,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_3 : LevelN true s35_T 8 s35_d_8_3 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1010 [9954154589608595263,16979944846934285816,1016647520458498527,4277112582620940523,13180665015078547983,11997059437188734830,10154433596085809569,14897539152541831647,15842429965738881248,5235449465721838571,7977181772864217567,16950928465291255286,7857669653560814539,13268803918306066511,12950513700593263037,1082259877229999541,15054898821548916157,4917302006058841792,2279137048532060323,12745677020703953393,12876548570061944974,7977035422852137456,13599797524114861103,17129668467251589326,2436481813493690561,11897930651297755716,12379865345282431835,16109570174825970347,3110592721744002913,143604160484351755,18208512506498774668,15847001518559194653,7790678063595654540,8558911863335012263,1877752513760184924,15811271650717846433,13889314495398636558,4909449226092867782,6608220948685444530,13374408723002739035,16208649358141468864,13895523283733116111,17726432981528531142,1081129584646223360,18091292983784316848,18126420868627995804,5061181241818364,12975208146302530837,1492012067989958932,18428643642158135473,13679241679542942512,13913574039255899935,13654665549903940044,16108706393302299103,2149923451356379889,12762600811458298335,17379656064347083039,16082641591109503501,1306365160125963505,17378280423890007217,16131645356568983821,5904222272563838705,1254285418522104310,12808549712303300378,13676325941575429631,1231189127379848652,3537611702774002143,1276912408717115667,1268778218208893723,2446498814561565499,1878311043037798902,206911396982682143,11298682149251448755,1589767355113786524,3680078685891837214,8870251884318901265,1109663355765461371,1151602287982746581,15068140321836612563,1878305675386277835,1004638003816101135,2454849022327897561,4690977378655925265,17848213311872637855,17753736925682958381,18186082444382434913,17943150135803691516,6985340058929527648,1791267001226944460,18163404522596605726,6562144239651343121,8897729350358612827,12731870876146838289,2190455843955878674,16290840579885916640,5418360994962019505,1514620036648412339,5887642154077390165,5959682160240056664,4548060609100428587,12784334043690046181,4995975594175186198,7630317588154070357,4991471899397920030,2318788549250823493,16075231015310803265,3405965169575333936,2200542911649966919,16551180611955580691,16797975697344929409,12772544174279466593,4846791169366121495,67]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_4 : List (List Nat) := [[w251,w5,w0,w4,w3,w2],[w5,w0,w250,w4,w3,w1],[w5,w0,w8,w62,w4,w3,w1,w2],[w69,w5,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w21,w4,w3,w1,w2],[w5,w0,w8,w4,w3,w1,w46,w2],[w19,w5,w0,w8,w4,w3,w1,w2],[w22,w5,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w25,w4,w3,w1,w2],[w14,w5,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w4,w43,w3,w1,w2],[w40,w5,w0,w8,w4,w3,w1,w2],[w5,w0,w8,w4,w84,w3,w1,w2],[w5,w0,w8,w4,w3,w64,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_4 : LevelN true s35_T 8 s35_d_8_4 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1030 [16076075932827267047,6782890646297320480,2164857444346080155,16407012654115240422,4295883292313327537,1089373491883100958,18162978543629183484,17436742526949193408,13904377868603998253,5026286567731234372,17877913503068111088,4305708574357730240,14538663814230924091,14967959359571218361,2304711674501857231,3310458876736237816,5442184966881474768,15909475555524001551,18212820555974368459,17978897413586476896,18378940425698217968,9867651035474231536,17452557929388153883,1106543262081164016,9363240703585793471,18156205589863712799,207160619617889916,2283882999187405935,18424526439810339551,8962171817583173405,558453093369362374,4934893198419262544,13022098362591713219,13753910492478818484,3543766450766991295,1151530609445436923,16073060913514622454,13267025124851766546,17370291820661235983,1103383073108615469,3765307544718738769,3535210744355852559,12758525565293524835,18107755340546750132,14743884396482132925,15843610463691337116,15019836745900283502,9005878552398554126,14965760610872892667,12965533061082054607,6833369029675835099,11091578970455665924,17116857598232461015,1360013484532403083,3526627332862237656,13632346141283753945,15550855613193699599,17281613580730355656,1143617296300757955,4971203505044192592,13024367756755705811,13537737718955497654,935562430500633567,13577164015550708924,13568427294779957243,3314573540495176187,14267611423415710145,13546947606965107819,13093577926758876416,13556745023624821699,12880227523438035746,12747948642712666290,10230979868014542031,18172305662715624699,17498282073725401870,12732468615603753312,18197688794535212648,13672239953707060476,15191435180834093965,16091112922406773457,12884892187011239938,3663031456316503477,14028907121351994660,3312432168880485055,6985628172470640465,1142824629454041615,14709022216250859762,1309980968783649985,2374034861903192305,2512951559036401288,12806480013604915298,1123492042841919361,4277112468237693874,3312640310552748027,1079963187452628097,14743831088157036492,7408694201431137436,15057875711385455887,1151598857757943368,14973554971496135875,15059209608168956159,4768484970539585500,13385182483505761551,10915898086816448945,6583085034032577807,16847064413449788475,17590845688734646768,14285970256124959809,4751645112441520625,7531178796683228211,9827170023869735199,2270291098548601887,4752313122935124788,18089599796177996555,15909475637227929823,142373294996774091,140121895020499423,1787963464956731423,4620484448433349343,4251947484977307428,17774406666333150011,11025358004549298945,3101584871482917367,13196356127466138620,9365474898699143391,207940786978044]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_5 : List (List Nat) := [[w65,w5,w0,w8,w4,w3,w1,w2],[w6,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w35,w3,w1,w2],[w5,w0,w4,w35,w3,w1,w2],[w490,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w189,w4,w3,w1,w2],[w7,w5,w0,w252,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w1,w190,w2],[w7,w5,w0,w255,w4,w3,w1,w2],[w7,w5,w0,w254,w4,w3,w1,w2],[w7,w9,w0,w4,w3,w1,w2],[w7,w23,w5,w0,w4,w3,w1,w2],[w13,w7,w5,w0,w4,w3,w1,w2],[w7,w31,w5,w0,w4,w3,w1,w2],[w7,w41,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_5 : LevelN true s35_T 8 s35_d_8_5 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 965 [2512746624316763663,17710237748993855352,15911142523703876832,18199659607932070347,18306935664357981692,3319118792429084128,6583102612119097154,11088132434749689659,3101585829260681463,9364690050357079036,7016871878192004285,13303856888143612446,9322410665403596221,867973774014073256,18329965359005874731,1880844493789993472,904321293319330586,16214068194822773534,2512749179187213651,1635117886408326426,16123500172584885713,1252388898708876578,18312444750155194591,3175932671895269933,3311203674795809820,5993722399674051635,15064610423498890556,5789446789231992669,365606438583550037,7715814138066568549,7723203136191796913,11048883613204841189,13054616685690443125,5860859824704850770,6294159062181042206,1203916109616208215,16507133455688131870,1233055691395407377,1374919369317946811,12754459215893566242,1743702001729068907,13487185893791766038,16095104535734565804,10605409464611484864,11686261706833600177,12768156972021743921,14279811741660673461,16121498401041558625,14036245323302750770,15136998663588725443,8206010526126248471,12911241423906149319,3313184994747551505,12446649064700430035,6706172295908195771,1674231959501163596,13970514147227734804,5185398069492022037,13479662233016202182,13961654499975119583,1255683874684649746,4268027824101831873,12732092978300916271,7261593798775280832,4818775809632324701,14254141060388992465,1242057452990770674,1614056809978813772,16227645874164033246,2167712321483582969,8371615010076902111,18033221685464285919,17613374716936959021,4818631691492906029,17613358172991338495,3311393976511291191,1747321691831271717,3310258306857089877,4913440067142153650,7761031161311339059,16083812203254365115,14678007173644444754,4897054111531518906,15831651185966429158,6066155678713532759,1253458598083407888,10749520920423247345,12442386030665673830,7378373234461007164,36923753678122480,5443597729687352387,11902440311301236031,18109782638074428774,9359937966599816493,9812247491208393160,16262999856206210623,13093006022601638592,17492281309104554933,1598210177778054445,3187471754262395692,5971525055415143500,2025542732623234666,14371399634809098540,4914065075137083795,8906216221984350099,1230542379387956139,16121538862070816572,7116181928607466594,14044109256907867078,7362808994913533027]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_6 : List (List Nat) := [[w26,w7,w5,w0,w4,w3,w1,w2],[w7,w49,w5,w0,w4,w3,w1,w2],[w7,w5,w27,w0,w4,w3,w1,w2],[w11,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w34,w0,w4,w3,w1,w2],[w7,w5,w67,w0,w4,w3,w1,w2],[w32,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w45,w0,w4,w3,w1,w2],[w7,w5,w0,w62,w4,w3,w1,w2],[w69,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w21,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w1,w46,w2],[w19,w7,w5,w0,w4,w3,w1,w2],[w22,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w25,w4,w3,w1,w2],[w14,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w43,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_6 : LevelN true s35_T 8 s35_d_8_6 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1151 [14490748273649751831,8515738177559637091,14036518031177835231,17713999609545802177,12435357978782492323,12370116702643287927,17754945089302052731,13884793005584193069,795832199148647092,6578469789275417407,827443709549951803,15441729365780343628,3313069187363050965,14036512621786545078,17754257128241152449,6729721885173606067,8006832452869639244,2391764351025414417,8299560972592918834,16121536663024365846,3178447026788219730,6722832710818835643,9060041148150692625,2157758781686210491,1277846014138789679,17739102525082157761,4329980121733849004,1879642361094632159,2455328282226524177,5971524414749117203,1006503809188703733,8277395310832050170,11248327701940350452,1950542978644775324,4277112580911863835,2030020755217040940,1277663809673867548,6722832096629140524,16085760629963562001,11030181980240155906,9179400031404914455,14511406398436217188,14036510337132378899,1573098514896044481,7398341261749130177,13523322023531328223,5497958434866994220,10462215020456550749,1085784339751858553,15108545605292711701,12759257379017462727,1923418825820949270,804784317689540987,4818594449001334365,15668832048175695317,17493617995695705013,3391558706708391725,15813815960706224402,1462388806116822031,9345453034727062292,17825031113714381347,3312040614920196032,2025526311616493255,5529079744281910459,9380922960906050892,13271128155459898241,1237635774399299860,14033721878183445215,15186389468635710154,11308817636665077237,4265510837012661584,18379173557889096539,2518126879311623213,14397090119097789468,4048168384194347031,5035637842181299121,9041420193794886581,8994520480022313335,3312040647304863612,5971697675578358600,7506921939822695373,15236486483994140603,17495271661118403527,1030404827613202477,16984142617369337275,17783113477932985840,8616305486465142544,13271535743641850649,1223377434666814259,12424449368783712527,13491864307290877430,13527436881514204732,9430326585091443805,3311952984267272270,13901398819663363064,15331603034617856449,4829355158251746549,13022571380176588596,4818831731508689080,16985343228928994810,9018767955733640128,4358752422804929682,3178446415210511633,14722088289175387067,9031229231137284056,10055213706980377344,9057915327544577867,4376169725678211807,924630536146468027,16121542160565796028,3665648671929341074,12948893121335618384,15343960410989732405,17778922410295147708,13527800161718982957,6281953794912547259,3223185474885209164,14678299613672805087,13478794837660728244,11037751699523198284,7376071053591513995,5528500531051008735,12442386030665673804,1135699640294619964,12684725760256193247,12875988294163477429,15943551015981412530,2519327347256980178,14677955624850813487,3008984938402140644,3310933607258264132,9345453596764979673,18392484666763089785,3311883934512582432,16121514006771058409,3177621537055027362,6713756864823954972,13961654457260417759,2290626]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_7 : List (List Nat) := [[w40,w7,w5,w0,w4,w3,w1,w2],[w7,w5,w0,w4,w84,w3,w1,w2],[w7,w5,w0,w4,w3,w64,w1,w2],[w65,w7,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w257,w3,w1,w2],[w9,w5,w27,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w30,w3,w1,w2],[w11,w9,w5,w0,w4,w3,w1,w2],[w59,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w34,w0,w4,w3,w1,w2],[w50,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w67,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w3,w1,w42,w2],[w32,w9,w5,w0,w4,w3,w1,w2],[w86,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w45,w0,w4,w3,w1,w2],[w58,w9,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_7 : LevelN true s35_T 8 s35_d_8_7 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1104 [1477963816256882712,16073677173452858049,16267788772733334690,1142512384351716032,8617667691937016269,18234798861018575801,14611879245874651088,18282151220886954434,8939074069211618369,9421846057355178271,12732691662470060936,16087407759870440114,17378379140195074130,3223306357812853773,2169675283050536012,4826735034397301836,17343557170397666084,809551383411513901,3389850608404494603,17743079918979187198,13481423088550046253,14033712060055462623,2183186217760388033,14365526433592710972,14601478573955046522,13523322026322686234,11736148271433559084,1084264651778475212,10787163125443735502,1086758060395903351,2519153497662808318,641215717539925164,3341005578781984358,2191949274048122975,13050121576118113894,13045618977271273553,11530923267316853586,17699333455333426682,3612788788459592237,11533554175485643595,4818587783363732191,14617735626264346867,15091837356679536046,15213069027171496362,382831390539525626,2464388409920001823,17370790533629785267,805565859943028337,2216239137484381969,1283931551802642908,7397731959222961765,15898017441387634086,14819705000281419466,12254700280593232607,3612788788459558304,15983799657520925515,11754196213311541677,7714092976282382559,17848573924648268511,7357652399180319533,11321699664330300959,2170472722195094737,10037171321307333968,9660693226710846347,12288249367916911528,11184841467772810307,17773072980297102235,17388945334124542545,1935047203876428881,16100643673210527137,5555805461766316210,18136803969666015707,1881856893061810989,8138305594489360797,9958658432709866207,12942108619454521784,5610378016945714611,13952993601207873009,11130478780326420173,8609355558782511785,17773077399902599578,17375434536853043745,12511214030731484961,1661724745498668490,4838064601135389341,12736706545947474228,17433964061887478455,11319622699633808918,12510210251534758369,14041963187317517809,1283931552081845955,7397890916005615463,3601378096201404326,18022738437431143130,12192443914215100784,1908307620122961783,17658421673967162639,18058609505554266673,7357951465017662509,13955835846512941359,17372370656810888221,13364312340355621266,15696137147653995191,3143706835928493564,5452182443487573547,8888763415666584427,837918819375360939,7548841830011005451,2117242967400259354,14828852578970630826,14819616481880230573,11660278768586652177,17753484619009814993,15860219643893453106,3670743882361806529,12948893141384475825,12876548587763972021,14041961554704937712,1904917]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_8 : List (List Nat) := [[w9,w5,w0,w62,w4,w3,w1,w2],[w69,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w0,w21,w4,w3,w1,w2],[w9,w5,w0,w4,w3,w1,w46,w2],[w19,w9,w5,w0,w4,w3,w1,w2],[w22,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w0,w25,w4,w3,w1,w2],[w14,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w43,w3,w1,w2],[w40,w9,w5,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w84,w3,w1,w2],[w9,w5,w0,w4,w3,w64,w1,w2],[w65,w9,w5,w0,w4,w3,w1,w2],[w13,w5,w0,w4,w3,w1,w2],[w5,w0,w140,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_8 : LevelN true s35_T 8 s35_d_8_8 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 1038 [13902619590597921807,13260092642029880900,4277112580920803761,1111280130995579919,17067777121156995692,14343715352562494621,17633959390172070125,17363176158853090288,14901793009802612582,16275673482669973197,11308816578229894848,4042855328491880207,1076628272704631586,3432570770176819935,7832014627399454154,14302427200367721472,4913435737316917255,13309466860324355219,14302451849471968440,2196752501507456103,15195089822543760666,11370799565518122256,16135497028679363821,15051554270855614930,15697818575192420604,1221354890302716636,10914812634365717518,3679712983737497142,3310393181925509963,12473311122128179092,15919341691668860573,435109538204458477,15451523096788356820,14829736505481236910,15496636855831558622,17119101582941401326,15328204418103302007,16113296646719009006,5561375833225549762,7361693873668188573,13911511089238861565,15122198923714612686,6151864915976876273,10037282741348925693,16130560016154184587,15769878384896586239,14686180960385315321,14298134931115343968,7735993391883795563,12732558185550034352,13602047287336415922,3312132658464320454,16117565935399795325,1070855050883094450,11357459910263490319,2282659784292765645,6969055567502434771,10019151323618708235,2098010135227411814,14816171856886553836,202876249533699855,3869634097770212688,17357665379759993634,3314546930187359277,3311222009001291659,13983519552187076445,2375796293736538361,9371817167937527788,13093012465000323976,2377411179080381365,7769518512425804022,15195123894787763226,18221224200757046301,2156357870183796013,15914873557080861710,9694613709357112556,15057332961173360884,17019664610643218278,1089059584592374957,9386677813380960503,13093569100806363931,18360559141976461555,18003754201249520945,9827773843658218561,2261122989910258719,12942108619454515332,5971507307290473136,18357131291582153200,11379712379541371917,13844025797190143468,4268105283148710399,13162802360741836379,12734340884690116458,17389206362485994162,3313753918042928641,14833991706261433614,8778045474366151215,6664781497197616246,11358389288714506086,15054911088092631839,2133893809341071049,6567446779694927375,3110592712833448763,1089067564139417355,16274275188401349367,6919206148303552512,2821830972920256592,6968523632650443047,3342337639878492190,7731306322128294368,4836340296451115883,5705521494181929539,3797857327312606751,98521433268072930,111215686547542800,9303048909335036238,12766315923564032658,5419153193766488850,482]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_9 : List (List Nat) := [[w106,w5,w0,w4,w3,w1,w2],[w11,w23,w5,w0,w3,w1,w2],[w5,w132,w0,w4,w3,w1,w2],[w491,w5,w0,w4,w3,w1,w2],[w5,w34,w0,w4,w61,w3,w1,w2],[w50,w5,w0,w4,w61,w3,w1,w2],[w5,w0,w25,w61,w3,w1,w2],[w14,w5,w0,w61,w3,w1,w2],[w5,w0,w4,w191,w3,w2],[w492,w5,w0,w4,w3,w2],[w13,w5,w0,w73,w4,w3,w1,w2],[w5,w0,w73,w4,w3,w1,w2],[w13,w5,w28,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_9 : LevelN true s35_T 8 s35_d_8_9 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 868 [594244450782731610,10557311960881005454,10028261875899331186,5971735267131476779,3797857327382867443,3692393935909728738,12819695023997274955,12919474803278245380,6259247285103762980,4477515157115645430,13072637875779396319,170578431518461956,15948704223653227310,3798989371905029187,16306280306204091204,461063047514174513,5233406098066677734,8347783091081819163,11725597576851592314,17603105424751160107,11172857506279231021,3312033885097117370,7718689149629674910,6946352400474326708,1952328107507658336,799695796807668145,5838070708221711025,6247976221864026398,8283323355346388331,4747712332761020084,7522762040827462451,12912421786765620280,5425486474866477878,4042855059577586499,3726084050136019998,4035283906122173798,3732971668078356024,12915409897200497187,3311046514763314868,3761830270780653966,12941995258574216068,2162268520001680819,7731341506500485308,6169419077113629547,13165343195808361323,4997647164331001014,12890109372409783733,3765886858402933588,5959640189668287044,14988069869716198069,13021065557837873634,16437675620404868790,6175925388742181410,16511021065033833301,2467482369619481267,2689315710705754660,10859803533675606505,17664769402351014430,215737599752007213,12352137121956244966,18110270742450039723,6917016612242322405,13072635064541795664,6198648890128408054,16505461691040260597,4913539713015426545,1532550669044752947,6896717566311273935,17645653379099124213,15856609273938382817,928112425089455467,1950535281260500325,3103175381489914241,7733899181265982129,3405965169575351989,6133870666431425351,4991471919933828597,3312062588819035829,17500800428874356085,3612788788556029954,2185075810085071691,84]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_10 : List (List Nat) := [[w5,w28,w0,w4,w3,w1,w2],[w13,w31,w5,w0,w4,w3,w1,w2],[w13,w5,w27,w0,w3,w1,w2],[w13,w11,w5,w0,w3,w1,w2],[w13,w5,w34,w0,w4,w3,w1,w2],[w13,w50,w5,w0,w4,w3,w1,w2],[w13,w5,w0,w21,w3,w1,w2],[w13,w22,w5,w0,w3,w1,w2],[w5,w0,w493,w4,w3,w1,w2],[w259,w5,w0,w4,w3,w1,w2],[w14,w87,w5,w0,w3,w1,w2],[w5,w0,w168,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_10 : LevelN true s35_T 8 s35_d_8_10 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 890 [18044239198677896970,12201060103594446821,1100091267704903085,16069114724250292032,12494503836265134768,5214937409650378912,1004503623790965241,15124671630136716203,13016281737613755562,16088341413932764662,7734572763323848690,13002723658683850309,9231001898913400918,7274121822497359408,12948380577742042246,16085154584631424437,2465263413464599282,16589663296793307955,3761424070515844658,1221283986868662752,2543219548043271957,432428351176881470,18109782246907043584,13310587383380722432,2541210928538472452,3761035977922661150,1782679164231204,6075957215358162261,5764701417014389550,2187890559749870142,16491554211823849951,4747407817780239906,5994926889148620395,5225111655651685512,4259903986615929361,4859088089235807067,2536376857422676787,5418732240286167858,3890879125988389707,3778289125836425269,6573881309143112520,3477623603386858331,7724572912631428437,4842555649059373279,3761432900154900963,290467741742419968,6072302701479343429,14795133452908623028,2603999990558777351,4463876795745913678,3324575923419607056,4468237154676946100,2843528539946476098,16541490477602440743,2460852043190313505,2170735424742499878,4899323955377967583,2171654426437345844,16581730684618546795,4477107367311711755,9303048909341196769,12766315923564032658,5419153193766488850,12805062194943123938,13022482846666207668,4494791107811653808,5425487215920701920,18077531966974672419,2172058055840247869,13081632369808835760,373237890186300244,2513108845249945390,3765886892079328000,5412802577947734498,2157574021702607390,17537328205557588457,4073677971858317232,9358911592138513307,1289632148094484782,1952340324996420880,6560437962426913160,2175775230468512555,2187492151848869467]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_11 : List (List Nat) := [[w102,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w169,w3,w1,w2],[w31,w5,w0,w4,w30,w3,w1,w2],[w11,w31,w5,w0,w4,w3,w1,w2],[w5,w0,w494,w4,w3,w1,w2],[w192,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w200,w3,w1,w2],[w5,w495,w0,w4,w3,w1],[w108,w5,w0,w4,w30,w3,w1,w2],[w11,w108,w5,w0,w4,w3,w1,w2],[w5,w0,w111,w4,w3,w1,w2],[w127,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_11 : LevelN true s35_T 8 s35_d_8_11 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 882 [9348846821416235450,9800776530977031048,8770649857273332152,6569444723219192723,17667055780638358027,17500946430441841375,3595477358430251066,3596602858510025695,16725906251345043035,18262342750029604277,1958594548743476781,16551259825704645893,16365660131874984785,16552190866941404593,6455162955068311683,12877393004080887127,13296978223816880821,6126307124708651493,279015942666814336,4464390403631756086,4842694181082515056,1964053786417906147,3763702360990169115,9814809787835304069,12806042936495961700,6582920281335219073,15011841114850107,3765936411718591283,4963885101743819571,9360199002076145204,16230552912747947550,9835884766385268145,13337154218033788955,9274515501096480949,2187445956015940382,17309735139925931622,2007348143160926269,10626726674573459896,818295427867282267,279000966129158118,11212610573454312363,9360082989586965939,6945032249718758238,16515514800900532251,6262288658556119058,1982068205784079955,6560437979674154376,16552391140941978411,801185434362306737,9469780503443925086,16725860939571245854,9247309521130435633,4324545548301718403,3745884343284998707,5419012757953407819,1982742945496052555,9600367478062331931,7244098505868702536,9813591753452895702,4277112580586713923,3674995935938679619,12912595147433390627,3761830270780847796,8277908713801900867,16804130001373983073,4747244359093962673,16247608192011420385,1161370011581091843,8185062078435891992,16360190623494484377,16808352584520638097,7666550957841593393,3838544873534788575,10923929710406354992,12877412795413936535,7124502133182800055,10611662990119153138,3683455742345247518,13098094683088302564,2203443506660128695,32064323]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_12 : List (List Nat) := [[w5,w0,w4,w170,w3,w1,w2],[w32,w41,w5,w0,w4,w3,w2],[w19,w41,w5,w0,w4,w3,w2],[w5,w193,w0,w4,w3,w1,w2],[w496,w5,w0,w4,w3,w1,w2],[w5,w45,w0,w4,w3,w1,w118,w2],[w58,w5,w0,w4,w3,w1,w118,w2],[w5,w0,w497,w3,w1,w2],[w498,w5,w0,w3,w1,w2],[w5,w0,w101,w4,w3,w1,w2],[w5,w94,w0,w4,w3,w1,w2],[w26,w49,w5,w0,w4,w3,w1,w2],[w26,w5,w67,w0,w4,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_12 : LevelN true s35_T 8 s35_d_8_12 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 801 [1221710109125747167,2175281639068946914,6003898989389722601,11065879411220689198,5972504431065965858,2955181063406728581,10427288146470984080,16674429697883497246,18224125511634970514,2670447859438922269,16319826427701904158,6784596674765603891,8594529895511966531,10533531417451269753,3314319067977782110,16293595871489224038,7358378086460235313,16581821152546416278,1006724953401358193,839331484152765197,2355685929322752939,11810579662803802910,2442954454582930347,16646141753089451806,16285710552983496289,1578372147677593858,16698890782384501003,2167329962030407265,12365510676349612514,13142056196295896987,3078134143590773223,4013865113667449412,8609487735752194459,13236945581147649803,1043615869804332487,13199887004513041227,13238254910689228214,12876559561236985786,2612839279452645296,8866315581125112899,12975960878988331895,4464692037919880167,5439129521814679841,13166044173514263419,12875996632809059253,16674329559673233586,2194180229790965345,12906887586337491787,2194909013532429108,4943578421811634658,2195147179481491355,1486714619996779675,3430368690151233838,5854101067694673401,2166761898504072107,9296241079568557847,799080072041140657,16656314872613245617,214407763993239073,12205104592492012007,17826055611980308390,1004900417943537197,12370105312368630589,17913915112523526687,11954675132302834957,13264190706184596235,16689112961651514912,16653793637396360099,214407763993239073,3110706079570375399,13048018472694493369,6578469789276126714,1021097805979794235,11618714976806177659,10611661890353618811,6493617171115505531,13149154560014318438,8627410035921107639,11054539276702807959,2458849045647424761,8609663865643615038,12917504479524433559,18932895112149687]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_13 : List (List Nat) := [[w26,w5,w45,w0,w4,w3,w1,w2],[w26,w58,w5,w0,w4,w3,w1,w2],[w5,w0,w499,w4,w3,w1,w2],[w500,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w501,w3,w1,w2],[w5,w0,w145,w4,w3,w1,w2],[w103,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w171,w3,w1,w2],[w49,w5,w0,w4,w3,w1,w42,w2],[w32,w49,w5,w0,w4,w3,w1,w2],[w5,w0,w502,w4,w3,w1,w2],[w194,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_13 : LevelN true s35_T 8 s35_d_8_13 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 866 [1431999182787804027,11608785262543862652,6573913344370764619,17760801835499355051,12747362539260006717,1005564072632694714,8897872037351503067,12334932406660979804,9084850595586684795,1925209335231133563,6578469789278223857,3110592593413225275,3078138962404342539,10932337993100571204,13098094683202185145,7953611731068500663,11033363792043402855,1165891245756915225,10957734098295067925,3103737754443814809,2203443506660126897,10837744717717390147,4734553158596166553,827423703562814235,11233678944158624604,3765908569571366430,16797924913985336297,7055244246807491633,7199318908676300942,2175571030394921502,4508633851180265961,11067685922552697314,13054618882396491920,16252630268872171152,7740363265273107122,4464422788892867403,4257786078960516001,1228087499095662878,4251681988342272256,8183466797156119480,12876085089712968049,13165348497905660080,16081129278932234720,5408272482323555792,12950165619913479856,1314480975147807665,3101620107698747303,3311782757364534027,5434555348094738342,12771634395743985211,4272542117661641595,4470802991412116254,2164942017548459579,16090810866857614907,1007789128371009697,5959675364913755501,12890742541519020976,5623621828043943508,4288469047825473083,6293597239757191963,12731872618558316729,17372559385798160867,10914812634884874813,8896592196687067915,17709780701502758827,12343939604829061693,5439023968707878523,12949457201464560491,12733851769637614517,13189759846489698992,827386585795131322,13238249894867020555,13093006134698489524,13454416693341239226,10914812634884907287,8911404834001550203,16608056802029579070,1504406673763492534,1158516583755037470,1962192005076358421,12745390454281410619,13020438345723064498,16190972488492430518,12745387480537851493,4288465107810609924,2584951528655371035,12732433575760853623,13122938463099859122,17848297163545031856,12818286742163063357,12818284543122650804,1504]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_14 : List (List Nat) := [[w5,w0,w4,w503,w3,w1,w2],[w504,w5,w0,w4,w1,w2],[w195,w5,w0,w4,w3,w1,w42,w2],[w32,w195,w5,w0,w4,w3,w1,w2],[w68,w5,w0,w4,w3,w1,w2],[w11,w5,w0,w4,w3,w1,w2],[w5,w27,w0,w30,w3,w1,w2],[w14,w5,w27,w0,w3,w1,w2],[w55,w5,w0,w4,w30,w3,w1,w2],[w55,w5,w0,w4,w3,w1,w2],[w505,w5,w0,w4,w30,w3,w1,w2],[w11,w5,w0,w30,w3,w1,w2],[w5,w34,w0,w4,w30,w3,w1,w2],[w11,w5,w114,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_14 : LevelN true s35_T 8 s35_d_8_14 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 912 [13107211458481359078,12767235120969765344,4980483444298367459,4259063309453537765,16193069967860054811,12818283237385220784,3594076900185507296,3594069983546796907,16073764521501395742,16937462583571785763,827267701760800692,2584973257900521339,7689599451669182393,3349458964011776891,13199887004513041227,12734692878818981302,4465242850894852786,7398018956830160802,13021796259881006351,12875993347192501173,2612827857117229234,8906347080232945587,13098094683183626103,13452788351064586935,6921851361915045815,16142576663835128543,2965675006768756789,13308902917919024935,16069123087960945842,3692404837179258674,12819695023997274955,13020436713702628868,3594468448379648184,17682650928192467787,5887642153975406723,817848802742511912,2164561952836899509,13165909236761510661,12961944749362970628,5971814751238449940,3319680820409807330,2171654422925157343,16073352568910875467,5972087711741119779,2400793196593761041,13063617959178748702,6102748353975224500,203471490669827252,18258401370211864320,136429473825552941,193657180664291408,16293543094685806635,5769112588288013361,12907935850059734789,1666154089483253428,6116519367809504597,6854011020094231636,2184469463036920173,17416575659064291531,13350707188139033405,13524555059908440246,14659764214326933170,5124890149837910501,13524555361556905277,2171825004746767542,1635155296157512671,7733899181267071199,3405965169575351989,2235280819731393351,13020788551241912151,6221285233700157110,6076575536255422805,12961410677518062676,16091890601356832337,2191918361269394979,4748252036476047360,2468506319931450453,3617480606212170724,5904519500942487025,2526883410997154627,1239581924288541490,1374584911575585971,6761699527714626363,6076575599572828125,6067438611839835973,1161468947566343531,2536726165532499201,3737799998153902898,5958533465173]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_15 : List (List Nat) := [[w11,w20,w5,w0,w4,w3,w1,w2],[w20,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w30,w3,w1,w2],[w11,w5,w0,w4,w3,w75,w2],[w5,w0,w4,w3,w75,w2],[w11,w5,w0,w4,w16,w3,w2],[w5,w0,w4,w16,w3,w2],[w11,w59,w5,w0,w3,w1,w2],[w11,w5,w34,w0,w4,w3,w1,w2],[w11,w50,w5,w0,w4,w3,w1,w2],[w11,w5,w0,w21,w3,w1,w2],[w11,w22,w5,w0,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_15 : LevelN true s35_T 8 s35_d_8_15 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 876 [6177564702228704725,17606087436018206021,76655113169892157,3694130501100298975,3313141580540719906,4923636722605221198,2512847860355978933,13483303098531372909,4463546734975598064,13166633589801568419,12879363506931699184,15145040236802207926,16121512670274969565,15471129009371498755,16121573554558537213,5176840231708805939,6083178982628450155,16374513500434592852,4930111946941183339,17651047307974231855,13020436711801705829,2441283072524859062,1970423656924438846,817727856492171701,4846750749808087733,16092860325733683682,4995975593634702899,18044610162887856722,4778849922522775325,2460410300427526686,13701394955388199396,18204076489318866469,16297170187312926493,12370098580138248625,7718740626597077611,8206190129873398699,16092858897294203678,6134508746175763507,6148351736988246565,3312944943784613227,4914083970781489687,16079348350154130483,16623705636531482419,7720650069662389281,16087776250061608229,3310834981111987617,3238896640046527035,2789353001427677673,6655312221557396053,5783711697103612267,17312755465985449810,5998220562058454077,3324593652512275957,16081796496623612895,3315315646976230211,10037149331342090603,2171264014902971275,3737782216292451139,9231001898913400923,4866193143327953712,15220859813020711347,3763530573977763325,2463768077650822196,3545198296290257715,5567769945727874227,9345453085256007156,4277112580586713923,6147696157182074321,1006186262498054145,4849019938704920876,4819718785571099444,4747026270294132020,4990677193079346256,18298652957600953428,4890678322358335277,16303651063523958534,4463084843189187761,13021118336009887876,16176100778208180408,16303756594887581731,4490777635179476017,2819853584119509983,4478106510331995431,2159369498168131621,3765971558530736111,7727652786416300514,33140843340318]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_16 : List (List Nat) := [[w11,w5,w0,w25,w3,w1,w2],[w11,w14,w5,w0,w3,w1,w2],[w99,w5,w0,w4,w3,w1,w2],[w60,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w95,w3,w1,w2],[w92,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w56,w3,w1,w2],[w5,w0,w56,w3,w1,w2],[w5,w172,w0,w3,w1,w2],[w5,w0,w173,w4,w3,w1],[w117,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w112,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_16 : LevelN true s35_T 8 s35_d_8_16 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 872 [482413387072652981,16079737304347133365,9940766768700805187,554751269646889439,12817864951989526302,4913427262259771060,4611768943161064995,3594523423961239775,5959024634147128132,6579759422050002219,4464286748659529045,4464445104864974100,5918544940087203252,8277334837645213700,7731345902942236150,13165345652238207851,9642871126901942,6775351132095424240,8255805220170976131,3137649441583633010,4471545694178446155,13310587383380751539,2399032131249446404,12906799624554105630,2241416612167174964,14140722501239839845,13266347211590221301,13094558532458068097,15776309273836041648,11181862963798736559,11183537656751411699,4463687214385443739,2187405513755362116,16552391222545494504,8587785059103874545,9679737889362719455,1958594499163841310,16551259825704645893,1983978459388800641,13094593424229171640,6809642415741384112,1950535198433615451,17599493279474267725,2198240522920296501,6560437971155655571,15123609865507527467,10212061894867373364,16074224872043688734,12797844265399489859,4504133654529606117,1255129845931214939,6220406968760906463,6003832330443982421,2198237126671225134,6148355670255801107,9347251299783390547,13094593553044706648,4503799406527690160,1259633445558585435,13381072467267465951,12768241596858522425,5788215351541914393,6574835329593064947,1779448647761901704,2187375175007940081,6809976663726525920,13741290679770673634,13381072467639611872,1377680832904170297,831055661191180699,12437132272085362718,3990538872805532151,3581517600526779712,13096669724133530008,16137837759463339458,12889057992546316385,14390101645053781055,2203179629692827077,4836463456055745659,18288870233654552899,2453386442112450605,10512357372657476133,2316858268386749214,11065879419810623527,13050121453947490786,13045619223044921425,2202791413177199442]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_17 : List (List Nat) := [[w5,w67,w0,w4,w3,w42,w2],[w93,w5,w0,w4,w3,w1,w2],[w5,w45,w0,w4,w3,w1,w42,w2],[w5,w0,w121,w3,w1,w2],[w122,w5,w0,w3,w1,w2],[w52,w5,w0,w4,w3,w1,w2],[w32,w86,w5,w0,w4,w3,w2],[w32,w5,w45,w0,w4,w3,w1,w2],[w32,w58,w5,w0,w4,w3,w1,w2],[w152,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w174,w3,w1,w2],[w19,w86,w5,w0,w4,w3,w2],[w66,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_17 : LevelN true s35_T 8 s35_d_8_17 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 847 [16101288073817362921,8609663865642185299,3836494686014549655,2441366003026633193,8373372475901470494,175393620561399630,12785467652602266338,12325020937650407857,16785115183040932651,8066502950009303521,18066950921312434609,4465056724431266545,16292529650355267365,12365510676349612657,4467323969026928539,1608874804024277877,3622056815354405361,8762658750156633211,1251010109811817367,12775440536575402363,4277077534943129876,17344121586918849451,12906756618079820573,340224858084816052,1779285921909904190,2443004012587284960,17374519984551815070,13164557839837641773,1635342213228968634,14188390191099441579,1431983271790841747,1956805907767755408,9601100355420140159,13354262698732006155,3665737663874801136,1124525675196141821,12349501245975373813,2878503416045572011,16117164417672669083,12819247995293674323,6043711845351144121,17503625271251123827,2171264566631580989,1288728420627985475,12349427305103614558,13198691060671992799,7731408953708090034,797518918978325355,1115497476641401771,8909812071677640181,12908515736232360875,8609644108795584327,13098094683041142711,13239089198513238295,13059870141950155802,12949455000416072059,1085563990734607795,1446240562814639893,8889030279698151315,10931328639320961451,245779818949349273,9447216886887699540,3124384866972039577,3395185868317338460,8880697273406841913,1374745207326399611,6635976832752675092,3763308610045156913,2026041391544737428,7292775983025938193,2458520225631659349,10462204020593270309,2473084882867284798,1970418493728894610,13085493010581967285,2175776329838177104,6807603458164093417,16801126426353726185,9293194513234389301,2443116911893398239,12818192464140690206,5504742768539648224,4252723420765113131,17977107136826684344,835337562057279037,8205289188687031054,16096415674973756924,12818287640599378114,12961561750282396151,4465233147108701876,16407141997247455093,16407141992807969969,5363133886641]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_18 : List (List Nat) := [[w5,w0,w4,w128,w3,w1,w2],[w129,w5,w0,w4,w1,w2],[w115,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w175,w3,w1,w2],[w133,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w506,w3,w1,w2],[w181,w5,w0,w4,w3,w1,w2],[w176,w5,w0,w4,w3,w1,w2],[w5,w0,w507,w4,w3,w1,w2],[w5,w182,w0,w4,w3,w1,w2],[w5,w0,w4,w78,w3,w1],[w0,w4,w260,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_18 : LevelN true s35_T 8 s35_d_8_18 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 783 [17974674873128305119,13138502409701923885,3338492364428558819,2180274041065375019,12961555325185117707,6437960655467920259,12875987807406479191,359872220339876016,18046732535885775327,4159552778428197933,4159552778428161547,12781436609860148747,7734563247888476946,12804773550992590005,3908551795248036739,804749237962905527,7740363066744835083,17383317521974573899,2178359795491146619,12736708275840348539,16192328207065801648,1255411338003473329,6220793683187057375,16509645508569183829,2178382468748739858,16520679232511874068,1962192005076607153,12745390730237270075,16190972483391893682,5061469923310829573,1982068205730791856,6560437966738723464,17924853231778487083,4504691171774357440,2171271710947783650,2166761791409888859,9660526956812112352,2587438940352012830,16148500896116792126,2821831179129030795,12877395202959325479,5063809880786108597,9345778583819674591,2821268945522662280,13092726845876516281,2164779163406491552,4504690473282970088,9635979718128153570,1490988669211894366,3581799109983723339,8771095082978476160,13092726837287139227,3314385082679080370,11183537600688230391,12906897984023016347,13057397567642089913,1289639764097401317,6140113928562401070,9808377341946306179,2187375114865206552,9347229827453793537,818407673720539163,3596136788652665691,13296978223836804405,13358766434552164837,6025960199203715684,9360084881464485941,13260852518662243208,10626726674571991937,818295427867282267,6573489310623014483,6810539627958757406,16131944424553782875,2164882679905776002,16191378765469397480,16725818408657165953,2164974132314584369,2203179623819117032,18077557619744803659,10513255438183999037,8208466718]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_19 : List (List Nat) := [[w15,w5,w0,w4,w3,w1,w2],[w15,w0,w4,w3,w1,w2],[w5,w0,w4,w63,w3,w1,w2],[w5,w4,w63,w3,w1,w2],[w24,w5,w0,w4,w3,w1,w2],[w24,w5,w4,w3,w1,w2],[w79,w5,w0,w4,w1,w2],[w38,w5,w0,w4,w3,w1],[w14,w5,w0,w21,w3,w1,w2],[w177,w5,w0,w4,w3,w1,w2],[w5,w183,w0,w4,w3,w1,w2],[w508,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_19 : LevelN true s35_T 8 s35_d_8_19 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 774 [14284848057441710080,7196723883286085105,11061715078767402511,10028261875899791737,945192704953502507,9430335507126214524,2180645884728833989,13020443860528392499,16804129803813723652,3596579520548222129,1674759016906921012,4913955196305044447,17429013620633312915,10037149812378334269,16808352032986516363,1135715445011242769,4855180982786847006,4468899833703426356,4688582760846319361,79007681311271185,9303048909345390974,12766315923681933721,16149508265693743890,4915243445227306481,17501071214671240851,5412923511475831869,18023005710679873713,17902898591823028121,3581517600672225085,12732997662806284696,18361070903765807800,16098167381462810925,278974690806966146,13309466354084233985,11066243565563544760,5412916957646066322,3761044068339736651,16124925141013438100,10611661464013766003,2163056824490236201,13340199981919896543,11489773012848785588,9358583937733182238,9430310218171015006,2187375655897607672,10788056378394972640,2158878650972113694,15195030990907170637,16077289820505447938,16815880159394203971,12994087289335601441,11020551967802376,16116181797152205296,2164652380380988370,3315182253377729603,3765870703749526495,411433815648191202,4755848497091051552,3690549528432488930,2965937153623666993,8104078209330133040,17344254086686127984,2382342827545689373,7744919684733068094,13238250504881844706,3595875967029419558,3567940753687701278,2173787462073245606,8605107283029815779,12905970936660434983,12901466513595660337,4499627358695926578,16302592918407576427,7016908516877344369,2965937183475121649,8104078071857616912,1202789934764332912,13237963760904299038,2441301131842692791,2175774211600492318,487]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_20 : List (List Nat) := [[w178,w5,w0,w4,w3,w1,w2],[w5,w0,w509,w4,w3,w1,w2],[w5,w184,w0,w4,w3,w1,w2],[w19,w5,w0,w4,w43,w3,w2],[w22,w14,w5,w0,w3,w1,w2],[w29,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w258,w3,w1,w2],[w104,w5,w0,w4,w3,w1,w2],[w80,w5,w0,w4,w1,w2],[w125,w5,w0,w4,w3,w1,w2],[w5,w0,w510,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_20 : LevelN true s35_T 8 s35_d_8_20 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 765 [253291475423739904,5037138861326893918,11321469694889866251,3765921947012227053,4836308241261835239,7927664347523966772,16221530675359456775,3593979229916118514,16162165118126158660,1735539651208748566,3103175162557739291,4846751132779483825,11981127378668896743,4836314084384641759,340224858084820788,5109196455364821902,4467768928247221063,5443597730002187331,16664236844239582944,12963360227632707483,1814378984845942259,7511425737059259103,4465760905871433273,10563507708952680824,3693853197198549657,2172743493853344291,2305876156477493797,16549372186007317282,23206782614526642,16080434492289842416,7740362977379104210,13165909236761510731,16068847740783894052,16076025342654806147,12738499696475970179,4288467750761839618,2821268944337976091,17343558636985704633,6426067202297625885,12817451247880016607,4463595262782087651,16149357537842671780,809252700421218342,16073875373308436814,2171266866479504771,2441992098424036875,12682183841222101822,4259063309554159618,16193016984335039259,801113727002784432,7669212213237643870,194182589253125087,12804773550992599854,3102429916918092419,16118715093286071051,16180639590010190866,12961392760671298481,16151843670692078051,16739329213198966305,1359821134365203973,16293471303171124734,135303573545279665,10022955646737845086,5959028344571925471,4259063309397609259,13350792970983979803,2157236501009337088,3266432281587166510,12370053247815431509,12987806661743993012,2164906211627907915,2165012424635457083,2971798378893745723,2178417674472722785,1537153874711460532,77652673186118421,4288464864540709557,1663826179198237467,12685280102385909945,12818284543098569187,1504]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_21 : List (List Nat) := [[w5,w185,w0,w4,w3,w1,w2],[w39,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w149,w1,w2],[w105,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w130,w1,w2],[w81,w5,w0,w4,w3,w1],[w134,w5,w0,w4,w3,w1,w2],[w5,w0,w511,w4,w3,w1,w2],[w5,w186,w0,w4,w3,w1,w2],[w179,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w1,w512,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_21 : LevelN true s35_T 8 s35_d_8_21 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 806 [12000748570387287691,13066273723412058847,13033615971015844788,4288465107082720516,10049986288357686043,804749237911861575,13453411226874696880,6077805739072424778,9826303661437750187,6430566193417502200,10655368550332055025,13266347211580850232,13092449523116775553,2157424000667661744,18343969564924174190,10657823374498258720,2202797003922889534,10845757650028207707,1290712876048719451,17374468741543419694,16551266708675991869,2187410861878156817,16077451616064639464,9836345955918256003,10921714567360014363,3124138436544109463,4464722956218075995,10129685973587895977,9347370574488535944,6565007559063341083,18017594975997090571,18084536292378346029,6565845733248064813,16551829510213747486,16816020882180349569,733509645436329457,3827639817230799583,2171269047656994149,6565844934905161765,9808322746283124766,6570340124050620856,13331376802396477576,13092726845876516273,13296890581206376080,3311309969849971168,16798007989290327834,16798006498377810993,15653936246886256257,9807575243085242882,6560437849314932599,18150033213147011883,4504130489415819216,2193789709621507047,9359076452515454555,1593873904895649630,2187375518592935441,2187410711554959496,9807575243085242882,6560437849314932599,8246627528163941163,5063244343050101278,3311591444964152287,2187375518592936522,13266347211460978824,13094059472856774785,2170934799549773232,2193789710583624680,16911263655471776226,6053693585431309072,12804773550992589652,13189683863767660931,18294148836482921136,12906827257802317569,4266108680782385635,2202792045879355678,4836327104644193803,1271104787867122484,4257060609905266966,2202792067354323230,3043854253389054209,4259063309420535307,13364761274738652088,3101620096546682770,1803]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_22 : List (List Nat) := [[w187,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w1,w131,w2],[w180,w5,w0,w4,w3,w1,w2],[w5,w0,w513,w4,w3,w1,w2],[w5,w188,w0,w4,w3,w1,w2],[w5,w0,w4,w82,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_22 : LevelN true s35_T 8 s35_d_8_22 := levelStep_fast (nl := 718) (nx := s35_x_7) (decHints s35_P 388 [12944435681315655339,4288465013028434144,8753075283597933339,804749237919199929,4916376281049915303,2180619677683803059,2178403062779077555,16095314344193077737,3312576606508023521,7292768783535563278,10512441539937658197,10511997513146643742,1962306862798736190,660782164579956795,13194996674309690041,1034735483771466416,3323696811245049281,8663548248851186608,12876038413160491895,18306867631550935728,16653813472870509101,12819248103590977715,2193781548197487072,3319688447852743435,4259884152365884383,12817938820434618142,207730998312333795,8611922297801127995,804752400822530743,2164857520354167595,14271445555013005799,17880099376222322165,12819248103591426605,13275207496331915744,8266207048567599539,804749237962897195,4470735713967661579,12732211737774682594,17433960954363687856,16293511064960602669,16725843315041705601,801203025468923505,511174686]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8 : List (List Nat) := ((((s35_d_8_0 ++ s35_d_8_1) ++ (s35_d_8_2 ++ (s35_d_8_3 ++ s35_d_8_4))) ++ ((s35_d_8_5 ++ (s35_d_8_6 ++ s35_d_8_7)) ++ (s35_d_8_8 ++ (s35_d_8_9 ++ s35_d_8_10)))) ++ (((s35_d_8_11 ++ (s35_d_8_12 ++ s35_d_8_13)) ++ (s35_d_8_14 ++ (s35_d_8_15 ++ s35_d_8_16))) ++ ((s35_d_8_17 ++ (s35_d_8_18 ++ s35_d_8_19)) ++ (s35_d_8_20 ++ (s35_d_8_21 ++ s35_d_8_22)))))
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s35_l_8_0 s35_l_8_1) (LevelN_append s35_l_8_2 (LevelN_append s35_l_8_3 s35_l_8_4))) (LevelN_append (LevelN_append s35_l_8_5 (LevelN_append s35_l_8_6 s35_l_8_7)) (LevelN_append s35_l_8_8 (LevelN_append s35_l_8_9 s35_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append s35_l_8_11 (LevelN_append s35_l_8_12 s35_l_8_13)) (LevelN_append s35_l_8_14 (LevelN_append s35_l_8_15 s35_l_8_16))) (LevelN_append (LevelN_append s35_l_8_17 (LevelN_append s35_l_8_18 s35_l_8_19)) (LevelN_append s35_l_8_20 (LevelN_append s35_l_8_21 s35_l_8_22)))))
def s35_x_8 := toC16 s35_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_8 : 306 = s35_d_8.length := by decide +kernel
def s35_d_9_0 : List (List Nat) := [[w6,w5,w0,w4,w3,w1,w2],[w5,w0,w8,w4,w3,w1,w2],[w7,w5,w0,w4,w3,w1,w2],[w9,w5,w0,w4,w3,w1,w2],[w23,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w61,w3,w1,w2],[w13,w5,w0,w4,w3,w1,w2],[w87,w5,w0,w4,w3,w1,w2],[w31,w5,w0,w4,w3,w1,w2],[w108,w5,w0,w4,w3,w1,w2],[w41,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_0 : LevelN true s35_T 9 s35_d_9_0 := levelStep_fast (nl := 306) (nx := s35_x_8) (decHints s35_P 994 [315083079411822655,450170796258947919,13668901757539552047,17966543638214194161,852299035265333092,17753392381258640140,3416349092177002357,14192730248040828781,5761227896497034486,6851379924518794224,13890913151372748024,8054122499956254192,14267930401286650359,15805380361176084672,868200759652365951,4823478236526045295,1855913994719673078,7060551709625358719,5845098023874768646,12805530026581190150,8531901345539975265,13155328906215648127,14540274966633559650,10014438792842148601,17999673484687428015,16931792739722304714,13182386870692084988,9158388559264093798,9158933722451466236,12798226774344307086,283937329428739264,1798634931272704319,7885630046667676662,17386411588416463503,3593619829163147608,2077036775349317403,17312363960069119772,9172790327771566070,2060662673218762992,16625307150487329868,9657518996098299634,10841983541808161206,17574747114450935990,2160674350636590603,15914863592877449172,17460982512081719775,2113628535303124253,15914723954767552285,18037443814141481439,2149657366681859357,16131037474503909149,15861075450219315297,15232573186925023,1514985289441759,576935858331345375,193702063127922432,3666036064518754059,16170374896963183798,5412802608436906993,2171262952945716107,6944584031162545331,6941457588163063302,11239121956263977439,14703679611964407620,5792862632834547935,2158638094413209680,17971198815230133974,10877914898373207581,4765946824255824054,4562146577753748587,2160741953254661621,5887477287681646375,12733246740729529371,10334968445974303414,5064049224248066145,7980624171935868486,8205294154378845680,16099034017619113031,17316428991691620032,2616680220371097373,432385302451219266,896742992108445440,1970359225031486,136808944854827017,3797857327376631342,16117825307824927202,12817890179165334897,8205427132106047713,9345119312309878927,9419428809351399451,17741398528215791659,13158220154371720989,17004957996844540851,4267646300865659315,12948380122112285531,6573878342908622261,4043661303684479835,6349503764115617928,9837982001735075976,17345757692327304841,16586224721568622621,1959803721661440946,13093569075640743982,4277112580586201523,10914257485514366491,10421258729184944025,13338422468207673823,13342919644468385937,5059308361157620976,4784448413309040246,8904636224261866276,11490821415133469788,8737902019882402452,121]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9_1 : List (List Nat) := [[w5,w0,w4,w3,w1,w118,w2],[w26,w5,w0,w4,w3,w1,w2],[w514,w5,w0,w4,w3,w1,w2],[w49,w5,w0,w4,w3,w1,w2],[w195,w5,w0,w4,w3,w1,w2],[w5,w27,w0,w4,w3,w1,w2],[w5,w0,w4,w30,w3,w1,w2],[w11,w5,w0,w4,w3,w1,w2],[w59,w5,w0,w4,w3,w1,w2],[w5,w34,w0,w4,w3,w1,w2],[w50,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_1 : LevelN true s35_T 9 s35_d_9_1 := levelStep_fast (nl := 306) (nx := s35_x_8) (decHints s35_P 937 [16607373779360163302,2093595281204125217,14924070339367593883,8083523598162770610,2563075345556665295,11176659330055464734,8266088141298834347,17831805875343451947,13224547039134046493,13198769249948474225,13124094212368155888,7635680439347240809,16130501856439986870,14924497683555663280,2193941185787771573,8083851017497506274,2159926447932283214,9874592747056859577,3139204556863017401,8536425320600539833,13364312340355621350,2988018656982975943,13229205382447469604,1012141263893344482,13804059571217404383,12803929113174409440,12878337188178037632,7738510346785452720,11486346969893548982,5434555345407978342,1881924797340524091,5412828802903124859,3106985793695730539,11664057001631746862,17343374509242114226,795871252799244829,2159488163650411291,12878337188178037594,12732439096974009008,12818287661268906722,16407144196194925815,16407144191831225521,622023440417022641,2165262995627697136,12817865440152089055,12961567466629675188,40532877691067137,766138605678297776,13309458383891641134,16151562535062996152,2644540083825942002,383021601204944670,14408534570322141663,2601378874544529887,7781109648293063490,11470113681793752560,13897851925059343384,145528093262279967,5211144273382409474,7722354731780613929,4930111956569863467,2159008509658616386,16103171323050712875,2979203399608194225,16088870739204485599,3128606841708189617,5260009772428997301,17363898124838191583,1006189626003506411,549245669261500204,13483201474440311263,13897875413573836324,9011122849333970610,986815122652651269,2472390293133898207,432348047866545844,16162044604391218944,10376416688913187251,1257613360393007104,16299851632757064159,12817013662333580465,1779285920567726857,9359125665344793056,9215201023740577416,2159967774709864696,4159552672745239415,17872550631342562107,9836345487400643613,829427778503411847,11184757961296677363,12948893145628914587,1962262510041969121,9829255975253261150,16107132923970067960,13969886666616075457,16760296064520257974,13969897248600011441,18068213358226642167,4159553105567123229,1995621383595055931,4268033320717236251,12818122066733259611,4259145077038101939,3890011]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9_2 : List (List Nat) := [[w5,w67,w0,w4,w3,w1,w2],[w5,w0,w4,w3,w1,w42,w2],[w32,w5,w0,w4,w3,w1,w2],[w86,w5,w0,w4,w3,w1,w2],[w5,w45,w0,w4,w3,w1,w2],[w58,w5,w0,w4,w3,w1,w2],[w5,w0,w62,w4,w3,w1,w2],[w69,w5,w0,w4,w3,w1,w2],[w5,w0,w21,w4,w3,w1,w2],[w5,w0,w4,w3,w1,w46,w2],[w19,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_2 : LevelN true s35_T 9 s35_d_9_2 := levelStep_fast (nl := 306) (nx := s35_x_8) (decHints s35_P 939 [17897192271270996377,2612673952324116375,8905747177118708803,13970043549345602652,10993771693562960281,4909127190630173470,11058442383127692338,10914810364308511867,8753101308354445890,17992410635365850703,16081925179304831757,12369991925303770049,8208670077155682255,2072183015399408095,2159197738164429227,8206290757813237724,13454980763549923374,8266123404149981945,547046350403368494,9735500052549826343,9193518883845354471,11177410159732530682,17430964618393156511,11186423396838349341,945178573381696415,2174904006283697655,17994899434850099687,15122974945834034946,691668808905619315,10426371387421735305,2157539364929976619,8905720053520155205,11030462432987012188,2403822376075523959,10674702826753069859,6980781284078664055,6874446522999758603,13165909251519932158,13237714471766582196,15122818171396075698,12803928045119398071,13317671316924510385,3101620668920983776,16103533316982664011,810132790742744257,2173949216803200571,801125110737739323,1021082492450420238,12686090038508826635,16192704670988962688,6857587139341126512,5434555346915815706,3133217767964745275,17400570008780753694,12818285651123417580,12818284551712585396,16128267647702136290,1963023869413427025,1044216938619422,1963021682621600223,16263542471373480478,12682294882228771585,4286868163170151170,16107271988143349275,16107282198851784401,9833759435940540641,830961971593603224,16365508955246551519,2463998618605474271,16262591728856708019,122641406877704753,4253002992155897371,4259141778577169211,2158560694930187698,2157274927632220309,10889127618760536126,13309466377981215792,16275734046007362744,4470070978191417094,11057033300518154719,122077540348824395,2164261775035858971,12546448775674080043,8618128397855388640,432239433325167506,4828457644038570463,7738001982227670836,16660014597963230123,7777186535624809970,8072420995067784107,8194161976211962231,805704529776679800,17293928124218307255,17293839190357769757,36058491145690909,17343092796200517639,4913955736934903718,5443597729357143923,13022896294346371552,2159227563875285176,33484440725295]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9_3 : List (List Nat) := [[w22,w5,w0,w4,w3,w1,w2],[w5,w0,w25,w4,w3,w1,w2],[w14,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w43,w3,w1,w2],[w40,w5,w0,w4,w3,w1,w2],[w5,w0,w4,w84,w3,w1,w2],[w5,w0,w4,w3,w64,w1,w2],[w65,w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_3 : LevelN true s35_T 9 s35_d_9_3 := levelStep_fast (nl := 306) (nx := s35_x_8) (decHints s35_P 673 [2997472764796430745,2412024031647607,17415151008864768185,13772606641435742090,12370099099820901132,3765868771015794795,2314968593527969657,17428684413465556736,2159361209134577555,959793610540822368,1049090244787242496,530728607431424,16086302554912584159,352039305616232113,17428789827684997918,16153007482087079943,12817811761636705202,819902186798494434,11465585074321350414,9273160925305572875,8133703284868979467,12670299965135828747,15428757340293105658,12980009522426928901,18094888651751096802,4251928786511193008,2318194781168316475,2466615983179297247,10356857126716844859,17899706408307596791,4294033939938983709,2159625710635539291,8727443402563385551,2159485072352951191,16102507347276466415,16264779995098026737,17345757692327304833,1982676441868533533,16107271988174100377,16107265916630761474,1982059411371229698,6336767172726523934,1954034893059587247,2171779237331199774,12949456086962216475,13266230258310808289,18279943701184345825,9836824119241465752,11212610542801854342,2272210509391585971,11212610542801854337,13294768072297669299,1957688279408980449,1957814712196954248,18054907779862113051,1011935780635026973,10914767314589970614,1011935780635024939,795817917403103967,809279805960460153,10426026700267450544,800246006156540279,6785679679791673528,207015457083155127,207015465210312567,12805836489886953593,2174007364438924145,7052558948444336823,2441709554190982691,2171265749083896606,12819280219556983271,50764142654178]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9 : List (List Nat) := ((s35_d_9_0 ++ s35_d_9_1) ++ (s35_d_9_2 ++ s35_d_9_3))
theorem s35_l_9 : LevelN true s35_T 9 s35_d_9 := (LevelN_append (LevelN_append s35_l_9_0 s35_l_9_1) (LevelN_append s35_l_9_2 s35_l_9_3))
def s35_x_9 := toC16 s35_d_9
theorem s35_n_9 : 41 = s35_d_9.length := rfl
def s35_d_10 : List (List Nat) := [[w5,w0,w4,w3,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_10 : LevelN true s35_T 10 s35_d_10 := levelStep_fast (nl := 41) (nx := s35_x_9) (decHints s35_P 60 [17532308789440802879,17415901617126129476,6900628776732475314,4572550411263849141,3428630961923785981,12879538216797971709,4541020070016443378,12879819421023986423,6853184446445622770,6857622918045807034,12]) s35_cfg s35_l_9 s35_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 11 := lowSearch s35_B s35_l_10 (by decide +kernel)

def T_raw : Nat := 290173101595977216
def wit : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s35_T) (V := 13) (p0 := 9) (p1 := 11) (p2 := 47) (p3 := 63) (by decide +kernel) (by decide +kernel) s35_B (by change LowN true s35_R s35_T 11; exact s35_L) h hlt

end PEqualNP.Outside.V_meta_129264__k13

theorem PEqualNP.Outside.V_meta_129264__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (290173101595977216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (290173101595977216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129264__k13.upper, PEqualNP.Outside.V_meta_129264__k13.lower⟩
