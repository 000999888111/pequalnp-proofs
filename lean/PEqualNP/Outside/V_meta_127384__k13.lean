import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127384__k13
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
def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [8451]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_2 : List (List Nat) := []
def s1_d_2 : List (List Nat) := decS s1_W 1 [8451]
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)
def s2_T : Nat := 255020220199601034
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
theorem s2_s_1 : SliceProp true s2_R s2_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,128,256,512]
def s2_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa,0xfcfcfcfcfcfcfcfc]]
def s2_P_3 : List (List Nat) := []
def s2_d_3 : List (List Nat) := decS s2_W 2 [90248912964]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := by decide +kernel
def s2_P_4 : List (List Nat) := [[0,2,3,1]]
def s2_d_4 : List (List Nat) := decS s2_W 1 [73780]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decH s2_P_4 4 [12816]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)
def s3_T : Nat := 9847948116067283106
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9),(4,3,19)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (2863311530,5,[3,4,2,1],true) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
theorem s3_s_1 : SliceProp true s3_R s3_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
theorem s3_s_2 : SliceProp true s3_R s3_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s3_B s0_B s0_L (by decide +kernel)
theorem s3_s_3 : SliceProp true s3_R s3_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) s3_B s0_B s0_L (by decide +kernel)
theorem s3_s_4 : SliceProp true s3_R s3_T (168430090,3,[3,1,4],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
theorem s3_s_5 : SliceProp true s3_R s3_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(2863311530,5,[3,4,2,1],true),(808464432,3,[0,3,4],false),(3422604288,3,[0,2,4],false),(2852170240,3,[1,2,4],false),(168430090,3,[3,1,4],true),(13107,3,[2,0,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_5
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 8 [9043556153098240,281750662086661]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,5,7,12,13,14,15,17,19,21,23,27,31],[0,2,3,4,6,8,9,10,11,16,18,20,22,24,25,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,32,128,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s3_QM : List Nat := [1,4,8,16,64,256,512,1024,2048,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 8 8 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfffff0f0fffff0f0,0xf0f00000f0f0,0xff000000ff00,0x2222222222222222,0x8888888888888888,0xaa00aa00aa00aa,0x88aa88aa88aa88aa,0xaaaa00aaaaaa00aa,0xcccc0000cccc,0x3300330033003300,0xcccc0000cccc0000],[0xffccffccffccffcc,0xf000f000f000f000,0xffcc0000ffcc,0xccccffccccccffcc,0xc0c0c0c0c0c0c0c,0x3300ff003300ff00,0x7700770077007700,0xccccfcfcccccfcfc,0xff000000ff000000,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xaaaaffaaaaaaffaa,0xaa00aa00aa00aa00,0xcccc00cccccc00cc,0x8888ff888888ff88,0xffff2222ffff2222],[0xaaaaa0a0aaaaa0a0,0xfcfc0000fcfc,0xff000f00ff000f00,0xf000f000f000f00,0xf300f300f300f300,0xfcfcf0f0fcfcf0f0,0xffff00f0ffff00f0,0xff00f000ff00f000,0xcccc0c0ccccc0c0c,0xf0f00000f0f0000,0xa0a0a0a0a0a0a0a0,0xffffff00ffffff00,0x3300ffcc3300ffcc,0xffcc0f0cffcc0f0c,0xffccf0c0ffccf0c0,0xccffccfcccffccfc],[0xdddd0000dddd0000,0xfff0f0f0fff0f0f0,0xffff00aaffff00aa,0xfafaf0f0fafaf0f0,0xffff3300ffff3300,0x2222aaaa2222aaaa,0x88aa00aa88aa00aa,0xaaaa2222aaaa2222,0xccfcccfcccfcccfc,0xff00f000ff00f0,0xff88ff88ff88ff88,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xf000f000f000f0,0xf200f200f200f200,0xfdfdf0f0fdfdf0f0],[0x2200ff002200ff00,0x2222ff222222ff22,0xfffff0c0fffff0c0,0xffff0f0cffff0f0c,0xf0c00000f0c0,0xf0c00000f0c,0xbbaaffaabbaaffaa,0xccccf0f0ccccf0f0,0xfff0f000fff0f0,0x8888008888880088,0x2222002222220022,0x8888aa888888aa88,0x2222aa222222aa22,0xf2f2f2f2f2f2f2f2,0x5f005f005f005f00,0xffffa0a0ffffa0a0],[0xaa000000aa00,0x5050f0f05050f0f0,0x5500ff005500ff00,0xff005500ff005500,0x3f003f003f003f00,0xa8a8a8a8a8a8a8a8,0xfcfc0000fcfc0000,0xa2a2a2a2a2a2a2a2,0xff0cff0cff0cff0c,0xf0c0f0c0f0c0f0c0,0xf0c0f0c0f0c0f0c,0xffcc0000ffcc0000,0x3030f0f03030f0f0,0xffccff00ffccff00,0xff003300ff003300,0x8888aaaa8888aaaa],[0xf3f3f0f0f3f3f0f0,0xc0c0f0f0c0c0f0f0,0xfffff000fffff000,0xfff00000fff0,0xcc0ccc0ccc0ccc0c,0xff0f0000ff0f0000,0xa0aaa0aaa0aaa0aa,0xffff0f00ffff0f00,0xf00ff000f00ff00,0xff00fff0ff00fff0,0xa0a0aaaaa0a0aaaa,0xf000ff00f000ff00,0xaaaaaa00aaaaaa,0xf0f0f000f0f0f0,0xccffccccccffcccc,0xcc00cccccc00cccc],[0xf0fff0f0f0fff0f0,0xf000f0f0f000f0f0,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xffffccccffffcccc,0x3333000033330000,0xf0f00000f0f00000,0xff000000ff0000]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [5611923]
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
def s3_P_3 : List (List Nat) := [[8]]
def s3_d_3 : List (List Nat) := decS s3_W 13 [0xa4245a1945091974,0x999428929b945015,0x4b06914013b6441c,0x49402964945b3174,0xa92a45329744297,90904389]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 1) (nx := s3_x_2) (decH s3_P_3 1 [0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 13 = s3_d_3.length := by decide +kernel
def s3_P_4 : List (List Nat) := [[8,11,13,16,17,18,19,3,9]]
def s3_d_4 : List (List Nat) := decS s3_W 96 [0x2042909524329d95,0x2909d952409d9195,0x919655200919524,74719666460259616,0x2043909520415a55,0x852ba41856a03165,0x1865241c98520ca1,0x5c41850186495069,0x5206c1856a018652,0xa8507b186524187c,0xf91855207a852047,0x528b018550187550,0x395204398520418c,0xb03155313a752043,0xa1975030a196559,0xab3175531197543,0x520429b950318a65,0x27941c95289159b9,0x57906916520413b5,0x159c203150469199,0x19955793175ac203,0x4b031525b0315503,0x3199bc503199652,0x2042949503199cc5,0x5520329524893295,0x1652432975203296,0x749501596495bb03,0x1cb6553159754159,0x2043db50ca317503,0x243dbc95243dcc95,0x50e9691650ec3165,0x150e916495031eb6,0xe9155da0315520fb,0x503175509a315520,0x1552033955031fc5,0x39755032a75520a9,0x4a17550a9175503,0x55310c755ea31755,0x150e918a655206b1,0x1652033965209afa,0xa2a5204a92a520a9,0xa395204a93952044,0xd52043900d52044,0xd5204120d5204391,2113840]
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 13) (nx := s3_x_3) (decH s3_P_4 39 [0xfa00f80a00f0807,0xf700f117400f060,0xf00fc00f2e00f2c0,0x25435143e00ff00f,0x6410f410f66543]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 96 = s3_d_4.length := by decide +kernel
def s3_P_5 : List (List Nat) := [[4,6,3,1,7,2,5,36,81,9,43,78]]
def s3_d_5 : List (List Nat) := decS s3_W 155 [0x520431d9621c4315,0x59620409852431d9,0x9621c41095204109,0x524109d95204109d,0x6552010952040919,0x3162041097620109,0x18620418b966a204,0x1862041849620469,0xd418620318665203,0xb1866a2041862040,0x418620418aa62047,0x6201865520185520,0x620f94186204180b,0x62043150d6204187,0x311baa660d20431,0x43170d6520311b62,0x313a66520313a620,0x20431624313a7620,0x3119620430a1969b,0x1197620311966520,0x3180d520ab315243,0x10a652043190d620,0xd431604310a7603,0x161a6520311a620a,0x4311a603161a5203,0x1b0d6043171a60f9,0x16620431c0d62043,0x8a60d0d4315202c3,0xe0d604318a520431,0x3162f0d431520431,0x9b962ba431520ba4,0x16208931b9620415,0x2794893162790469,0x203111d52001d315,0x2790316652790316,0x21d0431527943176,0x6043199520431996,0x1620432952043129,0x6204159496bb2043,0x5203159624893159,0x2431597620315966,0x520ca31520431cb6,0x6241d4315203131d,0x652431c9520431c9,0xeb60436917603691,0x952051d431620431,0x1d60431749603164,0x152071d315204316,0x691d20431620381d,0x623c031665208931,0x5204fb1520431a1d,0x5da204316204b1d1,0xc6c1d04315da0431,0x620431d1d6520314,0x2031aa66e1d20431,0x620431f1d6203165,0x655203166204317a,0x317650f943165031,0x317a620ea4316504,0x52031650f9315520,0x650317552031762b,0x5520310c6520ea31,0x316204fa15204e91,0x16520e93166209a4,0x316620fa16520e9,0x315209a3166202d,0x317662b20316652,0x22d3162043112d62,0x132d604310b76204,0x142d528b03152043,0x432a762043176203,0x4313962043397620,0x4a9176204339520,0x2044a176204a9152,0x520452d152044a15,0x52072d31520462d1,34090289]
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 96) (nx := s3_x_4) (decH s3_P_5 431 [0x463800f23620203,0xf609303030209303,0x2090460b00f63a00,0xf2d00fc00f1a00f,0x1f00f0c00f5050e0,0xf30010fd00f1010,0xf210ff00fe00f11,0x610f510f21410f31,0x10f610f210f0710f,0x31a10f910f2810f7,0xf01d10fc10fb10f,0xf051020ff10f5e1,0x10f1120f51c10f91,9274522064789759,0x20f27520f520f027,0xf0620f820f720f76,0x5720fd00f920fc00,0xf01920f820fe00f,0xf1010101027101a2,0x21010820fa20f720,0x2021942194102190,0xfc20f2310f02020,0xf4f20fe20fd20fd2,0x30f4230f1130f030,0x30f530f0430f2423,0x830f0030f730f146,0x2130f41202430f03,0x930f130f830f530f,0xf800f0920903a30f,0xfd30fc30fb30fc20,0xff20f040ff30fe30,0xc30f240f140fb30,0xf1340fd30f5d20f,0xf30f6140f0040fe3,0x10f440f4340f240f,0x4640f30314540f04,0xe20f840f740fe20f,0x40fa40f940f0510f,0xf0540f2030f610f4,0x10fc40fb40f19b40,72622897888313591,0x12902d40f1402101,0x40429d40f0129230,0xf10f40f1d10f0101,0xf01e10f01014050,0x50f350f58250f8f1,0xf750f650f550f04,0x20f020ff00f29185,0x50f340f430f920f5,0xb50f950f10a50f9,0x4101f40f21a50f29,0x119c40fa40f050f0,0xf10c50fa40ff40f,0x805050fd50f010d5,0x120f80f50fe50f81,0xf060f7802710101,0xf360f260f1550f16,0x60f320f110f20650,0x60fe50f350f560f4,0xf2660f750f0260f0,0xf360f160ff50f450,0x3030202760f0850]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 155 = s3_d_5.length := by decide +kernel
def s3_P_6 : List (List Nat) := [[4,3,6,7,1,0,11,2,121,122]]
def s3_d_6 : List (List Nat) := decS s3_W 36 [0x6204109520431096,0x11b6204185204318,0x3a62043192d62043,0xa62043119620431,0xd16204311a620431,0x96202c43162043a2,0x620431b2d620431b,0x279043162043c2d1,0x43159620431d2d6,0xd204316204369162,0x31f2d620431496e2,0x431620489316204,0x31aa6204314c623c,0x431620403d316204,0x2043166520315520,0x16204310b6203165,0x762b20431620f943,9080940578079793]
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 155) (nx := s3_x_5) (decH s3_P_6 564 [0xa00f900f0800f131,0xf43650c00f431605,0x10f50f00fe00fd00,0x210f2110f303420,0x50410f12320310f4,0x10f610f510f12561,0xa10f165910f810f7,0x10f125c10fb10f12,0xf020ff10fe10f2d,0x12012320f1220f12,0xf620f20520f2420f,72377702784513824,0xf920f2820f40232,0xc20f1231b20f4a2,0xe20f2d20f5010f15,0x30f3050030f1f20f,0xf5330f40230f201,0x201530f430f020d2,0xf2505630f4820f23,0xfa30f930f830f730,0xf130320c30f13b30,0xf01e30f313132d30,0x40f2140f040f3f30,0x540f440f0340f132,0x3740f0640f3510f,85850976823685426,0xf12940f840f14013,0x40fc40fb40f13a40,0xf050f4f40f0e40fd,0xf250f15101013150,0x1c00f0450f123350,0x50f550f640f1500f,0xf20950f850f750f6,0xc50fb50f610f3a50,0xf3f50fe50f0d50f1,78266562221639744,0xf13260f201010101,0xf03550f710f0360,0x60f30660f2560f46,81082454607196679,0xf23650f940f740f2,0xf3134a60f2120960,0xfd60f1c60f402b60,0xf0070ff60f12e60,0x70f232270f121417,0xfd10f30470f3233,0x1670f202570f3162,0x7720fe10f303770f,0x270fa60f323870f,0xd70fc70fb70f0983,0xf10f810f7110f021,0xf730f70e20f920f,0xf03750fc40f073e7,0xf280f180f080ff70,0x209670f8480f3380,0x80f12680f02580f1,0xfb60f2320e30f237,0x980f880f20098570,0x98c80fb80f2a80f0,0xf910f2210f0d80f0,0x430f0f20fa20f020,0xfd40f0930f830f2,0xfe80f460f060f85,0x90f1d80f3090f2f8,0x220f290f02120f01,0x490f03a30f0390f2,0xff70fb70f590f02,0x12e80f080f140169,0x790f820f690f4013,0xf0a90f990f890f5,0xe90f0d90fc90f1b9,0x20f320f310f10232,0x40fb30f530f030fb,0x70f560f160f950fe,0x90ff80f280f180fc,0xf30a0ff90f040102,4521271823040928]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
theorem s3_n_6 : 36 = s3_d_6.length := by decide +kernel
def s3_P_7 : List (List Nat) := [[8,9,0,10,11,12,13,14,15]]
def s3_d_7 : List (List Nat) := decS s3_W 1 [2114325]
theorem s3_l_7 : LevelN true s3_T 7 s3_d_7 := levelStep_fast (nl := 36) (nx := s3_x_6) (decH s3_P_7 37 [0x10f010f876543210,0x10f410f310f210f1,0x10f810f710f610f5,0x10fc10fb10fa10f9,0x20f020ff10fe10fd,0x20f420f320f220f1,0x20f820f720f620f5,47797903609]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 8 := lowSearch s3_B s3_l_7 (by decide +kernel)
def s4_T : Nat := 7378697629483820646
def s4_R : List Nat := [0,1]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 2 2 4 5 15 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s4_P_2 : List (List Nat) := []
def s4_d_2 : List (List Nat) := decS s4_W 1 [258]
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)
def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,128]
def s5_QM : List Nat := [1,2,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 9404222468949967490
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (170,3,[1,2],true) := mkSlice (w := 1) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(170,3,[1,2],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,128]
def s6_QM : List Nat := [1,4,8,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (51,3,[0,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(51,3,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := decS s7_W 1 [8451]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)
def s8_T : Nat := 255240122525207434
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,11,27)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s8_B s2_B s2_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (1426085120,4,[4,1,2],true) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
theorem s8_s_2 : SliceProp true s8_R s8_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
theorem s8_s_3 : SliceProp true s8_R s8_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
theorem s8_s_4 : SliceProp true s8_R s8_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s8_B s1_B s1_L (by decide +kernel)
theorem s8_s_5 : SliceProp true s8_R s8_T (2852170240,3,[4,2,1],true) := mkSlice (w := 9) s8_B s0_B s0_L (by decide +kernel)
theorem s8_s_6 : SliceProp true s8_R s8_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s8_B s0_B s0_L (by decide +kernel)
theorem s8_s_7 : SliceProp true s8_R s8_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(4294901760,5,[0,1,2,3],false),(1426085120,4,[4,1,2],true),(21845,4,[3,1,2],false),(65280,4,[2,0,1],true),(3233857728,3,[0,3,4],false),(2852170240,3,[4,2,1],true),(2863267840,3,[3,2,1],true),(252641280,3,[0,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 11 [0x211100020000010,0x1004007005003006,69007839281]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,7,8,9,11,14,15,17,19,23,24,25],[0,2,4,5,6,10,12,13,16,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,128,256,512,2048,16384,32768,131072,524288,8388608,16777216,33554432]
def s8_QM : List Nat := [1,4,16,32,64,1024,4096,8192,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 11 11 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xcc00cc00cc00cc00,0xc0c0c0c0c0c0c0c,0xcf00cf00cf00cf00,0xcccccc00cccccc,0xff003300ff003300,0xc0c0c0c0c0c0c0c0,0xff000000ff00,0x3030303030303030,0xfaaafaaafaaafaaa],[0xf300f300f300f300,0x5050505050505050,0xf000f000f000f000,0xcccc0000cccc,0xfcfcfc00fcfcfc,0xcf000000cf000000,0xff303030ff303030,0xffaabbaaffaabbaa,0x8c8c8c8c8c8c8c8c,0xfc00fc00fc00fc00,0xbabababababababa,0xcc000000cc00,0xbbaabbaabbaabbaa,0xccc0ccc0ccc0ccc,0xeeeeeeeeeeeeeeee,0x4444444444444444],[0xfafafafafafafafa,0x3300330033003300,0xcccc0000cccc0000,0xf000f000f000f00]]
def s8_P_4 : List (List Nat) := [[4]]
def s8_d_4 : List (List Nat) := decS s8_W 10 [0x9525031954256915,0x819567901352013b,0x9c91356009135203,0x2901735d92013500,3911356437]
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 10 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[7,5,0,8,19,11,12,4,14]]
def s8_d_5 : List (List Nat) := decS s8_W 23 [0x4251389642013f96,0x2601393642073936,0x420a013642599136,0x6250134962650136,0x9626013864279013,0x13642011a5201384,0x3596400913542009,0x32a6260135964207,0x13a520173a962017,0x2690152290135420,0x2013195420134a64]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 10) (nx := s8_x_4) (decH s8_P_5 48 [0x882710d00f160510,0x3010f01600f3f00f,0xf200f600f320110f,0x10f23244010f1210,0x27a00f5041900f4,0xf00f6900f1]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 23 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[8,7,5,0,4,1,2,6,12]]
def s8_d_6 : List (List Nat) := decS s8_W 16 [0x420136a64205a136,0x42013896427a0136,0x6425013642013936,0x3642013596420138,0xa35420138a642017,0x991362013a952019,0x6013542013aa6420,538134866]
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 23) (nx := s8_x_5) (decH s8_P_6 180 [0x3047101375467043,0xf0754670704346,72638205725774907,0xf0403801e00fd00f,0x50202010f300ff00,0x10f2034210f110f0,0x10f4510f410f0213,0x15810f710f120306,0x3a10f101910f0102,0xfd00f25b10f20101,0x10f3030c10f20910,0x202562020325020d,0xf101406e10f525,0x10f1302102c10f09,0x2121f00f020f013f,0x110fe00f63032030,0x3252120fa10f410f,227917566193]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 16 = s8_d_6.length := by decide +kernel
def s8_P_7 : List (List Nat) := [[5,1,0,11,12,13,14,2,15]]
def s8_d_7 : List (List Nat) := decS s8_W 1 [4325685]
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 16) (nx := s8_x_6) (decH s8_P_7 23 [0xf110f010f8765432,0x510f410f0310f210,0x1810f710f0610f1,2702151951]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 8 := lowSearch s8_B s8_l_7 (by decide +kernel)
def s9_T : Nat := 9852468586327244794
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,0,8),(4,6,22)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s9_B s1_B s1_L (by decide +kernel)
theorem s9_s_1 : SliceProp true s9_R s9_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
theorem s9_s_2 : SliceProp true s9_R s9_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(4042260480,3,[3,1,0],true),(50529027,3,[0,3,4],false),(286331153,3,[2,3,4],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [65568]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,23,27,31],[0,2,16,18,22,24,25,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s9_QM : List Nat := [1,4,65536,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x3333000033330000,0xfff0fff0fff0fff0,0xffcc0000ffcc0000,0x5050505050505050,0x5555000055550000,0xffccffccffccffcc,0x3300330033003300,0xcccc0000cccc0000,0xff000000ff000000,0xf000f000f000f0,0xfa00fa00fa00fa],[0xff50ff50ff50ff50,0xddccddccddccddcc,0xbbaabbaabbaabbaa,0x5550555055505550,0xaafaaafaaafaaafa,0xfafafafafafafafa,0xffaaffaaffaaffaa,0x5500550055005500,0xff000000ff0000]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := decS s9_W 1 [422660]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[3,2]]
def s9_d_4 : List (List Nat) := decS s9_W 13 [0x5527913052130695,0x95521489052108,0x5714305261930514,0x9052630295214399,0xa95210559514943,142733234707]
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decH s9_P_4 3 [1]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 13 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[2,1,5,7,8,0,11,12,13]]
def s9_d_5 : List (List Nat) := decS s9_W 14 [0x30621308521c9305,0x9621430e962d914,0x2962191430621430,0x3056214390521430,0x5261305214055214,0x9621494306213059,2179855]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 13) (nx := s9_x_4) (decH s9_P_5 44 [0xf1021400f300f01,0x5a00f900f4301060,0xf8320107105610,0x1078101f00f0164e,0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 14 = s9_d_5.length := by decide +kernel
def s9_P_6 : List (List Nat) := [[2,1,0,3,4,5,6,7,8]]
def s9_d_6 : List (List Nat) := decS s9_W 1 [2179845]
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 14) (nx := s9_x_5) (decH s9_P_6 25 [0x900f817065241302,0xf01c00fb00f0a00f,0x10ff00f0e00f1d00,0]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)
def s10_T : Nat := 180709692459319938
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,7,15)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(43690,4,[3,1,2],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,7,9],[0,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128,512]
def s10_QM : List Nat := [1,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 3 13 8192 67117057 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P_4 : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decS s10_W 1 [205060]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_4 1 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)
def s11_T : Nat := 2930199218849720490
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,4,[3,1,2],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,11,13],[0,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,2048,8192]
def s11_QM : List Nat := [1,4,16,64,256,512,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P_4 : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := decS s11_W 1 [205060]
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_4 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)
def s12_T : Nat := 12601264037412515552
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,512,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,16,256,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P_4 : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := decS s12_W 1 [205060]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_4 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)
def s13_T : Nat := 12601334466286251758
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,17,25),(4,1,17)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (3435973836,5,[4,2,3,0],true) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
theorem s13_s_2 : SliceProp true s13_R s13_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(3435973836,5,[4,2,3,0],true),(1431655765,5,[1,2,3,4],false),(4294901760,5,[0,1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,21,22,23,25,26,27,29,31],[0,4,8,12,16,17,18,19,20,24,28,30])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912,2147483648]
def s13_QM : List Nat := [1,16,256,4096,65536,131072,262144,524288,1048576,16777216,268435456,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf000f000f000f000,0xfff0fff0fff0fff0,0xff0f0000ff0f0000,0xf0ff0000f0ff0000,0xf000f000f000f0,0xf000f000f000f00]]
def s13_P_4 : List (List Nat) := []
def s13_d_4 : List (List Nat) := decS s13_W 3 [0x2105732105465105,56]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_4 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[3,2,4,5]]
def s13_d_5 : List (List Nat) := decS s13_W 4 [0x9646321064325106,0x43210196432100]
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decH s13_P_5 4 [12816]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 4 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[1,0,3,4,5,6,2]]
def s13_d_6 : List (List Nat) := decS s13_W 1 [4399365]
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 4) (nx := s13_x_5) (decH s13_P_6 7 [106181136]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)
def s14_T : Nat := 786453085251308266
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,512,2048]
def s14_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [205060]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)
def s15_T : Nat := 9870352142957185274
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s15_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 1 [205060]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)
def s16_T : Nat := 9852337469565601978
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,128,2048,32768]
def s16_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := decS s16_W 1 [205060]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)
def s17_T : Nat := 9838318971186100986
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (4042322160,4,[4,3,1,0],true) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
theorem s17_s_1 : SliceProp true s17_R s17_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
theorem s17_s_2 : SliceProp true s17_R s17_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(4042322160,4,[4,3,1,0],true),(16711935,4,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,15,19,23,27,31],[0,2,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,32768,524288,8388608,134217728,2147483648]
def s17_QM : List Nat := [1,4,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0x5050505050505050,0xf0f00000f0f0,0xf0f0f0f0f0f0f0f0]]
def s17_P_4 : List (List Nat) := []
def s17_d_4 : List (List Nat) := decS s17_W 2 [55045730209861]
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_4 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 2 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[1,0,2,3,4]]
def s17_d_5 : List (List Nat) := decS s17_W 1 [3301637]
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 2) (nx := s17_x_4) (decH s17_P_5 9 [8658100273]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)
def s18_T : Nat := 9262356915991249034
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,32768]
def s18_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_3 : List (List Nat) := []
def s18_d_3 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)
def s19_T : Nat := 3093457196460944110
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s19_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 1 [205060]
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)
def s20_T : Nat := 9259593851859939212
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (16711935,4,[1,0,2,4],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
theorem s20_s_1 : SliceProp true s20_R s20_T (4278255360,4,[4,2,1,0],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
theorem s20_s_2 : SliceProp true s20_R s20_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) s20_B s15_B s15_L (by decide +kernel)
def s20_Z : List SliceD := [(16711935,4,[1,0,2,4],false),(4278255360,4,[4,2,1,0],true),(2863311530,4,[1,2,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [65568]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,7,8,9,10,11,13,15,23,31],[0,1,4,5,6,12,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,128,256,512,1024,2048,8192,32768,8388608,2147483648]
def s20_QM : List Nat := [1,2,16,32,64,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xa0a0a0a0a0a0a0a0,0xaaaaaaaaaaaaaaaa]]
def s20_P_4 : List (List Nat) := []
def s20_d_4 : List (List Nat) := decS s20_W 1 [3280965]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_4 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[1,2,3,0]]
def s20_d_5 : List (List Nat) := decS s20_W 1 [3280981]
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decH s20_P_5 6 [1052722]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)
def s21_T : Nat := 2893606913523066920
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : SliceProp true s21_R s21_T (170,3,[1,2],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(170,3,[1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32]
def s21_QM : List Nat := [1,2,4,16,64,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 2 6 64 65 4095 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s21_P_3 : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := decS s21_W 1 [8451]
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)
def s22_T : Nat := 200413241481364168
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s22_B s7_B s7_L (by decide +kernel)
theorem s22_s_1 : SliceProp true s22_R s22_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(43690,4,[1,2,3],false),(3855,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcc00cc00cc00cc,0x3300330033003300,0x22aa22aa22aa22aa,0xfcf0fcf0fcf0fcf0,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c,0xcc00cc00cc00cc00,0xffccffccffccffcc]]
def s22_P_3 : List (List Nat) := []
def s22_d_3 : List (List Nat) := decS s22_W 5 [0x4120841703412064,151737402121]
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 5 = s22_d_3.length := by decide +kernel
def s22_P_4 : List (List Nat) := [[0,1,6,2,3,4,5]]
def s22_d_4 : List (List Nat) := decS s22_W 4 [0x4529120351201935,77365318147]
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 5) (nx := s22_x_3) (decH s22_P_4 10 [147656610864]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 4 = s22_d_4.length := by decide +kernel
def s22_P_5 : List (List Nat) := [[0,1,2,3,4,5]]
def s22_d_5 : List (List Nat) := decS s22_W 1 [73780]
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 4) (nx := s22_x_4) (decH s22_P_5 8 [1412567056]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)
def stop_T : Nat := 14920355201015280546
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,3,19),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,1,4,5,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[5,2,4,1,3],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,7,[3,1,0,5,2],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,7,[3,0,2,4,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,6,[3,1,0,4,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,6,[2,3,1,0,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (57421771435671756,6,[0,4,5,2],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (12249977906276641280,5,[5,2,4,1],true) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (6124988953138320640,5,[5,2,4,1],true) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (264913582878960,4,[3,1,0,5],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (11141290,4,[1,2,4],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (38281180957114504,4,[4,5,2],false) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (2290649224,4,[3,2,4],false) := mkSlice (w := 3) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (93458488382720,3,[5,1,2],true) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (186916976765440,3,[5,1,2],true) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (11574251045037015040,3,[5,1,3],true) := mkSlice (w := 21) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (14355223815585792,3,[0,5,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (1229764173535182848,3,[3,5,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (12249977903424471040,3,[1,4,2],false) := mkSlice (w := 41) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (72340172838076673,3,[4,3,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (4919131751843889152,3,[3,4,2],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (9838263503687778304,3,[3,4,2],false) := mkSlice (w := 35) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (844437815230467,3,[4,0,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[3,1,4,5,2],false),(12297829382473034410,8,[5,2,4,1,3],true),(18446462603027742720,7,[3,1,0,5,2],false),(4294967295,7,[3,0,2,4,1],false),(17361641481138401520,6,[3,1,0,4,5],false),(281470681808895,6,[2,3,1,0,5],false),(57421771435671756,6,[0,4,5,2],false),(12249977906276641280,5,[5,2,4,1],true),(6124988953138320640,5,[5,2,4,1],true),(264913582878960,4,[3,1,0,5],false),(11141290,4,[1,2,4],true),(13369548,4,[0,2,4],false),(38281180957114504,4,[4,5,2],false),(2290649224,4,[3,2,4],false),(93458488382720,3,[5,1,2],true),(186916976765440,3,[5,1,2],true),(11574251045037015040,3,[5,1,3],true),(14355223815585792,3,[0,5,2],false),(1229764173535182848,3,[3,5,2],false),(12249977903424471040,3,[1,4,2],false),(72340172838076673,3,[4,3,5],false),(4919131751843889152,3,[3,4,2],false),(9838263503687778304,3,[3,4,2],false),(844437815230467,3,[4,0,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 214 [0x3100313110411100,4539883779588161,0x3111002131002111,76632803926683904,0x1042210042110021,0x2031103001001031,73671845675280,0x2311032011043211,0x1003131604101103,0x11000d0433100431,0x1010001032210032,0x1003121002121002,0x323100320100430,0x4221400800f003,0x2001004021004001,0x2410200090202100,0x1320052141320052,0x2005311002005224,0x421102200532100,0x4021120010242220,0x4212005432112005,0x1200311422200311,0x52031120054331,0x5023132005233112,0x3422200421313200,9012839620673585,0x2004214302005224,0x421302200421300,0x3142220051142220,0x4222005324222005,0x200521430200300,0x51243320052243,0x5114322005224332,0x2432200512432200,0x1210051232220050,0x3102100604101004,0x210310412210543,0x2031021321021031,0x2105013132102011,0x210430210512430,0x1243021021143021,0x4322104302132102,0x210212432210211,0x1050132021051232,0x2103101002113202,0x1210213110532412,9308478879641633,0x5322122104213222,0x501213210423100,0x1010111032142220,0x2005433212002011,0x512203210541322,0x104201002111100c,0x2005314102002121,0x2200203120410422,0x53121220042241,0x1303211205423222,0x322130321130320,0x2032132023032313,0x500402111803221,0x1410200521410200,0x1312041043220031,0x3114103003111203,0x511410422300643,0x312030112043012,0x3004031204331203,0x1200020650311421,0x4152031130054031,0x4213005013132206,0x2313422300602313,0x1126042131026060,0x3005113032204233,0x302100532512422,0x1321063254331031,77424404782469922,0x533201220312160,0x1231061243021131,0x3100510a06124302,0x2430310653211430,0x5143021331063221,0x3106322134303106,0x2412310601320211,0x4053221331060153,0x704223022000716,0x1203220512422200,0x1320322020314053,0x4102003113212204,0x2230321313220532,0x54232323054232,0x6403113213204321,0x1322220503321220,0x1043230020015050,0x6533114103006214,81118755534545664,0x3041022041312041,0x3101604034132204,0x1220061313312260,0x5331142230054031,0x4322000e00b00316,0x41021211170421,0x1042240041332222,0x4224104007633114,7746321]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,7,8,9,12,13,14,15,17,19,21,24,25,26,27,28,29,30,31,46,47,48,49,50,51,56,57,58,59,62,63],[0,2,3,4,6,10,11,16,18,20,22,23,32,33,34,35,36,37,38,39,40,41,42,43,44,45,52,53,54,55,60,61])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,128,256,512,4096,8192,16384,32768,131072,524288,2097152,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,4,8,16,64,1024,2048,65536,262144,1048576,4194304,8388608,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,4503599627370496,9007199254740992,18014398509481984,36028797018963968,1152921504606846976,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 214 214 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f00000f0f0000,0xc0c0c0c0c0c0c0c0,0xffffffffaaaaaaaa,2863311530,0xffaaffaaffaaffaa,0xfffff0f0fffff0f0,0xc0c0ccccc0c0cccc,4289396650,0xf0f00000f0f00000,4294901760],[0xaa00aa00aa00aa,0xf0f00000f0f0,0xc0c0c0c0c0c0c0c,4042322160,0xf000f000f000f0,0xcccc0000cccc,0xffffffffcccccccc,0xffffffffff00ff00,0xff00ff00ffaaffaa,0xfffffffff0f0f0f0,0xffffffffffff0000,0xffffffff00aa00aa,3435973836,0xcccc0000cccc0000,0xf000f000f000f000,0xffffffffc0c0c0c0],[0xcc00cc00cc00cc00,0xffffffff0000cccc,0xffffffffcccc0000,0xf0f0f0f0c0c0c0c0,0xff000000ff0000,4278255360,0xf0f0f0f0fffff0f0,0xffffffff0c0c0c0c,0xff00ff00aa00aa,0xff00ff00000000,0xf0f0f0f000000000,0xffffffff0f0f0000,0xffffffffcc00cc00,0xcc00cc00cc00cc,0xcfcfcccccfcfcccc,0x3030303030303030],[0x30f030f030f030f0,0xffff00000f0f0000,0xffffff00ffffff00,0xffffffffc0c0cccc,0x3f3f00003f3f0000,0xcc0ccc0ccc0ccc0c,0xcccc0c0ccccc0c0c,0xfff0fff0fff0fff0,0xf0f0f0f00000f0f0,0xff0fff00ff0fff00,0xffffffff00f000f0,0xfffffffff0f00000,0x3300330033003300,0xffffffffc0c00000,0xf0f0f0f00000000,0x3030f0f03030f0f0],[0xcccccccc00000000,0xffff0000f0f00000,0xcccccccc0000cccc,0xf0f0000ffff0000,0xf0f0ffffc0c0cccc,0xf0f0ffff00000000,0xcccccccc0c0c0c0c,0xffff0000cccc0000,0xff0f0000ff0f0000,0xcfcfc0c0cfcfc0c0,4294967040,0xffffc0c0ffffc0c0,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f0f0000,0xf000f0f0f000f0f0,0xcfcf0000cfcf0000],[0xfcfcf0f0fcfcf0f0,0xc0c00000c0c00000,0xffffffff0000f0f0,0xc0f0c0f0c0f0c0f0,0xfff00000fff0000,0xf0f0f0f000f000f0,0xffccffccffccffcc,0xf0f0f0f0f0f00000,0xc0ccccc0c0ccccc,3233857728,0xcc00cc00cccccccc,0xffffffff00ff0000,0xccccc0c0ccccc0c0,0x3333333300000000,0xff0fff0fff00ff00,0x3f3f3f3f00000000],[0xf0ff0f00f0ff0f0,0xc0c0c0c0c0c0cccc,0xcc00cccccc00cccc,0xcccccccccccc0000,0xc0c0c0c0cccccccc,4294963440,0xf0f03030f0f03030,0xff00ff00ffffff00,0x3f3f3f3f0c0c0c0c,0xc0c00000c0c0,0xf3f30000f3f30000,0xffff000000000000,0xccccccccc0c0c0c0,0xf000f000f000f00,0xcf0fcc00cf0fcc00,0x3f3f333300000000],[0xff00ff00f000f0,0xf0f0fcfcf0f0fcfc,0xf0f0f000f0f0f000,0xf0f0f000f0f0f00,0xf0f0c0c0f0f0c0c,0xffff0000cccc,0xfcfcfcfcfcfcfcfc,0xff0ff000ff0ff000,0xc0c0c0c0ffffc0c0,0x30303030f0f0f0f0,0xffff00000000,0xc000cc00c000cc00,0xf0f0fffff0f00000,0xcccccc00cccccc00,0xffff0000fffff0f0,4293984240],[0xffffccccffffcccc,0xffffffffcccc0c0c,0xf0f0f0f0c0c00000,0xffff000000ff0000,0xff3fff3fff00ff00,0xff0cff0cff0cff0c,0xf0c0f0c0f0c0f0c0,0xf0f0c0c0f0f0c0c0,0xff000000ffff0000,0xf000ff00f000ff00,0xf0fcccc0f0fcccc,0xffff0000c0c00000,0xc0ffc0ffc0c0c0c0,0xff33ff33ff00ff00,0xfffff0f0ffff0000,4042260480],[0xf000f000f0f0f0f0,0xcff0c0c0cff0c0c,0xff00f000ff00f0,0xff00ff00ff0000,0xffffffffcc0ccc0c,0x33ff33ff22aa22aa,0xf0f00003f3f0000,0xf0f0000ff0fff00,0xffffffffcc00cccc,0xf0f0f0f00000c0c,0xffffffff0c0ccccc,0xfffff0f0ccccc0c0,0xccffccffcccccccc,0xc000c000c000c0,0xfff00000fff00000,0xf0f00000ffff0000],[0xf0fff0f0f0fff0f0,0x3333ffff00000000,3435921408,0xccccccccffffcccc,0x33ff33ff00000000,0xc0c0c0c0f0f0f0f0,0xcc00cc00ff00ff00,0xccc0ccc0ccc0ccc0,0xff0fff0f00000000,0xf0a0f0affaaffaa,0xccffccff88aa88aa,0xfff0fff0aaa0aaa,0x33003300bbaabbaa,0x3f0033003f003300,0xc0c0c0c0ccccc0c0,0xc0c00000c0c0000],[252641280,0x3c3c3c3c3c3c3c3c,0x33ff000033ff0000,0xccff0000ccff0000,0xffffffff30303030,0xfffffffff000f000,202116108,0xff00ff00fff0fff0,0xff00ff0000000000,0xf000f000f000f0f0,0xfff0fff00f000f0,0xffffffffcfcf0000,0xfffff0f0fcfcf0f0,0xf0f0f0f000f00000,0xffffffffcccccc00,0xffffffffeeaaeeaa],[0xffff00f0ffff00f0,0xf0f0000fffff0f0,0xccccccccc0c0cccc,0xf0f0f0ff0f0f0f0,0xfffff0f0f0f0f0f0,0xffcc0000ffcc0000,0x3f0f33003f0f3300,0xff00ff00ff00ff0,0xf0f0f0f0fff0fff0,0xcff0cff0c0c0c0c,0xffffffff33003300,0xff000000ff000000,0x3333000033330000,0x33ff30f033ff30f0,0xfffff0f00000f0f0,0xcc0ccc00cc0ccc00],[0xf0f0f0f000a000a0,0x3f3fffff2a2aaaaa,0xf0fc0c00f0fc0c0,0xffffffffc000cc00,0xfffff0f000ff00f0,0xf0fffff0c0ccccc,0xffffffffeaeaaaaa,0xc0c0c0cffff0c0c,0x3333ffff3030f0f0,0xfffff0f00f0f0000,0xf0fff0fff0f0f0f0,0xf0f0f0f000a000a,0xf0f0f0f00000c0c0,0xfffff0f0ffffc0c0,0xf0f03030f0f0,3233860812],[0xf3f0f3f0f3f0f3f0,0xf0fffff00000000,0xccccccccfcfcfcfc,0xffff0000cfcf0000,0x33330000ffff0000,0xf0f0fffff0f0f0f0,0xf0f00000f0f0f0f0,0xffff0000f0f0,0xf3f3f3f300000000,0xffff3030ffff3030,0xfffff000fffff000,0xfff0ff00fff0ff00,15728880,0xffffffff0f000f00,0xf000f0f0f0f0f0,0xff000000ff00],[0xf0f0ffffc0c00c0c,0xffffffff30f030f0,0x33ff33ff33ff0000,0x33223322ffaaffaa,0xff00f000fffff0f0,0xfff0ff0000f0f0,0xffff000000aa0000,0xc000c0c0c000c0c0,0xf0f0f0f0c0c0000,0xccc0c0c0ccc0c0c,0x3300330033223322,0xf0f0ff00fff0,0xffccff0000cccc,0xf0f00000c0c00000,0xff00ff00f000f000,0xc0c0c0c00000c0c0],[0xffffffff0f0f0c0c,0xf0f0f0f0000000f0,0xf0f0f000f0f0f0,0xf000f00afaaafaa,0xcfcfcfcfc0c0c0c0,3486502092,0xcc00cc00ffffcc00,0xf000f000fffff000,4279238400,0xfcfcfcfcf0f0f0f0,0xffc0ffc0ffc0ffc0,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c,0xf0ff0000f0ff0000,0xffff0c0cffff0c0c,0xffccff00ffccff00],[808464432,0x30f030f033ff30f0,0xfff00f00fff00f0,0xcc00cc0ccc00cc0c,0xf0a0000ffaaffaa,0xc000cc00c000cc,0xffff000000aa,0xff0fff0fff0aff0a,0xf0fcfcf0000cccc,0xf0f0ffff0000cccc,0x33ff33ff30f030f0,0xfff0fff0fff0000,0xf0ffff00f000f0,4289331200,0xcc00cc00cc0ccc0c,0xffff3333f0f03030],[0xf0fffff0000f0f0,0xfaf0faf00aa00aa,0xf0faf0fa00aa00aa,0x3f3f30303f3f3030,0xc0ffc0c0c0ffc0c0,0xc0c0c0c0c0c00000,0x3f3f3f3f3f3f0000,0xffccf0c0ffccf0c0,0xffcc0f0cffcc0f0c,0xccffc0f0ccffc0f0,0x3300f3f03300f3f0,0xffff0f0fcccc0c0c,0x30f0303030f03030,0xcc00cc00cc88cc88,0xffffffffc0f0c0f0,0xf000f000faaafaaa],[0xffffffffccc0ccc0,4294951104,0xffffffff0000c0c0,4294954188,0xffffc0c0c0c0c0c0,0xf0f0000cfcfcccc,0xc0c0cccc0000cccc,0xc000c000c0c0c0c0,0x30303030ffff3030,872349696,0x33003300ffff3300,0xcfcfcccc0f0f0000,0xffff00003f3f0000,0x3f3f33330f0f0000,0xccc0ccccccc0cccc,0xff0fff000f0f0000],[0xc0ffccffc0c0cccc,0xf000f000f0f0f000,0xf0f0f0f0f0f0,0xfcfc0000fcfc0000,0xf3f3f0f0f3f3f0f0,0xc0c0f0f0c0c0f0f0,0xfff0f0f0fff0f0f0,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0,0xc0c0c0ccccccccc,16711680,0xfcfc0c0cfcfc0c0c,0xf0f0f0f030303030,0xff00fff0ff00fff0,0xcfcfcfcfcccccccc,0xf000f000ff00ff00],[0xffffffffffaaffaa,11141290,0xf0f0f0f0f000f000,0xff00ff000000ff00,0x3333333330303030,4026593280,0xff00ff000f000f00,0xf0f0f0f2a2aaaaa,0xcf0fcf0fcf0f0000,0xcf0fcf0fcf0fcc00,0xf0faffff00aa00aa,0x3f3fc0c03f3fc0c0,0x3f3ff0f03f3ff0f0,0xf3f3f3f3c0c00000,0x33ff33ff030f0000,0xf0f0ffffc0c00000],[0xfffff0f00f0ff0f0,0xff00f000ffaaf0a0,0x3f3fffff0c0ccccc,0xffff3f3fcccc0c0c,0x3f3fffff0000cccc,0xffffffff0f0fcccc,0xcfcfc0c0fffff0f0,0xff00ff00c000c0,0xffff30f0ffff30f0,0xcf0f0000cf0f0000,0xf0a0f0a0ffaaffaa,0xffaaffaaffaa,0xff0fff0fff0f0000,0xffaa0000ffaaffaa,65450,0xcc00cc00cc00cccc],[0xcceeccee00aa00aa,0xffff0f0ff0f00000,0x3f3f0c0c3f3f0c0c,0xc0c0c000c0c0c000,0x3f3f3f003f3f3f00,0xffffffff0c0c0000,0xffff00000c0c0000,0xc000f0f0c000f0f0,0xcc00fcf0cc00fcf0,0x30f0f00030f0f0,0x3000f0f03000f0f0,0xf0f0f0f03030f0f0,0x3333f0f03333f0f0,0xcccc0000fcfcf0f0,0xf0ccfc00f0ccfc,0xccccf0f0fcfc],[0xf0f00000c0c0,0xc0cccc00c0cccc,0x3333f3f300000000,0xccccc0c0cccc,0x303030f0303030f0,0xc0c0c0ccc0c0c0cc,0xc0ccc0c0c0ccc0c0,0xf0f0f000f0f0,0xc0c0c0ccccc0c0c,0xf000f000f0a0f0a,0xf000f000f0a0f0a0,0xff000000ffaa0000,0xcc00cc00eeaaeeaa,0xf3f03300f3f03300,0xfff03330fff03330,0xffff0f0fffff0c0c],[0xf0f00000f3f30000,0xfff00f00fff00f00,0xffff000000f0,0xf0f00000fff0ff00,0xf0f0f0f0fffffff0,0xc0c00000ffff0000,0xffffc0c0ffff0000,0x3f3f3f3fc0c0c0c0,0xf0f0f0fc0c0c0c0,0xffffffff3c3c3c3c,0xffffcccc0f0f0c0c,0x3f3f3f3f00000c0c,0xf0f0fcfc0000cccc,0xcfcfc0c0ffffc0c0,0xc000c000c0c0c0c,0xcfcfcfcfcfcf0000],[581575338,0xffffffffffffcc00,0xffffffffffcc0000,0xffffffff00cc0000,0xccffccffccff0000,0xccccffffcccc0000,0xccff00ffcccc0000,0xf000f0c0f000f0c0,0x33333300ffffff00,0xccffcccc00ff0000,0xffffffff00f00000,0xff0ff0f0ff0ff0f0,0xa000a000aa00aa,0xcfcfcccccfcf0000,0x3fff33ff00000000,0xc000cc00ff00ff00],[0xff3fff33ff00ff00,0xf0f0f00ffffff00,0xf0fff0f000ff0000,0xccccccccfcccfccc,0xcccccccc0ccc0ccc,0xffff00000f0ff0f0,0xcccccccccccc0c0c,0xc0c0c0c0f0f0c0c0,0xffffffff00c000c0,0xc0c0c0c000000000,4244438268,0xfcfcccccfcfccccc,0xcccccccccccc,0xcccc0000cccccccc,0xfcfcfcfc0c0c0c0c,821047536],[0xfffffffff0c0f0c0,4291624908,0xcc000000cc0000,0xfffffffff0f0c0c0,4042309824,0xff00ffccff00ffcc,0xf0000000f0000,0xf3f3f3f3f0f0f0f0,0xcccc0000ffff0000,0xffffffff0fff0000,0xf0000000f00000,0xffffffffccccc0c0,0xfff0fff0ff00ff00,0xff0000ffff0000,0xc0c0cccc00000000,0xcccccccc0c0c0000],[0xcccccccccc00cc00,0xffff00000fff0000,61680,0xffffffffff000000,0xcc00cc00cccccc00,0xf0f03f3fc0c00c0c,0xc080cc88ffaaffaa,0xc0c0c0c0c0c0ccc8,0x3f3fffff002a00aa,0xc0c0ccccccc4cccc,0xc0c0cccc0080cccc,0x3fbf33bb00aa00aa,0x3f3f3fff2a2a2aaa,0xf0fffff2a2aaaaa,0x3fff33ff2aaa22aa,0xc0ffccff80aa88aa],[0x3f003300bfaabbaa,0xff00ff00ff2affaa,0x30303f3f00000c0c,0xfffff0f00c0cc0c0,0xffffffffeaaaeeaa,0x3f2affaa3f2affaa,0xa000a0ffaaffaa,0xffff00000f5f0000,0xffff0000f0f50000,0xf0f0f0f0fffaf0f0,0xf0f0f0f00050f0f0,0xf0f0f0f0f0f0fffa,0xf0f0f0f0f0f00050,0xf0f0000000a00000,0xf0fffff000a00aa,0xfffff0f000aa00a0],[0xffff0f0f00aa000a,0xf0f0000000a0000,0xf0f0ffff00a000aa,0xf0f0000ff5f0000,0xf0f00000fff50000,0xfffff0f0f0faf0f0,0xf0f0f050f0f0,0xf0f0fffff0f0f0fa,0xf0f00000f0f0f050,0xfafffff00aa00aa,0xff000f00ffaa0f0a,0xfff0f0f0fffaf0f0,0xf0f0f00050f0f0,0x3f3fffff0000c0c0,0xffff3f3fc0c00000,0xcfcf0f0fc0c00000],[707439274,0xf0f0000ffffc0c0,0xf0f0c0c0ffffc0c0,0xf0fcfcf0000c0c0,0xf0fffff0000c0c0,0xffff3333c0c00000,0xffff0000c0c0c0c0,0xf0f0000cfcfc0c0,0x3f3f3f3f0c0c0000,0xffffffffc0c0c000,0xc0c0c0c0ffffffc0,0xc0c0c0c0c0ffc0c0,0xffc0c0c0ffffc0c0,0x3f003f003f3f3f00,0xffff33330c0c0000,0xf3f3f3f30000c0c0],[0xc0c0c0cffffff0c,0xf300f300f3f3f300,0xcfcf0000fffff0f0,0x30f030f0ffff30f0,0xffff0000fcf00000,0xffff0000cf0f0000,0xf0f0f0f0f0f0c00,0xf0f0f0f0f3fff0f0,0x33ff33ff30f00000,0xcc00cc00fffffcf0,0x33ff33ff000030f0,0xcc00cc00cf0fcc00,0xffffcc00cf0fcc00,0xf0c0f0c0fffff0c0,0x3f0f3f0f3f0f0000,0xc0f0c0f0ffffc0f0],[0xffff33003f0f3300,0x3f0f3f0f3f0f3300,0xc0f0c0f0ccffc0f0,0x3333ffff003000f0,0xffff333300f00030,0xffccff00f0ccfc,0xcfcfcf000f0f0f00,0xf0f00000c0c0000,0x3f3f33330c0c0000,0xfffff0f0cfcfc0c0,0xffff0000fcfcf0f0,0xf0f0f0f3f3f0000,0xf0f0f0f0ffffc0c0,0xf3f3ffffc0c0cccc,0xffffffff0ff00ff0,0xfff0fff00f00000],[0xfff0fff000000f0,0xfffff000ff0ff000,0xccc0ccc0ffffccc0,0x333f333300000000,0xcc0ccc0cffffcc0c,0xfffff0f0ff0f0000,0xf0f0f0f00f000f0,0xfffff0f0ff0ff000,0xcffccff0c0ccccc,0xffffffffccc0cc00,0xff33ff3fff00ff00,0xccffc0ffccccc0c0,0xffffffffcc00cc0c,0xccff0cffcccc0c0c,0xffffffff00c000cc,0xffffffff3f003300],[0x3f3f33333f003300,0xc000cc00c0c0cccc,0xf0f0000ffffff00,0xc0f0ccffc0c0cccc,0xff0fff0ffff0fff0,0xf000f00f000f0,0x333333ff303030f0,0x33ff333330f03030,0xcccccccc3c3c3c3c,0xffff0000cfcfc0c0,0xff00ff000ff00ff0,0xffff0000ff0ff000,0xffff0000ff0fff00,0xcccccccc0ccc0c0c,0xf0f0f0fff0fff00,0xf0f0f0f000ff00f0],[4037079200,252317450,0xffff00aa00aa00aa,0xaaffff00aa00aa,0xf0fff0ffa0aaa0aa,0xffffff00aaaaaa,0xffff00ffaaaa00aa,0xff000000ffaa,0xff000000ffaaaaaa,0xff00aaaaffaa,0xffffffffffc0ffc0,4290838464,0x3f3fffff00000000,1061093376,0xffffffff3f3f0000,0x3f3f0000ffff0000],[0xffff0000c0c0,0xc0c0c0c0c0c0,0xc0c0ffffc0c0c0c0,0xc0c00000c0c0c0c0,0xc0cfcfc0c0cfcfc,0xfffffffffcfc0000,0xfcfcfcfcfcfc0000,0xfcfcfcfc0000fcfc,0xffffffffff0cff0c,4279041804,0xffffffff000c000c,0xfffffffff3f30000,0xff00ff000c000c,0xffff00000c0c,0xf3f3f300f3f3f300,0xffff0c0c0c0c0c0c],[0xf3f3f3f3f3f30000,0xc0cffff0c0c0c0c,4243651824,0xffffffff33ff0000,0xfffffffffcf0fcf0,0xfcf0cc00fcf0cc00,0xcc00cc00fcf0fcf0,4039176384,0xffffffff0f0c0f0c,0xf0cffcc0f0cffcc,0xf0c0ffccf0c0ffcc,0xffccffccf0c0f0c0,0xffccffcc0f0c0f0c,0xffccffccffcc0000,0xffccffcc0000ffcc,0xf030f0f0f030f0f0],[4092654576,0xffffc0f0ffffc0f0,0x3f0f00003f0f0000,3237003504,0xffffffffccff0000,0xccffccffc0f0c0f0,0x33003300f3f0f3f0,4244435184,0xffffffff3030f0f0,808513776,0xf0c0f000f0c0f000,4291624704,0x3330fff03330fff0,0xccfc00f0ccfc00f0,0xfcfcf0f0cccc0000,0xcfcf0f0fcccc0000],[0xffffccccf0f0c0c0,4042325244,0xfffffffff0f03030,4042272816,4278255564,4092850416,0xffffffffc0c0f0f0,3233870064,0xccccffffc0c0f0f0,0x33330000f3f3f0f0,0xffff3030fffff0f0,0xcfcf00000f0f0000,0xc0c0f0f00000f0f0,0x33303330fff0fff0,0xccfcccfc00f000f0,0xfcfcccccf0f00000],[0x33333030fffff0f0,0xccccfcfc0000f0f0,0xf0f0000cfcf0000,0xf000f000f0c0f0c0,0xf0f0c0c0f0f0,3435187392,3423390732,202165452,3435970752,3435924492,3435973632,3422604492,0xffffc0c0fffff0f0,0x3f3f00000f0f0000,0x3030f0f00000f0f0,0xf3f33333f0f00000],[0xccccc0c0fffff0f0,0x3333f3f30000f0f0,0xf00fff00f00fff0,0xf000f00fff0fff0,0xccccc000ccccc,0xfffffffffff00000,0xffffffff000f0000,0xccccccccccc0ccc0,0xcccccccc000c000c,0xffff0000fffffff0,0xffff0000000f0000,0xfff0fff0fff0,0xfff0fff0fff00000,0xfff0fff00000fff0,0xfff00000fff0fff0,0xcc0ccccccc0ccccc],[0xffffffffff0f0000,0xcccccccc00c000c0,0xffff000000f00000,0xcccccccccc0ccc0c,0xf000f0fff0fff0,0xffff00f000f000f0,0xf000f0ffff00f0,0xfffffffff0ff0000,0xf0fff0fff0ff0000,0xf000f00ffff0f00,0xf3f3333300000000,0xccc0cc00ccc0cc00,4293984000,0xccccccccc0c00000,0xcccccccc0c0ccccc,0xfff0ff00f0f00000],[0xf0ff00fff0f00000,0x33333f3f00000000,0xff00f0f0ff00f0f0,0xffffffff00ff00f0,0xff00f0fffff0f0,0xcccccccc00000c0c,0xcc00ccc0cc00ccc0,4278255600,0xcccccccc0000c0c0,0xff00fff00000f0f0,0xcfcfcccc00000000,0xffc0ffccffc0ffcc,0xc0c0000cccccccc,0xf0f0ff00f0f0ff00,0xfff00ff0f0f0000,0xff0fff00ffffff00],[0xffffff00f0f0f0,0xffffff00f0f0f000,0xffff00fff0f000f0,0xff00fffff000f0f0,0xcccc0c0ccccc,0xffff0000ffff3030,0xffff0000fffff000,0xcc00cc00ccc0ccc0,0xffff0000ff0f0000,0xccccccccccccfcfc,0xff000000fff0f0f0,15790320,4042321920,0xffffff000f0f0f00,0xff00f0f0fff0,4042260720],[0xff0000f0fff0f0,4026593520,0xc0c00000cccc0000,0xc0c00000cccc,0xffafffafffaaffaa,0xc0ccccc0000cccc,0xf0f0f000ffffff00,0xfff0f0f00ff0000,4293980400,0xffffffff00f0f0f0,0xc0c0ccc0c0c0ccc,0xfffffffff0f0f000,0xffffffff0f0f0f00,0xcccccccc000000cc,4042326000,0xfffffffff0f000f0],[4043305200,0xfffffffff000f0f0,0xcccccccc00cc0000,0xf0f0f0f000f0000,0xcccccccccc00cccc,0xf0f0f0f0f000f0f0,0xffff00f0fffff0f0,0xff0f00000f0f0000,0xf000f0f00000f0f0,0x3030303030f030f0,0xf0f00000fff0000,0xf0f000f0f0f0,0xfffff0f0ffff00f0,0xf0f0000ff0f0000,0xcc000000cccc0000,0xcc000000cccc],[0xc0ccc0ccc0c0c0c0,0xccc0ccc0c0c0c0c,0xfffff000fffff0f0,0xfff00000f0f0000,0xcccccc0000cccc,0xf0f0f00000f0f0,0xccccc0c0c0c0c0c0,0xcccc0c0c0c0c0c0c,0x303030303030f0f0,0xc0c0c0c0c0ccccc,0x30303030f0f03030,0xc0c0ccccc0c0c0c0,0xc0ccccc0c0c0c0c,0xc000c000c000c,13369548,0xffffffff33330000],[0xffccffccff00ff00,0xf0f0f0f0fcfcfcfc,0xff00ff00ffccffcc,52428,0xffff000033330000,0xfff00000fff0,0xfff0fff000000000,0xfffffffffff0fff0,0xf00ff000f00ff00,0xffffffff0000ff00,0xff00ffff00000000,0xfff0fff0f0f0f0f0,0xf0f0f0f0f000f00,0xffff0000ff000000,0xffffff00ff00ff00,0xff00ffffff00ff00]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := decS stop_W 1 [134720884]
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[214]]
def stop_d_4 : List (List Nat) := decS stop_W 17 [0x37b694958a076495,0x364954238cd49529,0x5e2d236949590d5a,0x7d36495ab4223d49,0x80bc7583d8076510,0xd2359a2903e0e51a,0x84d58af90765807a,0x554c05f1d651f936,0x5510c8e7554c0bc7,1080023]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decH stop_P_4 1 [0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 17 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[210,205,206,214,215,217,218,221,222,225,228]]
def stop_d_5_0 : List (List Nat) := decS stop_W 250 [0x1190766142cb7496,0xc94968a40274968a,0x614190c00d361076,0x23f2d49603766949,0x6949640da3749640,0x8ad4237b49603699,0x37b696129437b496,0x61437b8949612919,0x7b694960a4237b49,0x7b614192f0e36423,0x19252d3a61419da3,0x9496142348d49614,0x42db7a49629237a6,0x34961419252d3961,0x1427a3949614252d,0x39ad66237a669496,0x9648c237a4961192,0x19201e364da237a4,0x94961419238cd614,0x42394b49629234b6,0xb94964da234b4961,0x1436cb94961470d3,0x2364961424acb496,0x496140c23aad68a0,0x25a36949614239cd,0x366425a3c1d49629,0x425a349690d1195a,0x49615a368949690d,0x4e2d234961425a39,0x9496119e2d236961,0x642317d49525a366,0x23cb4961c423cb49,0xcb6423cb694960a4,0x5dfc234961419da3,0x4962923b9694964f,0x317db949614239b9,0x94d6102371d49642,0x423acd496142306d,0x3496290f3d234961,0x8d0236949640bad2,0xad49690d02364965,0x6140c25b4964023c,0x4d39496140c23949,0xd6140239bcd61420,0x923d496ab1419223,0x614239ccd4961423,0x239d8e6ab4023949,0xd64023962d496140,0x2368d496140c23bc,0xd496140c2306d614,0x1050d36496023610,0x7d3651236a4d496,0x4961402e8e496119,0x4207d3496140281d,0x23f8e6ea2a402761,0x2362a1076c96140,0x69a2a023669a2a29,0xa4023962a102371d,0x3962a40cc23962b2,0x239dcd62a1dad02,0x3662a140209e62a1,0xa140219e62a1050d,0x81d614ecd278d362,0x68a10767962a1402,0x11e239610714d679,0xe61033d239796140,0xa4027fa614023929,0xd0236b4d840276e,0x88d64c8037664c82,0x103788d66120d023,0x82902368102321e6,0x31e612902388d64c,0x768103798d681023,0x6810db76683d8402,0x688a107669a80376,0x76fac9681000d7c9,0x9807668140bc7610,0x396d9840e0d761ad,0x840cc3976814000d,0x91d7668103ead66,0x2339e68109c76681,0x699684041e236140,0x368103684d69a803,0xb840239627d82902,0x9c4d61402dbc4d63,0x62b4023c4d614023,0x216ddb68402351e,0x3d36140216d39614,0xa829093d36812909,0x3fa69a82903fad69,0x9a8061e2369a2902,0x281d69a4023e0e6,0x969a837d02369a84,0x1a80bc2368140aa3,0xa3d4d6140aa349e6,0x614023926d61a80a,0x71e02362b402326d,0x7d36102371dfa681,0x683d802366812904,0x23959e6a8d840239,0xca6140269e396140,0x57d80236614239fa,0x281dfa6810360bd6,0x6c968a4f90276140,0xa61f9376ba61f907,0xf92384d61f93699b,0x52d363b4f9236614,0x14081e21bd614f92,0x923b0d68af902366,0xd614e2df9236129f,0x129f92361f902371,0x361294f9c0d3621d,0xd4f9236129a3df92,0x39614f9232bd61b8,0x9023962d6ab4f902,0xd36514f9239ca64f,0x621d1f923661f950,0xd4f923514f923e4d,0xd09614f90281d6f4,0x40730d0966a402f1,0x760958a10760966a,0x968a40705d0968a0,0x7c8d09610714d60,0x69096140bc709614,0xd9402f2d096d9076,0xdb36d6103684d096,0x9614023936d61402,0x305d60968a025b60,0xe61033d2390968a0,0x246d09614023979,0x6ab403905d096ab4,0xd2756ab24d023909,0x6ea40234d56ea4b3,0xd0355c615d10756,0x5664c4025f1d64c2,0xd4c20d0236d94c07,0x1e66d8d4c03766d8,0x1080d5f1d6610759,0x29023610bc780d56,0x564c489e235d8d4c,0x7598d6120db3d593,0x66105b7598d6d910,0x1a1e0756683d1075,0xbbfcd610bc7502d6,0x610595f1dbb61075,0xd756c961075bbc8d,0xd7561075b1e661b3,0x62b8a075668a1000,0x1e1075668a0cc756,0xa07566100dd7566c,0x14d68a07560b6e98,0x107563bd61000d75,0x9075661034d56c96,0x589610bc597562cd,90278704313338823]
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 17) (nx := stop_x_4) (decH stop_P_5 102 [0x14423f90f331cc0f,0x28d0f8d0f0cc0f44,0xfbd0f52666065553,0xcd0f2f90fbd0fbd0,0x101cd0fcd0ff90f0,0xffc0fcc0f881077,0x90970e0f8fd0f2fd,0xd0f012e0f2e0f00,0xd0f0901010202009,0x3e0f12e0f0a10f03,0xf3e0f4d0f3e0f19,0x76e0f5e0f021915d,72340174399299087]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := decS stop_W 27 [0x4bd756140bc599e6,0x6961a10bc75610bc,0x6ab40cc75610bc75,0x3b402396f4d10756,0x56137d093d35667d,0xdd239568a0cc239,0x23568a1056d56610,0x62c25d023562c0bc,0xbc2356125d029c5,0x9c5610bc2a1d564c,0x6140d1e395610bc2,0xe02356144d23571d,0x5610235d571d61a9,0x33d23956107ad23,0x96033d239562d6ab,0x223d56b9ea8d4023,0x124d0aa3956e9ab4]
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 17) (nx := stop_x_4) (decH stop_P_5 10 [0xe0f1901018195d0f,450800]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 277 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[205,210,159,206,204,161,37,209,26,166,167,44,186,162,208,177],[175,163,191,160,182,195,158,201,178,185,157,169,170,171,174,331],[337,340,341,364,414,460,214,215,217,219,222,225,165,168,233,235],[238,244,253,255,257,260,261,268,299,301,314,319,328,332,333,335],[338,342,343,346,348,188,370,382,383,190,384,386,390,408,39,409],[428,429,431,196,453,455,456,461,468]]
def stop_d_6_0 : List (List Nat) := decS stop_W 250 [0x799497ea14190277,0x49714192cb761402,0x2345d4961423745d,0x9023614023c9e614,0x71402380d4974c41,0x237e1e714023bb49,0x966a402374971419,0xa141902776a40234,0x7c9497119076c968,0x971419376b971402,0x593749714237b94,0xd36714190c237714,0x4190c37671419000,0x3766971403764971,0x7141923772d71190,0x37694970a4023749,0x771419023f2d7402,0xd239949714190da3,0x9714c3d2349614c3,0x2d234971402366d4,0x7142399b94971401,0x6994971405939949,0x7119036996971403,0x23e8d74023996949,0xf1e419237b714190,0x7b71419202e37b71,0x927b3a68ad141923,0xb6129419237b7141,0x1937b89612941937,0x37b71419237b6714,0x14237b4960a14192,0x7b6971a1419237b7,0x41927a63a7141923,0x48d61425937a4971,0x294237a497141923,0x7a612919237a6971,0x237a8949714192db,0xd361419252d36714,0x1927a39671419252,0x6497141927a39614,0xa119237a6714237a,0x1dd6119237a66971,0xa4237a496141923,0x237a7148c19237a7,0x4237a69496148b19,0x7a40d71419239ad6,0x419da237a7141923,0xb4971425934b4971,0x19234b6971294234,0xb614234b89497129,0x2364b49714192394,0x4961a1192364b714,0x4192dc4b60a4234b,0xd4b74234b694961,0x41929c4b61419234,0x3b961419da234b71,0x70d23497141970d,0xc497141936cb9614,0xa129190237140236,0x4acb69a119023679,0x14234ab949714192,0xa64971290234a497,0x1419023f8d710234,0x234970a40234a497,0x402d1d349714082d,0x234968a119023671,0x71423b9c94978a40,0x3aadb9610236c949,0x7c714023aad67142,0x192cb3a614190c23,0xcd6142595a349714,0x9425a34971419239,0xd71291925a369712,0x925a37141925a3c1,0x1195a3689690d141,0x5a3961425a389497,0x71419e2d23614192,0xa36a972b141925a3,0x71425a3649714195,0x2317d611925a3669,0x370a425a34961419,0xa369496148b1925a,0x4971419232dd6425,0xfc0234971455d023,0x23cb71c402349614,0xc141923cb71419fc,0x3cb71423cbb94971,0x1923cb67b4d14192,0x4960a141923cb714,0x41923cb6971423cb,0x237177d423b94971,0x23b94971419f5dfc,0xe61c423b949614fc,0xd23b94961423b9d9,0x97142593b94974f5,0x1b3b971419e2d23b,0x29423b9497129419,0x4971291923b96971,0x19239b961423b989,0xdb9614236b949714,0x54d1923b96142306,0xb949611923acb961,0x4192317db970a423,0x3b9614192b1db961,0x4235cb949614212e,0x69496422d23b9496,0x61423b922e6423b9,0x9da3b96141932e23,0xb971419fb3b96141,0x2e23b961419233dd,0x9714023f0d497144,0xc402349610259364,0x9349711902371d62,0x402331d497129025,0x3ac7129402306d71,0x1902387d71291902,0x37141921b394d714,0x23ba497109d41902,0x96141923acd61290,0x94023497142394d4,0x7129190f3d237e92,0x30b49714190bad23,0x29023494dd729402,0x9496129023694971,0x4023c1d496290236,0xb497158d19023697,0xd1190236714023d,0x8949790d40234969,0xe940238949710236,0x894971419023cad7,0x14190c25b640230b,0xc2339714025b6497,0x614190c239614190,0x9023971419204d39,0x14190cc23972b141,0x6497141923923d67,0x1402339497140239,0x9ccd6141923923d6,0xb141902397141923,0x4961419023962d7a,0x4190ccc237140239,0x649714192368d671,0x14192368d6140c23,0x2349614190c21b37,0x2b1419204d37140c,0x297d614204d36497,0x740234976d614190,0x23606d7140236bcd,0xd719b0236497140,0x9050d36611902361,0x49721d1190236711,0x236494dd710236ba,0x497102364952e710,0x236694971a10236,0x36a4d60236694961,0xd60a402306d61192,0x5bd23496419023a7,0xd60a42372d4960a4,0x2372d4961419235d,0x3496148c02349714,0x5148b02349748c02,0x265d3496451d2349,0x497140292d349740,0x2310d49614023a2d,352349758723904]
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 277) (nx := stop_x_5) (decH stop_P_6 825 [0xda1a051a1431a102,0x9379543040404da0,0x198401304d904847,0x5ea8d0f20ea34040,0xfa8d0fd9fa212502,0x2ad0f504da01a950,0xb50bfa0249ad0f,0x38930dd0f3cd0f04,0x2020dd0fcd0f300b,0x51b0321b1b04d93,0x914905090fd0f151,0x2b50e0f4a0f5a954,0x2e0f3b1710f153b1,0xffd0f03e0f095105,0x14e0f3e0f2e0f0e0,0x4e0f2b16e0f55e0f,0x5a914b10197e0f10,0xb8e0f00e0f8e0f4b,0x5142a12a15b2b195,0xf019ae0f0ae0f2a,0xf493a534956b492e,0x6b49ce0f3a53a7e0,0xfde0f4a14a144a1,0xfe0f7b19de0f0ce,0x193e0f0091e9097b,0xf0910f0fe90f0f0,0x917b5b4e0f0191f,0xf102f0f50fe0f5e9,0xb04041f0f3f0f6e0,0x405f0f31048b148,0xf41304040435f0f,0x9413101038b0306f,0x7f0f7f0f216f0fa,0x8f0f0408f0f31314,0x14313130ca0f5979,0xf7f0f9f0f09f0f3,0xaf0fea02040d938f,0x402af0f89408d0f8,0x9bf0f5009faaf0f0,0xf231204041bf0f6,0xb3ef0f09bcf0f3cf,0xab212001fabef0f9,0x121bb0001fbb2121,0x1f212121201f212,0xbbb2301f201f0cb3,0x20601f092dbcb1d,0x2db9b030209601f2,72972663721107493,0xa0f040701f4701f1,0x694801f01015a9d,0xf3901f801f9f0fda,0x1fb01f23901f1a01,0xf4040320701f43b0,0x40eb301f31040b01,0xf0fd01f2104ebcb1,0x913021013d01f0c,0x9021e01f30801f4,0x20601fe01f092020,0x30901f3242030090,0x413142a01f4210eb,0x1f2121242192020,0xf303011f040f01ff,0x3691691059032011,0x3240111f111f694,0x311f590211f30593,0x1f598230311f211f,0x2893eb9b8b5b8941,0xae0f411f4ef0f193,0xf894001f19511fab,0xbb511ff01f30511,0x711f2349611f611f,0x25811f2130711fd9,0x811f06ba11f911f3,0x5f0fde0f0403911f,0x11f5a1b11f5a15a1,0x35249b11fd11f31c,0x21ff11f3532e11f,0x21fe11fd11fc11f,0x49121f32d01f201f,0x9469130811f711f1,0x4221f32321f221f6,0x3242534911f03420,0x7903121fa11f0219,0x353421f421f0321f,0x3521f0521f353535,0x383621f230b0f328,0x1f231db7b1b0b389,0x42191821621f2572,0xe93016913021942,0x83230f0f2324304,0x9402404202020092,17247248888]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 250 [0x23496140250d3497,0x740f3d234964019d,0x2349714e9e02349,0x1400ae2349714f9e,0x2349714021ae3497,0x4023ae34971402ae,0xd3497b7d40234961,0x402340d4971402e0,0x234971423a4d4961,0x71402fb3497140da,0xa2349640da236949,0xd6402fb36949740d,0x192362e614190281,0x79971419207d3614,0xa1402380d72a1402,0x27c972a14023bb72,0x72a140593772a140,0x402366d72a140376,0x972a14012d2372a1,0x2a40236ea2a40239,0x9972a140593997ea,0x14070d2372a14036,0x34a72a140236c72a,0x9a2a402369a2a402,0x34a672a1290234a7,0x2a14082d2372a102,0x36c972a1402d1d37,0x2a1455d02372a102,0x23f0d72a14fc0237,0x72a102593672a140,0x235ae72a14024ae3,0x2a1290259372a140,0x78d372a1402331d7,0x2940329d72a12940,0x372a129023ba72a1,0x40230b7e92a29402,0x72a1290236972a29,0x402372a129dad023,0x2a14023db72a16ae,0x368972a17ae40237,0xa14078d38972a102,0x8972a140329d8972,0x230b897e92a4023,0x9672a14025b672a4,0xa140233972a14023,0x4023672a14023962,0x3672b2a402362b2a,0x140238ae72a40cc2,0x3672a1409ae2372a,0xa10236ba72a19b02,0x366971a2a1023672,0x2a1dad023672a102,0xc02372a10236dcd7,0x72a148b02372a148,0xd329d72a14023aae,0x4ecd2329d7140278,0xe372a14ecd2362a1,0x40292d372a1402ba,0x372a14023a2d72a1,0x250d372a14075d2,0x72a1402e0d372a14,0xda2372a1402340d,0x372a1402fb372a14,0x23dae72a1cae402,0x72a140eae2372a14,0x277972a1402fae3,0x7974c4023796ea14,0x107679c968a14027,0x7969714000d36797,0x14023f2d79710376,0x979697140da37797,0x14023e8d79710369,0x367979a129023797,0x14023f8d7979a102,0x4d67978a10236797,0x16dd402379710231,0x2e36718c02379c97,0x72c1023679714027,0x930be72c12902379,0x7102371d79614025,0x938dd7140237dd79,0x182e402379714025,0xac797129409dd237,0x402387d797129023,0x3797109d40237971,0xbad237971290f3d2,0x7158d02379697140,0x8dd89790d1023679,0x451d237989714023,0x679714023cad7971,0x1402397971a1025b,0x797140cc2397972b,0x402397971a102396,0x614023962d797ab1,0x11e2367140297d79,0xd71409dd2367140,0x50d3679610236791,0x79721d1023679710,0x23a7d7961033d236,0x2377140281d79640,0x768ea1402778ea40,0x1402799fa78ea402,0x40376c781402cb77,0x788d74c840237781,0x120d02380d714023,0x402368103780d678,0x80d71402388d64c8,0x20d0593778129023,0x1d37781402db7781,0x81023bb02d78140d,0x2397781037602d7,0xbb781027bbc97814,0x1023bbc978105937,0x23bb781023bb8978,0x76a840273a71a810,0x402701d781402dc7,0x6d681402786d7d98,0x814070d377814028,0x34a7679a8402377,0xb2d681402792e781,0x7814082d37781407,0x8a140277810376c9,0x27fac9781076c968,0x977814027f1d7140,0xd98140767d981405,0x730d6d984027a97,0x2d61ad9840277814,0x81405973a781027c,0x5937678140763a7,0xadd71405937fa781,0x7810376897814023,0xb4023778140200d3,0xd377814000d36782,0x781405b767814000,0x2b40376781403976,0xb03767840cc37678,0x6fa7810376ba7819,0x971a810376714037,0x14023a2e78103766,0x2d377814023b2e78,0x7814037a2d781409,0x23ead7814023bdd,0xdd78140291d77814,0x14023ddd7814023c,0x740d78140e0d3778,0x7814023f2d781403,0x4029c778140236bd,0xfb3778140da37781,0xfa78c2e402368140,0xea4026b6ea402399,0x330d68ea40234a78,0x37ea4023fa68ea40,0x36c9978ea4d2e02,0x9979a84023997814,0x59399fa781034a6,0x9fa78103699ba714,0x8103699697140369,0x23e8d781402384d7,0x968140fb39978140,0x7d840236810260dc,2]
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 277) (nx := stop_x_5) (decH stop_P_6 379 [0x1f28309521f40401,0x821f40480404321,0x4020282892840402,0xf40404921f028920,0x4040404621f89a21,0xf2dd0f824089303,0x25389269236f0f1f,0x1010301691921f21,0xfb4a21f721f2169,0x4f90c00cf9c21f4,0xf4f21fe21f04fbfb,0x940c0f9f21f0e21,0x19f94031f04031f,0x31f331f3231f131f,0x4231f040131f194,0xf631f0540f04531f,0xf09731f431f19331,0xf0404831f831f831,0x4094931f03b0f631,0xb31f54b0f1c140fb,0xb0f5015b0f10c21c,0x11c01f21f0e21f15,0x131f1031f210b31f,0x4b0fd31f231fc31f,0x31c31f0453e31f73,0x1931f2d31f5631f,0xf01a041f2c02c202,0x441f341f241f6141,0x1f20341f141f541f,0xf61636641f441f24,0x41f741f641f3c741,0xa941f541f6aa41f9,0xc204c6b910203c26,0xe41f5c2125c80204,0x51f02026c316c20,0x287c7a20202027a,0x2351f06a2020202,0x28a0351f2019e41f,0xa6c08c9a28a02019,0xc29a0851f849c027,0xc409c407c27b0f48,0x902c428b0f408202,0x1fb51fac0ac951f1,303803270325]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 250 [0xd389781290260d37,0x10260d36c7810260,0xb6b727d80260d368,0x81402396b781402d,0x37b89781294037b7,0xd7814023e2e78140,0x4025937812902396,0x8973b829402373b8,0x3b84023673b84023,0x3c4d71402593c4d7,0x4023c4d897129402,0x348d714023c4d671,0x7814023f2e781402,0x252d3781402db7a,0x7a7814027a397814,0x29c7d023782b4023,0x237814edd023781,0x81402303e7814fdd,0xa0d678140593a0d7,0x781402313e781403,0x916d37812902a6d3,0x12940216d3714025,0x6d367140216d3897,0x7814020ed3714021,0x2db3c78140231ed,0x3c7814023d7d7814,0x84070d2378140239,0xa784070d2385d79a,0x40236c714070d23f,0xc78402385d6c79a8,0x10236c6781290236,0x234a7140236cfa78,0x9a812902379a8290,0x293d379a8102367,0x23669a8290236814,0x79a840293d379a80,0x23fa69a84023fad,0x3e379a8ec02369a4,0x12902395d7814022,0x3e78290234a85d78,0x234afa7810234a3,0x3e7814023f8d7129,0x1402dc4a78140234,0x3b2d687bd402368,0x14082d23fa787bd4,0x23671402d1d3fa7,0xe78140239d3788a1,0xfc023c9781402353,0x63e710236fac9781,0x818b023c97814023,0x231d78140aa5937,0x7812940aa37d9814,0x5d402378129ec023,0x897812ed40237812,0x1ec0238978140aa3,0xbc237d9814023978,0x3678140aa3678140,0x23c2da961ad9802,0x4bd371a8402aa378,0x149d40aa378140aa,0xd4d78140aa373e78,0x1a840aa368140aa3,0x359d7d98402e0d37,0x8137dec023781402,0x1d3a781ec02359d7,0x81402393a7814023,0xd8978129023b0d7,0x250d3b0d781023b,0x6d7140259326d781,0x2326d89712940232,0x7d61402326d67140,0x8105a3689781423e,0x2d0237814025a397,0xb782b4025a37814e,0xd840236b4d84023c,0x389781402383e7b4,0x4023f0dfa781fc02,0x71d6812902364d71,0x12902593fa781023,0x1dfa7142593faca7,0x12902391d7140233,0x23781290250d378,0x129423fa7821d129,0x237812940c0d37e9,0xb8d402378129a3d0,0x697129423faca781,0x290239c7129023fa,0x3db7812902fb3781,0x83d84023683d8402,0x3db6784023db93e7,0x6714023dbfa78102,0x236fa897890d1023,0xa897818b02389710,0x140232bd7e91423f,0x9ca78140c0d38978,0x14025b3971423fa8,0x2339782b4025b68,0x97840cc2339782b4,0x2b40239682b14023,0x339fa7840cc23968,0x7814023923d71402,0x402397814023946d,0x7814023969d7ab81,0x239ca78140239a9,0x3fa6140239fa6814,0x678140297d62b402,0x23610d78102343d,0xd3678102391d6781,0x781050d366810250,0x23e4d7821d10236,0xfa714236faca7814,0x1023a1d671a10236,0x2fb367810239c678,0x3e7814023a3e7810,0x8402343d7814023b,0xc3e757d84023657d,0x814028bd37814023,0x23d3e78140233ed7,0x378140230bd78140,0x4023e3e78140247d,0xfa71402e0d3fa781,0xda23fa71402340d,0x81d71402fb3fa714,0x78140281d6814023,0x23f3e781402356d,0x37714f9027997814,0x6a4f902366a4f902,0x5937714f9027c97,0xba714f90376714f9,0x3df92399714f9237,0x9714f9059399714c,0x92399ba714f90369,0x96d614f9237b614f,0x673b4f923514f923,0xf9024ed714f9237a,0x14f9024ed8971294,0xd8971294f9021bd7,0x9070d23714f9021b,0x4a714f90236c714f,0x9082d237129f9023,0x3614f902d1d3714f,0xf90236c978a4f902,0x3b0d514f923b0d61,0x71294f925a371f92,0xf923cb614f925a36,0xf923614fcf923614,0x71294f923b971c14,0x3f0d7140214e304e,0x29f902593714f902,0x31d714f92593ca71,0x29f923ba614f9023,0x3ca7e91294f92371,0xf9024e2371294f92,0x9714f9081e237129,0x9023db7129f90236,0x9714f901be23714f,0x4f9238971f902368,0x9714f92389ca7e91,0x4f90239614f90233,0x236ca71f9236ba61,5369]
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 277) (nx := stop_x_5) (decH stop_P_6 427 [0xf62192806bc060bc,0x4d51f0603b604a0,0xa24b061ff51fe51f,0x1f23a0402a4e51f0,0x61f194af51f239d5,0x19361f261f0061f1,0xc0b96361f24261f0,0xf6461fbb0f4461f3,0x761f661f561fca0,0xac4c861f6b96b00f,0x6a61f0561f961f60,0x6b61f03761f661f8,0x32082420761fb904,0xa4b9cc2046c015c0,0x4aad61f0051f262a,0x4cc602867ad61f0,0xf61f04aa0cce61f4,0x61f0b97c84f61fcc,0xf6261171f071f06b,0xfda0f02171f62071,0x1371f2dc59419041,0x19a41f0471f6371f,0xf06a571f4571fb94,0x2628a061962dc371,0x9671f626392628a6,0x62aa871f5a771f23,0x1f6f92971ff96212,0x6598c9a32a71f197,0x6971f01b71f9a659,0x404a71fb940dc9c2,0x1f0db0f471fb71f0,0x4181041c71f23c7,0xd1fcec0ecd71f34,0xd69181f10dfc0430,0x7009107090309110,0x310381f0920d7183,0x481f30590305920d,0xd1d71f81310310,0x1ec0581f3401581f,0x9130d30330d1009,0x913781f10330d090,0x3414313130301036,0xd59881f1069781f1,0x81f4059359981f00,0x481f31c81fb81fa,0x1f031881f3018959,0x1f81fe81f31041d8,0x91f131303d9091f3,0x1f10dfc359291f31,2448437305]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 250 [0x239bd61a1f902367,0x3614f92391d614f9,0xd14f923614f9250d,0x923614f92c0d3621,0x42bef9023714a3df,0xd3714f90233be71,0xf902340d714f902e,0xfb3714f90da23714,0xea1402709714f902,0x40270974c4023096,0x966a40236097d96a,0x4d0230976a40aa30,0x96140286d0966a42,0x140270971407b2d0,0xc90968a40270968a,0x714027f1d0971076,0x76097d914059709,0x60ad94027097d914,0x2769097140730d09,0x971027c2d096d940,0xd36097140200d30,0x971405b760971400,0x3766909710376ba0,0x9714023bdd09710,0xda3709714023f2d,0x97103699ba09714,0x2384d09710369969,0x9614023e8d097140,0x60d309710260dc90,0x78a4026b09612902,0x2360971402334e6,0x97140252d30973b4,0x23097129c7d0230,0x14fdd02309714edd,0x336d7140259336d7,0x402336d897129402,0x930971402336d671,0xed402309614079d5,0x30971403a0d60975,0x44e2309712902a6d,0x9714020ed3097140,0xdb3c097140231ed0,0x714023d7d0971402,0x230971402393c09,0x79a102360979a129,0x23609714023f8d09,0x978a02360968a10,0xe0230978a402305d,0x7102314d60971454,0x230971025b6c909,0x18c023c909716dd4,0xd09714023c8d097,0x40231d0971405933,0x9712940aa3097d91,0x23097d929023690,0x125d4023097129ec,0x8909712ed4023097,0xc02389097140330d,0x97d91402390971e,0x40aa36097140bc23,0x3097d90236690971,0xd40aa3097d948c02,0x7140aa3d4d097149,0xd097164e40330d09,0xda2309714074e330,0x137dec023097d940,0xed371ec02359d097,0x4026ed3671294026,0x96129023b0d0971,0xe2d0230971423e7d,0x30977ed402309614,0x2940230971484e02,0x961c402394e0971c,0x2593abd71423abdb,0x9714023abd897140,0x290230972c102360,0x97102371d0962c1,0x290230971402a4e3,0x12940c0d309721d1,0x3097129a3d023097,0x2369ca0971b8d402,0x9790d10236097290,0xd389097140232bd0,0x14025b39097140f7,0x360971a1025b6097,0x2b140239097ab402,0xd6097ab402396097,0x1023960974023962,0x6d097ab40230961a,0x1402390971402394,0xd096ab40239096ab,0x239ca0974023962,0xd097140297d09614,0x23610d0961023610,0x360971050d360960,0x4023e4d09721d102,0xd0971033d2360971,0x310d09740b4e2310,0xf4d40230964028bd,0x1d09640da23ca097,0x76aea40275714028,0x59757ea4027561d,0xb7e9ea402757ea14,0x3d275997ea402750,0x8d71075ac99614b,0x40234d5997140275,0xcb757b4d14027571,0x615d1402757e9142,0x20d0235710756f0d,0x574c4023561d74c1,0xc1037567d94c4027,0x23774c403755c74,0x4c20d02356d8d4c4,0x23521e64c037566,0xe7120d0380d55c71,0xbe4023571402354b,0xf1d714027591e715,0x780d567140280d5,0x3571406be3757d91,0x8d4c402364c12902,0x23564c40237be6d,0x3571023531e64c29,0xb3d2357120d24d02,0x20d023c4e57120d4,0x561d714023f2d571,0x561d8ed7120d0593,0xd9120d0597574023,0x598d6d9402758ed7,0x7120d0375ac71037,0x65d37571403758be,0x71409be3757120d0,0xdb756683d140275,0x75679ed10235bb71,0xb3d23502d79ed103,0x2d71a1e40275714,0x37598d67d910756,0xabe7105b75602d71,0x6a14023957140375,0x275bb7ab1402757,0xb71075bb5cc978a1,0x5975bb714025f1db,0xb7ab14023957d910,0x35bb10d78a10235b,0x4e76ad4e02356102,0x235e4e66a40235e,0xb2d76a1402586d74,0x40275aed76a14075,0x5c976a10756c976a,0x14025f1d7124d027,0x2d76a1407530d76a,0x375bbe76a10275c,0x3576a40375f4e714,0xa6a0235671cbe402,0x5f4e76a54d023561,0x424d0aa3576a4023,0x23576a40211d561,0x25f1d01d76a4dbe,0xe71407530d01d714,0x3d275c97140235eb,0x6714b3d59375714b,0x275b1e714b3d375,0x757107561d6c9714,0x1402586d705e1402,0x567140235fbe705e,0x115e4027579a1037,0x3756714023525e7,285276372367521]
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 277) (nx := stop_x_5) (decH stop_P_6 471 [73905886120315155,0x314016910301491f,0x34291f981f14191f,0xf10091a81f093091,0xf000d01095903b81,0x1402103230303591,0x1804107791f691f0,0x71f850d040d78020,0x2ec70a91f160d71d,0x13d0f60d40db91f1,0xd91f7c91f691f010,0xba7f91f791f80ba,0xbafc13d0f7107072,0x81f00a1f10d4f91f,0x1020d1010180a1f1,0x1f1a1f8620f0381f,0x12a1f4011a1f042a,0xf1581f40d8601b94,0x184a1f60d1073a1,0x91f14a1fa91f7041,0x10750dc91f43a1fb,0x10ba104d91f7350d,0x1f1014781f030d10,0xb81fa81f1981f288,0x70190d81f789c81f,0x145a1f0719271191,0x50d1397a1f16a1f4,0x1f1397a1f1e81f73,0x391f81f3979a1f8a,0x731437091f1d9391,0x391f291f136191f3,0x1491f4073075a1f3,0xfaa1f2121591f320,0xfba1f029aa1f0ba1,0x12570d270d41a041,0xea1f1531480d141f,0xd1990d241f72990d,0xb1f51b1f60b1f80,0x1b1f59919980d151,0xd0c0f1541f590d1,0xa1f1c0f2b1f01218,0xd2c0f4b1f03b1fe,0x91641f03b1f2b1f9,0x1f516b1f465b1f12,0x7b1f13c5291315b,0xf59b1f28b1f7b1f1,0xa41f10108b1f1941,0x16a5291290ab1f0a,0xf8b1f0bb1f1ab1f5,0x9b1f19b1fcb1fbb1,0xdb1f10c921231029,0x21fb1feb1f5eb1f0,0x91f691f031071073,0xf00c1f3014012077,0xc1f1c1f120c1f7b1,0x3254c2150c1f1201,4117]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := decS stop_W 250 [0x2756714027525e7,0x1b7568a1075668a1,0x78a14039d7578a40,0x4027578a1407505d,0x668a402750b7e98a,0xd756c97107514d,0x6c971000d75c9610,0x2b10756c9710c075,0x756c9710cc756c97,0x56107560bc97e910,0x1075acc9614035e7,0xbd75c9714075fcd6,0x971402753bd7140b,0x275c97140234d5c,0x71405975f1d71bed,0x940275714075f1d6,0x757d9105975672cd,0x597589d72cd94059,0x1d714075c8d6d940,0x10756897d940275c,0xd567140bc2757d9,0x6140bc7567d91400,0xad9107567140bc75,0x2da97d9107566971,0x91402cdd5710275c,0xd757d914025ddd7d,0x1407540d7d9140e0,0xd57d91402f2d57d9,0x140da757d914026b,0x53a7d9140fb757d9,0x4075ced67140200d,0x93a714000d563a71,0x402f2d53a7107566,0x37567140da753a71,0x571403757dd72c10,0x40597571451d5937,0x714059334d5715d1,0x375ac710235add69,0x6714037587d71290,0xd3569790d10375,0x35714000d3956102,0xd375697140c000d,0x567140756cbd7100,0x40cc397571a105b7,0x5610d7ab14075671,0x566103ead5661037,0x140334d5671091d7,0x9c75661033d37567,0x5ac71e1d03756710,0x45e375ac710245e3,0x235610ded75ac610,0x7140231ce570ce40,0x232ce57f4d140275,0x7140234d555e7140,0xaa5d757143ce0235,0x7140fba5d757140d,0x2354ce7140da9c75,0xd5615ce402357140,0x4041e2357ea40211,0xe23579a103569971,0x78a103569971406c,0xd56996140593508d,0x6103569910d71043,0x35608d71035684d,0x699710a1d5699614,0x402357ce71e1d035,0x3571402eed508d71,0xd129023571408ce2,0xc56140260ddc5727,0x9ce60d35710260dd,0x67b6d14023957102,0x235fed78a10256b,0xd6710265e3567129,0x1294357b710235fe,0x8971290357b697e9,0x2f0e357e914357b,0x57b7140235ace714,0xb290235697140da3,0x235673b140239573,0x73b023566971a3b0,0x8b023573b48c0235,0x573b4023540d73b4,0xb40259373b40da23,0x67d3b294023767d3,0x236767d3b4023897,0x4023675e767d3b40,0x673b2902350fd73b,0xb40239563b402395,0xfd785e3b0235673,0x4bce023573b02356,0xce73b4cce023573b,0xece23573b40235d,0xd67402db5b5d63b4,0x2395b5d6402395b5,0xce7140252d53a740,0x1423548d7140235f,0xe57129023dbd57e9,0x142db7a57140230d,0x39571402351de7e9,0x14252d357140252d,0x1e7e91427a3957e9,0x40232de571402355,0xbd567102359ad671,0x713de4023571023d,0x2358cd7140201e35,0x35714024de357140,0x12902357140dad3d,0xa7a5e1290235795e,0xd39567140a0d563,0x71a103a0d567140a,0x355de7103a0d5669,0x1403a0d540d71402,0x3a0d57140236de57,0x18d14023957140da,0x51fd714025d7d3a7,0x402395d7d7129023,0x1fd67102b5e35671,0x717de40235710235,0x239de571402358de,0x71070d2c5e357140,0x3d3569a129093d35,0xa129035fad712909,0x50b7e99a29023579,0x1061e23579a29023,0x23569a402b1d569a,0xec0293d3579a451d,0x1d569a140281d571,0xa137d023579a4021,0x5e357140235ade79,0x710e5e356612902d,0x2395678a1025b56,0x5672b8a0235678a1,0x1e10235678a0cc23,0xd3567100dd23567c,0xa103505d678a1039,0x560b7e98a0235678,0x8a140256d578a023,0x4023578a40211d56,0x9710239514d61bde,0x3563bd710cc2395c,0x357140235cde7102,0x3503da2d71402dde,0x6714022fd3957140,0x206e356710235f5e,0x356710bc25935710,0xcd929023572cd902,0x9357d91023571d72,0x90aa35697125d025,0x697d9129029c5712,0x4035ede7125d0235,0x5710bc235897125d,0xaa39567140bc239,0x9561402395fde714,0xbc24bd357140aa3,0x356971a10bc23571,0x710ee40356710bc2,0xa3566971a10aa356,0x67d9102a1d56710a,0x32d5c2d6d91029c5,0xc56148c0aa357102,0x14ec02dc57140aad,0xb0aa3571ec02dc56,328]
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 277) (nx := stop_x_5) (decH stop_P_6 406 [0xf02c1fa0d10a0d12,0xea6c1fb0d4c1f3c1,0xdc0d60d40d5c11c,0x91f05c0f2010279d,0xd9c1f2d0dc0d12a,0x1f59c1fb91fb31fb,0xf26c0f0521e41f2c,0x4c1f6c1f20b0d3c1,0x2d0dac1f120c0d21,0x380f0101010bc1f1,0x1f399380f0db1f20,0xb1fa9eb1f2bc1fac,0xc0f20ca2cae0dca3,0xec1f29fb1fc91f27,0xfc1ffc1f2ec1fe0d,0x91f051f5d0f49e0d,0xfcb1f4b1f0d1fa9d,0xd1f3d1f2d1f491d1,0xc20ba3d1fc9017a2,0xc0f29020af91f217,0x351f75170d2ca025,0x5996c0fad0f99599,0x9749f0d1f0d0498a,0x19918c0f19a59919,0xdbc1f5d1f18c599,0x1c919c50991995a,0xf025d1f107140101,0xc9ac951f1202ba1,0xb51f529129712121,0xd021bc0125020a1f,0xa94a0f1c90c910a0,0x6e0f5e0f710f3b2b,0x46d1f010121d51f,0x50a1016d1f49120d,0x4b4e97e0f0539051,0x493a16b040a2a4a9,0xf1e9161f13944a0,0x159013f0f02f0ffe,0x1461f79561f12010,0x1f5ca0f661f1ac0f,0x1f7d1f3034290186,0x37d1fb61f03529a6,0x1f8d1fc93a1f0165,0x1f18d1f3c1fc919d,0xf16c1f9d1fb0d04c,0xd0d0c0d104a1fad1,0xd1f12121015ad1f1,0xfe0d2ac1f028d1f9,0x92cd1f1cabd1fbd1,0xdd1fdd1f1cd1f212,0xfbc0f1aa49ec1f29,0x2d1fd61fed1f01d1,0xd1f13d1f0e1ffd1f,17702703]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := decS stop_W 173 [0x540d711eeec02357,0x140daaa357140aa3,0xaa356974c40aa356,0x40aa395d4d7149d0,0x6971a10aa35d4d71,0xd0aa35710aa35d4d,0x6140aa352ee7143f,0x3eeaa357140aa9c5,0x57140a1d530d6140,0x281d571ec02e0d3,0x7d9140256d57d914,0x1e35671402395ced,0x714039c5d567140d,0x5689712944d25935,0x1444d23956144d23,0xd39567142dbd5d56,0x7142d5d3956142d5,0x3541d72c023541d6,0x23541d71d72c2902,0xfd7102db541d6710,0x4ee2395714023954,0x710235b0dc1d7140,0x35e7d7c6d1402395,0x1402356ee75ee142,0x57ee712902ebd357,0x90d105a356714023,0xa3957e915a356897,0x914e2d2357e91425,0xa3571e2d0235697e,0x2352dd67e92b425,0x2357102ebd35671,0x7140239ee5718ee4,0x3cb5714025fd5aee,0x4023bee57e9b4d42,0x2357140da3cb571,0x7126e0235616e129,0x235e7d71cee40235,0xe71c140239571c14,0xe4023571c40235de,0x35715d10235671ee,0x235fee715d12902,0x23560fe40235614,0x7e91023571d7171e,0x935d571023571d0b,0x1fe2331d57129025,0xdba714022fe35714,0x9d0235ba71023587,0x356f4d1290235710,0x3fe402356129047d,0x56971290c0d35697,0xe1d235ca71b8d023,0x67158d0239c57129,0x24fe35783d10235,0x89710235d5689714,0x95cbd71451d2336e,0x1a1025b395714023,0xe35671025ba1d567,0x1025b5610d710246,0xc23571025b46e567,0x71aab023567ab40c,0x9546d71033d23395,0x40c2395ca7140c23,0x39571402395fbd71,0x239562d7ab2b402,0x57ab40cc239572b4,0x23956719b0cc239,0x740239556e67a8d4,0x66e5671aab023956,0xa0239562d6714239,0x3957102395610d71,0x2395e4d7146fd02,0x39571033d2395614,0x40237fd571476e23,0x3956a8d140239571,0x40239556e6a8d402,0x23d57ab140223d57,0xe14023957e914239,0x6d76fe140239575f,0x40aa3957ab140254,0x7ab14039505d7ab1,0x3950b7e9ab402395,0xb124d023957ab402,0x956ab102395c2d7a,0x423966e561476e23,0xfe7e940239562d71,0x27fd395714023957,0xfe5614027fd56140,0x40cc235fbd714028,0xd23572b0235610d7,0x102359fe672b1033,0x86e670cc235610d7,0x71096e2356710235,0x102356757d102356,0xd6126e050d356f4d,0x10235e4d7103560b,0xca710235e4d6971a,0xd2356ca712356a4d,0x35661402afe561e1,0xbfe0235a7d71007d,0xfe740235a7dcfe74,0x40235efe7140235d,0xe56143fd0299d571,0x4000f023571402ff,0x235714a9d02dc571,0x9d02dc56153da9d0,0xe57148b02a6e571a,0x100f2356148b02b6,0x35614200f0235714,0x18b02d6e561c6e02,0x23571c6e8b02357,0x1402400f5614300f,0xd357e9140281d57,0x40235500f7140dac,0x1d571402600f3571,0x2a5d56d57ab14028,0x57140da3e6e57140,5383032787]
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 277) (nx := stop_x_5) (decH stop_P_6 234 [0x107901f61f014790,0xe1f0121229212020,0x3932e1f2e1f1e1f1,0x21539495795450a5,0x12ab50212792e1f1,0x10da0f15320212cb,0xd02312913159a01f,0x12121dc7943e1f70,0x1471f5104e1f4e1f,0xab1f571f5e1f145,0xf0d1213212124e1f,0x232f0d1323232515,0x797e1f0156e1f079,0xf6e1f55a1fd31f23,0x8e1f5121671f07e1,0xa9e1f391b11f5391,0x217a1f3239e1f395,0x1f12298a1f49ae1f,0x973229ae1f9a1f9e,0x9321539539539324,0x71f0379235313933,0x91291315955d1f1a,0x93528c0f51b71f52,0x79479316721f3133,1385304596]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1423 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[205,210,159,204,206,161,175,26,162,167,37,44,177,166,209,132],[160,131,127,23,191,186,199,125,201,129,146,208,39,81,126,158],[163,38,113,195,179,190,123,143,178,180,119,124,137,196,202,85],[86,87,96,117,130,84,95,102,189,106,185,144,1149,142,97,104],[103,107,111,140,92,101,11,112,110,182,136,88,89,99,108,121],[632,662,1240,215,83,91,94,382,15,485,509,116,617,626,774,834],[862,910,1087,1118,1124,1170,1392,1446,1493,1546,214,216,82,218,221,227],[229,236,244,249,264,90,268,276,277,288,292,324,327,332,334,9],[359,361,100,388,395,408,10,435,486,491,12,517,115,527,547,563],[566,568,571,581,589,614,615,616,618,619,628,629,639,645,647,649],[651,654,655,656,657,658,660,661,665,670,671,674,675,677,678,679],[684,686,691,704,706,708,712,714,719,760,803,817,825,128,840,842],[849,858,944,950,958,977,979,984,987,989,990,991,992,993,997,998],[999,211,1003,1004,1007,1008,1038,1045,1054,1065,1075,1083,1114,1115,1116,1122],[1160,1169,1175,1228,1229,1245,1250,1251,1253,1258,1264,1267,1273,1281,1282,1285],[141,1428,1437,153,1449,1460,149,1489,1502,154]]
def stop_d_7_0 : List (List Nat) := decS stop_W 121 [0x3745d71419027997,0x714192345d614192,0x23bb7141902380d,0x76a1419023781419,0x2301d76a1419023,0xa71419027c971419,0x19237b9714190273,0x3768141905937714,0x8141903767141902,0x2374970a14190237,0x9714190237698140,0xc3d2361419c3d239,0x7141902366d71419,0x239981419012d23,0xea14190237ea1419,0x99b971419023d6d7,0x4190593997141923,0x9949714190369971,0x4190239969814023,0x27a3a61419237b61,0x7141925937a71419,0x37a897129419237a,0x71419237a6714192,0x37aa970a1419237a,0xa714237a49614192,0x237a6971a1419237,0x7141925934b71419,0x34b897129419234b,0x714192364b714192,0x34ba970a1419234b,0xb714234b49614192,0x234b6971a1419234,0x71419070d2371419,0x90234a814190236c,0x79a141902379a141,0x34ab97141902395d,0x129190234a714192,0x234a81190234a67,0x140234a4970a1419,0xd1d371419082d237,0x8a14190237141902,0x36c97141923b9c97,0x714023c949711902,0x2303d7141900cd23,0xd714023aad614190,0x237cb971419023b9,0x714190237c681419,0x2363a8141923b93a,0x14192595a3714190,0xa389712941925a37,0x141925a367141925,0xa3a970a141925a37,0x71425a3496141925,0x5a36971a141925a3,0x714eb02349714192,0x2363d71455d19023,0x71419fc023714190,0x9023b981c1419023,0x714023b949712941,0x923cb6141923cbb9,0x7177d41923b97141,0x923b971419fc23b9,0x419f5d23b971c141,0x3b9714192593b971,0x1923b98971294192,0x3b971419236b9714,0x141923b97141921b,0xb97141923b9a970a,0x423b94961419235c,0xb971422d1923b971,0x923b96971a141923,0x7141923b913d7141,0x2593671419023f0d,0xd72c141902371190,0x9025937141902364,0xd714025934971291,0x9021b38141902331,0x29419023a9812941,0x94d612919023ba71,0x1294190238141923,5229384712632553]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1621 [0xd10a0d2102612d20,0x3532d41050f1022,0x99d0f32d054a14a1,0x451394a391394a3,0xf439653042d3903,0x52d464504cd0f3bd,0x45453404395206a5,0x605053045ed0f45,0x30303070e0ffd0f,0x753053401e0f3393,0x2d25262e0f26a531,0x575050604e0f2106,0x1050f22d14a70510,0x4a14a1030421b0d2,0x6e0fb0d072d1b0d1,0x565d92d965cb57b5,0x88e0f5797e0fcb10,0xf5859e0f672d524,0x95862d2856b506ae,0x203082d5be0f6b55,0xa0d707ee0fde0f0,0xed0f7a52d42d9d0f,0x4e0fa0d1e0f0e0f0,0xee0fbe0f7e0f6e0f,0x1f0f5050f0f4fe0f,0x206fe0f82d47b406,0x4a394a2f0f202603,0x26a5303f0f390302,0xd9592d4250320439,0x20312d5f0f25342,0x343038b3030712d2,0x32124a3260203925,0x21025266f0f20210,0xf252850252507f0f,0xf0f0a0d707a2d8f0,0xd05f0f7a92d3f0f2,0x28f0f7f0f6f0fa0,0xd030462bf0f4af0f,0xcf0f120d4aaf0fa2,0x4a20d4a0ef0fdf0f,0x101f001f120dff0f,0x20d0401f301f201f,0x497701f601f0501f,0x9130d17b2d51ff0f,0xd10f908130d391d,8823589185590547,0x79a01f579c2d101f,0xd2d5b01fc2d58515,0xc0d39d01f105f950,0x1a91c0d201f10f95,0x11ff01f8e01fc0d5,0xf901bc5211f111f0,0xb2d81bc8bc301f80,0xde2d311fbc5151bc,0x611ff949401f0f2,0x915f95811f711f71,0xf049149101911f5f,0xfe01fb01f901f501,0x9601fa11f711f311,0x1ff91e2d5b11ff94,0x71f9d11f10f950c1,0x1ff2dd2d49701f05,0xf41403414d9105a1,0x9505395795795e11,0x3d5f11fd50f4517,0x1d0d1035d0d41530,0x84843948121fd0d4,0x14145034221f5404,0x7039303013d321f4,0x621f101534521f73,0xfe11f42d07313453,0xf521f321f121ff11,0x3113d57039303721,0x1f921ff90450821f,0x721f303d404041a2,0x30239179b21f4260,0xa9260db26c21f210,0xfdb14d21f6a96030,0x31ff21f307404e21,0x379b33930323600,0xb21f14131f136746,0x31f4144a4034d21f,0x514179f21f55c602,0x4604540480331f5c,0x2403431f4146031f,0x7a7075631f40531f,0xa0e21f92dc21f52d,0x1f431f331f231f07,0x3023920266a60463,0x230202626731f210,0xf7b3072e0f831f21,0x3260a31f3236931,0xf2620b31f24a2121,0x31f21262d6020931,0x31f731f7a07a707c,0x7a4e0fa31f07a08,0x177a02c31f7ab31f,0x491742f904923910,0x75240e31f56d31f0,0x31f4939149104540,0xf31f50f94904942d,0x3041f102314e31f2,0x91b2d53502430301,0x5141f2121202121d,0xd341f2241f525279,0x210641f2541f5023,0x1f120841f33d2121,0x280b41f2a41f8294,0xd41f43d33d282841,0x20f41f249202053d,0x51f2149212051f49,0x63d04943d1491011,0x41f841f341f141f0,0xf249202251f051fd,0x249121050249351,0x2251f53d23d49449,0xa451f363d3203049,0x3451f42d96403937,0x6402484836f94230,0xf93551f40348439,0x86234651f3394963,0x1f7a303393202a25,0x930303030651f355,0xf1751f5391391403,0x3910304213910851,0x1f540d4a951f3934,0x31f4a40d22d4a0a5,0xf1b51f5140d041f1,0x51f50d51f40d0c51,0x1f4034f51f24214e,0x14121410061f4875,0x130851f3161f4034,0x3234261f3031303,0xf3393493030061f3,0x302141461f320361,0x41f2661f125561f2,0xd861f73d2021279a,0xf212121032123083,0x4a42b51f241f4a61,0xf21272d032b61f12,0x1f49391014914c61,0xd49f61f40e61f2d6,0x2021202c51f30173,0x131342312071f323,0x1f04a2f41f0171f3,0x1f4920371f239227,0x3493493493490347,0xd51f951f042d3949,0x61f261f161ff51f3,0x1f231f6f0f06e0f4,0x1fa61f861f561fb3,0x571f471f0071f3c6,0x49394124040671f3,0x33935024571f771f,0x410403232021871f,0x51f34a71f14971f2,0x71f02671f383d40e,0x49020c71f239201b,0x7bd71f2126032602,0x3032f9e0d4624264,0x2636f9462f71f339,0x181f212626081f26,0xe0fd71f052d47373,0x7ae11f901f7f0f7,0x2f71f32093de0d03,0xd7a181f561f141f0,0x35cc253950642e0,0xf281fcc156792796,0xf673d581fa3d2381,0x952a52a63781f681,0x9881f2a5792a42a7,0x35397925390981f3,0xba81f3923681f279,0x90402a2592b3d407,0xd81f20c81f2dc257,3894362154]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 114 [0x236971294023497,0x1419023c1d712919,0x1902371419023db7,0x8119023689790d14,0xb898e9141902389,0x4023894971419023,0x339681419025b671,0x1419023967141902,0x9023961419023397,0x23614190c2367141,0x419204d36714190c,0x2372b1419023681,0x41902376d72b1419,0xb36814190cc23681,0x190236a981419021,0x6ba719b190236714,0x7140236497119023,0x2366971a1190236,0x2361402306d6119,0x1419023ac7154d19,0x9021b37119023ac6,0x7141902332d70a41,0x5bd2370a419023a9,0x14192372d70a1419,0x349714192372d60a,0x70a40234960a1402,0x9023dc7148c19023,0x153d419023a98141,0x237148b19023a98,0x190235ca97148b19,0x2b1d61402349a974,0x6141951d23614190,0x90265d37140212e3,0x2d3740235c496141,0x19023a2d71419029,0x10d719b402349714,0x19075d2371419023,0x23714190250d3714,0x23ba49721d14190,0x211d6e9402349614,0x1419019d23714190,0x3d23714190274d37,0x740230b49614190f,0x800f71402349700f,0x23494dd71402349,0x496140234952e714,0xa14023497422d023,0x6949614023694971,0x71b7d41902374023,0x2322e614190239fd,0x371419023a1d7140,0x2340d7141902e0d,0xc7141923a4d61419,0xda2369814190239,0x9814190da2371419,0x2fb37141902fb36,0x714190c9d2371419,0x2e0236141902d9d3,0x39972a1402377144,0x2a140234a72a1402,0xeb02372a14023c97,0x372a14023b972a14,0x129402372a140259,0x23672a140238972a,0x70a2a1402372a140,0x278d372a14023a9,0x72a1402329d72a14,0x4023ba72a19b4023,0x30b6e92a402362a1,0x71a2a1402372a402,0xdad02372a1402369,0x72a14023dcd72a14,0x380d797140279979,5631955040670722]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1506 [0x1f277a37af81fdc,0x281f7a331ff11fb,0x3d7a181f861f341f,0x307a0881f7a27a9,0x1fe81fb3da81f7a3,0x291f37a30191f09,0x3dd2d7b391feb2a6,0x7beb1b483d23deb0,0x302f90191f091feb,0x5291f323541ff97b,0x95a9d01f60356c26,0x641ff9491f6c156a,0xb691f3036591f7b3,0xd626591f26081f27,0x12c3d04791f21233,0x91fca25a904991f2,0x91f07a2960f7373a,0x691f37a030d3d7a4,0xf841f121fe01f07a,0x91fc3d2791f7aa61,0x920b91f426a827aa,0xf82042c91f42480f,0x2824111f52482d91,0xa1f0a1ff91fe91f4,0x6423a1f4242a1f51,0x211f60356a253950,0xa1f6a1858582221f,0xa1f56a6a1f5a1f64,0x62b61f6941f8a1f7,0x49a1f6a4545fa262,0x91fd91f2b91f8242,0x1f2ae0faa1f3204e,0x28e0f42ca1f424ba,0x83f31f424da1f398,0x4fa1f3923ea1f239,0xb1f2394f91f52023,0x1ff941b1f2424800,0x1ff9424020b1f30a,0x9023430c323023b4,0xd32f92043922b1ff,0x1f20aa1f31a1f0e3,0x1f2ea1f781f6044b,0x243d03602581f45b,0x7b1f6b1f4282820,0x48459b1f48b1f646,0xb1f47373ab1f4848,0xa1f0c91f92dcb1fb,0xca1f07a9a1f4a1f3,0xd3de0d01b1ffa1f3,0xf0fbe0f0e3d32302,0x31f431f321f311f8,0x1f7ae0dc61fd41fc,0xdb1f4ab1f6b1f279,0xde2d5202fb1feb1f,0x1f0c1f2421b26213,0xd047b424646404db,0xeb1f53d4f2da2d82,0x381f6d61f049fb1f,0xe61f4971c1f05b1f,0x3d4074962477b492,0x1f497496a3d4046a,0x212c1f21c1f727f6,0x3701020505f93950,0xf33924932f932f90,0xf3232f902f9323c1,0xf3905c1f39324c1,0xf3923020243902de,0xc1f30303049306c1,0x272097a37c1f0306,0xf02ee0f50d372349,0xf0092631f521f711,0x3c1f3202071f3051,0x3d8c1f24c1f39339,0x1f7c1f42424811fe,0x50621f605703238c,0x4504911f324f9010,0x39c1f464024151f6,0xa30492722c1f7630,0x973030350d39c1f7,0xf4923907492271f4,0x249202371f497ac1,0x1fac1f050dbc1f49,0x2d93902602471fbc,0x950cc1f213239230,0xc1f3932392803283,0x1fcc1f6b1f7a303d,0x230ec1f307a302dc,0x1f37b1f7b30f9496,0xc1f25302390525ec,0x5396030539a9395f,0x90d1f395398b1f56,0x533932369b1f530f,0x900d1ffc1f303393,0x93030ab1f881f303,0x39039c3db3d43904,0x9042739494543907,0x42439071d1f4923,0x1f40262473949439,0x2d1f1d1f2d1f49c8,0xa34909a91fe81f40,0x349737350d33d1f7,0x7a303c90f3490949,0x3493493d00f34d1f,0xf3736d1f5d1f0949,0x1ff81f34977a3d60,0xf38d1f7d1f0949bb,0x7a34973f0d349c90,0x1f571f073492cb1f,0xf7a303f0d047a49d,0xf30bd1f3ad1f2db1,0xd1f093f0d37a0cd1,0x1f091f30090ed1fd,0x49373737303030eb,0xd0e1ffd1f0974374,0xe0f03943941e1fe3,0xa04721fa11faf0ff,0xf7a40671f4251f07,0x23924927fb1f4191,0x494174247029d1f0,0x939506047a4771f0,0x23920267602050f,0x20ad1f21327b2302,0x1f5032023922e1f5,0x9bd1f21b32821fc1,0x5390254e1f3e1f3,0xcd1f392300c1f7b2,0x6f96040921f6767b,0x521f0ffd1f07b404,0x971f42a21fd11f02,0x1f20b03023920232,0xc61e1f47b40e1fdd,0x71f60306260ec26e,0x207ed1fec1346eca,0x492024974923920,0xf3d001d7b492c71f,0x8e1f01d9a07e1fba,8190996050993648,0x1fde1f0ce1fba04d,0xf1ffe1f01d9aee,0xf04d1f1ff3dba19a,0xba9a4f1f3f1f02f1,0xa0ba19a6f1f5f1f0,0x8e1f9a08f1f7f1fb,0x3019a09f1fba9aba,0xf1fba303baaf1f30,0xf1f0f3d33933903b,0x1d030bafe1f9e1fc,0xff1fef1f493014d1,0xba5f1f411dba002f,0xba14dba002f0102f,0x3030402f302f202f,0x2fba270f2602f24d,0xba902f4930802f70,0x3034dbaa02f0ba59,0x2fbab02f3ba03ba0,0x12f44de02fd02fc0,0x2f0112f04d121d20,0xd030ba412f312f21,0xf612f3512f034d11,0xe1f912f812f49712,0x11d9f1f6f1f0f1fa,0xf4b12fa12fc02fba,0xf12fe12fd12fc12,0xfba3009ba3022f03,0xef1f9a1034909122,0xf202f54d49222fba,0x522f422f9a54dd02,0xa54d49622fba812f,0xa054d49e02f302f9,0x930822f722fa12fb,0x2f49a22f922f304,0xd24d4399a03b12f4,0x49012f602f404944,0x22fb22f30c12fba0,0xe22fd22f094930c,0xf1f9a49d12f702f3,0x2f812f032ff22fe,0x9a4ba49ba49e12f8,0x9aba49232f132fba,0x1d249ba49f12fba,0x439149105164d501,0x1f4501432f346f3d,0x451534850fa57e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 191 [0x237976a140237798,0x140237901d76a140,0x7793a71402779c97,0x9814059377971402,0x4037679714023767,0x96980a1402377981,0x2366d7971402377,0x79814012d2379714,0x4023797ea1402399,0x971402379d6d7ea1,0x3699797140593997,0x7140239979698140,0x36c79714070d2379,0x9a140234a7981402,0x7995d79a14023797,0x1290234a79714023,0x34a79810234a6797,0x4082d237970a1402,0x37971402d1d37971,0x1023679c978a1402,0x2e360a1402379c98,0x1400cd2379714027,0x9d7971402303d797,0x40237c679814023b,0x3797140236793a81,0x237963d71455d02,0x379714fc02379714,0x94023b97981c1402,0x79714023f0d79712,0x4025937981025936,0x4d72c140237972c1,0x9389d79814023796,0x1290259379714025,0xc7980a1402593798,0x2331d79714025935,0x81294021b3798140,0xba797129402379a9,0x1294023798129023,0x9712940230b798e9,0x379c1d7129023796,0x9714023db7971402,0x367989790d140237,0x80a1402379898102,0x79898140235c7989,0x230b79898e914023,0x79814025b6797140,0x239679714023396,0x9796140233979714,0x2b14023679814023,0x7976d72b14023797,0x140cc23679814023,0x79a9814021b36798,0x19b0236797140236,0x23679710236ba797,0x3610236796971a10,0x54d0237961409dd2,0xac79614023ac7971,0x70a4021b37971023,0x379a971402332d79,0xa148c0237980a402,0x9e9d8148c0237970,0x23dc7970a140237,0x8153d402379a9814,0x23797148b02379a9,0x40235c79a97148b0,0x2b1d796140238dd6,0x7971451d23796140,0x292d3797140265d3,0xd714023a2d797140,0x5d23797140237910,0x7140250d37971407,0x11d79621d1402379,0x714019d237971402,0xd23797140274d379,0x71900f40236140f3,0x799fd71b7d402379,0x14023a1d79714023,0xd7971402e0d3797,0x140239c797140234,0x3797140da2379698,0x2fb379698140da2,0xf61402fb379714,0x40c9d2379714023a,0x79981402d9d37971,0x8814027997814023,0x3745d88141cd0237,0x814023780d881402,0x40237881402380d7,0x814023702d88120d,0x23bb78140237bb8,0x2376a81402378814,0x14023701d86a8140,0x2d27781402301d78,0x78140234a788140d,0x237c988173d4027,0x277814027c97814,0x788140273a7d9814,0x40237b98814eb023,0x9377814025937881,0x8812940237881405,0x4023768814023789,0x4023788140376781,0x788140237a980a81,0x40237ba8819b4023,0x2378140237fa781,0x781402376981a814,0xd0239988140afd23,0x781402366d7814c3,0x4023998814012d23,0x378ea40239978ea1,0x78ea402368ea1402,0x9d23997814023d6d,0x98814026b997840f,0x2399b988140234a9,0x9781405939978140,0x402399a988140369,0xfa781402399ba881,0x4023996981402399,0x60d37810ad023681,0x97810260d3681402,0x25936b8814026bc,0x98812940236b8814,0x236b688140236b8,0x7b781402cd237814,0x81402396d7814023,998507062]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1542 [0x9345030ab3710101,0x1f2532f51fa13505,0x19a51074d51518e,0x9515019e1f510501,0xe1f596b15179051d,0xd5874d50158732fa,0x32f101932f401084,0x346fa104d84d41ba,0x1f5340b1d9ce1f40,0x3064dee1f3064dde,0xfe1f201350593430,0x851b0f1f59205151,0x10b14c32f94d5015,0x179411f1f2194d03,0x30a95612f1f61030,0x4f1f303f1f46a910,0xb3103e32fd32f0,0xf515f1f510134103,0x6051406f1f404d32,0x2154f32f3103e32f,0x103040651fa17f1f,0x11b03041d918f1f2,0x1042f1b0532f60d3,0x1042f4142f1030b3,0xf374d1051819f1f2,0x5149059342f01242,0x945100951049442f,0x94442f0450545100,0xf1f450141041b100,0xf1f463454049346a,0x401039303414058b,0x351cf1f21812153,0xa4da4d61b11d4151,0x43031a4d642f0930,0x2f213742f134103,0x141642f842f1b610,0x2f1d91a42f942f0b,0x351102f510b64b4,0x42fb4dc42f597951,0x2a51402f2af42f1e,0xf0402a059224d04,0x52f579602f5927,0xb1b252f2a1152f59,0xb300b09047c702fe,0x351a02f5590b0931,0x352f1b09351a9510,0x2f6842f0b11b3031,0xb42f50b1c02f2135,0x552f5a91452f942f,0x121d0652f1244d04,0xbfa8112f41a9012f,0x10752f40b4800940,0x52f458212f415158,0x51a52f41415952f8,0xafa818560351312f,0x52fb52f56412ffa6,0x4545450b10b1456c,0x1b404852f09512f5,0x431b300b09612f31,0x2f340bd52f090403,0x1b43952f0712f4e5,0x2f41bf42f10f52f4,0xf41845a12f4101e4,0x4162f1460b12f062,0x2f8cc12f2545262f,0x151b362f05a52f75,0x1bd12f41b4141404,0xfc42f14994d84d04,91497273602907986,0x1201b4d40494b4d1,0x5020505601462f0b,0xb10342f410022f43,0x4096056009430340,0x414051410122f415,0xf0490b462f491303,0xb51049452f0ba42,0xb1049552f0b4049,0x4106722f3900b05,0x398822f39311b403,0x93010b103580301b,0x5922f3903062f1b3,0x3056a22f3953054,0xb31262f53162f415,0x4540404945103950,0x410b104940451049,0x54040494ba40052f,0x601044945104914,0x41061b22f210105,0x1fcc22f2fc311b03,0x301b04562f50b00b,0x1b41091060600950,0xba32f9cd22f29c4,0xb03050403409101,0x301561e22f6141b4,0x1b050491b0493460,0xdd4d2c4d0501b049,0xf4d030131d2020e4,0xf70c62f05d232d03,0x192f62f19e62fd62,0x3919019072f319db,0x92e62f141d172f19,0x5d15d196b0372f21,0x6b070d772f672f22,0x90a72f972f672f19,0xb72f1903190206a1,0xe72f0304d72fc72f,0x3ab3231903030102,0x923009082f0335d0,0x102282f182f73091,0x5d382f219da2da19,0x5d682f245d0482f0,0xd882f1926a202075,0xa70d265d0b72f225,0x75d972f20a82f26,0x2f7082f0120c82f2,0xb5d02a5d95d85dd8,0xf020202392f72c5d,0xf4d010e5dd5d7e72,0x80d21920219b0d03,0x20a72f2372f0da0,0xfcb06b80dd5d85d2,0x26b892f241d1792,0xf5dc72f2cb15d019,0xd219b92f70d0a92f,0x6dd92fc92ff5d80,0x2f0a2f0cb80d16d0,0x45d772ff62f26b1a,0xd26de5d95d75d65d,0x5956d46d4a2f6b36,0x6d192a5d0335d020,0xaa2f9a2f26d8a2f6,0x19dada2f076dba2f,0x1d04fb431d09a36d,0x2f24a2f792fc82f3,0xdc5dfa2f286d03d7,0x2b2f31b2f0b2f046,0x6b2f5b2f4b2f096d,0x30271902056d19da,0x19027b2f31926a20,0xd4d4231921902191,0x2020203e4dc4d202,0x9030737d4d8b2f20,0x9b2f02e4dc4d3231,0xf2302308b092ab2f,0x2fcb2f8b3208bbb2,0x2328b020098b23db,0x82f020127208b020,0x19da219a29b2f022,0x2feb2f20ab2f19da,0x20202cb203a6d0fb,0xd202026b20211c2f,0x3059c6d3c2fb6da6,0x9ab6d030325c2f30,0xb2f8b2f04fb431d0,0xc2f33c2f1c2f31dc,0x27072c6d037c2f26,0xc2f7190db2d6d190,0x19d6d7bc2fe6d199,0x9a0dc2f7cc2fe6d,0x19270d6d20202027,0x2dba92fe6d2192cb,0xd0892fbc2f2ec2f0,0x2029a21926b009f6,0xf0d2f04919219049,0x2d2f2199a020d1d2,0x4d2f9a4193d2f049,0x497d2f6d2f5d2f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 157 [0x25937a814023c4d6,0x8812940237a88140,0x237a688140237a89,0xd781402d3d378140,0x4d0d02388140233c,0x814d0d0238988129,0x234b8814c7d0237,0x8140234b89881294,0x23a0d7814079d237,0x3681402a6d378140,0x4025933c8140216d,0x898812940233c881,0x40233c688140233c,0x37814070d234a881,0x234a6c8814070d2,0x34a88140236c7814,0xa840234a79a81402,0x8402369a81402379,0x85d781402395d79a,0x1290234a7840234a,0x234a8810234a678,0x8140234aa980a814,0x2e3d37140234afa7,0x2d78140e3d368140,0x81403b2d6814023b,0x2d1d37814082d237,0xc9888a1402378140,0x10236c97814023b9,0xac97814023c9a988,0x8140bfd23714023f,0x25938814023cfd7,0xd9812940238d9814,0x2368d9814023898,0x7d984023a97d9814,0x8140aa3681402aa3,0x330d681402330d7,0x2371ad9840237814,0xd681ec0236814ec0,0x4025933a881023c2,0x3a8812940233a881,0x402363a881402389,0x3b0d7811ad023681,0xd681023b0d681402,0x14eb25a371402326,0x5a3881402595a388,0x4025a38988129402,0xe5d7814025a36881,0x81455d0237814023,0x23cb781402363d7,0x237814fc0237814,0x8142342db9781c14,0xb989881294023b98,0x81423b9ca7814023,0xf23681404cd237,0x67814023f0d7140b,0x2c81402378102593,0x2593781402364d7,0x881402593a988129,0x593fa781402593ca,0x9881402331d71402,0x9023ba781294023a,0xa8e9812940238812,0x4023fa781294023c,0x1d78129023697129,0x814023db7814023c,0x236897890d140237,0x9881402389a98810,0x2389ca8e98140238,0x6814023fa8978140,0x14025b67814025b3,0x233968814025b68,0x3397814023967814,0x3688140239681402,0x82b40236782b1402,0x2b4023682b140237,0xc236781402376d78,0x678140236a98840c,0x810236ba7819b023,0x236fa78140236ca8,0x66971a8102367140,0x781402332d781023,0x4023fa70a84023a9,0x3dc78148c02370a1,0x153d4023a9881402,0x2378148b023a988,0x714023faa978148b,0xdfd02371a84023a9,0xf68140239bd7814,0x1402343d714023c0,0x3a2d78140292d378,0x781402310d781402,0x2ffd378140efd23,0x1d71d00f40236814,0x14075d2378140239,0x402378140250d378,0x37e91423fa6821d1,0x402c0d378140f7d2,0x814a3d023781]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1555 [0xfad2f9d2f8d2f049,0xd2f22b4d2f192bd2,0xf203d2f0d2f230d8,0x2d9d2f2e95d2fcd2,0x1d2f2ed2f0dd2f2c,0xf2c0dad2f25a6d2f,0xf1921e2f0e2f0fd2,0x2190bcbd2f2997d2,0x20719729a0719719,0x2f0203e2f22e2f30,0x7192e2f5e2f2194e,0x9ad0d302d50f022a,0xf497192190492492,0x98e2f21907e2f6e2,0x2fae2f497199e2f4,0x2f2192de2fce2fbe,0xee2f209e2fae2f6e,0xf2f0fe2f2390be2f,0x92f2f01f2fce2f20,0xfdbde2f197e2f200,0x382f0da194f2f3f2,0x2f23023021902da2,0x2f6f2f1920da215f,0xf207d03019da027f,0x2eb2f05ddb030cc2,0x1af2fdb9f2f07d19,0x2f3f2f1900d19030,0xf2f0190bf2f1906f,0x73023ef2f03df2fc,0xd0190fb2f482f09,0x9ff2f00d19030090,0x203f3103f9b003f1,0x3f199b3303f9b19,0x9b30503f2099b034,0x19109b190351d19,0x3f1907f2f4f2f19,0xda803f2a07d41d27,0xf51dff2fcf2fbf2f,0xc0903f5c1905c703,0x9019da1901901915,0x3fdf2f9f2f1921,0xa03f219031a6d45d,0xc03f019b03f3da19,0xf5f2f404040319da,0x720903f4303f0af2,0x3f720270729a0720,0x55d9a0729a55d2d0,0x26a2882f70e03f72,0x1f03f2302302026a,0x23020230225d0219,0x113fda7a82f1013f,0x13f30a3732213f30,0x3f19219413f20323,0x13f75d65d2020211,0x9a03713f2613f315,0x2f020013ff03ffb4,0x720720513ffb04c8,0xd1071927192199a0,0xf219813f20190385,0xb13f00d2a13f0913,0x3fd13f000dc13f30,0x203023f0f13f2e1,0x917d2223f95d123f,0x70a5d8b300d00921,0x7192190423f7202,0x223fe13fa13f813f,0x723f623f07523f9a,0x2a23f79a923f823f,0x72029ab5d278b020,0x5d70bb2f72b5d9a0,0xf3523f17d00d093c,0x1909b3719b23fa23,0xf13fb13f19c23f2,0x23fd23f19071979b,0x392f9ada7403f07e,0x51dd5d02370423f7,0x90302302f23f0232,0x492e5d03033f021,0x233f27d190493923,0x9049333f27d19049,0x3f633f533f433f04,0x1923249833f20273,0x9533f21927d2433f,0x7d633f233f203903,0x92c33fb33fa33f03,0x192190237d733f1,0x3920219139020239,0x320303192304230,0x9ae33fd33f019219,0x1040d39039019f4d,0x902413f19f33f019,0x3043933903043f1,0x93833f0398a32319,0x3f20302b33f2a103,0x929a492030392304,0x1143f20320321924,0x11921980d2192da2,0x961d3195a0923209,0x61d343f22a241d11,0x21920231443f247d,0x434d4543f34d1920,0x1d41c2f792f143f0,0x202543f4443f0342,0x3f913f2cc0302030,0x9261d1643fccdaf2,0x43fda57d743f2a29,0x7d2a02a0a2a192a9,0xc43fb43f2592306,0x2a2e43f30dcd43f2,0x43ffb903fdc49449,0x40402a4fb4443f06,0x30f43ffbe43f67d,0xa2a77d61d053f51d,0xeb0f43feb19dcda5,0x23209da30209ebe9,0x253f02030db01923,0xf15d6c0453f353f3,0x6c1c20f2fed2fec2,0xa091653f6c553fda,0x3da3035a35a753fd,0x2753f19553f343f2,0xf22b21853f37df5d,0x53f01287d0303953,0x4494d53fbac53f2b,0x203fb0404653f0fb,0x3f87d853ffb4960f,0x9206d0096a71d2d5,0x1926a71d21926b21,0x921906d202f53f09,0x3f71d27072041921,0x916d21926b163f06,0x63f263f192071d21,0x1921916d2463fc93,0x190190302024192,0x90e2ff6d270d6a03,0x3f023fc91922f2f1,0xf6d270d1563f6a03,0xfc9192763f19663f,0x192a33f6a963f863,0x3f19c919a63f2c92,0x6a219219c63f6ab6,0x92192992263f09fa,0x363f063f2f53f091,0x92192190a2f29919,0x9931932e92399091,0x931e2f092b92f303,0x239923c33f092190,0x20c2319d63f0c319,0x230c3192e63f090,0xf190c99463f163f2,0x219e9199921921a2,0x3f226d19203a63f0,0xf1901904073f19f6,0xa473f373f273f173,0x2573f04b6d36d19d,0x3f0303b63f014d19,0x63f563f40414d467,0xa2f04d63f34270fc,0x3f853f513f43c2f4,0x917d46d202773f67,0x929919773f2873f9,0x92a73f973f199921,0x24c6d56d19019e91,0x3232037072092190,0x921902193fb34030,0xd78b092190343231,0x32190907c03f035,0x2713f19b73f0193,0x41931920c3953f19,0xc3230303034fb403,0x9230492492023200,0x19fb19049190493,0x73fd73f0c73f66d2,0xf63fda39020239e,0x2da3929a2f0266d1,0x9f73f02139323230,0x8a39323aa2f20323,0x3073fda30083f230,0x424920491908a30,0xf9a0183f276d3492,0x173f743f39019da2,0xa2302391902283f1,0x257d039383f076d8,0x3f57d1939030333f,0x3f943f0139373f27,0x403930302483f347,0x904920202087d67d,0x90c53fb43f491921,0x4919c43f583f21]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 133 [0x4023fa71423faca6,0x1d714023fa6971a1,0x1402e0d37814023a,0x239c781402340d78,0x78140da236988140,0x2fb36988140da23,0x237781402fb37814,0x614f902399714f90,0x4f9234b614f9237a,0x21bd614f9024ed61,0x714f90234a714f90,0xf925a3614f9023c9,0x14e3714f923b9614,0x4f902304e714f902,0x9023714f90259371,0x714f90238971294f,0x14f9023714f90236,0xd23614f9023a970a,0x614f923ba614f928,0x4f923ca6e914f923,0xf714f9024e2371,0x14f9023714f9023e,0x909714f90236971a,0x1cd0237098140279,0x971402380d09714,0x14023709814023bb,0x30976a402370976a,0x76a40230966a1402,0x61d0971402301d09,0x140d2d2709740237,0xc9097173d4027097,0x7d91402709714027,0x237098140273a09,0x98140593709714eb,0x4037609714023760,0xa0980a1402370981,0x23769098140237b,0x98140afd2309714,0x66d09714c3d02399,0x14012d2309714023,0x3097ea1402399098,0x402309d6d7ea1402,0x909714026b990971,0x4036990971405939,0x981402399ba0981,0xd023096140239969,0x96140260d309710a,0x26bc909710260d30,0x812940236b098140,0x2334e6140236b609,0x971402cd23097140,0x2396d097140237b0,0x60983b4023096140,0x2d3d3097140237a,0x98140233cd09714,0x3890981294d0d023,0xc7d02309714d0d02,0x230971402336d614,0x4023a0d09714079d,0xc0981402a6d30971,0x233c09814025933,0x140233c890981294,0x23097140233c6098,0x140236c09714070d,0x30979a140234a098,0x402395d0979a1402,0x60971290234a0971,0x140234a09810234a,0x961402e3d30970a,0x23b2d097140e3d3,0x30971403b2d09614,0x2d1d309714082d2,0x30968a1402309714,0x4eb023c90988a402,0xc909810236c90971,0xbfd230970a14023,0x9814023cfd09714,0x4023098d91402593,0x91402389098d9129,0x3097d9140236098d,0x402aa30970ad9402,0x30d097140aa30961,0x7140330d09614023,0x23097d940236909,0x961ec02309614ec,0x2363a0981023c2d,0x2309614026ed3614,72400]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1409 [0xfd53fe43f543f049,0x83f30773ffb03673,0xf883f404030783f6,0x986d2034f43f3983,0x873fda0279b0900,0xbb23f20b2f0286d7,0xf232da22b2023022,0x3b83fa83f2021683,0x3f231b2f2020c320,0x2f7009296d329978,0x90973f053f7194b,0x9c83f25b2fe9195a,0x9883f2e923023190,0x83f0996d19e9232e,0x277d0307c2f6b2fd,0xec3a73f77d19ec5a,0x470391081d12983f,0xf81d093ff83f74ca,0xf010393f293f1193,0xa47039593f81d493,0x793f693f181d74c,0xa93f49993f893f01,0x3949c93f5917b93f,0xf439497459170390,0x439073949e93fd93,0x404739490a3ff93f,0x147439402a3f1a3f,0xa3f4a3fca4043a3f,0x193f6a3f7ca70395,0x490ca017a3fca104,0x3f19a3f8a3f49390,0x90ca3f3949ba3faa,72401872777749491,0x63d390304fa3f139,0xca497d39820f7030,0x3973949497d39494,0x7d394974ca497d49,0x93f1b3f047394949,0x3439404ca41693f2,0x59d3d3b3f2b3f410,0x3fca3a3ff93fd93f,0xa2b3ffa3faa3f04b,0xa05b3fca2aca594c,0x7b3fa7d39ca4040c,0xca7a249b3fca8b3f,0x4bb3f0ca030ab3f,0xcacb3f4ca0ca39ca,0xb3fca0a3fe93f103,0x421d2fb3fb7dca1d,0x4394dc1c3f0c3f40,0xc93f793f393f0340,0xc3fdb3fba3f7a3f4,0x30744c3f93d3c3f2,0x34350d3393034930,0x931734ca339303ca,0x4ca4495c3f049034,0x7c3f6c3f39493949,0x893f0493f8c3f390,0x5b3fca4390ca0439,0xd47030390302c3f4,0x9c3f0390390b7da7,0xf7b3f3b3f7ac3f49,0xcc3fbc3f43c3ffb3,0x39494a20f8b3f449,0x97404394ca4ca747,0x3fca30747394ca44,0x930303ec3fdc3f4c,0xd3ffc3f404ca73,0x4f0d3ab3f4074394,0x591c7d5902181d7,0xf3411948a1710301,0xa0fa5919414012d3,0xd7d0145941593400,0x9105903f83f10101,0x934030300971d7d5,0x103035901093fab5,0x303035d3f14d3f59,0x107ab05903596d3f,0xd3f17059159010ab,0x71e7d03a59707107,0x9d3f591fa121193f,0xa07f7d591591ad3f,0xd18d08dcd3fd7d09,0x3f75948d38d03a28,0x30591010591012e,0x8d5915901cb293f1,0x994d3f13e3f05910,0x94e3f6b393f59159,0x8df7d590159058d5,0x3f0128d0378d68d1,0xd0340a1018e3f449,0xaae3f1019e3f468,0x93f010178d48d734,0x59240341fa124015,0xb371c7d20343a101,0x3590593430c7d098,0x93f1088d7d3f1201,0x259793f759159126,0x8d59013a03a590a0,0x414de3f893fa8d9,0x8d7313a1ee3f498d,0x8d4040400a0e20fa,0xb8d7074c8d1010ab,0x1f3f01010101c8d4,0xe3fc8d88d01b8d41,0x91049140a5910593,0x945910590492f3f5,0xf4959045910993f4,0x3f49459013a10a93,0x42f3f03f3f5910b9,0xf3f40a104f3fc93f,0x39740459108a993,0x3f595f3f40404594,0xf413a107f3f4106f,0xf9f3f8f3f04975f3,0x3acf3f049bf3faf3,0x3f01459104945940,0xf013a1049ef3f1df,0x10004f18f3f04ff3,0x90ff3f599f3fcf3f,0x4f1af3f8a0104f5,0x404f4bf3f304f02,0x3f140aef3f3a504f,0x3f1030590404121a,0xd10301591041db2a,0x4f099b3011941488,0x130303a310704f60,0x59bb1da3a3f10104,90424117931827279,0x4804f31031704f41,0x430f70a00a070159,0xd3a00a03a70700a0,0xae7d0530f70a0e7,0x40591fa124a3f10,0xa04125a3f10300a,0xa09d3f310a03041,0x100a03a31030904f,0x1f3fad3f16a3f60d,0xf31a04f0a0303590,0x10c04f30a030ab04,0x4f14d04f127a3f10,0xd105910d8da04f90,94296248830460919,0x4105901759047059,0x14f1114f010308d0,0xd3a414f0314f0a42,0x59714f3059614fe8,0x14f914f1814f0103,0xdc14f043b14f059a,0xd30a4f8d3ad14f18,0x701ab3f14f013028,0xf414f10ab0145910,0x4f024f10390f7d14,0x59403a7075d3f012,0x4f3a214f038d3a04,0x24f3a38d0830f791,0xa303424f030324f2,0x17059f8de8d048d0,0x30f7a14f614f413a,0xa7070624f524f409,0x75910141012e3f00,0xa049824f724f149,73]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 204 [0xd09614023b0d097,0x14eb25a30971023b,0x60981294025a3098,0x23e5d09714025a3,0x9714eb0238909814,0x363d0971455d0230,0x9714023cb0971402,0x1402309714fc0230,0xb90971c40230961c,0x4023b9098142342d,0xd61423b9ca097129,0x4cd2309714023ab,0x8140259342d09814,0xd0971402342d8909,0x2593609714023f0,0x972c14025930981,0x2364d0972c14023,0x981290259309714,0x93ca0980a1402593,0x1402331d09714025,0xa0971294023a9098,0x294023098129023b,0x71294023ca098e91,0xc1d0971290236909,0x714023db09714023,0x68909790d1402309,0xa14023890981023,0xa098e91402389098,0x25b360981402389c,0x9614025b6097140,0x402339609814025b,0x3909714023960971,0x9814023909614023,0x40230972b1402360,0x98140230976d72b1,0x236097140236a90,0x9810236ba09719b,0x10236097140236ca,0xd09710236690971a,0x4023a90971402332,0x980a4023ca0970a,0xc0230970a148c023,0xa14023e9d098148,0x3a909814023dc097,0xb023a9098153d402,0x236148b023097148,0xdfd023097140f00f,0x97140239bd09714,0x292d30971402343d,0x9714023a2d097140,0x310d0961402310d0,0x9714023010f6402,0x2ffd3097140efd23,0x971402391d097140,0x50d309714075d230,0x721d140230971402,0xd3097140f7d2309,0x14a3d0230971402c,0x1d097402369ca097,0x402e0d309714023a,0xc0971402340d0971,0xda2369098140239,0x9098140da2309714,0x2fb30971402fb36,0x5998ea1402375814,0xea14027576a14023,0x1d9986a140275998,0x4059759971402756,0x759981401b759971,0x40275990b8e91402,0x935997ea14023571,0x110f140237581405,0xcb757140235210f7,0x8f6e140237581402,0x2357e914237545d,0x7140275f0d7f6e14,0x140237581403756c,0x310f74c40237574c,0xd02380d57402375,0xd86a1402380d5812,0x80d581402380d561,0x3780d567d914027,0xd71403780d55c81,0x1402356c7140235f,0xc4023564c1402357,0x235812902380d574,0x23561d86a120d40,0x9120d402758120d4,0x7567120d0593757d,0x120d401b37581403,0x5698120d403755c8,0x23758ed8120d0237,0x37571402db757140,0xed14023758140d1d,0x2d810235bb02d79,0x561d02d86a140235,0x914027502d814023,0xc02d810375602d7d,0x1402397571403755,0x5bb81402375410f8,0x23561dbb86a14023,0xbb810275bbc97140,0x59375bb7d9140275,0x5c81401b375bb810,0x375bb698140375bb,0x3956140233957102,0x7510f14023571402,0x35bb89710235bbc9,0x9814021b35bb8102,0x235bb7140235bba,0x1d71a10235bb719b,0x4027500e71402350,0x2375714037503d71,0x102375610f71d4e0,0x501d76a402307e57,0x140d2d27586a4023,0x986a173d4027586a,0x14027586a140275c,0x76a1402753a8d96a,0x275d6d86a402753a,0x6a1405937586a140,0x1b37576a14037568,0x86a140aa37586a40,0x3750b8e96a402375,0x1402375e1e86a402,0x237581424d023758,0x6a140234a586a140,0x37c576a140235c98,0x76a402353a76a402,0x2593581402332d5,0x86a1294023586a14,0x235686a14023589,0x976a4021b3576a14,0x402aa3586a40235a,0x3576a140aa3576a1,0xa402350b7e96a402,0x513d71a6a4023576,6963235]
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1740 [0x409d1010a108a3f4,0x1490109d409a3f49,0xa3f59724f0a24f8a,0xf10ba3f824f409da,0x24f059039140ab24,0x410124d24f0101c,0x40304594049343a1,0x4041059039ca3f8a,0x140591410139da3f,0x93403030ea3f3034,0x24f18a09101018a5,0xf49f24f348a0314e,0xfa3f08aa24f01034,0x363d3e9e24fb24f1,0xf034f0494030303a,0x18a1049234f3a134,0x234fd24f1134f03a,0x35904121b3f13a4,0x19d19d410a424141,0x4303119d434f0930,0x1bb122b3f1341303,0xa3a141434f534f0a,0x310634f3b3f1d3d5,0x10359041da4b3f10,0xa5b3fbb991314f59,0x4bb734f0abb591d,0xa040bb5940592a7d,0xf59834f3a7b3f597,0x29d30a34f590934,0xa5abb1e9ab3f7c3,0x3a09329de94e9e8d,0xabb3f593e9090a30,0xc59304f10359041d,0x31c34f0a0935911,0x534f3a12db3f10a3,0x7d2b3a13a1c34f41,0x34ffb3f121d0412b,0x8d191d403e34f10d,0x424140a59d8d43a5,0x3a58d00943afa91d,0x340f7044f43ad8d4,0x15991d40488d3a40,0x91d42415999144f,0x344f159c9244f43a,0xc3f1544f414444f,0x4101644f3590416a,0x3ffac9b14f59504f,0x844f59744f416a1c,0x913a41a44fc9944f,0xb44f4c94c913a145,0x9404244f09259459,0x34399399090c319,0x9499343ac44f0904,0x4f4159459424101e,0x1404192c3fe44fd4,0x8d40a054f4f44f14,0x154f3c3f493d98d6,0xf8c403b44f040a40,0x59544f044f124c3,0x14149941590a254f,0xda8d78d994e94994,0x590ab059009014f8,0x308a310350d3037,0xf014f41012435943,0x90092b43a12bf14,0x1941594091010590,0xa40799414e914101,0xc3f494594040494c,0x101398a040459105,0x30410a041391010,0xa8a590128a310a4,0x9013a10359459030,0x98a0a030d44f0a0,0x590590a3454f354f,0xa049e44f0a8a590,0xf0590404940490a0,0x41554f0101396c3,0x305908a4010128a1,0x1591041397c3f8a0,0x8c3f3f44f414030,0x403a3103054f734f,0x403a0e34f3a04940,0xa1459109c3f49459,0xa10ac3f491834f08,0xa3f0d49934f413,74592147990795508,0xa0412dc3f101059,0x12ec3ffc310a2b41,0xa040754f593a03a,0x100a101090095999,0x2fc3f9ce94109104,0xe9424f01013aae3f,0xe94654fe95904034,0x5a5910415a0d3f14,0x2d2103010c4d3414,0x4f0c7de4dd4d64d1,0x208939d4a954f85,0x854f022959d49d89,0x54f012954f014a01,0x5c0f1021239d515d,0x4f21249d0a1d2910,0x8938b59d3064f1f5,0x402121253430890,0x1f4d22d518a05009,0x1569d0164f51354a,0xa040332d69d01010,0x4f24a53450108a34,0x501a921b1d212136,0x4f17c62f1a95105d,0x64f031664f316956,0xf510964f864f1017,0x64f3169b64f51a64,0x4f1c64f51764f516,0x62f5580f59156796,0x1b64f564fd64f51e,0xf64f031093e64f15,0x17b0f754074f1191,0x764fa9680f70664f,0x529374f274f174f0,0x2f5670f1b91b90b9,0xfc64f864f5b1d1f6,0xf2780f7d9474f374,0x21250351e64f0964,0xf34621db60306961,0x4f098a3392d3f072,0x4169303129316957,0x74f674f3432fcd0f,0x931874f696093567,0x4f5141d5dc169352,0x592914874f574f97,0xf5923030a74f5790,0x4f593c20c74f5b74,0x28084ff74f050e7,0x2e74f51372f5184f,0xb98589284f51084f,0x179b958aa596b150,0x584f79484f384f10,0xc3b9412e64f684f0,0x5184ff74f3089103,0xd784f291c560115d,0xd92150125d529179,0x101031984f1a1051,0x984f6d64f590a84f,0xcf64f074f1672f65,0xc84fd915b84f1211,0x9d284fe84f12d84f,0x72ff84f54ba84f57,0x1a929094fd84f517,0xc1d51c989d5170d5,0x30589d089103c891,0x195c904505458590,0x50aa1394f5945454,0xf594f58494f1972f,0x694f1a72f6529694,0x494f890b98b91810,0x85603516a51b91a1,0x999d56fa6afa6a81,0x452305369454589c,0x1b72f5695894f659,0x1c72f65294974f59,0x9451584545419045,0xd72f569994f51591,0x505010210514159,0x505a94f05607101,0xfa94f56ab7106059,0x94f130510c94fb94,0x29f94f0e94f5910d,0xa4f500a4fc1d189d,0xa4f3a4f2a4f0d7d1,0x4f015050e72f1014,0x5a4f101d91010185,73847141564741008,72903122791867633,0x4f4101704fd0f101,0x10101b901a4f10a7,0xa4f354010d310310,0x300956ab5969017,0x1201031020500976,0x2905303026957959,0x4f84d3f030389d01,0x4f09a4f56ab1248a,0x3f703010303531aa,0xab35b3ba4f03035d,0x501ca4f0ab303030,0x5693035138a4f530,4456648612529]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 224 [0x10f86a1424d02358,0x2dc7576a1402357,0xd84023561d01d714,0xc501d7d914027501,0x5714023dc571402d,0x235601d86a14023,0x37571402b1d75714,0x40237c4e5814b3d2,0x3a714027561dc981,0x937561d84027561d,0x714037561d681405,0x2586d614027586d,0x375714027517e714,0x9a1402375814070d,0x27592e71034a7567,0x5a9814075b2d6140,0x275aed7173d4027,0x375814082d375714,0x7103756c978a1402,0x2756c978a140275,0x1b75c9710756c961,0xc98140755cc97140,0x2750bc98e9140275,0xa7122d0275c97140,0x400cd37571402753,0x59758140275f1d71,0xd914059757d91402,0x75898d9129402758,0xd914027568d91402,0x1402758d91407567,0x6d9140275a980ad9,0x914027581407530d,0xd6d91402756981ad,0x4059753a710275c2,0x563a714027563a81,0x80a1402753a81407,0x23758140275693a,0x981c1402375814fc,0x42375b981403756b,0x5672c14023758e91,0xa140593758105937,0x9757140593755c80,0x5975f0d714027e5,0x9d82c14059375814,0x593758140593758,0x7140593750b8e914,0x1b3758140235add,0x8129023756981294,0x5937571402375c1d,0x9790d14023758140,0x3755c8981037568,0x357140200d375814,0x40c023758140200d,0x375682b140237581,0x81403756a981401b,0x3756ba819b023756,0x6981a10237568102,0xd375681023756,0x375714000d356714,0x71405b756714000d,0xc03756814039756,0x75682b1403756814,0x719b037567140cc3,0x14037568103756ba,0x756714037560b8e9,0x571037566971a103,0x2375ac8154d0237,0x75ac7102375ac714,0x72d810375ac61403,0x48c0237581402375,0xd3758148b0237581,0x1402bbd3571402bb,0x5d37581451d23757,0x7140bbd375714026,0x23a2e5714065d375,0x757140235b2e7140,0x40375a2d714092d3,0xdd57140237510d81,0x14023ead5714023b,0x7510e8140291d757,0x1402334d75814023,0x3eed571402334d57,0x58140211d7571402,0x4023758140f3d237,0xf71bed4023571bed,0x27537e7140235810,0xd571402375698140,0x40235ddd714023cd,0x540d7140e0d37571,0x4023f2d569814037,0x2d5714023f2d7581,0x236bd569814023f,0x5698140236bd5714,0x29c756981402a5d7,0x569814029c757140,0x140da3757140da37,0xb3757140fb375698,0x714e1d023758140f,0xa10f5714023910f5,0x7140247e75714023,0xd9d3757140c9d375,0x57140235b10f7140,0x57e235714020e23,0xd57c10f140235714,0x10f2357140d2d2a1,0x8140e10f2357140d,0x5998e914c3d23599,0x35020f7f10f14023,0x7120f14023571402,0xd402358c2e140235,0xcd40f9d2358ea15c,0x815cd401b3599815,0xd2358ea14012d235,0xd1b35998140f9d12,0x1012d235c9714012,0x5a9814012d21b358,0xf140235714012d23,0x8ea1405935998220,0x990b8e9ea4023599,0x3599320f8ea40235,0x58ea140256b71402,0x235c98ea140234a,0xa7ea40237c57ea14,0x40259358ea402353,0xd7ea140235898ea1,0xa402357ea1403530,0x357ea402350b7e9e,0x40235697ea422d02,0xf8ea14d2e02358ea,0x35998ea140235420,0x356c997140f9d59,0x9979a14023599814,0xd1d359971034a56,0xc978a14023599814,0x3503d9971035699,0xb981c14023599814,0xe35997e91423599,0x814020e593571402,0x990b8e9140593599,0x9b03569971405935,0x569981035699ba71,0x40356990b8e91403,0x996971a103569971,0x154d023599710356,0xe3599710235ac997,0x614035ac99714057,0x65d359971035ac99,320]
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1912 [0x94535ba4f6d3f093,0x213560135d5095b5,0xf89056c94f710589,0x5059fa4fea4f0082,0x345030ab06056013,0x750505601010b4f5,0xf0b84fb74f4d54f0,0x43b4f2b4f1b4fd54,0xfb94c74f1891013c,0x51b4f0121c914b4,0x91cb50710105b4f1,0x1e74f0152b4f01d,0x4f59b93b4f58596b,0x1182f4a16b4f215b,0x14a10d94f129214a,0x2f724a107b4f1292,0x1029204a897d3f28,0x3b482f051382f602,0xb4f1018b4f310369,0x51018181b9089109,0x589589b4f5aa145d,0x890505059682f529,0xe7d55d724a59894a,0x9ab4f0aa4a0e94f5,0xaaf94f020202908,0xf1a10582151882f5,0xcb4f010bb4f31894,0x4bcb4f5db4f59891,0xf8185165d510181,0xf9d3fa82f1532f2e,0x4fc1d1394faa0ad3,0x4f010c4ffb4faaeb,0xf893c4f22c4f011c,0xb4f2aa0205c4f4c4,0xaa21261212024b1f,0xf4b7c4f20c4f6c4f,0x2ac4f0259c4f28c4,0x1274d162d210bc4f,0x4f0a4f62f7d175d2,0xf010ec4fb9da9d5b,0xd4f20fc4fb911c4,0x40494f2021d4f089,0x412d4f0a9d124c4f,0xaab9d3d4f125c4f,0x5010501051024d4f,0xfd82f4a1c0f8924a,0xf2a4f594f274fcd3,0x4f4a06d4f5d4fea4,0xf08d85dd990d207d,0x890d5d4f694f084,0xd4fd92d9ad4f9d4f,0x92cd4f0281aad92b,0x90ded4f792c9d29d,0xd990d79fd4f2c9d,0x95d2c0f1e4f0e4f8,0x86d4fd84f374f18d,0x2028d5aa82e9dd9d,0xa4e4f890a5d89020,0x4a9aa80f2a80f894,0x292294a38db5d72,0xd029204afa4f3a4f,0xe4f2d9d6e4ff9dc5,0xbe4f0ad9e4f8e4f7,0xa290e9d48daace4f,0x52e3f392f74a259a,73435222055602767,0xde4f21051d5d5d95,0x5fe4f85aa5ee4f01,72650049977685249,0x14791ad2f4f11f4f,0x172d791580101510,0x6924a0403b0d69d0,0x902ad17d4f0212b3,0x90db1d180d61b918,0xf5d91cb4f4f22ad6,0x6f4f5120212125f4,0x2ad9d4f21b1d212,0x1cb0ad4f21d91cb,0xd901d97f4f1cb0d9,0x59892f1530188959,0xd1798f4f5158aa52,0x3e90b98f4faf4f3a,0x1cb5cd4fe9308910,0x31291a051d9b950,0x4f579d18910bf4f1,0xc9d51f5d589189bf,0x1518912a92904f4f,0x893e3fa92f179212,0x89de4f794b279279,0xf4b794b179030179,0x3b92f84848e0fcf4,0x58596b1051099399,0x17910158af4fb951,0x121998a4f4b57912,0x94bb92157929cf4f,0x4fdf4f589587c4f8,0x2f4b732f9e0fb9ef,0x4ffd4f4bb94e3fc9,0xf595b94bb94bb9fe,0x5798c4f579589d92,0x8959789ff4f50179,0xb80fb98009b98579,0xa28f84fb9258d06d,0xdf4f5b94ad005f8a,0xfaa16d5955ad8918,0xfae0f8ef4fb95305,0x4f0a2f00915b99c4,0x596b5ad015b958ac,0x854bb9bc4f581a2f,0x51405f5826d59565,0x36d5b95b9605f6ad,0x958a9d596b05868d,0x9d0b958705f596bb,0x6d5805f04ad54b8b,0x91b90b95aad9d594,0x5b9a05f905f1b91b,0x56d84d82d0ff4fb9,0x56011ade9d2978d,0x1501479105059a4f,0xb05fb93ad10294ac,0xa1d10601b93ad101,0x84f12970b90b9790,0x5f170fc4fb90b93,0xf1a1d07d05f01b9c,0x79b924202104de0,0x2402090789151014,0x202042402071009,0x8912424210895f4f,0x4f20b91d4f090890,0x13910b90584fb968,0x1e05f35d9166d58a,0xa2f53054b591d920,0x53919a2f51582598,0x2f540589051d9213,0x913f05f5823559aa,0x51405f994f1a5918,0x30588e3fba2f792,0x1a90305176d51579,0x346391da2f516ad5,0x5f40605f51015f51,0xf0b947ad18910111,0x4f7424215f071064,0x60705f7f4f3d4f06,0x5ca4f0560750505,0xfb91044c4315f105,0x6754240b970104d4,0x13c4050504a10505,0x8a1391b941a18910,0xf9d20169505186d5,0x9fa2f53054b89591,0x1a5010b2f56e4f25,0x89090517e4f5131,0xa8e4f53591b2f505,0xf0f0f21218910b91,0x21019e3f2b2f932,0xb91f4f9e4f030204,0x5196d51b901a3c5,0x15f415f1b910ad03,0xf51b9401615f0b95,0x5f51aa13466914b2,0x4041615f415f4090,0xae3f5b2fa32f1f0f,0xf4fbe4f208934092,0x2f6104891515f402,0xe4f5c0f13466916b,0xa05f44c715f4101c,0x5051010560720507,0x501050aa50505050,0x1212125035105050,0x9f9210107302a926,0x760724b10202020,0x93905009020306,0x269389097b2f3234,0x2920259232922920,0x4240302295c0f292,0x2420125291424202,0x4525342021890424,0xd120349d2290239d,0x9b2f09089041059,0x540110d31ab2f209,0x8b026902815f3103,0x23039d2060575096,0xf090892692030324,0x49d08b3232930bb2,0x2915f08b3030303,0x20298b02059d329,0x232931a329329123,0x23240093229db2f3,0xf31eb2f50a956021,0x2910b15f1fb2fa15,0x5f51a6d510181810,0xf3103aa0212518b1,0x1ad15f52d15f1c15,72907521442089633,0x2126121201256203,0x592592521d91e15f,0x951125f025f5f15f,0x9592098db6d52952,0x25202958592225f2,0x290295325f592520,0xd729b929229425f1,0x21026a8dc6d94da2,74904642270532240,0x1d12907029029091,33687306]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 228 [0xd5997140520f2357,0x4092d35997140243,0x4d71402359910d81,0x23508d9981402358,0x99714023508d7140,0xf402357140211d5,0x97140720f2357162,0xd359971402a1d59,0x97140235e8d7140e,0xd0235998140fb359,0x7140235820f714e1,0xd02357140d9d3599,0x10ad0235a970a10a,0x40235710260d5c96,0x71290260d35727d1,0xd35a9810260d3589,0xa10260d357140260,0xd35710260d356c71,0x260d35727d10260,0x5810260d35a970a1,0x402358b6d1402593,0xd140235898b6d129,0xa97b6d14023568b6,0x140256b7b6d40235,0xb3a810256b6c978a,0x256b63a812940256,0x98140256bf0d7140,0xdb56b712902356b6,0x6814023956b71402,0x56b66981a102356b,0x7148c02356b81023,0x2356b81402dc56b,0xd7140265e357148b,0x29c56b7140235fe,0xf71402cd3589714,0x402357b814023592,0x140202e357b81f1e,0x23578ad1402357b8,0x14023567e78ad140,0x2357b8140257b3a7,0x712940357b712940,0x2357b68140357b89,0xb70a1402357b8140,0x402357b8e9142357,0x571402357b6981a1,0xf140235714023e2e,0x98129023596d7a20,0x25935814023596da,0x3b1294023583b140,0x235683b140235898,0x70a3b4023573b140,0xb4023573b40235a9,0x2363b402356971a3,0xb402375e667d3b40,0x23573b402593573,0x73b402358973b294,0x3b4023573b402356,0x73b4023567e7b20f,0x350fd785e3b40235,0x4025935b5d73b402,0x5d8972940235b5d7,0x40235b5d6740235b,0xf235714027a563a8,0xc140237a58140c20,0x8d7e91425937a582,0x294237a581402354,0x81290237a5698e91,0xf2e57140237a5c1d,0x81402db7a5714023,0xa589890d140237a5,0x252d3568e914237,0x9568140252d35714,0x4027a395714027a3,0x76d82b140237a581,0x4237a568140237a5,0x981a10237a568e91,0x2351dd810237a566,0x81402351dd70a140,0xd20f57148c0237a5,0x148b0237a5814023,0xa540d81402359ad7,0x23dbd5698140237,0x7a5814023dbd5714,0x402d3d358140da23,0xf777e140235777e1,0x9d3d357140235e20,0x71402d3d35681405,0x2d3d358140d3d356,0x402d3d356980a140,0x3cd7f20f14023571,0x235030f71405935,0x357129c7d0235714,0xd023569814edd02,0x5714fdd02357129d,0x130f35714d0d0239,0x8140235687e81402,0x23571a1d0d02356,0x4d0d02dc5714230f,0x3e714330f023571,0x95e1402357140235,0x35714d0d023540d8,0xd029c5714430f02,0x714d0d0da235814d,0x30f35714530f0235,0x7a5e140235714026,0x2354b8129023597e,0x902354b698e91294,0xb7e9142354b89812,0x23564b814023954,0x4b81402dc54b71a1,0x29c54b714023540d,0x57140da2354b8140,0x35730f714079d593,0x30f4023a0d581402,0x14023a0d5930f818,0x3575ed14023a0d58,0x235a30f75ed1402,0xd571402a0d53a714,0x23a0d58140593a0,0x714023a0d5681294,0x23a0d581403a0d56,0xa14023a0d580a140,0x3e714023a0d56981,0xf14023571402351,0xa9812902a6d357b3,0x2593581402a6d35,0x8d12940235818d14,0x56818d1402358981,0x253c63a818d14023,0x35714044e2357140,0x2353c94d714020ed,0xd712902353c69814,0x2db53c71402351e,0x7d7140235d7d6814,0x23953c68140235d,0x3c6814023953c714,0x2353c66981a10235,0x3c81402c30f35710,0x235d30f7148c0235,0x57148b02353c8140,0x353c40d81402b5e3,0xc81402351fd71402,0x70d2358140da2353,0x70d23585d89a140,0x1070d234a513d814,0xe30f714070d35b97,0x14070d2358140235,0xc814070d2350b8e9,0x585d6c89a1402356,0x234a56c13d814023,0x235712902356c710,0x235040f7f30f140,0xcb9714eb0356c714,0x8102356c67140356,0x56c0b8e91402356c,0x1402140f35714023,1277430866775]
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1711 [0x5326392305259252,0x21253510f15f212,0x2025f590312525f3,0x9de3f5c2f5305295,0x625f71f54f0125f2,0x25fe15ff54f04240,0x297051915f05672,0x5305259252029029,0x3210325f2125321a,0x2904291012189125,0x3f6c2fc32fbf0f03,0x31017c2f634129ee,0x50205425f710725f,0x102ea01202702020,0x8dd6d74a144b04b0,0x5f9c2f701204a69b,0x9169030231036982,0x9794bc8de6d72917,0x90794825f297916,0x691bc2f600966910,0x4b41e91925f04691,0x4029091020270104,0x1691cc2f60096691,0x825f069dc2f70469,0x270402909129069,0xb25fa25f10100929,0x30306923010f904,72411649730043651,0x1d25f4b1f3f010aa,0x2aa12d25f120202,0x1510de4f21212aa1,0x69e25f1212691090,0x1ec2f61c11acf4f6,0x9c25f1691aa81092,0xf25f250901f6d8c,0x4242b98f4f14035f,0x40502a25f925f012,0xb0125020907104ea,0x5fe25f05209f25f4,0x5925601020690103,0xf15cf0f41329231,0x4010ef0f491510df,0x5ff0f4903423123,0x1f5595851001f81,0x5f135f5790d2f591,0xd2f201f516915023,0x1f1510335f5a911,0xf04a020d49401f03,0x435f51692335f135,0x1a635f1535f4601f,0x12d2f51235f701f4,0x9523169536929305,0x4593d2f56956956,0x3031214d2f45451,0x69735f592595d2f,81466316950799107,0x3f3f7d2f0303835f,0x30342a35f935f42,0x3c35f531053b35f,0x903d35f51935f531,0x35f735f0301e35f0,0x45f045ff35f4902a,0x45f5910b93f245f1,0x51030861f35f6103,0x445f5851045f5951,0x151145f503565930,0x30635645f545f813,0x51518345f245f180,0x45f0303845f745f8,0x5f5493a45f531539,0xc45f0903b45f5174,0x612b0845f445f301,0x15a5851595e91518,0x71995155a5d45f60,0x899185f45fe45f81,0xd1055f4108515181,0x9092302d921212b2,0xd92b30d155f302bf,0xfa01f55903052059,0xfc2d255f57959cd2,0x355f79e9255f0135,0xf235f29d2d7ceb69,0xf90930455f3e9735,0x5129351dd2f513e9,0xf1c51391ed2fd01f,0xf9093555f5135d45,0xc0d555f0655f305a,0x1f5755f8a95a335f,80935742176641776,0x82055f844f3ffd2f,0x12755f8855f50301,0xe45f545f42111f42,0xe2f211f51fa16a1,0x45f835f5aa635391,0x90935955ff45fc96,0xf09a55f30991e2ff,0x855f99f94210b55,0xd8c2899bc009955f,0x5f0c55f299935fe2,0x199a35ff2d4194d5,0x11f49104240121f9,0xbb35f42811f42016,0x1f41901014210492,0x9c35f4ea40e55f91,0x5b11f49505215909,0xfc2102f55f50c55f,0x21049599d35fc11f,0x9c25d55f355f0501,0xf065f20635f2d11f,0x56753403701e9e35,0x5481791045011940,0x14165f1045419404,0x45340890341a265f,0xe2f1642432624542,0x61250365f565f3f2,0xf61250356f3f3e2f,0x5641940357f3f4e2,0x4304356695419454,0x6105035063576502,0x5f03415e2f603069,0x7505040302316936,0x7505402265f06306,0x3969603069613906,0x6902310369465f09,0x50f790412a465f51,0x846691d0da903d1d,89337594246198401,0x21f101010621f306,0xd92345921f306698,0x2372026cf3f2a21f,0xf491810281410329,0x1034231234030df3,0x9121016e2f60565f,0x1665f8510581086d,0x21215ef3f7e2f180,0x920865f765f565f8,0xa65f1765f965f216,0x65f41ac65f14b65f,0x369518e2f5030518,0x9e2f569050231695,0x124545106951ff3f,0x1203030692305923,0xf5042420303d65f0,0x26004f262565fe65,0x9104fee2f5251030,0xa393253953052057,0x56127ceb69f65f38,0xc5629204ffe2f503,0x85653304f0f2f541,0x8569d1d042182d1d,0x5f404f1f2f840301,0x4665f242052d1de6,0x4c9d65f56fa156a5,0x5f28c23504f2f2f5,0x94194275f0175f76,0x42420924049865f2,0x375f419494240742,0xf50521049504ea40,0xf2fc2502475f0175,0x75ff65f491209a65,0x575f20c65f29c22,0x29313b21693f2f39,0x29675f4f2f121212,0x3292316419b21f45,0xb121791240404121,0x2902916f2f030303,0x297f2f1291db2901,0x3696107d62969612,0x6301261a12932909,0xd21f466966941419,0xf62941974f296419,0x12941db0402919f2,0xd91398a3941a91db,0x52a5691bb2a16035]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 195 [0x5240f716cd023567,0xa1290234a5814023,0x353a79a40237c579,0x79a129023579a402,0x9a4023579a102356,0xd3589a402355c70a,0x293d3579a140293,0x579a140235fad814,0x402350b7e99a4023,0x9c579a1ec023579a,0x7140223e35714023,0x23595d79a140235,0x1290234a585d8129,0xf357140235340f7,0x14024acb57140244,0x533e71c140234a58,0x1290234a5810234a,0x571290234a50b8e9,0x235f8d7140540f23,0xa571402343e57140,0x2640f3571402dc4,0xa5714024ab1d5714,0x2d5e3571451d234,0xa5714024a11d5714,0xc5e34a571b7d0234,0x5710c9d234a57102,0x235b7e7a7e14023,0xa970a140e3d35714,0x40e3d357140e3d35,0x140e3d35b7e7a7e1,0xb2da977bd1402357,0xbd14035b2d714035,0x357173d40232d577,0x5e4023571740f402,0x358140235840f711,0xd2350b8e914082d2,0x7102d1d356714082,0x5a40f7940f140235,0x91402d1d35814023,0x3571402d1d350b8e,0xc7e0235671402e5e,0x7c57140235b40f71,0x8a402353a78a4023,0x21b3578a1023567,0x3588a40235a978a4,0x239d3578a140239d,0x78a14023505d8140,0x2350b7e98a40235,0x5710235b9dc978a4,0x2e5d5c971454e023,0xc9714023553e7140,0x140235c981fc0235,0x67e914235b9c981c,0x25b56c971023514d,0x6c981023956c9710,0x102356c9810c0235,0xc9810cc2356c982b,0x3560bc98e9102356,0xc9714035e2357102,0x6dd40235710235ac,0xdc98140232d5c971,0xc0235c9714023572,0x5c9714023563e718,0x140235fcd718b023,0x35c971402b1d5c97,0x1402353bd71451d2,0x35c97140211d5c97,0x40235c40f71b7d02,0x40f7d40f14023571,0x2f40f357140235e,0x8d7140235050f714,0x23563a81402dc53,0x1150f4023503d814,0xd81402250f3503d8,0x503d681294023503,0x9b4023503d814023,0xf5714023503dba81,0x235b9d714023350,0xe8140235450f7129,0x50f357140237c5d7,0x14fc0237c5814025,0x750f7140650f2357,0x402850f357140235,0xd356814027cdb571,0x14022fd35714022f,0x3956814025b7c568,0x14027c395714027c,0x7c568140c0237c58,0x237c56ba819b023,0x5a2d8140235f5e71,0x40206e357140237c,0x9358d91025935681,0xd94023572cd94025,0x7d9402593589d82c,0x259358140235c8d,0x7140aa59357d9129,0x231d57140593530d,0x129402aa358d9140,0x23569812940aa357,0x129ec02357d91290,0x2357d940235c1d7,0x812ed402357125d4,0xa35897d910235689,0x71403530d897140a,0x2395681ec023589,0x68d914023957d914,0x40bc2357140bc235,0xa35671402aa35681,0x81ad91023568140a,0x232d57d910235669,0xa1402aa358d9140,0xc023570a140aa357,0x80a10235c2d70a1e,0x2dc57d9148c0235,0x7d9148b02358d914,0x530da97140aa35a9,0x714ec0235a981403,0x5c2da971ec0235a9,0x149d402aa3581023,0xa3581402aa35d4d8,0x2aa356981a1402a,0x357140aa4bd35714,0xaa3573e7149d40aa,0xd7140aa35d4d7140,0x40aa357140aa3501,0xd7140aa356971a1,0xe3530d7164e40353,0x1a1403530d714074,0xa1d571403530d697,0x1402e0d358d91402,0x57d914023540d8d9,438222883]
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1668 [0xf605609646419454,0x605710969b729bf2,0xfca0fd32ff21f010,0x29691604fff2fcf2,0x75f975f875f775f1,0x93b03b03b2ab75fa,0x31fc75f690693b6,0x4f003fdf2f19e32f,0x34129b15f9b4f170,0x9b30169329303291,0x29014e75f03d75f0,0x75f20690103f0930,0xf2f68a1391f75f37,0x5f5b10169141061e,0x3f1069085f013187,0x5f409b4293975f20,0x29185f09b40430a7,0x5f0403f34b75f034,0x30293f75f296928,0x503f6101060609f9,0x93b79b3460306961,0x1d53b51030231036,0x64703f03b15c0415,0x4034119464194304,0x541306539119131f,0x3f5054385f310310,0x15c02aa75f15c180,0x21060b75f179485f,0x531f293029402901,0x3f61804fa03ff32f,0xa1c03f51030261b0,0x7290290207150961,0x4292071d75f05650,0x5f012404029e75f0,0x201185f046507448,0x2920290675f5069,0xa012070342312027,0x102ea0120270102e,0x72ea089089d03f30,0xe03f09089089ea0,0x70207020892502ea,0x3290609ea0eaab4f,0x1212181240404121,0x3209312412121a24,0xd912401213410312,0x4150305139012121,0x64585f641945585f,0x91095660d1605609,0x785f685f01060300,0xfa85f985f885f01a,0x113f1042f931fb85,0xfb4fcb4fa04f904f,0xc85fd25fd15f0c4f,0xd14f85fe85fd85f,0x323101201a1c4f66,0x85f201a2c4f1361a,0x301261213f61ac3c,0xfac03095f093ac60,0xd323d85f3c4fb04,0x31e85f7ad304c4f6,0x4f0501195f060d30,0xf2601010f85f4c5c,0x1253063923026c04,0x41313f8030406102,0x95f3101413f83696,0x395f120403269012,0x4f142f2a85f4212,0x685f4246c4fdb4fd,0x18d8d28200908212,0xad28785f6395f2aa,0x5f9c4f2841aa1218,0x5fac4f2009a85f88,0xc4f2128ad0985fb8,0x595fa9d1204e85fb,0x60b9d7121812f85f,0xf2fc4f102067ec4f,0x24202021f04f242,0x695f102125326913,94351494212653572,0xa1613f603ea61069,0x21271713f60941e,0x20247210670d4f2,0xf4c42d4f01214702,0x90151195f0567595,0x9029703292372026,0x1505752907056012,82213788329247237,0xf1795f2142105991,0x5a6965a514545895,0x2404941e95695129,0x921049421009104,0x60921042c4009439,0x935609509f952092,0x951a951311a11c52,0x509009f9120995f0,0x2421009009990402,0x16a142421995f204,0x85aa6c91691c95fa,0x95f4209408f31f43,0x520941914b95f0a,0x895f28a2009a95f5,0x5f40b95f50521049,0x9d4f29129ad90dc9,0xf37d4f890f4109ad,0xd4f36934319ade95,0x9203202d9210241a,0x95fbd4f2d9114f2d,0xf610a5f2121e95ff,0x1212101318601813,0x790302d9214f2d92,0x910d0101314f913f,0x813b7989792793b7,0x414fa13f31317981,0x5f5b1795b8414179,0xfe8d1a12a5f0301a,0x41791a3a5f0291a5,0x92979614fb13f343,0x1a3aad303013b697,0x90f793232cd4faad,0x5f79714fc13f2121,0xf3b794a5f2793b0a,0xfd13f29121a953a5,0x5f13ba9291ca9814,0x60121c9d5a5f29f9,0xa92291e13f603079,0x9434914f2a922932,0xff13fa903029a94a,0x27a5fe1d82029a14,0x2121b14f023f824,0x488982bad8188a5f,0x5be1d81aa8242698,0x21212820e4fc95f0,0x8c14f123fbc0f821,0xc9869e1d1e4fed4f,0xaa5f85a5fc95f5b8,0x91ca5fba5f803081,0xda5fbad7a5f81317,0x14f223f180306379,0x2fa5fea5f821218d,0x5f0b5fd9d17dba5f,0x5f41a11b5f0169ea,0x9029fa5fe9df8dca,72386756070641696,0x329329035b3b5f37,0xf14f3202b5f09232,0x1090324204323b5f,0x7b5f6b5f5b5fcad0,0xf5b10cad1ea45029,0x5b5f0892923737b5,0x306b5f09743b4121,0xf09037ea03298b5f,0x9187914104e4f423,0xb29213692523f187,0x42109b5f310ea5f5,0x5f1a5f41a13ab5f1,0x61623f6390f171fa,0x17915b101bb5f318,0x5b179024f723f313,0x1030cb5f5b1795b8,0x315b1823f6030796,0x30185bbaddb5f81,0xb15b18124f923f18,0xb3cad1fb5feb5f85,0x5f5ba23f7030c5f5,0x9030301c5f3103eb,0xcb5f3013c5f2c5f0,0x2a9224f2a920fb5f,0x2d9324f2d92d9230,0x929204c5f09230,0xf3b09009f9d03292,0x23f03b4c5f0200b5,0x213b20137e4ff9db,0x8e4f1026c5f05c5f,0x35c5f20322929b5f,12329]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 232 [0xda2358d914029c57,0xd91402fb358d9140,0xc0235714023559d7,0x1ec023559d7137de,0x2d53a71402dc53a7,0x810235950f614023,0xe356812940230e35,0x402a50f357140230,0xd53a714029c53a71,0x40235b50f71402a1,0x53a7140235c50f71,0x235d50f71402e5d,0x53a81402cb53a714,0x235e50f714fc023,0x3a7140235f50f714,0x235693a8140231d5,0x8140235060f71290,0x5669d8140235ced6,0x814023569d714023,0x9563a814025b563a,0x814023953a714023,0x6ba3a819b023563a,0x1a1023563a810235,0x353a8102356693a8,0x48b02353a8148c02,0x53a7140235160f71,0x235a2d3a8140243d,0xa7140235260f7140,0x540d3a8140291d53,0x140da2353a814023,0xc5d58140e7e59357,0xd5460f81360f4023,0x593c5d5714023c5,0x681294023c5d5814,0x3c5d56714023c5d5,0x571444d259357140,0xd235897129444d23,0x571444d235671444,0x23d5d57142593d5d,0x71423d5d58971294,0x35560f71423d5d56,0x7129023f7e571402,0x541d68140660f235,0x2593541d8102593,0xd82c4023541d72c4,0x60f5712902593541,0x23541dc1d7140237,0x1d7140235860f740,0x541d68981402db54,0x71402354fd681023,0x9541d681402354fd,0x140239541d714023,0xad023571c1402357,0x711ad0235a970a11,0x1402357140250d35,0x971290235b0d708e,0x5b0da9810235b0d8,0x1a10235b0d714023,0xb0d710250d35b0d7,0x235b0d708e10235,0x5810235b0da970a1,0x402358c6d1402593,0xd140235898c6d129,0xa97c6d14023568c6,0x4235e7d6c6d40235,0xa3571425a3563d71,0x14025a358142ad25,0x580a140595a3582c,0x359cd7e9142595a3,0xe9129425a3581402,0xc1d8129025a35698,0xe25a35714025a35,0x790d14025a358144,0x5a35898105a35689,0x714025a3957e9142,0x25a35814e2d0235,0x81405a356a982b14,0x5a3568e91425a356,0x1025a3566981a102,0x25a35814023517d7,0x14e6d25a357148c0,0x52dd7148b025a358,0x402ebd3569814023,0xe5d581402ebd3571,0xd14023577ed14023,0xd714023e5d56987e,0x35960f714235b963,0xf71484e023571402,0xeb02357140235a60,0xf71eb0235ac7154d,0x1402357140235b60,0x56140235fd57c60f,0xf140235714025fd,0xf5714023563d7d6,0x23f60f5714023e6,0x1070f4023563d814,0xf714170f023563d8,0xf02357140235270,0x5714eb0fb3571437,0xf0235714470f023,0x814fc023cb581457,0x23cb581c14023cb5,0xb4d1402357b4d140,0x23cb5814023cb568,0x8e91423cb570a140,0x670f5714023cb569,0x716e140235714023,0x402358129023518e,0xd4f5d023581c177d,0x177d4235b9ca8177,0x23581c14fc02358,0xc235b9ca814f5dfc,0x89714023583e714f,0xfc021b3581fc0235,0x35714fc0235a9814,0x1fc02357770f1402,0x71c1423542db981a,0x25935814023870f5,0x1c1294023581c140,0x235681c140235898,0x71c4021b3571c140,0x2c0d3581c40235a9,0x14970f023581c140,0x571c14023594e81c,0x2353ad814023a70f,0x14235e7db9712940,0x35b984ad14235b97,0x401b35b9814e2d02,0x8e91294235b98129,0xb96981294235b9ca,0x355cb98981290235,0x7e914235b9898140,0x56b9ca81402395b9,0x71a102356b981423,0x5acb97154d0235b9,0x14023517db981023,0xfb971402b1d5b97,0x70f40235714235b7,0x70f71432e023571c,0x40da35b97140235d,0xddb98140fb35b971,0x402353dd71402353,0x3571404cd235a981,0x40259358e70f1402,0x4ad1402358984ad1,0xf23571a4ad402357,0x40235080f7140f70,0xd715d1402593581,0x40235f0d8102356f,0xd815d140235715d1,0xf0d7140180f235f0,0x40235f0d81290235,0x7140235f0d0b8e91,0x3280f5712ad02356,0x71292ad023571402,0x23567140235380f,0xf572b14023572c1,0xc129023571402348,0x35a972c4021b3572,0x14023580f572c402,5371835223]
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1593 [0xb5f2a5f090090ad3,0x424f069042c5f011,86319769470352975,0x2901ce4f00ad2692,0x23f60306961ac291,0x3f343490f697941c,0x5f29792979524fd2,0x29a94a943403028,83706163320826115,0x9207690905100906,0x50394251010b4f6,0x5710605101060674,0x503105639351040,0x141036041f306391,0xf23f579510135135,0x8c5f013635105051,0x6356590910ee4f14,0x90148c5f52409023,0x51051033f5856695,0x102421ad10151051,72345689229690132,73753286055188739,0x2d912f4f02350301,0x681028141202d92b,0x81019912b121012b,0x1ac5f8799c5f179,0x4998991212159918,0x94bc5f034a94d92b,0xd4bc5f79e9343bb7,0x4a9434e9dad794da,0xfdad45aa903dada9,0x34794dc5f8404cc5,0x97699cc5f489940,0xf56562b996d92b7,0x5e95856e95e97569,0x5a55a5ec5f6a9097,0xfc5f8097095655a5,0x899790f899650d5f,0xa65a696199565699,0xd69791e97916965,0x2d92d92b2d920401,0xeadead641212122b,0x2d5f890f1409132b,0x3d5f6bc5f1212ead,0x9879e97921212d5f,0x2092aad510de95a7,0x9010da91a91209f9,0xec5fa913ba9295aa,0x5fa94d5f10d1ca95,0xcc5f1214d5f2293d,0x9f1d812182f1d806,0x82f1d89989918206,0xa842fc5f4ac5f242,0xc5f8126d5f8fa186,0x8a38c981420d5fd,81100116329640961,0x30513901ea102ea,0x5690502316953695,0x9d27d1951569569,0x29129517d5f50545,0x51049245451233f5,0x2951333f51695029,0x9290295104969501,0x1201010145102904,81117776821442851,73819295184031071,0x69d5f0292294a121,0x94aa24f833f49210,0x6912126024929208,0x94ad5f2069209262,0x419241f403479897,0xeb69bd5f42454891,0x1f09304e90423d7c,0x51391e937d5f1a54,0x91a641f09353911a,0x1891dd5fcd5f2902,0x7d33d5189dd5f569,0x6a1fad2039fad513,0xa51a33f941f51fa1,0xfd5f6c98d5f1695a,0xfb33f12121a41f82,0xc03010e5f8898b24,0xc33fb41f0931e5f2,0xd12e5f99399369ea,0xe5f0e5ffd5f0ea43,0x13e5f28c22cfad22,0x53d4191e5f144e5f,0x89f41f4942489012,0x1906492424202420,0x524ea405e5f151f4,0x493e5f5351f49523,0x3014e5fbd5f01210,0xe5f534501c24f090,0x4326236268910146,0x40493026d24f2642,0x5106040260260292,0x5139693209212503,0xe5f3568a39835603,0x6938909396939897,0xf950513960424009,0x6360404324095009,0x751f026493463632,73048387431352209,0x5f030d33fa51f539,0x3430164fe33f098e,0xc51f1542b51f5795,0x5f03940d8a390103,0x19e5f404a469d8e,0x3513903e51f1ae5f,0x69be5f098a313460,0x5fce5f2921693031,0x3423424291412abe,0x61f2c4030342420,0xf503513930303439,0xf6ce5f2941851f33,0xde5f439291291043,0x23009340e9142c40,0x1ee5f36931213693,0x695e24f201050560,0x3fe5f01290230302,0x310f5f68a124030,0x9f9f24f432430103,0x129211f5f6060500,0x393013933949ee5f,0xe5f473d15661f120,0xa929083d1e5f1820,0x61f4c9fe5f412292,0xc01215605264119b,0x61f406401e61f492,0x2926171f4942010f,0x404932301271f49,0x1032c32c031871f3,0x971f3489ae5f3402,0x92036a71f3694691,0x42421069230b71f4,0x2030303021245253,0x9029049202020201,0x42121022f5f6f4f2,0x210b1d12122f5f62,0x5f3f5f09364f3269,0x123030343030312f,0x120403212123f5f5,0x4242031d91204f5f,0x5f5f351398a39626,0x6212621bb2632601,0xad19da4d26340609,0x89090c341ead9ad2,0x69560958a1391693,0x5f434f642f213509,0xa21a247d212d5fe9,0x9f9603212169622,0x5a6965a610960356,838]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 217 [0x23564d72c1402357,0x6102593571d71290,0x1b593571023571d,0x8e91290259358129,0x57dd71290259350b,0x14025950e5714023,0x2357140259b1d57,0x1451d259357182e4,0x23571425960e357,0x1402a4e35714680f,0x11d5714025935d57,0x40780f2357140259,0xd35714019d593571,0x402331d581405974,0xf828e140235728e1,0x1d581402331d5880,0x331d50b8e9140233,0x129438e023581402,0x3587d71290235ac7,0x129021b35ba81402,0x235814021b3594d8,0x40235a981294e6d0,0x98109d402357109d,0x569a981290235baa,0x2902391d57129023,0x5ba71290250d3571,0x1290235710980f23,0x57129023510e721d,0xf140235714023acd,0xd81423594dca7a80,0x3548e7129402355a,0x140235b80f712902,0xe870ee912940238,0x90e358e912940238,0x1290235698129402,0x57129402c0d358e9,0x3d0235712940c0d3,0xa81b8d402357129a,0x235d57129023569c,0x12940211d5712940,0x235712940274d358,0x40bad23571290f3d,0x9812902a5d356981,0x239c571290239c56,0x9812902fb3571290,0x2357129e1d02356,0xa0e235698129e1d,0x57158d0235697129,0x23db5814023c80f,0x883d140235783d14,0xdb56714023db593e,0x8e914023db581023,0xd80f5714023db50b,0x7140e02356714023,0xf80f57140235e80f,0x790d102356714023,0x235a9790d4021b35,0xe910235689890d40,0xac8971023560b898,0x4023572d89810235,0xe589718b02358971,0x402b1d5897140250,0x8971451d02358981,0x60e358971451d235,0x9814090f02357142,0x980e870ee9140238,0x2352bd7e9140238,0x897140f7d3589714,0x235cad7140c0d35,0x897140235d589714,0x25b3957140211d5,0x5681402356cbd814,0xc025b571a1025b3,0xf5682b14025b5714,0xb56cbd814025b190,0x719b025b56714025,0x25b5a971a1025b56,0x58140c0233958140,0xc2339582b1402339,0x68ab14023568140c,0x233956819b023395,0x57140c0239571a10,0x4023957140204d39,0x568140cc239572b1,0x9546d6814023923d,0x4023958e56814023,0x69d8ab1402395681,0x39562d6814023956,0x6819b02395671402,0x956ca8140f6d2395,0x81a1023956714023,0x402357ab14023395,0x81402339562d8ab1,0x3950b8e914023395,0x14023923d5714023,0xccd714290f023957,0x239546d71402395,0x95714023958e5714,0x239569d7ab14023,0x957140239562d714,0x402395a9714021b3,0x3957140f6d239571,0x1402395ca7e91402,0xcc235814023950b7,0x1402368d568140c0,0x6fbd8140c2356ca8,0xa10c023568140235,0x1b3581402368d571,0x140c235ca7140c02,0x4d358140235fbd7,0x10204d35682b1402,0x5681402368e5681a,0xb10235682b19b023,0x3571402368e571a2,0xb402350b7e92b402,0x97d561402397d572,0x1402356390f81402,0x600e819b0cc23568,0x9b021b3568140235,0xda981021b356ba81,0x23dc56814023587,0xa9819b02356a9814,0x2356a98102356ba,0x6710235669a981a1,0x343d56710490f235,0xd710292d3567102,0x2391d5671023561,0xd356610250d35671,0x6821d10235671050,0xfd02357146fd0235,0x6814023565ad8146,0x90e35681402378e5,0x81ae910235681402,0x35e4d7140235e4d6,0x81402c0d35681402,0x669ca81a102356ca,0x140235590f710235,0x11d568140235d567,0x8140211d56714023,0x4d3567140274d356,0x671033d235671407,0x2e0d35671023a1d5,0xc567102356a4d710,0x67102fb356710239,0xb0235a981e1d0235,0xac714023ded57148,0x23ded5ac719b0235,17797058578192]
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 2062 [0x26f5f29616932093,0x12612122914161d6,0x9229229229229212,0x2842f1081f212922,0x95f62534f1343f21,0x8f5f7f5f6893d5ff,0x947d18961a147d61,0x29f5f12127f5f128,0x25a294029028f5f1,0x2b2d924f4f5a942f,0x2b2612122b2d92d9,0x29229212bb42f212,0x62345f4f29242423,0x2623263622b262b2,0x94d92b423426634f,0x103462b49f5f034a,0x42342890f0242464,0x12b41012b4242142,0x300935798913b10,0x5f3b1cc13b030323,0x1cc79040301cc5af,0x592790317910bf5f,0x69212a16914202a0,0x93ade9729b4da3d4,0x21e94040e9401012,0x581f891e90402101,0xc2189af4fe91e42f,0xfbb2a1695e9cf5fa,0x4045681f43045cf5,0x12f42f781f121426,0xdf5fea890101992,0x199df5f1991ea404,0x56ef5f51743f5129,0x952905157d515179,0x34f943f5bb2a5296,0x92a12aff5f516917,0x9981f8a394bb2a52,0x934601006f353913,0x3632539352300953,0x5879304e95695181,0xd59b3d04067d2a03,0x95920402a0224da7,0xf1518107ceb2a146,0x53106f585834fb43,0x3695295934fc43f1,0x5279a34fd43f2515,0xf297ceb7ad30206f,0x7929d306f206f106,0xbd49f5f79e9343bb,0x15e9595e90bd7940,0xfc81f141e95e9545,0x1044c692a41e9052,0x101e9152fd81f212,0x92ae94c404e9aad0,0xa51053f5406f169e,0x177d610692a5f561,0x1bb2a1296961a696,0x7ceb4c306f2a4c69,0x252f391f5a406f29,79470541455102865,0x5291a9101253f096,0x3b09309784f353f3,0x3031293506f3b30,0xfa91316c13b03293,0x6f61553f61291453,0x40316c4d5f79d50,0x606f16ca91a9555f,0x3035139a9031a910,0x5609646964194291,0x91f2910956095163,0x4f1c34f753f352f5,0x11a6429dd5f129bf,0x1247f5f360329129,0x706f18f5f2292fad,0x204015a65a616912,0x21953f66f5f2941,0x2a95a2a925a2a929,0x52f2040421255a26,0x6f25a2940290215,0x63255a255a2625a8,0xdb7d1c3d87d04035,0x3f60356121040244,0xa9e34f2532d34fb5,0x402901241c53f535,0x3429652f991f5a4c,0x45aa9030bda94a94,0x415a50351706f0bd,0xd71d18212124245a,0x9500908698898291,0x5169906f8c916988,0x3906f014106902d8,0xb06f24ad02d005f0,0x98419b91f4c06faa,0x53f09f9009404848,0x9c9009694040489f,0x9906f24090424200,0xf428424282005f00,0x44f752f2002d2d06,0x2924074e06f4ad0,0x3063f84184d91f02,0x163f16a81818399,0x8181895adf06f018,0x20f06f99d098ad69,0x16f282305f144f8,0x6f5116f02d151284,0xf419e91f41519901,0x9316f489d1d41216,0xf91f4fa46a416f4c,0xa1f5454545696419,0x4f363f263f2852f0,0x81616f516f212124,0x921694545489f1d1,0x52f1a1f2fac916ac,0xad463fc92b90f699,0x16f8ad698e1d1895,0x69c9154526989c97,0x420755f69c94816f,0x1da16f916f422a1f,0x5f4665f242216f8d,0x16f516f094242099,0xf305f344fe1d2827,0x918c5f24b16f7a5,0x242c9616f08f1d25,0xf444f42c16f4ac5f,0xf41542816f458d16,0x6f42425f16f20e16,0x2d25316f04242502,0x544fa52f126f2c90,0x1810141d16fb16f5,0x9c1d644f3569898,0x3453230310969093,0x1226f581316a1030,0x4184955f0403016a,0x18031810326f16a8,0x1663f5a1f51fa16a,0x9526f426f1695aa5,0x94826f726f5626fc,0x4c9926f464545641,0x6fa156a541196a1f,0x44f763f64c9a26f5,0xa6c95fa16a1b26f7,0x2f7a1fc91c91695a,0x2944f844f863f1b5,0x1b26f726f09c1d21,0x212badc26f1c91c9,0x45f26fe26f89d26f,0x136f242036f69545,0xac951963f99d51aa,0xc951299dc9fa1c96,0x1424336f5c9236f4,0x44fc91c9c52f8a1f,0x16a15c9436f1c91a,0x91892691aa6c96fa,0x52c91a63f629261c,0x94c9456c95fa516a,0xe26f826f4fa46a41,0x41fd5f536f41436f,0x5aa6fa156a54c942,0x6ac9b44fb63f6469,0x36f1736f636f4fa4,0x3c94f26fc9454128,0x936f0484819aa1f4,0x82316f8192ba1f18,0x9424936f416f0942,0xf4353930351da1f3,0x343233942c848ea1,0xf0938a3403020935,0x8c240430469190b1,0x6a36f19210900942,0x4f956095142b36f0,0xc40693242e5f090c,0x5603560951034240,0x63f3d52f2b1f4109,0x69358909356c44fe,0x36f242816f501410,0xf42ea501210d36fc,0x19df5f14f36f0e36,0xf1ac154250101214,0x642421e9121e9cf5,0xf61f63f815181862,0x12121a218f15f046,0xd06f416c36f12624,0x1fd36fa36f1ae16f,0xfd44f073f4062f7b,0xf8169025f405fe44,0x605f146f66ad1173,0x41273f61ce5f2918,0x41246f6929129629,0xf1373f19162f8b1f,0xc0f346f6ad519f44,0x45452912958c0f18,0x73f262f9b1f69569,0x31f16f84151054f4,0x4210091015399838,0x20142421f5f10842,0x2812125026f8048c,0xf45154f573f80348,0x2446f1510546f446,0x546f41a646f6928c,0x836f1404746f0419,0xf840499499403402,0x6f48994034794846,0x481581501019970,0x9815994034836f54,0x4e941e910994149,0xf116f29941215994,0x4f362f2b36f1a126,0xf1c06f6941805f25,0x16941873f6105b06,0x412121a20b5f325f,0x4692946f14141269,0x9646f454190c1f45,0x5f61a41973f61016,0x3f616f5f291b5f90,0x1942a412911a41a7,0xa746f41425fa05f4,0x9410492010606011,0x90d05f6060710102,6203449386514]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := decS stop_W 177 [0xa7d61690f0235ac7,0x714023586e740235,0x2d572d814096e235,0x8c02332d58140233,0xd8148c0235b0e814,0x35a98140235b0ee9,0x40235790f7148c02,0x3570a1402343d581,0xf4023570a14092d,0x581990f402357189,0xf023570a1402391d,0xa1402c0d35814a90,0xdca70a140c0d3570,0x8c0235ca81423572,0x58148c05bd235814,0x2de9d80a140235dd,0x40235dd571402357,0x23570a140e0d3571,0xa140fb3571a18c0,0x35a98140235b90f7,0x299d501d7143fd02,0x8148b023501d8140,0xd358153d40299d35,0xf0235a97148b0299,0x14a9d0235a981c90,0x57cd71a9d0235a97,0xd402357cd81402dc,0x8148b02357cd8153,0x6e5a97148b023dc5,0x1402b6e5a971402a,0x35a97140c0d35a97,0x8e0235a981d90f02,0xe7188e0235a97148,0x35c0e814e6d235c0,0xd4e6d02358148b02,0xa714023e90f57153,0x235a9814e6d235c,0xd0e2353ad714f90f,0x8153d402353ad814,0x35a97148b0d0e235,0x53d023564d7140fb,0xa9714020a0f5a971,0xe0d35a971402d6e5,0xe718b023598e7140,0xb8b02357140235a3,0x357148b0235ca819,0x235a7da971a18b02,0xf71401a0f235740,0x40235a971402352a,0x571402353a0f7a8e,0x2d35a9714a0f4023,0x714035a2da971409,0x56a0f71402355a0f,0x1402357a0f714023,0x35a971402358a0f7,0xa3d0235a98140f7d,0xa971403540da9714,0xb1d9a0f57140da35,0x402b1d5aa0f71402,0x5ba719b402b1d571,0xa0f51d2361402b1d,0xf71451d2336e614b,0xda0f357140235ca0,0x7140235ea0f71402,0x402357140235fa0f,0x721d14023570b0f1,0x2343d58140235b3e,0x57d140235757d140,0x23571402351b0f7,0x14023c3e572b0f14,0xb0f573b0f1402357,0xb4e23510d8140234,0x14028bd3510d8140,0x55b0f714028bd357,0x6b0f140235714023,0x3ed71402353edba8,0x1402391d58140235,0xe57f4d1402357f4d,0x2357b0f714023d3,0x23571402350bd714,0x247d35ba88b0f140,0x58140239b0f57140,0x7d35721d140247d3,0x140235ab0f814024,0x5714023bb0f5721d,0x2355ad81402cb0f3,0xf02355ad81db0f40,0x1402fb0f35714eb0,0x1c0f61402350c0f7,0x91402e0d35810235,0x358e914023540d8e,0x402fb358e9140da2,0x581402352c0f7e91,0xc0f813c0f402c0d3,0xc0d3581402c0d354,0x2c0d356981a1402,0x2357140235e3e714,0x23540dca81a1a3d0,0xa814235a4dca7140,0xd235ca7140da235c,0x140211deed5714e1,0xf57140211d555e7,0xd56c0f7140211d5c,0x40237c0f57140211,0xd3581402358c0f71,0x5ac0f819c0f40274,0x235bc0f7140274d3,0x57140235cc0f7140,0x3ec0f5714023dc0f,0x7140235fc0f71402,0x381d571402350d0f,0xe57140281d561402,0x40207d3571402362,0x358140da2a5d3581,0xe6e56981402fba5d,0x140da239c5814023,0xd0f714e1d0239c58,0x1d0da23581402351,0x8140a0eda235814e,0x56d571402356d569,0x4e1d02fb35814023,0xe5698140235f3e71,0x28fd3569814023b8,0x35714023b8e57140,0x232d0f5714028fd,351995450947348]
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1423) (nx := stop_x_6) (decH stop_P_7 1153 [0x21012102941042a,0x49129229b46fa46f,0x20890262462f2c1f,0x9e36fac012304929,0x21f910f36f525104,0x2290129242120209,0x9029012142021229,0x3232021c46f31032,0x6f21040493232021,0x35030135295301d4,0x320242424202039,0xf3922920402010f9,0x9320213060515c1,0x5035142902913202,0xf46f14505e46f212,72638206356375283,0x415156f03ea23141,0x256f356f6741256f,0x156fcadf46f67329,0xf056f256f5b0356f,0x6f53109104ea57b5,0x5303556f51049345,0x5314545103ea0493,0x56f4190656f60329,0x26404ea756f556f4,0x56f6402060505139,0x6910303419756f36,0x13856fea60913293,0x6fea11a3103ea009,0xf09131a11a091395,0x3513856fa56f6956,0x346213c951b73f50,0x12134ea40b56f419,0x96420f2926103693,0x340292104942404,0x3230313134106092,0x53893131a33913ea,0x3520534049404324,0x5453026305c56f60,86844965523917108,0x20210671d75f056,0x2390702902904952,0x10806f0b40ac1f49,0x4920202902049020,0x4932924009290290,0x1452316953290290,0x21c73f6030a92639,0xe73f09030d73f1a9,0x5103023103046f3b,0x73f5123209312503,0xa38909318510351f,0x30354f1310609f9e,0x1083f6101a454f32,0x493ea0091030126,0x3041d9154581202,0x9030151d91183f6,0x146fef5f015f554f,0x20351283f5103231,0x1209329230209579,0x6f51a951383f5035,0x5452012932909334,0x3f61526901050601,0xff5f510304106148,0x9106013951035031,0x5124369603069613,0x421016955a6965a,0x7ad040401204969,0x9c2fc2040404d56f,0x14040401ec040404,0x6921510541040690,0x41ae56f142152921,0x51583f503051106f,0x92fc2f56f3029320,0x46f5053053953502,0x9066f20e56f29c26,0xf306f604303654f6,0x7505ca4f05607746,0x5f0460751915f056,0x7151195f0567118,0x1410510567502056,0x6961069510142104,0x750205601415a65a,0xf901261a10510560,0x83f5125035109209,0xf21c96c5f560351a,0x1b83f212562f12e1,0x589c9166f562754f,0x513e1f39aac9d56f,0x30514e1f3901060,0x6f415f539946f415,0x15f2903c2366f026,0x66f13c6929129015,0x615f021092b941a3,0x9410609104016901,0xa0404042466f109f,0x266f13c404049c22,0x20351c83f51b901a,0x129102a040457c5f,0x10291c51d83f5035,0x513940466f120103,0x6030410613901050,9049470413051449]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 2193 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[205,210,159,204,206,132,177,161,131,81,175,146,26,38,44,162],[166,36,167,209,127,37,160,129,123,199,125,119,86,116,143,126],[23,124,11,195,141,196,10,100,140,113,115,137,16,1094,12,13],[1,15,144,20,142,108,178,105,25,80,114,136,24,39,21,201],[28,79,30,158,109,9,180,208,27,1034,1061,191,31,17,22,102],[103,111,19,1033,1052,1053,1085,1086,1121,1140,1141,1171,134,1209,1269,130],[1601,1603,1693,147,1856,1859,1916,2006,2012,2013,2322,214,323,369,446,492],[536,573,574,727,770,834,951,988,1029,1030,1031,1032,1075,1143,1196,85],[1721,1843,107,110,216,217,221,233,237,267,325,354,18,29,447,451],[459,463,471,32,495,522,578,586,611,617,668,729,760,836,842,858],[862,897,954,980,1056,1100,1116,1139,1142,1259,47,48,49,1467,1512,95],[1604,52,1703,56,57,59,63,1936,1961,2014,2052,2114,67,2225,72]]
def stop_d_8_0 : List (List Nat) := decS stop_W 46 [0x9023997141902377,0x34b61419237a6141,0x714190234a714192,0x90237c71419023c9,0xa3614190233a7141,0x14eb190237141925,0x923b961419023b97,0x2371419025937141,0x4190238971294190,0x21b371419023671,0x970a141902371419,0x190235c71419023a,0x3ba719b419023714,0xe914190237141902,0x2349614190230b7,0x2371422d19023714,0x4190236971a14190,0x236141902313d71,0x7971402377972a14,0x40234a7971402399,0x7c7971402379c971,0x714023793a714023,0x23b979714eb02379,0x7971402593797140,0x4023798971294023,0x1b37971402367971,0x970a140237971402,0x235c7971402379a,20]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1511 [0xd73bb3d7d0f22d09,0xd0f0ad0f73a73ac3,0xb22d090d3d7cd0fb,0xb0e0ffd0fed0f093,0x3e0f2e0f71e0f193,0x3b093b090194e0f0,0xf0922d6e0f705e0f,0x23ae3d27b8e0f7e0,0xce0fbe0f0ae0f23a,0xf097b22d090f3d2,0x19200f0ffe0f2ee,0xf201f0f7b097b09,0x40d0940d3f0f092f,0xf0f5f0f40d4f0f09,0xf9f0f08f0f7f0f6,0xfcf0f0bf0f40daf,0x990d0990db3d09df,9006168178397392,0x90d301f201f0101f,0x93a601f501f0401f,0x9801fe3d701fc3d1,0x4d4a01f901f0ab0,0xbc01f093a09ab090,0x1f0e01f4d01f74a,80971376328507807,0xf111f3a093a70470,0x90311f3a5c09211,0xa2411f093a5ced0f,0x95c0901920511f3,0x1f711f03a0611f5c,0xf393a911f394a681,0xc11f719b11f79a11,0x3a04d39f3dd3d079,0xd11f0394f0ffd0f0,0x9390390e11f71939,0xd0950d09cc0950d0,0x1f121f021ff11f50,0x1f50d421f321f022,0x9609721f621f052,0x1f821f6cc6030206,0x9030a21f6063a92,0x6090c21fb21f63a6,0x30419d21f4609609,0x1f60960960960960,0xff21f09b3d6030e2,0x1f231f131f6cc031,0xee0f090e0f431f33,0xb11f411f09c01fcc,0x1f631f531fccd11f,0x1fa31f931f831f73,0x1fe31fd31fc31fb3,0x2c3d4141f041ff3,0xe0f1e0f1904241f2,0x19424daef0f5f0ff,0x26462043a0a190a,0x4441f204ea32d2da,0xa531ff11f190214d,0x1921932d2641f3ad,0x741fda41941941b2,0xff0f6f0fd9272424,0xd970841fd01f3a1c,0x631fd21f2021fd97,0xf2941f3aea3a641f,0x93a0b41f3a9aa41,0x1fd41f7c41f3a63a,0xa0051f3af41f1ce4,0xada251f3a7a151f3,0x190351f3a4a03a63,0x7a77a74a001f7f0f,0x51f3a2731f19121f,0x1f551f7eb2192194,0x69e3d23a751f4a65,0xa51f951f0209851f,0x51f4023ac51fb51f,0xa09f51f462e51f6d,0x61f061f02da32d2e,0xf2e0f0361f24d21,0x1f8f0f690f0f23e,0xf69511f2e01f4ea1,0x831f4221fe11fc11,0x61f451f3a32d2ea2,0x61f661f45b561f24,0xf24861fea4694697,0xa606b392a61f4961,0xf79c61f3ab61f394,0x41f19931fe61fd61,0x24e0ff61f79461f9,0x2f01fcb201f9f0f0,0x321f0f3d20071f6c,0x42d3f61f02a31f3,0x3062271f093203c3,0xf571fcb471f371f6,0x24d23a771f230671,0xf190d3d342d6b33a,0xf14d36b063630871,0xb71fa71f3a33a971,0x301faf0f19cb42d3,0x1f19421f0190196b,0x561fa41f196b3b3,0xb3030fbc71f042d3,0xbe71f009030d71f6,0x1f394a6009f71f0c,0xc31f79181f393a08,0x9609281fc71f792,0x481f381f661f3a6,0x1f603a581f63a603,0xf60881f781f60968,0xb41f746096090981,0xa81f6096030761f4,0x551fd41f4606030,0x90609a64ab81f796,0xa6e81fd81fc81f00,0x60f81f393a034d64,0x1f39679651fe41f4,0x34d390291f191f09,0x4a491f391f399a79,0x1fbf0f1f0f05e0f,0x21f521f611f011f4,0x41f741fd31fe21f8,0x71f571f861f751ff,0x81f581f281fd71f6,0x91f591f091fb81fa,0x31f7939891f791f6,0xa7943a4a91f991fe,0x3a08b591fb91f394,0xc7bc501fcf0f0270,0x31f3621f03ac91f6,0xad91f230961f3a2f,0x93a07bc2a3e91f3,0x691fbcf91f3a63a,0x6c004d43a8b3a03a,0xd2a1f1a1f14d0a1f,0x646404a1f3a1f24,0xf2f0f06e0f3a08b,0x21f03a048b601fdf,0x51f3a48b0041f47,0xf8b047c4030a61f4,0xf5a1f03a0891f791,0x393a7a1f394a66a1,0x8a1f03a792141f79,0x1f0bba1faa1f9a1f,0x1ffa1fea1fda1fca,0x3b1f2b1f791b1f0b,0x7b1f6b1f5b1f4b1f,0x44d7904a9b1f8b1f,0x1fcb1fbb1fab1f79,0x2d098a1f0c090cdb,0xc1f72a12a54d75,0xd09064d12c1f1c1f,0x76c1f15c1f4c1f52,0x9019c1f08c1f7c1f,0xa1f8c098cac1f700,0x72a12a74d752d099,0x4d1ec1fdc1f0cc1f,0xfdc70d1f152d0908,0x2d1f700901dc01d1,0x54d12aaa1f9c099c,0x1f0094d1f74d3d1f,0x92a09094d16d1f5d,0xd1f19d1f48d1f710,0x92a130d0470090a,0x1f2a09cd1fbd1f2a,0x9ba1f30d5c0910dd,0x1ed1f2a092a4c1f0,0xe1f792a0090fd1f,0xa2e1f1e1f079260f,0xa4d04e1f713e1f02,0xa4d02a94d84d64d0,0x605e1f715c1f0a90,0x30419dc40609ca1f,0x7e1f6062a6e1f60,0x62a609da1f6cc603,0xf10960909e1f8e1f,0xa1b0300960304ae1,0xe1f1054d1ea1f1bd,0x142a0d1f6c1f190b,0x4046164012a0a10a,0x1ee1fde1f015b62d,0x1f1f2a1900f1fb4d,0x1943f1f2f1f162d4,0xf9a3a9a2a42a4194,0x1f8d1f2ad9dc7fa1,0xaae1fdcd97d9704f,0xfdc5f1f2a5b1f1f2,0x1f762a07f1f2a6f1,0xf2a0af1f2a9f1f8f,0x2acf1f17a2aebbf1,0xb0df1f2a02a62a1b,0xa17a7190b1feb4ae,0x2fff1f1ef1f2a197,0xa5b2a202f102f700,0x2f6974d41b1f5be,0x2f502f402f04093,0x4046464042a702f6,0x4902f802f041b62d,0x8c1f7c1f0b02fc4d,0xf2a9d1f4691d1fdc,0x6945e1f4e1f69ed1,0xdcc02fef1f2a62d4,0x469f02fe02f4d02f,0x2a112f4012f2a469,0xfb079120f212f79,0x1512f412f0312f2a,0xb3c612f0c02f5f1f,0xf0dc09c1f2b1f3cc,0xd30712f99fd1fad1,0xf0ff1f2f1fdc3084,0x30630303072d3612,0x32a3a12f912f0306,0x172dfb32ab12fc4d,0x1061630c12f1064d,0xe12f2a12ad12fb4d,0xfb6bfb3c72d3f12f,0xf6f1f19010193b1f,0x303022f072d30d02,0x979bb0f122f7930,0xa009322f03c222f0,0x2fdc3f1f422f02,8944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 46 [0x3ba79719b4023797,0x97e9140237971402,0x2d023797140230b7,0x6971a14023797142,0x237913d71402379,0xd2d2378140237714,0x6b78140239978140,0x78140237a7814023,0x40234b7814d0d023,0x234a78140233c781,0x978173d402378140,0x1402338d7814023c,0x233a7d981402378,0x237814025a37814,0xd7814023b97814eb,0x1402593781402342,0x238978129402378,0x4023781402367814,0x237814023a970a81,0x819b40237814028d,0x23ba78140236ad7,0x3ca7e98140237814,0x23714023fa681402,0x68140236971a8140,0x14023709714f9023,0x99097140d2d23097,90110935174299683]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1351 [0x22fe02f2a096b1f6,0xf602a62a030622f5,0x2f822f6097b1f722,0xf1f74090a22f6092,0x7930096030f02f47,0x8f1f4609a64a8b1f,0x9a644d796060102f,0x22fb22f0099b1f79,0xf1f4e22f02ad22fc,0x220ff22f79202f9,0x7c042a4132f032f,0x707ab1ffc3afc02a,0xf2a0302a232f9970,0x432f332f2a030012,0x7c2a7c2a02a062a0,0x2fb4d532f99094d4,0x32f832fc4d732f63,0xf7c8b7c2a0646409,0x2a042d1f0ac1fbb1,77393176598036544,0xf09aa32f792a0403,0xa02a0792ac32fb32,0x6f32f07b92d82d02,0x342fd4d142f0042f,0xf0642f542f442ff9,0x3be4d942f842f742,0xfc42f92d82db42f0,0xf052ff42fe42fd42,0x52f352f252f0b152,0x52f752f652f552f4,0x3bb52fa52f0952f8,0xe52f3bd52fc52f0,0x2f390c3b062ff52f,0x9f9162f039207bb4,0x62f03b92d82d3903,0xf2f92f9f4d206262,0x762f662f562f0462,0xb89a62f005d2862f,0xc62fb62f092d82d7,0x2fe62fd62f207b02,0x72f207b0072f20f6,0x8c372f20272f7b01,0x572f39472ff903b0,0x72f0772fb62f672f,0x90bb72fa72f972f8,0x72f0f9d72fc72f03,0x82f0b40d89f72fe,0x2f382f282f182f79,0x682f582f07940d48,0x82f039882f782fc9,0xb06060606039f99,0x90d060b82fa82fc9,0xf9d82fc82f0b060,0xf79f82f0b4a6e82f,0x9392f292f192f092,0x4d592f492fd4dc9f,0x6c96c90792f692ff,0x92fa92f992f892f0,0xfab89d92f015dc9b,0xc9039f9c62f0c42,0xf0f92fc9e92ff9c9,0x2fab0c9ab1a2f0a2,0x42f09cab0c9f902a,0xf4a2f3a2ff90bf9d,0xf939f90396a2f5a2,0xf968a2f7a2ff9ab,0x42fe42f5c09a2ff9,0x5c0f90f9772f02f,0xa2f20ba2ff9aa2f2,0x95cf90da2f5c0f9c,0x39abfa2fea2f05ce,0x2f39039c9f9c90f9,0xb2f1b2f0b2f0b005,0xf5b2f4b2f393b2f2,0x9b2f08b2f7b2f6b2,0x2f39f9bb2fab2f39,0x39f915d005de4dcb,0xeb2fdb2f0390152f,0x60390390c2ffb2f,0xd3c2f2c2f01c2ff9,0x6c2f5c2f4c2f7950,0x950d9c2f8c2f7c2f,0x2c90ac2f602252f7,0xbc2f6230205c2f60,0x649230cc2f606f9,0x2fec2f6f960dc2f6,0xc9d62f0352f60fc,0xf1d2fc90d2f6aa2f,0x306cc3d2f60302d2,0xa64d2f0f90604960,0xc97920d2f5d2f0b4,0x52f0c96d2f202d4d,0x2f872fe62f2552f4,0xb2f8ac92092fc918,0xc9620c9f9dadb2f0,0x8d2f28aeaa2d2026,0xc926c2fda0225dc9,0x2f28aa2d2f9ad2f2,0x2fdacd2fc98ac9bd,0xf2652f1b2c92c9dd,0xfa82f782f282f972,0x1a0ed2fe92ff9192,0xf27c2f1ceb2f1b2f,0x21af9eaf9ad2f1d2,0x6f900e2ff91cfd2f,0x3e2f1c2e2f1e2f1a,0x5e2ff91a1c4e2ff9,0x9da6e2ff90f99a1c,0x2f4a07e2ff90f96f,0xf882f382fa72f275,0xf2b2f6af9292fb82,0xf92d2f28c2f4afb2,0xaf94a9e2f26a8e2f,0x9ce2f4abe2fae2f6,0xee2fde2ff4d2ebf,0x2f1f2f0f2f02fe2f,0x9626c902f93f2f2f,0x2f4f2f02daa2d20c,0xb935d27f2f6f2f5f,0x952f852fea899f2f,0xfc9482fb72ff62f2,0xb9c9ba2f2f92f392,0x929c2fea0c2f3b2f,0x2f2b98e2ff9a2d2c,0xc9b9cf2fbf2fc9af,0xf2f2c9ef2feadf2f,0xa52f5bea2003fc9f,0xd20103f9920a2f02,0xb320cbb2d8923005,0x3f289630620303fc,0x3cb893f935d2f940,0x3f990e4d3cbb2d89,0x603f25d306363050,0x2d3803f703ff93f9,0x2f072f0b52f6b89b,0x3039894b2fca2f1a,0xf2f9e2ffd2fbd2f0,0x3f6b30306bb2d89a,0x3f0fb6ba03f8990,0x60679c9f9c9c03fb,0xc52f79f9d03f794a,0xbf2ff960e03ff902,0x96f90230013ff03f,0x3f213f049113f60f,0x92413f0b4a60f931,0x613f513f60679f97,0xd52f60813f60713f,0xf9c960f90c9172f0,0xf96030cf2fc90e2f,0xf1e2fc9604960306,0xa796913f79679ae2,0xf9b13fa13f09a64,0x3d2f034d04a6c13f,0xdf2fbe2f2e2fcd2f,0x4a7967960bd13f79,0x52f09a634d796796,0xf06da2f2a2f272fe,0xfef2fce2f3e2fdd2,0xf913f0606903f303,0x2f52ff13fe13fd13,0x23f99899b2f0f90,0x3f89ff2ff9230f9,0xfbc3223ff9123f2a,0xc89bcf9896f90e13,0xf99015d3bcf9893b,0x5d523f423f25d323,0x9063630723f623f3,0x90c9372f0062f8bf,0xc94e2ff9c903039f,0x13f8b3c98b89003f,0x823f8b898b0f90f,0x3f39b23fa23f923f,0xf0f23fe23fd23fc2,0x3f233f79133f6033,0x3f633f533f433f33,0x33f09a933f833f73,0x3fc33f79b33f606a,0x4d394af33fe33fd3,0x823f0c143f043f04,0x149343f08cc2d13b,0xa9e91e9a945d1049,0x43f743f643f0543f,0x89b43f055d1943f8,0xd43fa90c2d1c43f0,0x53f053ff43f0e43f,0x3f353fa9253f1011,0x653fa901553f045,0x43f0000f39753fa9,0x9853f04c14c108cc,0xcc2d17b923f8c0e,0x965d1049149953f0,0x53f0b53fa9e91e9a,0xf0c2d1075d1d53fc,0x9063f1014c0a9f53,0x3fa9014c0163f4ca,0x200f39363fa9026,0x3f563f0463fe900c,0xf863f1763ff53f66,2403]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 49 [0x23097140237a097,0x7140234b09714d0d,0x234a097140233c09,0x97173d4023097140,0x2338d09714023c90,0x97d914023097140,0x4025a3097140233a,0xb909714eb0230971,0x1402342d09714023,0x230971402593097,0x9714023890971294,0xa140230971402360,0x2309714023a90970,0x19b402309714028d,0xba097140236ad097,0x7e91402309714023,0x402309714023ca09,0x99814023690971a1,0x1402759971402375,0xd023758140235997,0xd8141cd02357141c,0x23545d7140237545,0x5714023780d58140,0xd40237581402380d,0xb8140237502d8120,0x40235bb71402375b,0x375814023707e581,0x86a14023576a1402,0x3501d7140237501d,0x7140237561d81402,0x234a758140d2d275,320]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1495 [0xa23f79300fa63f79,0xd63f0e9c63fb63f0,0x90f63fa91089e63f,0xf273f4173f073f04,0x23f490e9473f0373,0x910490490490490b,0x79400f573f3904a,0xf873f0e9773f673f,0xcc73fb73fa73f973,0x73f45d1e9abe23f9,0x4914940e73f65dd,0x901085d1083ff73f,0x383f4283fa91040e,0xf394a9040483f1,0xf583fe90e9d43f05,0xd0e90883f783f683,0xfe99ce91f9f23f30,0x3fe90e949a83f983,0x3fe43f1890c83fb8,0x901d83f0e90e9076,0xe90e90f83f1e83fe,0xc193f093f0600f39,0x700f3904a940e909,0xf393f293f0f43f39,0xf793f693f593f493,0xfb93fa93f993f893,0xde93f39e9d93fc93,0xf0e985d75d55d0a4,0xa3f790f93fa91053,0x90490033f79820f0,0x3f3a3f2a3f01a3fe,0xf64906a3f5a3f14a,0x407a3f4904c0153,0x3f4c40494a3fd83f,0x49e99a3f490308a,0x6133f49030aa3f49,0xf49e9490ba3f1049,0x1890ea3fda3fca3,0x40b3f1fa3f490101,0xb3f79301b3f49030,0x3f0e9049079920f2,0x5b3f4c4b3ffa3f3b,0xf1045d1da433f1b0,0x3f4063f253f106b3,0x1e98a293f14e997,97903624965395604,0x418a95d19b3f8b3f,0xf1d2d4bb3fe94b3f,0x4e9db3f48a48acb3,0x3f4ca9f9533f9ae9,0x283fa73f273fa986,0xf1a393fa90eb3fe9,0xbbb3fe90b3f4c5a3,0xc3fe9fb3f4c1ae95,0x2c3f1c3f1a49e900,0xfeb4c3fe903c3fe9,0x1b5c3fe90e94a633,0xf106c3fe90e949e9,0x16a493fa9b73f373,0xf17c3fe95b3f8a3f,0xc3f9c3f6ae96a8c3,0xf65d4ea733f5be9a,0x3f04dc3f0cc3fbc3,0xe91d3f0d3ffc3fec,0x1bd2d40449449404,0xb9a5d43d3f2d3f04,0x3f163f4c453f353f,0x9383fc73f4f63f96,0xf93f593fb94e83fe,0xc3fe9d2d44c46a3f,0x3f6d3f45d3f4cb97,0x49d3fe98d3f4b97d,0x3c89833f3cb9ad3f,0xf83f483f04c0553f,0x5d30bd3f9989693f,0xd898c3fcb3f4c307,0x4930dd3f893030e2,0x93fd3fed3f894930,0x2dfb3e90e3fa5d3e,0xe3f1055d189933fe,0xe3f95d1049149301,0xd34e3f3e3fe91e92,0xb3f10301010189e2,0x893030e2d895d3ff,0xa33f79a20f5e3f79,0x4904e947e3f6e3f0,0xfe90a90a96490e90,0x9e3f6d3fe90408e3,0x890e949e9030ae3f,0xde3f79ce3fbe3fe9,0x9fe3fee3f079b20f,0x96b33f490e90e90e,0x2f3f1f3f0f3f4904,0x263f653f03f3f490,0xf40c3fe94040e904,0x3f7930e9490307d3,0x1c3f44909a794ac3,0xf44d794904909c3f,0x3f4f3f0d33f79c90,0xb3f1b3f6f3f0e95f,0xd3f8d3fac3f2c3fd,0x9fc89043ffc7f3fd,0xe98f3f99a90a90a,0x9f3fe9899d3fe903,0x989e98949e90af3f,0x99085d489143f7ce,0xddf3fcf3f95dbf3f,0x944940ff3fef3fa5,0x904363f0753fe904,0x3fe9404089b93f0e,0x7f3f89489ad3f43c,0x2d710004f70910e9,0x1097090104f70918,0x1204f8aa70910709,0xd192d21252d122d2,0xd8404f304f7092c2,0x925923d13d703df2,0xd85829809817b25,0xd80988c7b8c7b39a,0x3974375920098000,0x6709343ff32f191,0x4f7071909719037,0x30474096094960b,0x1730c04f60629656,0xf710e04f70d04f10,0x710370961042f7d0,0x62960967f04f0709,0x10949b3d60014f65,0xc13ba93009603047,0x114f19291142f710,0x4f0414f314f7214f,0xf714f15614f71951,0xf1a14f71914f7814,0x159a54914a565b14,0x45d1d4dc954dc3d4,0x14f5056c0db0d5c9,0xa10a1519890f14fe,0x747591591b5d5190,0x4f7d9342fa97a954,0x2224f124f757aa61,0x24f71324f7aa7aa7,0xf624f10d78709714,0x95924fa90824f724,0x10c24f7b24fa24f1,0x4fd24f72971442f7,0x4f71034f71f24fe2,0xd709729a9234f113,0x434fa90710d87033,0xd24f75769542fa97,0xf734f759634f534f,0x34fa34f934f71834,0xd569549565c34fb,0x4f5056509529e0dd,0xc1fad0fc959a90f3,0x3f4642fc94d20f50,0x97044f569597c954,0x9244f144f5746976,0xf54747444f5344f5,0xf4b19010c13b1544,0xa44f944f7844f744,0x3990707b44f07190,0x742f11c1fbd0f399,0x4f39139743f643f,0x124f714f030104f3,0x31b44f01534fe24f,0xe44f304fd44f0c5d,0x54f154f054f1f44f,0x4f08354f1054f092,0x901654f01554f45,0x4f954f854f08754f,0x9434fb54f7a54fb0,0x3992c1fcd0f39939,0x570f842f3570f399,0x49363493943f843f,0x4fd54f0104fd5d39,0xf0d99064ff54fe5,0x64f364f264f03083,0xf0764f3664f564f4,0xf303083964f09864,0xf30630630b64fa64,0x2935e64fd64f0c64,0x1c5d4b329f64f53,0x942f71d5d70074f1,0x4f71174f01c5d371,0xde5d149139491027,0x2912975106163001,0xdd3d3111dc5d9957,0x9071955de4d3a964,0x103b0307030f5d71,0x843d00911dd5d00c,0x974f7009874f0090,0x4f0404fb43f39039,0x1634ff24f224f81,0xb74fa74f404f174f,0x92091701d74fc74f,0xfe74f09c43fb42f3,0xaa80d44f15921f74,0x42f7105920084f09,0x729195129129151c,0x184f19aa10d54f15,0x7109710284f7214f,14415]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 56 [0x375c98173d402757,0x758140275c971402,0xd91402757140237c,0x2753a714023753a8,0xb9814eb023758140,0x4025937581402375,0x237581405937571,0x6814023758981294,0x8140375671402375,0x1b375714021b375,0x5a980a1402375814,0x14023755c8140237,0x40237581403755c7,0x7581402375ba819b,0x4023750b8e914023,0x37581422d0237581,0x14023756981a1402,0x59358140237513d8,0xd2d235898140d2d2,0x7140d2d235a98140,0x23517e7140afd235,0x81a140d2d2358140,0x23757140d2d23569,0x714c3d0235998140,0x354d0f714c3d0235,0x9814023566d71402,0x23599815cd402359,0x14012d235714012d,0x2357ea140235998,0x98140235d6d7ea14,0x56b997140f9d2359,0x8140234a59981402,0x7c599814023599c9,0x140235993a814023,0x3599814023599b98,0x1405935997140259]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1848 [0xd43fd42f392092a9,0xa090e44f7484faa7,0x90684f20584f098a,0xaad0d1aa1784faa0,0x84f7b24f884f1951,0x44f72971e42f7109,0x10910970910e54f0,0xd33daa0a84f7109,0xf1ed0f21b84faa8e,0x2e43f1f42f2124c1,0xff44f19734faa709,0x4f1d84fc84faaa74,0x4f094f7f84f212e8,0x100c13b1294faa19,0x1df54f071904bf0d,0x70707844f494f192,0x3931d3931d3931d0,0x931d3931d090b31d,0xf914f09f43f052f3,0x54f0834f034f324,0x4f694f594f09274f,0x4fa94f994f894f79,0x9809d94fc94f0b9,0xa090a4ff94f0e94f,0x8104b121d1a4f09a,0x64f0719039701010,0x8943d01397097010,0xaa1aa7081801081,0x905c1f1fd0f39109,0x7070053f152f39a,0x19b74f01254f154f,0x4f04a4f3a4f72a4f,0x194246a4f707015a,0x4240153f252f198,0x8719108190921903,0xf7d04f1909101980,0xe0f09108a4f17a4,0x103049b10961352f,0xaa4f09a4f1909109,0x9109151452f19109,0x8a264f15129190a2,0x694f2f2d114f1091,0x20d17190ba4f1819,0x450fea4fda4f153d,0x450fa976c1f11e0f,0x2d1450f253f1552f,0x4f70a291290900df,0x74f454f934f7aa42,0xa70a0b4f1fa4f01c,0x90a2a4f1794f0a7a,0x11b4f010d53d20d1,0xd4b4f3b4f702b4f,0xd9652fa97a920d72,0xa364f5b4f7aab5d7,0xd871894f787aa781,0x4fa907b4f76b4f10,0xf1909151aa09aa8b,0x2f710ab4f741da24,0xa464f144f7297175,0x4f1bb4f71994f716,0x9eb4fdb4f8139cb,0xc4f0198fb4f33d78,0xe0f63d8a92424080,0x92353f852f17c1f2,0x4fb9429212516946,0xc84f2121698f5d56,0xd9a4f873a4fa94f,0x81c4fbb4f71753d2,0x5c4f4c4f3c4f2c4f,0xc4f7c4fa963d6c4f,0x76909ac4f699c4f8,0x53d20d78cc4fbc4f,0xa90ec4f8dc4f041d,0xa978c1fa93e0f63d,0x2f63da9670f7670f,0x14f7863d453fa995,0xd74f554f7134faaa,0x97d84fa84faa384f,0xc4f7694a4f7b94f6,0x20d2d4f1d4f0d4ff,0x3b174d4f20d3d4f7,0xa104b109101010c1,0x4f109664f01244ff,0x5d4f71901003d74,0xc4f6b4f17d4f6d4f,0x100900903d390391,0x84f654f0a34f624f,0xf2992999d4f8d4fe,0x1553fa52f9c1f4e0,0x2030592590302398,0xa4f0815a4fc94f20,0x17bd4fad4f80808d,0x190074f10910094b,0x91b52f19181cd4f7,0x901764f31344f5a1,0xb02c4fd94f684f18,0x9ed4fdd4f00c103,0x4f7009fd4f0843d0,0x82059259020390e,0x4f010cb4f8ea4f02,0xf083902e4f39091e,0xfb34f234f724fb14,0xaa09c52fa97a9f84,0x4e4f7aa3e4f444f7,0x1fc4f3c4f7097203,0xf70706e4f785e4f7,0x768e4f76739717e4,0x7871ae4f7099e4f,0x9653fd52f74306d7,0xf709709030572970,0x3903434700d4f4c4,0x6f04f13d00c013b0,0x4fa64f854f04ba40,0x9094f13d0616b0,0x70181d4f3b4faa4f,0xfce4f00c103b006d,0x8fe4f009ee4f1de4,0xbb423d0390f4f701,0x94f23db64f954f04,0x90392d4f4b4f0091,0xf1f4f05900c013b3,0x59042943f4f012f4,0x80294faa4f4f0090,0x2f7a90751d020d01,0x4f3544f72970a9f5,0x4f7aa6f4f78907c6,0xf5c4f7aaf94f727f,0x9f4f788f4f7103d4,0xaf4f514139151d70,0xdf4f434fcf4fbf4f,0x1005f09ff4fef4f1,0x5f305f8205f105f,0x7006d605f505f194,0x62fac1f6e0f3434,0x29824f404059753f,0xa4faa0590305c34f,0x6c4f7b4f20d6a4f0,0xf700c103b0704d4f,0x905f009805f70705,0x70397b05f10a05f8,0x207070aa7d64f070,0xd2120219c05f121,0x92d05f1921212190,0x2121219219121209,72340551332922865,0x394090b491651391,0x52918509853f162f,0xf05f509012058209,0x9290508089395090,0x8081810084f3903,0x992020015f992992,0x55999202920115f,0x5905906c0215f59,0x980c3b0c3b02059,0x4b111dd5d057aa51,0x1d121d09aa098090,0x1d7009018010d874,0x7e0f720370819435,0xf707953f262f1912,0x9498e0f60415f315,0x4096098304740960,0x96730515f6062965,0x94960615f6562960,0xdd0d849565230680,0xe3d410715f5056e0,0x9719265d1f4d274d,0x72aa725474786916,0x2a92915f815f7528,0x2072a15f0900d287,0xfb15f8257292a959,0x2000d272a9272c15,0x2652a959207d15f8,0x62f2cc1fae0f4549,0xd5050a272b53f44,0x950a70a7e15f57b,0x5f2f15f582475292,0x47470125f5056502,0x3204f004f899385,0x1fbe0f0b15f815f8,0x1c53f662f562f2dc,0x8225f0101808212,0x415f0425f325f808,0xf38399259259525f,0x50f399399ec1fce0,0xfd53f3862f762f7,0x4f394936349375,0x5f725f625f08204f,8331696991788930,0x30c25fb25f8304b3,0x9d25f889308038,0x30630f25fe25f303,0x235f0135f3035f06,0x139829335f532935,0x8358298086f0d849,0x5d3284df3d31a0d,0x83930780807875d,0x80c15f915f8a0d08,0x8a62f3908c017b39,0x1590592080435f80,0x9625f8ca8f74f098,0x3fb62f3920910980,0x12915105920098f5,0x725f15729195129,0xf7535f1981c62f71,0x735f71097190635,0xf19815129b0d1291,0x2919aa10935f2835,0x5f21270825fe15f2,0xf397190801d139a3,0x35f198018c17b925,0x394b10810701907b,0x5f0721d193970101,0x5f159212107019a2,0x9103049b10910c3,0x35f08101d62fee0f,0xab25f219d05f109d,0x90120219f2d12128,0xf41df2d192121821,0xfa9291292f35fe35,0x1f1fe0f21435f225,0x12063f1e62f2120d,0x2018190a10a70a10,0x9259145f045f7021,2709]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 57 [0x5699714023599898,0x714021b359981403,0x3599a981401b3599,0x98140355c9971402,0x3599ba819b402359,0x8e91402359981402,0x235998140235990b,0xa1402359981422d0,0x13d8140235996981,0xad0235614023599,0xd356140260d3571,0x97b6d14023571026,0x256b3a7140256bc,0x6b8140259356b814,0x2356b89812940235,0x6b81402356b68140,0x2356ba980a140235,0x981a1402356b8140,0x2cd23571402356b6,0x96d71402357b7140,0x63b1402357140235,0x40235b5d63b40235,0x937a5814027a53a7,0x12940237a5814025,0x7a568140237a5898,0xa140237a5814023,0x37a57140237a5a98,0x1a140237a58e9142,0x3d357140237a5698,0x81402353cd71402d,0x235814d0d025935,0xd02358981294d0d,0x5814d0d02356814d,0x235a980a14d0d023,0x14c7d0235714d0d0,0xd0235814023587e7,0xd0d02356981a14d0,21999721637652]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1518 [0xf710159700dc05f1,0xd80981821276ac25,0xf2a9000d86982910,0xf2870f21d1fa90f0,0x63fa9f62f2a92870,0x69769a35f735f721,0x45f445f345f245f7,0x12745f59645f2595,0x7b39f15ffa10e05f,0x845f203d19018c1,0x3d3981810945f59,0x90d15fa15f19a45f,0x9219010c45fb45f3,0xf19030025f5a1915,0x45f0808098181072,0xf262628209a9039d,0xf45f709a92703e45,0x70708055f245f209,0x721876255f76155f,0x967074375970759,0x5f59263f172f7037,0x6315f013d4347034,0x5fe25f325f04ba40,0xd08c017b02061641,0x12445f045fd35f13,0x81455f355f05920,82566657616908411,0x5f04bb4023d39592,0x45f145f23df25f42,0x5908655f59059395,0x5908c017b02035f0,0x370a902590590590,0x92755f7292292820,0x20645f209855f72a,0x55f595592078955f,0xf59859101218595a,0x1d5943420c55fb55,0xf89059135f359045,0x9363f372f2d1f2f0,0xd55f2020745f5905,0xe55f2808c27b2810,0xf39202070207397,0x3929090be20f39e2,0x55f02909463f472f,0x49465092909065ff,0x916d439509c95945,0xf509509563f572f3,0x5f509c0d52950165,0x90465f365f509026,0x9539665f509565f5,0x90b16d3916d516d3,0x65f09663f672f390,0x65f509765f365f51,0x39a65f965f00908,0xfd65fc65fb65f039,0x50294b08f65fe65,0xa09075fca8109ca1,0xf3920910165f509a,0x175fca09763f772,0x1d0ca080ca009012,0x375f275f19390392,0x2941d1950a291010,0x872f1918ab65f151,0x9908190a2475f101,0x29d972a92a91ca10,0xd9eb4f8d9365f5d9,0x972f3981d91ac65f,0x82d9ca2d92d9863f,0xfca1d98ca1275fd9,0x10cac0d1ca990575,0x9191099ca675f190,0x196ad65f1465f512,0xf698ca197a21a72f,0x8775f186913915b4,0xd86924240990169,0xb9e65f6956929691,0x69269963fb72f169,0x69ca8375f69175f2,0x55f20839975f875f,0x99ed4f6c965f590f,0x1ca8a75f0808202,0xcab75f19394b1891,0xf0065f5a1999c75f,74484654193112421,0x665f50290739101,0xca20299d75f6cca,0x99ca08991875fca,0x8f75f99395e75f99,0x5905029051d9901,0x910ca975f575f0ca,0x63fc72f792097984,0x82985109085f809b,0x4910592009185f80,0x129285f510949179,0x585f485f05385f29,0xf09850f0910685f1,0x63fd72f7917913f0,0x985f885f1785f09c,0xf090c85fb85fa85f,0x4795f85fe85f0d85,0x5f509095f5850949,0xf79409c959409019,0x90295f509d63fe72,0x3ff72f79509395f5,0x95f495f09a794ae6,0x95f895f795f695f5,0x9b95fa95f685f089,0x7926d7926d090502,0xc95f7926d7926d09,0x5ff95fe95f09d95f,0x93a5f2a5f01a5f0a,0x6d09895a5f4a5f00,0xd3936d097936d393,0x5f7a5f6a5f093936,0xf790890799a5f8a,0xda10aa5f71785f4f,78865078800683441,0x95f14219510ba5f1,0x9190a6a5f8ae95f4,0x19da5f1710ca5f16,0x96f0f7a99aa91ca9,0x9985f885f78282fa,0xa5f7d92970295f72,0x77a5f1af95f595fe,0xb5ffa5f769717d9,0xa292b5f101b5fa90,0x4a104b5f73b5f197,0x5f1382f7f0f71eb1,0xa0a5f695f7a85f08,0x615b5f717a78a5f6,0x956927b5f6b5f691,0x5f019679b5f8b5f6,0x5b694ea692446dab,0x82f18f0f69c50f42,0x969b85f2694f63f4,0xb91a5f795f695692,0x697171aa5f699a5f,0xcb79eb5fdb5fcb5f,0xc85f209f0f793c79,0xf082089895f05920,0x6d71c5f010c5ffb5,0xf710685f2c5f1014,0xf0f79fb16b7913c5,0x89995f0395f5a19a,0x9089d85f040d7910,0x5f5b5ffa5fda5f00,0xcf0f79fc79bc02cb,0x2089a95f07e85f20,0x71db5f704c5f7029,0x5f6c5f7970705c5f,0x7046d8c5f105047c,0x90df0f797c048b79,0x89b95f04290f85f5,0x6491397eb5f0b5f0,0xf582f39710916491,0x572912975109073,0x90bc5f1ac5f9c5f,0xf0ec5fdc5f7cc5f1,0x2680d5f700901fc5,0x391d5f8582980949,0x9173f682f392092,0x940592009802d5f8,0x19033d5f40a5194c,0x741941942d5fcc5f,0x73f782f3761d2a92,0xf767d947192d9272,0x729705d5f7294d5,0x437306d5f7d97d97,0x127037d5f77a2919,0x7a77a7373f882f19,0xd5f469548d5f7404,0xc5fdc5f694c94039,0x4b9429454194842e,0x2fc5f03bd5fad5f,0x340820cd5f325903,0xf30bc5fdd5f19037,0x3919019019347ed5,0x2f39549465096464,0xffd5f58509473f98,0xe5f5090195904d5,0x39290508bc5f3950,0x70730ad5f7190390,0x2e5f31e5f719bd5f,0x5f3e5f9904702920,0x5f035e5f4054194e,0x860960346d5f590d,0x949607e5f56e5f6,23088617173]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 55 [0x354b81402355d0f7,0x29402354b8140259,0x64b81402354b8981,0xa1402354b8140235,0x54b71402354ba980,0xa1402354b8e91423,0x23571402354b6981,0x14023a0d5714079d,0x4023571402a6d357,0xc8140253c3a718d1,0x2353c8140259353,0x81402353c8981294,0x2353c81402353c6,0x81402353ca980a14,0x53c6981a1402353c,0x4070d234a5814023,0xa56c814070d23571,0x81402356c7140234,0x2357146cd0234a5,0x9a140234a58146cd,0x23595d79a1402357,0x8140234a585d8140,0x4a53a8140237c4a5,0x14eb0234a5814023,0x34a57140234a5b98,0x5810234a56712902,0x234a5814021b34a,0x8140234a5a980a14,0x234a58140234a55c,0x140234a50b8e9140,0x513d7122d0234a57,0x1402e3d35710234a,0x235b2d7140e3d356,0x235814035b2d6140,0x40235a980a173d40,0x57140235aed7173d,20980554]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1587 [0x471060606060606,0xa10a41901610a61,0x941034191c9ef0f4,0xd9672956d7d92a91,0xf0f7a9d97d970762,0x9e5f74717a82fa9f,0x371617a6730ae5f,0x82f001f717a17a71,0x464695be5f7171b,0x9469429456924694,0x1f4034ce5f74046,0x4de5f69414694c91,0xf306206302302303,99367363505488385,0xf301019347ee5f19,0x90d4960906019301,0x702a90be5f9e5f40,0xde5f7501f3062063,0x4046406470fe5f31,0x4034141f5f0f5f1,0x34ae5f0601f3404,0x82f3920979849209,0x9802f5f809673fc,0x20093f5f80829852,0x913949161491059,0x9773fd82f391391,0x55f5f291294f5f51,0x908f5f17f5f6f5f0,0x5fbf5faf5f19f5f0,0x90901ef5f0df5fcf,0x4549465006fff5f3,0x73fe82f39409c959,0x6f509106f585098,0x406f590306f50902,0x506f09a394a79509,0x5f08806f706f606f,0x9799f5f03950298f,0xb119da1910906f71,0xf195190a06f190a1,0xa506f1942af5f2f5,0x73f092f194961948,0x19719099069190a9,0x7297bf5f279a71c7,0xfb06f7d92970306f,0x2f67230fd971a606,0x7697197d97a73f19,0x79970d06fc06f7d9,0x7a49670729e06f70,0xb174a70997f06f19,0x92f7a76a706f719e,0xf016f697197b73f2,0x6949649695692116,0x9901967316f216f,0xf698695b469ea694,0x6f6956929df5fcf5,0xf392f330f694b980,0x9719719906f69c73,0xc390cb0516f416f6,0xc08205920ef5f203,0x7716f099099616f6,0x8f5f816f19019799,0x106b99916f719039,0x19079406f5a19fb,0x7ff5f20fc390bc2,0x6f7099a16f6c0292,0x9099099b16f71941,0x19d16f99395c16f9,0x6f5907c408b990,0x7516fd06f0794290,0x5c0d1951492f1910,0x91951951f16fe16f,0x8491026f50159052,0xf2123d1f1701f216,0x29184f82d73f1592,0x26f8d91d91521d98,0x8015298098680851,0x26f326f19525226f,0x1590529198125254,0x19515ca1692f1910,0x6f51951626f526f5,0x7a29149166d49172,0xfca7a61659015291,0x6f590109765f5826,0x1f66d1059a26f192,0x6d15ca1194d1f180,0xf1966de73f1792f6,0x7a17a15ca535f214,0x26f595c26fb26f19,0x95ca5915915d26f8,0x4ca5ca5f26fe26f1,0x7471970305194c9,0x36f748036f609496,0xf600965030236f41,0xf901f39935030336,0x73f992f892fc95d1,0xfe16f52b5391391f,0x436f010150503526,0x540404591591595,0xd1fa01f399399105,0x2fa92f060f399356,0x63493060f083f3b9,0x50635f284f39493,0x2999636f536f02b,0x6f5736f2b5030293,0x36fa36f0936f3083,0xd36fa26f383c36fb,0x630f36fe36f30308,0x309046f505305630,0xf5871d5491395029,0xd04d4181d5056246,0x519071985d15d394,0x9c10ab050703076d,0x395070159081d50,0x26ff16f505d92f39,0x940595546f050506,0x71905129109c1ab3,0x91070572919536f0,0x1903970190291053,0x4c94010719636f07,0xf464645b26f19819,0x1019404190903646,0x46f1909516746f16,0xc01f40946f154298,0x94034c26f126f1c9,0x160f19a19a100941,0x160fa978d1f1d01f,0x929160f283f1e92f,0x756d136f826fb5d1,0x736f436f1929a46f,0xd91d91029546f76d,0x6fb46f7591591519,0x29569509529029c4,0x99d1fe01f41db505,0x5295c9383f1f92fc,0x4f19836f236fd26f,0x1591969169735f38,0x109c1ab146946959,0x291901905d46f10,0x1ff01f2992590105,0x239591483f0a2fad,0x89059936f3590359,0xe46f595218595591,0x4040590590101020,0xf46f151295955940,0x29056f190915a26f,0x1911a2f19159151,0xf5909c10ab015a03,0x59256f009050156,0x920394059009356f,0xb404059a36f05905,0xe26f326f4049c4a,0xb46f40406464e36f,0x456f409c4ab04040,0x394159556f00950,0xf36f0f26f426f404,0x5095050394c46f04,0x39856f756f656f0,0x14910726f026f729,0x6d139186d1614916,0x583f3a2f392090b8,0xa56f1956f202909,0xc56f1b56f202909,0xb86d3986d092909,0x9683f4a2f392909,0x82909e56fd56f029,0x56f8290980949239,0x392090b8530f239f,0x9584f809783f5a2f,0x3982909066f80290,0x66f029584f09530f,0x3f6a2f3929093981,0x6f99202390290988,0xf9920208b56f2026,0x6f995a0990820366,0xa684f99466f6c0a5,0x2066f08c56f0105,0x390392908a56f391,0xab9cab290290784f,0x1d509c0d5850959c,0x9015905290950908,80]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 54 [0xd1d35714082d2357,0x5714c7e023571402,0x237c5c988a14023,0xc98140235c93a814,0x235b9c9814eb0235,0x5c98102356c97140,0x140235c9814021b3,0xc98140235c9a980a,0x40235c981402355c,0x971402350bc98e91,0xbfd2357122d0235c,0x35714023cfd57140,0x23538d86d0f1402,0x14023538da980a14,0xcd23571402353a7,0x35714023503d7140,0x235b9d7147d0f02,0xb9814eb0237c5814,0x25937c58140237c5,0x9812940237c58140,0x237c568140237c58,0xa819b40237c58140,0x259358140237c5b,0x8d9129402358d914,0x23568d914023589,0x80ad91402358d914,0x2aa357d9140235a9,0x530d7140aa356140,0x581403530d614023,0x2356981ad914023,0x35614ec02357d914,0xd810235c2d61ec02,0xf23571402353a01,0x402353ad6d81408d,0x2357140230e3571,1350927]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1591 [0xbd1f1111f2168491,0x4f82983f17a2f212,0x12921980e0dd0d88,0x1298680829869169,0x6f666f6929566f80,0x2161491614912976,0x8a2f212cd1f1211f,0x90b0d101512a83f1,0x10a1292835fb24f1,0x6f2902616201290a,0x2a66f1966f20186,0x19292121866f2919,0x60949629c66fb66f,0x29030e66f298d66f,0x39939929f66f6009,0x3970f029dd1f311f,0xc83fb83f970f9a2f,0x4f984f3949363493,0xf99290075f935fb8,0x3053071d176f076,0x476f3376f0276f29,0xa66f383676f576f0,0x976f876f0298776f,0x1d10129029063063,0x15c076f397190297,0x90a76f729190130d,0x9701939502910101,0x9201019176f07193,0x903b76f26262291,0x9209c76f19d83f2,0x9d76f16101920219,0x1291910300961612,0x1f0910f76f1e76f5,0x86f19091aa2f41,0xf866f295db186f29,0x9286f692276fe66,0x69486f229386f102,0x1f210686f2586f02,0xf1ba2f212ed1f151,0x4fc84fa84f192e83,0x969169175fa35fd8,0x1886f786f192121,0x6f3910190fa986f1,0x90e84f1030d15c37,0x2592010a86f50291,0x86f2292822920303,0x86f2120f83ffd1fb,0x20d86f202020920c,0x6ff86f12915ae86f,0x2096f512919129a6,0x198901476f310191,0x29196f2015a1ca2f,0x9030d25c2020239,0x2009396f02296f0,0xfba434020f84f202,0xa876f0ba0b66f666,0xf030d015c020ba6b,0x786fba086f04094,0x9bb496f0bb0ba012,0xbb0c66f766fbb43,0xf00930d105c2976f,0xb04194f052012596,0x4f039290290886fb,0x90b849209696f29,0x8509093fea2f392,0x9796f8052985098,0x913949161497520,0xa509193ffa2f39a9,0x90996f1896f5905a,0x90159057509aa0,0x6f08057503903957,0x2059059395290599,0x90590299a96f6c08,0x39996fb96f990995,0x183959740c96f99,0x905084b395905a01,0x91d7121d0a4d392,0x921e1f711f798491,0x8980210f0d494f88,0x5920898298510680,0xd104b14913949189,0x9e96f51061619001,0x1f791895f96f2912,0x19893913912e1f81,0xf1989010b35f844f,0x6f2a6f0891a6f0a6,0x6060799a64a6893a,0x5494395060604740,0x890564a6f5871d50,0x893e1fa11fc959a9,0xa6f5940a76f50707,0x7949046798978955,0x190426a6f1906019,0x719068a6f17996d7,0xb11f794916799a6f,0xb1da101049b00961,0x510aa6f1018a1911,0x8ab9198a10a14219,0x1aa979aa91ca9171,0x705a6f72970a6f27,0x711a7d9ba6f71a29,83820646442837945,0xb14a16a7da6f1901,0x391716a7a7196a7e,0x95992fa6fea6fb91,0x2b6f71b6f00b6f1b,0x4eab92b9196d3b6f,0xb914e1fc11f25bb9,0xb94694691a6f291d,0x171b96917695b929,0x4679b95b6f4b6f7,0xf706072a6f207949,0x97b6f714b6f706b6,0x67996d71068b6f77,0x6f7073a6f5904904,0x3f0b2f0a3993995b,0x794f694f0a212129,0x6f06973d0a2b0a8a,0x50a10cb6fbb6f3ab,0xd2beb6fdb6f0a20a,0xc6f0a2fb6f0a173,0xfd91290a24250a4,0xa9393f1b2f399363,0x1c6f2bd9894f2a92,0x2b692beb6fd91ad9,0xd98d923c6fd92c6f,0x302b5c6fd94c6f2b,0x7c6fd92b06c6f32b,0x30a2b7a9939972b,0x8c6f7a597a2b032b,0x994f2121493f2b2f,0xf7a19c6f2b7a6a7a,0xc6f7a5bc6f7a2ac6,0xfdc6f699939912bc,0x20300a73d692bec6,0x30f0d6ffc6f69569,0x4f69242593f3b2f7,0xf2b73d69b9b94fa9,0x6922d6f691d6f9c6,0x256944d6f3d6f698,0x693f36991d296924,0xd6f305d6f990c94f,0x6f0590308027d6f6,0xd32bad6f9d6f328d,0xb30bd6f993982011,0xb2fa0d304b3cd6f2,0x8dd6f01030d94f4,0x95a0e6ffd6f3ed6f,0x161491614911e6f3,0x91090ba1d1391a1d,0x5109793f5b2f3913,0xf053e6f291292e6f,0xb6f10904b111d864,0xd6fac6f3c6f2c6ff,0xf17d6f6d6f02d6f1,0x5e6f4e6f39090dd6,0x9a1d090ba1d39a1d,0x9893f6b2f39a1d3,0x9e6f8e6f7e6f6e6f,0xbe6f009ae6f964f0,0x809809492398ce6f,0xb8a6d239a0d85829,0x9993f7b2f392090,0xbc6f0c6f809e94f8,0x3980592009ed6f80,0x6fde6f8e94f09a6d,0xd39a6d0939d25fee,0xf009a93f8b2f39a6,0xf94f9b2f30f6ffe6,0x33d6f2b01f6f990,0x6ffe6f32be6f4e6f,0x2b4f6f05303f6f2f,0x6f5f6f99392b81d3,0x3f329305307f6f6f,0x34d6f4c6f00a4fb9,0xf6f359ce6f5e6f,0xc959439290290504,0x39b6d43954946509,0xf6f58509c93fab2f,0xfd6f590cc6f5c6f8,0x6d394f6f5081d509,0xb6d395090bb6d39b,0xf6f509d93fbb2f39,0x90e6f8d6f0af6f9,0x39a30f09290046f5,0x3fcb2f39090ba30f,0xe6f9d6f01a4f09e9,0x1064f397bf6f1811,0x8089083903919070,0x997cf6f4b1029050,0x4b3903919070a25f,0xfef6f10df6f50290,0x748007f089060ff6,2688260]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 60 [0xd0f81402353a95d8,0xf023571402353aa,0x814eb02353a814bd,0x9353a8140235b93a,0x129402353a814025,0x563a8140235893a8,0xa1402353a814023,0x353a8140235a93a8,0x40235ba3a819b402,0x93a81a1402353a81,0x40e7e23571402356,0xd235614023c5d571,0xe571423d5d561444,0x2593541d814023f7,0x81294023541d8140,0x41d6814023541d89,0x6140235b97140235,0x235b0d711ad0235,0x235710235b0d614,0x814eb25a357c6d14,0x25a3581402595a35,0x14025a3589812940,0x25a35814025a3568,0x14025a35a980a140,0x25a358e91425a357,0x14025a356981a140,0x5d5714eb023e5d58,0x14eb235b9714023e,0x3589814eb0259358,0x4eb021b35814eb02,0x235814eb0235a981,0x55d0235714eb55d0,0x714eb0235cd0f814,0xf02358140235d7e,0xd0f140235714ebdd,0x3d714eb023563d8e,0x2deb023581402356,0x981a14eb02358142,0x23513d814eb02356,0x14023cb5b9814eb0,5371054935]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1560 [0x9636f997107f1291,0x7207f15310190701,0x391019019176f99,0xf193050307f58039,0x507f193024060407,0x310607f10637190,0x3807f7707f190101,0x7f101510319d11f,0xdb2f1910a1421909,0x391d198a192a4f1,0x2976d7ef6f2a9171,0x97d97072970a07f7,0x70b07f7275feb2fa,0x29730c07f91d711a,0x3717a710d07f101,0x7f05716a71fb2f7,0x942450017ff07f1e,0x5169469ff6f2f5db,78796713023934994,0xf030193317f7217f,0xf93f0c2f15e1fe11,0xa5f375f4a4f3a4f7,0x7171b969b91906fa,0x717f617f517f417f,0x308204b302303099,0x7f030cf6f9905a4f,72402295306941313,0x917f7bf6f1939101,0x60a17f702a903193,0x1417f70b17f70730,0x730d17f3063c17f7,0x7371e17f7037030,0x5070702a9517f707,0xf70207f707302920,0x9305303f17f71617,0x7f99393030303392,0x7f06a4f301027f10,0x9798492397717fc0,0x20989127f8098920,0x6149189098982985,0x8939139109139491,0x27f29129227f5109,0x7f427f1989098953,0x890989727f627f52,0x9496490964964909,0x27f927f827f09893,0xc6d09890989b27fa,0x9c6d39c6d39c6d39,0xfd27fc27f8909893,0x943949465f27fe27,0x37f5850989409c95,0x989137f50989090,0x37f20a1b10ada8a5,0xf10a127f20a150a2,0x142c27f827f0a427,0x8a0a8a0a39993999,0xf8a437fb983d0a2c,0xd90a83d2c637f537,0xfd9527f2d99ad91c,0x137f5d929d27f927,0xfd97737f2cd92cd9,0x37f1ad91a392cc30,0xa2c1a2cd92c692c6,0x2c937f7a2c837f1,0xa37f7a2c7a993999,0xb17a4a6a2c7a0a2c,0x2e27fa27f7a127ae,0xab37f2c6a16a7a15,0x95692d37fc37f697,0x37fe37f699939996,0x69eab98a83d692cf,0x727f627f698695b4,0x9b956929f27fb27f,0x2c83db969b9d30f6,0x549b6096b969b37f,0x109609496cc0b1d6,0xf09030096030418,0x79290979e30f79e3,0x47f029091a3f1c2f,0x94947952909247f1,0x447f509c1d52950,0xd6d479509c959409,0x47f5092a3f2c2f79,0xf509747f590647f5,0x47f509d6d7950847,0xd090a47f509947f5,0xc2f790979d6d79d6,0x47fb47f79093a3f3,0xe47fd47f09a794ac,0x608157f057ff47f,0xc2f7927980905029,0x9257f8096094a3f5,0xb1da105920357f80,0x91016c2ff11f1911,0xad47f151291950a2,0x557f1810457f198,0x2719757f657f1719,0x71021f729a7a91c7,0xf7297875a3f7c2f6,0x1721ae47f857f547,0x57f70a57f957f787,0xc57f19016c1d101b,0xf71eb14a10d57f70,0x647f729718c2f121,0x57fe57f7196af47f,0xf698067f1869161f,0x2408267f01967167,0x1f692425b694ea69,0x948696a3f9c2f122,0x42b9057f69569296,0x67f69367f8e57f78,0xc79cb79667f567f4,92308433610602387,0x57f0767f80b47f59,0x1787867f0808086,0xf710967f19061891,0x21f79fb16b791a67,0x7f747f0247f5a194,0x79367f1989157fc4,0x7f957f757f06050d,0x9fc79bc798467ff5,0x847f729730621f7,0x1567f72b67f70292,0x67fc67f079707087,0x48b79701810504d,0x5029040721f797c,0x49607667fa57f059,0x9320961903042409,0x9164916491960671,0x3f1ac2f6a9091094,0x57291297510967a,0x90407f1f67fe67f,0x80871507fc76f098,0x496096077f700901,0x234177f809314219,0x9419234277f19424,0x19032377f1921921,0x219212192198a3f2,0x7f19794904679219,0x19677f590577f247,0x4019308fa1910198,0x9463193193193592,0x2419219626234291,0x492656e1f921f424,0x51929a3f4bc2f245,0x190a190a19777f50,0x5219219585292095,0x77f5619419565026,0x9619424325192508,0xa77f977f80961921,0x96d5684960b77f56,0x2d1d190496568693,0x9240849606193194,0x29652306806d77f9,0x77f193424019d1d6,0x407f349364931931,0xf53060889e77f190,0x9965087f29329f77,0x493497e1fa21f383,0xf019019aa3fcc2f3,0x8308198177f19357,0x4679306063030803,0x45187f4640459049,0x3232021902730240,0x4032622926287f32,0x46454387f5984190,0x94590077f3487f46,0xf206020492602345,0x9601020202079587,0x1f60787f1687f760,0x1091903049b161f2,0x949164916491096,0xf6a9031f09360f61,0x29751096ba3f1dc2,0xf1987f887f057291,0x7f846fd04f090607,0x90b87f1a87f7170,929851033727]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 59 [0x23518e714eb02357,0x8177d40235b98140,0xc0235714fc0235b9,0x571c140235b9814f,0x402353ad71c14023,0xb9714f5d0235b981,0x25935b981423542d,0x9812940235b98140,0x2356b98140235b98,0x9814021b35b98140,0x35b9a980a140235b,0x71402355cb981402,0x35b9ca7e914235b9,0x81422d0235b98142,0x5b96981a140235b9,0x40235b913d814023,0x23571404cd23571,0x402593542d84ad14,0xa9814023542d8981,0x23542d814023542d,0x4023542d6981a140,0xd814027e2593581,0x235f0d714025935f,0x7142ad0259358140,0x35fd0f8142ad0235,0x7102593567140259,0x1402593581402356,0x564d72c14023572c,0x402593589d814023,0x5935812902593571,0xa14025935814021b,0x55c814025935a980,0xf6d2593581402593,0xa8e9140259358140,0x59350b814025935c,0x581402331d571402,0x235a981294021b3,0xd71290235ba71294,0xf6d235814023594,0xe91294023581294]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1958 [0x1d60629656809496,0x5c1de87f60a6030d,0x60a315194960f87f,0x467d94565931e6d5,0x14131f297f197f65,0x303397f408142410,0x7f646294687f6940,0x414104231f597f49,0x4303697f41418459,0x58e1fb21f6464646,0x3f4ec2f644954946,0x7f50569597a4f6ca,0x807f699a6fe76f79,0x7f897f5095295694,0x95650465a97f5999,0xc97f50b97f566946,0x497f197f6787f03,0x1d97f303149331f3,0x39919b3409363603,0x493499e1fc21f349,0x3fda3f49fc2f3493,0xf08a4f64936493ea,0x97f99f76f946fc35,0x7ff97f030607f30e,0xf33a7f2a7f1a7f0a,0x303083095a7f04a7,0x356a7f0306060606,0xa7f606297a7f5329,0x1949b1d65629608,0x793060304f6d1901,0xf60597f297fb1d30,0x630303049349431,0x57faa7f094030609,0x6090d97f15921012,0xf0d2f7921ba7f8cc,0x916105920809fa3,0x8af97f1542940a61,0x903409461c9531f4,0x9b127d9a92a91941,0xa7f1a167fca7fe6d,0xe1f631fd21f2f6d0,0x1d90b3f1d2f3131a,0x40ecda7f8487010,0xb7f9b1fa7fea7f4,0x1091616101099b30,0x1897f51291910308,0xd2f731f1916a1a7f,0x192b7f1b7f141912,0x29454a87f69857f4,0x3b7f14094b92a7f4,0x9a4f4c9831f40348,0x1015b7f4b7f48418,0x791997ffa1906109,0x61931f7949163a7f,0x7b7f406b7f9b0090,0x23b87f030da7f190,0x3038031a31f30359,0x93610091619b348,0x7f3a97f5a19349b1,0x8b7f319b31f3894a,0x605925920767f79,0x90689b7f0090491,0x1b7f80c31f7949b0,0xc496896060c87f60,0x86f04d35f0aa4f6c,0x2b7fea7f40090090,0x6ab7f09603086030,0xf397f309609809cc,0x4934931909030697,0x19091b3f3d2f3493,0x40793034b7ffa7f,0x46e31f79406bb7f4,0x4040090601804049,0xb63c97f532937030,0xb02031f31fcb7f39,0xf46403438315b7f9,0x4eb7f84104645db7,0x4294d87f034fb7f1,0x430b7f459041f35,0x49106061c7f0c7f,0x799b207930906018,0x926520904020141f,0x3b3f4d2f79409794,0xf205820952928509,0x7950903c7f5092c7,0x84c7fba7f09a794a,0x6c7f089060805c7f,0x77f191b2da205029,0x4b3f21928a4c7f23,0x277f192425920219,0x19eb24a592592192,0x8275b3f276a5c7f2,0x592590792477f19,0x902c7f5a19fb106b,0xf0720fc2bc201981,0x97c7f702920896c7,0x8c7f590592027207,0x7c408b020590795,0x5121205905905904,0x12519b0d2fa4f10a,81382696303796882,0x28a9c7f200d19291,0xf51920b4f1515121,0x5491616149212ac7,0x1670129109101291,0xbc7f015091025076,0x210dc7f907f1cc7f,0x6d2f212be1f1241f,0x475f114f1926b3f1,0xec7f2190a10a1575,0xd7ffc7f72121ac7f,0x7f40251942425250,0x194964192194231d,0x7f0a319424062d7f,0x1d7f3d7f20629645,0x4d7f606065652319,0x242196191b2da234,0x1529524254019424,0x1a2d262d32d41db5,0xd1953d8ac7f52d2d,0xd7f1d7f529583d73,0xd8095ea41941985,0x5bea0e1d5056e0dd,0x9b92956910d85bea,0x46946952985891d6,0xf5258b3fde1f2529,0xa21437fab6f21b4,0x421920255d7f2352,0xf32ee1f441f32995,0x6249262499b3f8d2,0x25993ca5f992ba4f,0x207d7f537fbb6f99,0xd7f23557f099907f,0xad7f39d7f8a5d7f8,0x6203250229282292,0x5025292525356302,0x56f1dbd7f5054956,0x5d3b4d14d4102d50,0x107d5199951995d2,0x10a11b2da2534593,0x58a0f1f2519402d2,0x2028acb6f22b4f02,0x1f219a19a1252025,0xf1ad2f2121f1f164,0x292ec7fb5d192bb3,0xd7f1929637feb6f1,0x10e7f29fd7f2e6d3,0x91e7f8207d18d7f2,0xb1da1293e7f2e7f1,0x19fa51291018a191,0x25129199d7f8a1b9,0xf2f1f28a11e7ffa1,0xa212da4f0259cb3,0xa657f4e7f2302302,0xa291291512421928,0x1bd2f19125129198,0xa198901ad7f31819,0x5e7f0a21b2da8a15,0x8e7f47e7f26e7f12,0x8a3f1f2129e7f192,0x28a2592ea4f59259,0xda19213493198a28,0x7f190198a191b191,0x197198ab9190a5ae,0xf041b4da4c948a42,0x4da5f045f3b4ffc7,0x6404034ba40a410a,0x2412e7f4757f0464,0x90a1b119da1948a4,0x31942195190be7f1,0x3069db3fcd2f1949,0xa41b4da8a197190,0xe7f48ade7f14ce7f,0xf7f14fe7f24540e,0xb4f0d7f0a48a4194,0x43e7f0346a4145f4,0x60f161491614918a,0x60fa974f1f1841f5,0x29560feb3f1ed2f5,83606183018594449,0xf7fa07f12f7f1f7f,0x11c6fd9129198103,0xf781812919d9b07f,0x1c1a2a9295f7f4f7,0xf941f040f29a1aa9,0xb4fd97d91a3985f1,0x1a6f7f781a010186,0xf7f81a7f7f51afa7,0xfa1a81e7ffada7f8,0x2a91aaf7ffa09f7f,0x1f6dbf7f71a7d9a9,0x1f2df7fcf7f07d5a,0x3ffd2f31316f1fa4,0x5a821a85a10101fb,0xff7f5a13030ef7f,0x8f56d79aec9a503,0x208f29108fe6d590,0x1d7d9717d5308f75,0xd297f1fb41fec596,0xc0c3f61d0e2fec61,0x57ecd97d97d9597e,0xc72907ef7f599f7f,0x78508f6d9629ec7e,0x49c41f60608f6290,0x986d937c06f6d987,0x29708f62983af7f2,0x7140f79a7a91c727,0x9769719808f271a3,0x8f7d92970908f72,0xf1fd41f1a71a71aa,0x91c3f1e2f34361d8,0xf2c08f9a1cb08f2a,0xf7fbab46f9e5ffa5,0xa7f957fd97d97d94,0xf6d2d08f4ba2e7fe,0x71a76ba4040ba0ec,0x30217dece08fba1a,531078187936]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 54 [0x350b812940235ca8,0x1290235697129402,0x23db57140235c1d7,0x2357140259357140,0x90d14023571440e0,0x1b35898102356897,0x80a1402358981402,0x55c89814023589a9,0x40f6d23589814023,0x9ca8e91402358981,0x2350b8981402358,0xb56714025b356814,0x56814025b5614025,0x1402395671402339,0x4023956140233957,0x2357140c0235681,0x8140204d3568140c,0x14023572b1402356,0x356814023576d72b,0x14021b3568140cc2,0x235671402356a98,0x3568102356ba719b,0x914023568140f6d2,0x560b81402356ca8e,0x971a102356714023,0x4023500e71023566,0xe02357140235a971,0xac7154d023561438,0x5710235ac6140235,0x4021b3580a4021b3,0x5814021b35ba819b,0x332d570a1402332d,0xa140235b0e81402,692565793432]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 2215 [0x18ff08f7879a71c7,0xf7d92970118f7290,0x2e2f37240f7ba218,0x9769719fa7f72c3f,0xa30318f71a708f7d,0x418fd91a79a1a1c1,0x1a618f21a518f71a,0xabb1a718f51abbba,0x9f1fe41f7818fbb1,0x7fbbc46f1a34361d,0x40ec4bb3e7fd95f,0xd9a51abb1a71a74,0x18f918f76d5970d6,0xd18fc18f07db18fa,0x9028ff18f17de18f,0x70d60d70d60d70d2,0xd051f60d70d60d59,0x60d1a2960daf1f70,0xb4f1a3c3f70d4e2f,0xf6d5f0b5f575f597,0xf4c6f1a29d06fae5,0x1a50b7f59a57fc07,0x8fe08f1a29ff7f59,0xf349363634932931,0x89128f9903099a07,0x39929036363031a8,0xe2f329bf1f151f38,0x1b5f9988b4f4c3f5,0xf837f6c6f9929993,0x32983831a2983b57,0x60f1614916149129,0x60fa97cf1f1251f8,0x29860f5c3f16e2f8,0x61670c0d10910151,0xf1328f228f012907,0x5fa24f190428fd07,0xa6f129f06f3b5f67,0x8f2919a37f7a17ad,0x28f628f759159152,0xd5051bda1bda297,0xa10a1500d41d19b,0x2919002d50565295,0x4965419419421215,0xc57f7a3706828f19,0x59319928f290c1d6,0x9929a28f60329629,0xf329df1f351f3593,0x6349363496c3f7e2,0x99934b5f9959ab4f,0x99d07f30b28f992,0xf6ac28f29593d57f,0x538f1d59e28f3d28,0xf82963036303296a,0x295528f29db290e7,0x1451f218c28f928f,0x7c3f18e2f212ef1f,0xb37f9c6f19bb4f82,0x1038ff28f198e57f,0x8f6afa190faf1d10,0x9196a191eb14a1d2,0x26a1fa19138f5912,0x27e7f59305930590,0x26a27a218c3fff1f,95007779988934439,0xa191338f59129191,0x9e2f198901e28f35,0x905904e7f26a15a1,0x8f7a2eb24a6a5925,0x38f638f2538f1243,0xf6a002f212838f77,0x1949376a1b7f2cb4,0xa726a77a29938f70,0x6a76a7196a7eb714,0xba0404628f0ba434,0x102f551f0ba6ba03,0x4aa38f219c3fae2f,0xbe5f5b5f2ebb38f1,0x2b7ff57f7a17a17a,0x6a76a72121f28fba,0x4a72970c38f77aba,0xa7e38fd38f19eb17,0xbe2f19037194937b,0xbf38f6a596a7ac3f,0x404728f0bb4340b,0x7a6a1eb16a4a6abb,0xa6a12148f16a048f,0xb7a202f651f6abbb,0x993956a76a7038fb,0x5698d0d69527d695,0x7d56924242424099,0xc4f8692bc3fde2f3,0x90b6f286f569569a,0x926956910d8117f6,0xf69585348f69b942,0xd27d837d5395448,0x24240648f50548fe,0xf2437d5302f851f4,0x69ac4f82cc3f4ee2,0x8848f69748f286f5,0x8f5469469948f585,0x9ca5090b837d09a4,0x5ca509dc3ffe2f3,0x1ac105ca009b48f8,0x519c48f827d69569,0x24242424e48fd48f,0xc3f0f2f1402f951f,0x92156946910d872e,0x4f87f07ff48fb942,0x6f515216f48b5fbc,0x7f217fdc6f1b6f38,0xb2ac158f058f51e3,0x358f258f80927d5d,0x1f42424558f458f5,0x41f2f24db5502fa5,0xf4658fbc4f82fc3f,0x958f858f386f5758,0xc58f5858b58fa58f,0x91f58f5e58f4d58f,0xb1ac1db161491614,0x602f1b51fac1ac1d,0xac0d3f12f2faca97,0xaa50761676980915,0x17f1168f068f015,0x775f19833d10268f,0x316fce5f8d5f9b5f,0x1ec6f692b6f15aa5,0x815719f37f69317f,0xb7575468f368f781,0xacdbac8dbacdbacd,0x5aa5ac702fdbc51f,0xac1d3fdb3f2facdb,0x668f568f775f833d,0x968f5aa5868f768f,0x67fc68fb68fa68f,0x68fd68f8aa53b7f8,0x78f078ff68f5aa5e,0x48f694aa5aa278f1,0x8f3404258fc48f85,0xf8cc4f4c9d51f437,0xf4548486f4694478,0x78f678f4b9529578,0x6698fb4f49e51f67,0x33b6f49b6940878f,0x8f49b84296068669,0x606065a78f658397,0x358f74049b34b78f,0x5b4ea40c78f54864,0x952948694c9f51f4,0x5d78f69454846946,0xfd48f8648f995993,0xf061fb95c78f3458,0xf2f4f2f2440f5802,0xf58dc4f24242d3f5,0x585f07f69e78f586,0x88f46946945f78f8,0x1f38399529088f50,0xfa60f39935902f16,0xa60f3d3f37f2f6f2,0x980c4f6349363493,0x88f995a5993ab5f9,0x83267f099017f301,0x3293b98383b955a5,0x388f288f35a35889,0x2935b95356303630,0x488f809549565b95,0xd4299e1d5056588f,0x46d8a5d35d3c4d24,0x540f395348995994,0xe1db9558fe48f805,0xeab9245b950378f5,0xf5b02f361f25bb94,0x98ec4f9f2fb92540,0x9258686f5688f69b,0x94788f529b946946,0x98d68f180813915b,0x92b919978f8df7fb,0x2f461f25bb94eab,0x181c4f888f69b91c,0x5b929b94694698b9,0x8fa88f988fb92fa8,0xf69f5d4248f7f8b8,0x92125169469b9c88,0x8f18b48f08131592,0x2f561f0301938e6,0x182c4f5d3faf2f1d,0xfd88f82b95a8367f,0x8f692098ff88fe88,0x40229c58f058f94,0x788ff78f429198f2,0x29dbe02f661f4242,0x3c4f26d3f4bf2f24,0x298f2969245ffc4f,0x398f24417f694b6f,0x94695d88f2988f29,0xf5db5095498f2946,0x8f529798f698f598,0x9594c96945052989,0xcf2fc94f02f761fc,0x90d4f4c4fc97d3f4,0x4517f5b6f69345f5,0x469469e88fa88f59,0x7f68fd58f6949349,0x969532a98f998f69,0xf695b694ea692b91,0x9719b98f269b9640,0x4b9694569296971,0x40464ba078f368f4,0x40464640404288f3,0x45f1d4f45b4ea4c9,0x4c98f69786fcb5f4,0x2d98ff28f4467f69,0xf6925429e98f4b94,0x469ea69450a8ff98,0x56929691a8f2695b,0x178fe58f69493494,0x3019a78f69578f7,0x698d3fdf2f0b0f69,0x8fb9697197194b7f,0xa45404a8f43a8f2a,0x6a8f45a8f6945b4e,0x299a8f8a8f487a8f,0x278f468f40469454,0x2d4fb94388fb941a,0x38f469886f4545f,0xf158fa48f448f2b9,0xf0d78f778f229f58,0x93d29aa8f2b92088,0x93d961f293d293d2,0xf93dff2f2b92012f,0x3d4f5c4f29db29d3,0xd5fdb5f875f645f2,0xf3d6fb9416fde5fb,0x7f2567fba8f29617,0x929ca8ff88f2b95b,0x5da8f292a8fe98fb,0x8ffa8fea8f5db589,0x4c94c9405295290b,0xfc94112fa61fc959,0x4f6c4fc9ad3f4003,0xeb5f975f745f594d,0xf717f4d6fb9516f4,0xb9098f59b9594667,0x29050094b393a8f4,0x888f710744f39039,0x6163001d104b16b0,0x89fb6b8547d5a510,0x30308085a1901019,0x406060799a64a689,0xf39060604196f7f,0x2fc61f79740f3974,0x9845f05d4f892931,0x2989296b7f577f02,0x92b8f50549439589,0x95943989056f1d52,0x57d4395412fd61fc,0xf5908d4f6d4f8939,0xf5040a86f5050b45,0x503b8f589138f7f7,0xf54b8f0557d39589,0x398906b8f5b8f7f7,0x2fe61f7957d3957d,0x45f09d4f7d4f8951,0x1897b7f677fc45f9,0x192612ff61f79189,0x9207b8f889889802,0x2903079490467985,0x8b8ffa0fa03b8f40,0xfa028fa1988ffa0,0x106049b8f07079fa,0x290304904679fa18,0xfa059a88f9f7f050,0x20992590308996c0,0xb8fab8f809910899,0xf39139491614917b,0x3f99a90712f1071,0x6167080918bd3f1,0x11d9905729129751,0xc86f266f708104b,0x9908719cf6f5d6f,0xd6c5920823999707,0x99cb8f09980299f0,0xe2db2d359230db8f,0x5a3eb8f235938999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 59 [0x8d23580a40235a97,0xa19b4023580a1402,0xba80a1402356ad80,0xa14023580a140235,0x580a140235ca8e90,0x3572d80a1405bd23,0x14023572d70a1402,0x356981a0a1402358,0xa148c023580a1402,0x35e9d8148c023570,0x235a901d80a1402,0xd8140299d35a9814,0xdc5a98140235a97c,0xe814023dc5714023,0x235a98140235a9c0,0x14e6d0235714e6d0,0x5a98140235a93ad8,0x35a964d8140d0e23,0x153d40235a981402,0x5a98140235a998e8,0x148b02357148b023,0x355ca970a1402357,0x814028d235a98402,0x6ada9819b40235a9,0x40235baa98140235,0xaa98e9140235a981,0x140235a98140235c,0xe5614023569a981a,0x14023b1d57140250,0x1d023571402b1d56,0xe3561451d2356145,0x8140265d35714260,0x55cba819b402355c,0x714dfd0235714023,0x235ba71402359bd,0x3d57a8e140235714,0x140292d357140234,0x3510d7140235a2d7,0x57140efd23571402,335740883]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1657 [0x2d42d31895923891,0xb792325989921927,0x30590590793c79c,0x9059020fb8f59082,0x81c8f202700c8f35,0x628262c8f3232032,0x2082020203c2cb23,0x320202020793c8f,0xf363836303594c8f,0x35932303590375c8,0x406303030303c3cb,0x3cb0636303030ba3,0x5927c8f6c8f0803c,0x3030dd3fb1d30620,0xc3cb379c8f8c8f30,0x3836320380271f33,0x59238bc8f037ac8f,0x3820ab8f371f303,0x8dc8f606cc8f3483,0x471f60b1d6562960,0x6d86f04080ad4f49,0x8c8f6030238f848,0x3238ec8f23299303,0x922902d3029fc8f2,0x53030d8f59899522,0x3035999329353293,0xf912f23295953402,0x8fbb8f2590259ed3,0x24ac8f592028acb,0x42424eb8f2832923,0x24549265a12f771f,0x5fbd4f2fd3f4403f,0x8f505716f41c5fa7,0x817fad6f8ae86f1d,0x8a5852928524867f,0xc8f48a50265eb8f2,0x5902fc8f5002d59,0xe3fb12f255930593,0xf2726adb8f272590,0xf5a301025a859cc8,0xe5d3d8f764f992d8,0x3d8f99134d8f730,0x396d8f5d8f01d19,0xf194b99101019019,0xf8d8f397d8f5add6,0xd8fad8f19f65f9d8,0xd8fe5d10103cd8fb,0xa19996cdd8f7190a,0x9161491019919995,0xf391940f0940f394,0x3f99a90c12f1871,0x9109104be5d1e3f5,0x7291297510616708,0xf074f1908a0d9905,0x7056fee5fdd5fb75,0x719bf6fbd6f0c96f,0x610997070990c88f,0xfd8fed8f19fb16b1,0x2e8f991e8f5a0e8f,0x104e8f19157f3e8f,0x64e8f193035e8f7,0x319319319346e8f3,0x1904067e8f19496,0x19bf7f406896967f,0x60629658e8f60304,0x99e8f5a301030d1d,0xbe8fae8f3614a7f9,0x8f7ae8f306193134,0x93030190fb36b3ce,0x19ad7f47d3de8f12,0xa92a931351ee8f5a,0xf6e8f71abd8f5d8f,0xf2547dee8f5a1be8,0xf603f3131d12f971,0x1a21a85a101012e3,0xffe8f15103030303,0xe28f995a31f8f0f8,0x43132f8f5a129219,0xfcd8f6d8f4d8f4c9,0x5ace8f45e8fb9dd8,0x71f592f8f5a15a51,0x3f703f13131e12fa,0xb959b9181810103e,0x94c94c9430303030,0x49465f12fb71fc95,0xe3f4803fc94a40f5,0xc5fc75f59cd4fc94,0x96f3f8f505916f43,0x4a67f917fcd6fb90,0x9b9338f589529559,0x4b94f8f5046547d5,0xcb6f8f50e1d55f8f,0xf0d9925908cb893c,0x8528968032080808,0x17b8f7f8f889329,0x22fc71f791859219,0x1907959208021920,0xb79597409f8f8f8f,0x9af8f030190fb016,0xf8f4329307035a08,0x31cf8f35abf8f34,0x8f38df8f31d88f5a,0xff8f1903035a02ef,0xb106b025a079009f,0x109f3635a020319f,0x35329307036209f,0x59e88fef7f303181,0x3034ba40630995a3,0x303030fb36b79636,0x8e8f19796d1d3030,0xf19fb36b35f8f730,0x30409f5a0e8f309,0x5a536f8f53293099,0xf88f5a99a03fe1d3,0x9509f381f8f31023,0x9953293293535a8,0x8f13609f89953293,0x9098fff7f99303de,0xf09798b40f098938,0xf098939b40f39b40,0x39890989438f85e7,0x43d0290508009390,0x390871296f256f08,0xf222fe71f798c40f,0x43d8939c40f39c40,0x9b7f8809f709f080,0xf909f089538f6e7f,0x4a322ff71f689a09,0x638f8406060799a6,0x6864939060606060,0x93949649c09fb09f,0x396f356f080fd4f8,0x606089738f8e7f86,0x9d40f398d40f0989,0x89e7f098939d40f3,0x425492653989838f,0x9f50589422f181f,0x50d45f22e4f0e4fd,0x8240890565292850,0xf009049262894895,0x9f2060209062909,0x6f09f5905902079e,0xf009049406059079,0x2059059090659a09,0x3f79268492092090,0x85098085096e3fb0,0x4910520019f80529,0x9f59059b50949179,0x9179109109f8f111,0x5595097e3fc03f7,0x86096059b0090159,0x2909496012d5c1d6,0x9a794a7950960305,0x9f8f08af8f05ba50,0x9164916491052905,0x3f1e03f6a9091094,0x319f18183e4f168e,0xa17f1519f419f009,0x9b17f0929f45f090,0x1290900c8f1298f2,0x1f64914916491649,0x3f1f03f212522f38,0x90619f103e4f129e,0x10a1292055f5e4f1,88259074006717962,0x926102bf8f1719f2,0xdf8f11c8f21398f2,0x4926829619619292,0x9f829696819f8698,0x81f6849269249091,0xf49013f2492622f4,0xb6f29696e4f82ae3,0xef8f82986c17f697,0x9364932966966929,0xf8fa19f990a17f34,0xd19fc19f838b19fb,0xf681f34939929060,0xf49113f349029722,0x155f7e4f0ce3fbe3,0x29030498f2903029,0x979849209296060,0x82909ee3f213f794,0x912909e19f802909,0x3f79409161491614,0xf19f202909fe3f31,0x9012029090009f1,41]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 48 [0xd5ba80e0f1402357,0x402391d571402391,0x35714075d235ba81,0x250d35ba814075d2,0xba8140250d357140,0x140235721d140235,0xba814023510e721d,0xf02357141e0f0235,0x71402355ad7142e0,0x914023714023548e,0x7e91402380e770ee,0x290e3571402378e5,0x581402353e0f7140,0x2356981ae914023,0x7144e0f02357e914,0x2c0d357140f7d235,0x35714a3d02357140,0xa140235ca8e91402,0x5d5614023569ca81,0x61402311d5714023,0x19d2357140211d5,0x2357140274d35714,0x14023537e7140f3d,0x359fd71b7d402357,0x715e0f4023571402,0x23a1d5714023569,0x40d71402e0d35714,0x140235a4d7140235,0x56981402a5d35698,0x140239c57140239c,0xa2357140da235698,5133]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 1507 [0x9f0802909a794a79,0x6707671096062900,0x97037029f5974967,0x4916491649757340,0xf3f1513f6a909109,0x9129f18189e4f160,0xd17f1329f229f00,0xf71e17f095ae4f09,0x904c8f1598f5008,0x67676c1d76760570,0x9273052975594749,0x92822f781f684924,0x9f821f3f49613f24,0x85268d97d97d942,0x7529f80852980986,0x6756768762525676,0x7570305297674967,0x2f881f6164916491,0x2f3f1713f6167192,0x7190629f109e4f16,0x108f77a60167a17a,0x590109947f529129,0x5761059209f1729f,0x91798f698f5108f7,0x7373757567675915,0x47593829f5730673,0x75a22f981f349399,0x64936493f3f813f3,0x17f70929f9970707,0x898f5308f75030d,0x9f383b29fa29f03,0x35606060678c29f2,0x8d29f60602930975,0x6d49612d5e29f6,0x35603017d5605059,0x5730496012d73730,0x9892684920920947,0x9189829852098920,0x29f29f5109491394,0x131091895039f291,0x89b98f808f109893,0xf585094943958909,0x4093434098909139,0x9050989908f50989,0xf7960a38fb08f467,0x3f799ab81f796913,0xfc08f4604a8b1fc3,0x99a794a796060b38,0x10095029239f0807,0x799a794a79c98f7,0xd08f10339f502906,0x890809a04a60d98f,0x3bc7980807950290,0x3030e98fba3099fc,0x30630539f3439f0,0x9f639f9963ba03ba,0xc48b796464030673,0xa79404040e08f407,0x50839f580799a794,0x3f79209798492090,0x9fd38f8094f3fa1,0x1d80829852098093,0x491614910592009d,0xfb13f79179109161,0x29129939f51095f3,0x61b1d5a7f05a39f,0xfe38f018ff08f109,0xe8f7c8f6c8f1a8,0x59409c39fb39f009,0xc13f7954946509c9,0x18fd39f585096f3f,0x5012d509409f5901,0xba4609a64a79e39f,0x9f20fc3bc2060604,0xd30620e39f7297b3,0xf39f3192a8f73012,0x3502930303049f70,0x290c39f5907c38b,0x30249f319149f995,0x903a8f318f307f3f,0x3949649096496490,0x48f418fce7f0989,0xf390398909895a8f,0xfe4f090290508ee4,0x90596f556f555f,0xf6496493906a8f71,0x893949649b22fc81,0x49f549f449f0349f,0x18fde7f060890096,0x96060897a8f148f5,0xc22fd81f68492398,0xf8602590749f8892,0x8982985206089fe7,0xf616491649189620,0xf18939161d22fe81,0x6010190849f10ee4,0xa49f29129949f510,0xf618f0f7f1960895,0x9896060899a8f8a8,0xff81f64946564643,0x505900f4f894e22,0xc49f585050b49f5,0x489065895718f594,0x905083f4f398956,0x5710504f4f39039,0x492032f991f79239,0x96f2656f50889398,0x520898580d49f806,0x1394918929850680,0x590e49f103f4f149,0x91f7918955a50616,0x101989395a1132fa,0x68955a0895595190,0x60604ba4609a64a,0x6f1d5871d5058b06,0x9051d897c8b29505,0x504895295940505,0x91f3913949161491,0xf023f99a90232f1c,0x9f18186f4f1298f3,0x81d99029061670f4,0xf029855f015f1905,0xba8f2919207f1f6,0x1491614912907099,0xf212332f1d91f216,0x106f4f129f3f1123,0x2955f8f4f190059f,0x16201298a2f6f129,0x102d201ca8f29026,0xc8f21ca8f2919025,0xa439f192921f8f1e,0x159f809849868298,0x3d0e1d829086259f,0x3de91f2a3d2a3d2a,0xa3d223f2b92432fa,0x5f5c5f9f4f82af3f,0x6fb929b16ffe5f1e,0x29509f8298f17f3f,0xf60629f39f539fb9,84832357293917017,0x29607070749f91f6,0x29049f629030da8f,0x659f559f71d99599,0x59759f04ff4f06c0,0xf59950995918f050,0x4f996c0959f51859,0x5f9950409959df,0x4916149105a18f34,0x1f391e40f0e40f39,0x323f99a90532f10a,0x9f1818ef4f15bf3f,0x99905091061670a5,0xff75f105f1902912,0xf5f6f05750f5f3e5,0xea8f5b18f719107,0x9f580d2505707099,0xfb59ff1d59859f55,0x632f1a1f34342c59,0x9f59205fcf3f423f,0x52959403559499d5,0xd280d280d1a5930,0xd2a1f280d684988,0x80d523f21a2732f8,0xf0e59f305f82df3f,0x5d16f1f5f4e5f8c5,0xb7f8027f6f6f1a52,0xa29858680609f85e,0xf639f1a525022981,2433353]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 9 [0xfb3571402fb35698,0x14e1d02356981402,0x23569814e1d02357,0x1402347e57140a0e,0xd9d357140c9d2357,92008164397356034]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 2193) (nx := stop_x_7) (decH stop_P_8 299 [0x859515659f1070f1,0x434fa519f59f5595,0x3f623f832f3a1f43,0x59405f0590df4fef,0x5355940305295940,0x70f161491614916a,0x14a1f070f1a70f1a,0xf070f15fa119932f,0xef4f16aff3f1723,0xb55f505f190069f1,0x6590156a7f6f15fa,0xb8f5c18ffa505961,0x196a291295901895,0xfc18f595fb7f387f,0xde8f10d8f5915fa8,0x5fa6a739f195fa59,0x59fb59f5959f046a,0xf594269f0169f30f,0x605f496043434d18,0xbb040369f6c55f0,0x8f4e18fbb48469f6,0x96065249f650300b,0x6419c59f4079302,0x4f18f0407c48b35,0x2908805f3903903,0x849239029029905f,0x5f8892b32f5a1f79,0x980856f290569fa0,0x1892989290680892,0x6a1f791614916149,0x9f10805f1892c32f,0x202e55fb05f19066,0x8929019089290616,0x6060799a64a68929,11008541328]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 652 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[81,146,36,177,205,132,26,11,38,131,116,166,29,18,25,80],[16,12,108,13,115,10,105,24,1,79,100,15,28,20,30,21],[114,27,109,31,3,4,32,334,335,2,113,98,7,8,40,618],[674,33,749,750,14,156]]
def stop_d_9 : List (List Nat) := decS stop_W 44 [0x1402379614190236,0x7140230968140236,0x40d2d23571402375,0x2356b71402359971,0x2357140237a57140,0x71402354b714d0d0,0x40234a571402353c,0x35c97173d4023571,0x5714023538d71402,0xd91402357140237c,0x23541d71402353a7,0x235714025a357140,0xd7140235b9714eb0,0x4025935714023542,0x2358971294023571,0x1b35714023567140,0xa970a14023571402,0x71402355c7140235,0xb40235714028d235,0x5ba71402356ad719,0x7140f6d235714023,0x40235ca7e9140235,0xd023571402350b71,0x6971a14023571422,0x14023513d7140235]
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 652) (nx := stop_x_8) (decH stop_P_9 2386 [0xd0f8d0f7d0f06d0f,0xcd0fbd0f0ad0f399,0xe0ffd0fed0fdd0f,0xf3e0f2e0f391e0f,0xf7e0f6e0f5e0f4e,0xe0fae0f0499e0f8e,0xfee0f39de0fce0fb,0x92f0f1f0f0f0ffe0,0xf04f0f3f0f49394,0xf8f0f7f0f6f0f5f,0xfcf0fbf0faf0f9f,0x1f001fff0fef0fdf,0x1f401f301f201f10,0x1f801f701f601f50,0x1fc01fb01fa01f90,0x1f011ff01fe01fd0,0x1f411f311f211f11,0xf811f2711f611f51,0x11fb11fa11f39911,0x21ff11fe11fd11fc,0x39321f221f2121f0,0x721f621f521f421f,0x2a21f39921f821f2,0xd21f4939c21fb21f,0x1f031ff21fe21f39,0x1f431f331f231f13,0x1f831f731f631f53,0xfc31fb31fa31f293,0xf041ff31fe31fd31,0xf441f341f241f141,0xf841f741f641f541,0xfc41fb41fa41f941,0x7906979697969d41,0x96d0f79079697969,0x697969796904f0f6,0xea79e21f69c01f79,0xf251f151f0051ffa,0xf651f551f451f351,0xa51f951f851f1751,0x51fd51fc51f2b51f,0xea161f0061ff51fe,0x1f461f361f261ffa,0x1f861f761f661f56,0x1fc61fb61fa61f96,0x1f071ff61fe61fd6,0x1f471f371f271f17,0x1f871f771f671f57,0x1fc71fb71fa71f97,0x9000ff71fe71fd7,0x6000f6000f019076,0x51f161f0f21fd01f,0x1f094181f09081f0,0x4481f0201381f028,0xa0af9709681f581f,0x981f881f0781ffae,0x81fb81f090a81f09,0x209e81fd81f1091c,0x1f191f09091ff81f,0x90f9090af900a229,0xf90a05f0f0a7d0ff,0x1f0ae01ff90af90a,0x91f391f0faeaf903,0xf09791f691f591f4,0xfb91fa91f991f891,0xff91fe91fd91fc91,0x3a1f2a1f1a1f00a1,0x7a1f6a1f5a1f4a1f,0x1f1781f070198a1f,0x2ca1fba1faa1f09a,0xf60b60b01b0b60b0,0xda1f391f0131ff01,0x1b1f0b1ffa1fea1f,0xf404b1f3b1f42b1f,0x703901906b1f5b1,0xf29ba29ba0ba049,0xf29ba29ba8d0f011,0x8b1f7b1f0231f011,0xf2bb1fab1f9b1f01,0xfb1feb1fdb1f0cb1,0xc1f2c1f41c1f0c1f,0x6c1f5c1f44c1f03,0x11f6838190703838,0x1f8c1f7c1f0331f1,0xf4cc1fbc1fac1f9c,0x201fc1f0ec1fdc1,0x732d1f1d1f40d1f,0x13d1fa81f451f019,0x310f38384d1f020,0xf8211f3438389d0f,0xd1f6d1f5d1f04431,0xf0ad1f9d1f48d1f7,0x390dd1fcd1f4bd1,0xe1f01fd1fed1f049,0x9ca6ca0ca021e1f0,0x531f311f6ca6ca02,0xe1f4e1f3e1f2e1f0,0x408e1f7e1f46e1f5,0x955a4a75ae1f9e1f,0xa04a5a4a5a4a05a1,0xa51506f0f5aad0f4,0x14a631f5a411f4a5,0x81fce1fbe1f651f5,0x1ffe1f0ee1fde1fb,0x1f1f1f2503d1f50f,0x261f24f1f3f1f52f,0xf6f1f5f1f01491f0,0x1f59f1f158f1f7f1,0x1fdf1fcf1fbf1faf,0x2f5002fff1f051ef,0xf6500f0202f15110,0x511f61907101b500,0x302f101361f0731f,0x2f4602f502f402f,0x16a902f1210802f7,0x2fc02fb02fa02f17,0xaa6a0aa2e02f10d0,0xfaabd0f6a06aaa6a,0xfaa611f6aaa107f0,0x1f0561f461f6a831,0x2f0f02f101da1f59,0xf312f1212f112f01,0x712f612f512f412,0x190a12f1912f812f,0xfa02fc12fb12f070,0x1b600f6600f02d12,0x5010931f711f6150,0x45140f12fe12f451,0x2b62449276392192,0x62b8f0fcd0f292b6,0x222f122f022f262b,0x661f422f2120322f,0xf42f02f5f1f691f0,0xf822f722f622f522,0x22fb22f42a22f922,0x3b63b01b3b63b02c,0x1f01907a31f811f6,0xf22fe22fd22f0276,0x2f0232f132f4032f,0xf4632f532f432f33,0xa32f932f0832f732,0x619476022fb32f01,0x2f4f51fc32f27419,0x40f32f191fe32fd3,0xf1f142f04d1f042f,0xda60342f4242f143,0x9f0fdadd0f646da6,0xfb31f911f6da6da4,0x4ea1f791f961f861,85409097651837727,0x642f542f442f4202,0xa42f942f842f742f,0xe42fd42fc42fb42f,0xf052f0490390f42f,0x52f01352f252f152,0x4b64b0294b64b024,0x52f652f552f02026,0x70390190202852f7,0x610f295b295b0490,0x11f295b295bed0f0,0xa52f1952f0c31fa,0x2f02d52fc52fb52f,0x2f162f062ff52fe5,0x562f0462f362f426,0x938308762f662f4,0x3731937af0ffd0f3,0x31f8b11f38383819,0x2f862f0090a61f3d,0x112f7f1f0a81f396,0x6b3e52f442f522f,0x2fd62fc62f09b62f,0x3030306b952f3e6,0xf3172f1072ff62f3,0x72f472f32372f272,0x2f872f772f2672f5,0xf373900f73a72f97,0xf6b3c72fb72f0451,0x2f131f72fe72fd72,0x382f282f23182f08,0x8383082582f482f3,0xf31e0f0e0f900f3,0xc11f383838900fbf,0xf891f0b61f3e31f8,0x3542f622f212f8f1,0xf882f782f682f06b,0xfc82fb82fa82f982,0xf82f30303e82fd82,0x2f292f192f3092f0,0x72f0490390492f39,0x20f02692f592f01d,0x920f29920f029099,0xf682f0f31fd11f29,0x992f094892f09792,0xb9c9b9b92fa92f40,0x9c9b9195b9c975c9,0xf0fb92e0fc9b9c9b,0xb9e11fc9b9515c9c,0xc92f651f5c9041f,0x1fc61f05e92fd92f,0x1fa91f991f081fd6,0x1f5d1f9c1feb1ffa,0x42fd22f722f5153e,0xa2ff92f051552f6,0xa2f7b501a2fe72f5,0xf6a2f55a2f4a2f23,0x782fb62ff52f27a2,0x9a2f7b58a2f1792f,0x2f51ca2fba2faa2f,0x510b2ffa2fea2fda,0xf7a77a0977a77a71,0x1917177adf0f73e0,0x1f7a141f7f11f7a7,0xac1ffb1f0b1f09e6,0xb2f9f1f14e1f6d1f,0x2f742fe22f822f01,0xa2f1882f09062f65,0x13b2f092b2f3a2f8,0x2f6b2f5b2f104b2f,0x12ab2f9b2f8b2f7b,0xfcb2f101d919bb2f,0xd92fb2f10eb2fdb2,0xd919d919d919d919,0x9119ef0fd94e0f19,0xf19241fd9021f19d,0xf1b1fb91f181ff61,0x15e1f7d1fbc1f0c1,0x752f842ff22f922f,0x892f982fc62f162f,0x3c2f2c2f1c2f0c2f,0x7c2f6c2f5c2f4c2f,0xfb81f5891a758c2f,0x2f05bc2f0ac2f9c2,0x51fc2fec2fdc2fcc,0x2f272f51d2f0d2f0,0xf3d2f2db2f7b502d,0xa8926d2f5d2f54d2,0xf1a891a09891a891,0x918951aff0f895e0,0x341f89121f1a8958,0xc91f09171f071f1a,0x8d1fcc1f1c1f2b1f,0xf5312f1af1f56e1f,0xf852f942f032fa22,0xc2f17b5a82f09262,0xd2f158d2f097d2f0,0x2fcd2fbd2fad2f59,0xe2f5fd2f1ed2fdd,0xb244927639219261,0x8b001f6e0f298b68,0x271f01e2f40268b6,0xf1fe91fd91f4371f,0x203e2f2e2f2412fb,0xf46e2f5e2f24e2f1,0xf2b2f9a2fb82fd62,0xe2f47e2f27d2f1c2,0xe999e999e929e2f8,0x1fe97e0f99e99909,0xf99299e999e99910,0x999e92441fe9221,0xc1f3b1f09471f997,0xf1f7e1f9d1fdc1f2,0x2f2e12f512f702fc,0x9be2fae2fa42f13,0x362f0ce2f191f090,0xf22c2faa2fc82f09,0xf0f2ffe2fab9b7e2,0xf4f2f3f2f2f2f1f2,0xf6f2f0472f0905f2,0xaf2f9f2f8f2f27f2,0xf2f5d2f09109bf2f,0x59a959ab2e2f9b1c,0xf2f0ef2ff51fdf2f,0xf0203f2103f003ff,0xf482f503f403f303,0x1803f6a2f703f603,0xab9bb03fa03f903f,0xa959a959a959c03f,0x1f598e0fa959a959,0xfa92a959a959a920,0x1f571f2541f59321,0x1f3c1f4b1ff91f28,0x2fdf1f8e1fad1fec,0x2f232ff12f612f80,0x2fd82fe62f462fb4,0x2f3c2f3b2fba2f99,0x3fe03fd03fab9b8d,0x3f213f113f013ff0,0x249239513f413f31,0x3f813f713f2613f0,0x2b13f0a13f913fc0,0xf2909bb0f6c13f21,0xbb0f6bb0f301f9e0,0xa1f094771f671f26,0xe82f09712fef1f40,0x3f4d03f24c2fca2f,0xf29a20f02e13fd1,0x4907039019029a2,0x13f0641f421f2915,0x3ffe2f4515023ff,0x140102223f123f0e,0x1fae0f383830845,0x41f8521f38191714,0x323f11a1f0871f37,0x9d2f103c42fb22f0,0xf2f8e2f523f423f,0x30123f10d13ff03f,0xf049039623f12130,0xf02923f1823f723,0x1f291029b20f29b2,0x13f1f2f410841f62,0x3731931937314100,0x2f3b23fa23f03d1f,0x3f272fd23fc23fe7,0x3f033f2301f23fe2,0x83082333f233f313,0x83135501fbe0f383,0x971f3941f8721f3,0xd42fc22f01052a1f,0xe2fad2f54b2f1503,76020169854612217,0x6bb6bb0151530301,0xb6bb049070390190,0xda2f533f433f026b,72828555099073327,0xf3838348202633f,0xf821f29838601fce,0x3f493733f3937a41,0x1f3a1f4a71f19483,0x40812fff1fbd1f4c,0x62f04d1f40933f40,0xf7b2fea2f4f82f35,0xf213f3f2fcd2f6c2,0x33f4482f472f3a33,0xd33fc33f2020343b,0x9014233f313e33f4,0xf01043ff33f04903,0x29cb29cb243f143,0xb41f921f29cb29cb,0xc2f8b2ffa2f092f0,0x20313f4f2f4dd2f7,0xf0249239443f343f,0x843f743f643f2543,0x86a43f21243f943f,0x26838701fde0f383,0x12f002f4a1f4b71f,0x2f9b2f0b2f430409,0xf620234342ed2f8c,0x1ffe0f29220f6220,0x5244927639219280,0xf4025a1f4c71f261,0x4a12f14102f50b43,0x43fc43f2192f772f,0x2514240e43f2515d,0x8a9a8a9a8a21f43f,0x8a0f0f9a8a9a8a9a,0x8ab21f9a219a901f,0x1fd71f191712c41f,0x1f5c1f5b1f6a1f58,0x732f219e1fcd1f1d,0x2f662f0053f1e42f,0x2fd2f1a92f292f87,0x53f153f1413f8f2f,0x53f101343fc33f22,0x1f53a2a75f43f123,0x53f553f050453f3f,0x2f853f753f6a2f56,0xfb53f0a53f953f5d,0xa120d53f233f5c53,0xa2a3a2a3a2a3a2a3,0x52aa01f3a1f0f2a3,0x2d41f3ac21f2a251,0x6b1f7a1f681fe71f,0xae1fdd1f2d1f6c1f,0x762ff42f832f2515,0x2f15b92f392f972f,0x513f9f2f20e2f5ab,0x3921443fd33f2515,0x3ff53fe53f101491,0xf6320f6210163f06,0xf21b01f2f0f29320,0x2f4202f18a1f4f71,36426176081831]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 44 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[18,29,214,215,216,217,218,219,220]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [20980566]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 44) (nx := stop_x_9) (decH stop_P_10 64 [0x1013021010101010,0xfdd0f87615041010,0xf1e0f0e0ffd0fed0,0xf5e0f4e0f3e0f2e0,0xf9e0f8e0f7e0f6e0,0xfde0fce0fbe0fae0,0xf1f0f0f0ffe0fee0,0xf5f0f4f0f3f0f2f0,0xf9f0f8f0f7f0f6f0,0xfdf0fcf0fbf0faf0,72602960394256112]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 14920355201015280546
def wit : Circuit := ⟨[⟨.or, [0,3]⟩, ⟨.and, [1,2]⟩, ⟨.and, [7,3]⟩, ⟨.not, [2]⟩, ⟨.or, [9,4]⟩, ⟨.and, [10,1]⟩, ⟨.or, [11,5]⟩, ⟨.not, [12]⟩, ⟨.or, [8,13]⟩, ⟨.and, [9,4]⟩, ⟨.or, [15,14]⟩, ⟨.or, [6,5]⟩, ⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 7) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127384__k13

theorem PEqualNP.Outside.V_meta_127384__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920355201015280546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920355201015280546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127384__k13.upper, PEqualNP.Outside.V_meta_127384__k13.lower⟩
