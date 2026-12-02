import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127863__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18446462603027742720
def w3 : Nat := 18446744069414584320
def w4 : Nat := 11574427654092267680
def w5 : Nat := 12297829382473034410
def w6 : Nat := 17361641481138401520
def w7 : Nat := 18446650250148904960
def w8 : Nat := 18446744073709486080
def w9 : Nat := 12297829379609722880
def w10 : Nat := 18446639212082995360
def w11 : Nat := 14757320200119123968
def w12 : Nat := 18446744072109465760
def w13 : Nat := 2694881440
def w14 : Nat := 18374966859414896640
def w15 : Nat := 18374873400926535680
def w16 : Nat := 14757395258967588864
def w17 : Nat := 6845575888801652480
def w18 : Nat := 187647121205930
def w19 : Nat := 225176545447116
def w20 : Nat := 18229723555195321596
def w21 : Nat := 9838263505978427528
def w22 : Nat := 11529390970613309440
def w23 : Nat := 12297829382472990720
def w24 : Nat := 47851476196393130
def w25 : Nat := 176609055252640
def w26 : Nat := 18374966856730566400
def w27 : Nat := 11574427654092226560
def w28 : Nat := 6872316419617259520
def w29 : Nat := 71777214294589440
def w30 : Nat := 14699973487531969536
def w31 : Nat := 18446742978492825600
def w32 : Nat := 6872222596056678400
def w33 : Nat := 18374966855136706560
def w34 : Nat := 281470681784480
def w35 : Nat := 3689348814741897216
def w36 : Nat := 18446744069414625440
def w37 : Nat := 18446744073709527200
def w38 : Nat := 18446462603027783840
def w39 : Nat := 18446687779573189836
def w40 : Nat := 11574427651397386240
def w41 : Nat := 1085086035472220160
def w42 : Nat := 4278255360
def w43 : Nat := 17361376567555522560
def w44 : Nat := 4294942880
def w45 : Nat := 5497853135693827148
def w46 : Nat := 18158790778715962368
def w47 : Nat := 280375465148160
def w48 : Nat := 18398892593229332480
def w49 : Nat := 6148914692499742880
def w50 : Nat := 18446744072850505728
def w51 : Nat := 14757170958595522764
def w52 : Nat := 6872316418017198080
def w53 : Nat := 281470681743360
def w54 : Nat := 278159262022908
def w55 : Nat := 9280934547926319308
def w56 : Nat := 47851479048563370
def w57 : Nat := 47851476196436650
def w58 : Nat := 18446727516610621680
def w59 : Nat := 41120
def w60 : Nat := 71776849222369280
def w61 : Nat := 2863311530
def w62 : Nat := 12249977906276641280
def w63 : Nat := 18446650250148946080
def w64 : Nat := 3689330050029780992
def w65 : Nat := 723401728380766730
def w66 : Nat := 17216961135462248174
def w67 : Nat := 6124988953138320640
def w68 : Nat := 14757170666537746568
def w69 : Nat := 12297829379620864170
def w70 : Nat := 18446463333172183210
def w71 : Nat := 17361553176610734080
def w72 : Nat := 264913582878960
def w73 : Nat := 14757170082422194176
def w74 : Nat := 18374910784321932288
def w75 : Nat := 9259542123273814144
def w76 : Nat := 18446638524888227840
def w77 : Nat := 723401731075648170
def w78 : Nat := 12297829379778152970
def w79 : Nat := 18446567464654274560
def w80 : Nat := 12297829382304604320
def w81 : Nat := 13889313184910721216
def w82 : Nat := 868082074056920076
def w83 : Nat := 17721934948970067440
def w84 : Nat := 11596945995831746800
def w85 : Nat := 12153149036796881064
def w86 : Nat := 18229445395933298688
def w87 : Nat := 18226345803934399728
def w88 : Nat := 18229670572478745804
def w89 : Nat := 3689292520605548544
def w90 : Nat := 9151454082924314368
def w91 : Nat := 18446567056632405760
def w92 : Nat := 18398892597513093120
def w93 : Nat := 6872316420712079520
def w94 : Nat := 18374966859425447840
def w95 : Nat := 150117696964744
def w96 : Nat := 18446639212082954240
def w97 : Nat := 14757395255531667456
def w98 : Nat := 17294086455919964160
def w99 : Nat := 6076574518398440532
def w100 : Nat := 3674993371882992384
def w101 : Nat := 17361654726817545468
def w102 : Nat := 18374686483949813760
def w103 : Nat := 14757320200119126024
def w104 : Nat := 18446744071570489472
def w105 : Nat := 11601167819835637760
def w106 : Nat := 11601168184907857920
def w107 : Nat := 6148820870539223200
def w108 : Nat := 18374966858559258624
def w109 : Nat := 3689423872731381760
def w110 : Nat := 14757395256811736140
def w111 : Nat := 12297829379609764000
def w112 : Nat := 6148820870539182080
def w113 : Nat := 57421773583188172
def w114 : Nat := 18446744073692774400
def w115 : Nat := 11574532515718799520
def w116 : Nat := 723401728380807850
def w117 : Nat := 18446744072098979840
def w118 : Nat := 18446639207788052480
def w119 : Nat := 12297642465496268970
def w120 : Nat := 730144484010
def w121 : Nat := 5787213827046174960
def w122 : Nat := 57421774858276044
def w123 : Nat := 18446742978492890880
def w124 : Nat := 3435973836
def w125 : Nat := 71777214277877760
def w126 : Nat := 57421771435671756
def w127 : Nat := 2459565876494606882
def w128 : Nat := 5787213827046133840
def w129 : Nat := 11574438692158220970
def w130 : Nat := 18442521884633399280
def w131 : Nat := 67555025218437360
def w132 : Nat := 18446686903399861248
def w133 : Nat := 70932776479359228
def w134 : Nat := 3472328296227680304
def w135 : Nat := 71776851906764970
def w136 : Nat := 6917353103096217600
def w137 : Nat := 18422818332915818240
def w138 : Nat := 71776810550927520
def w139 : Nat := 47851478880788650
def w140 : Nat := 11574532107696930720
def w141 : Nat := 11574251732231782560
def w142 : Nat := 18446744071008444160
def w143 : Nat := 18374862405810298880
def w144 : Nat := 104861626531840
def w145 : Nat := 12297652773417781770
def w146 : Nat := 18446567460359372800
def w147 : Nat := 45036686163353760
def w148 : Nat := 17294086455919964400
def w149 : Nat := 17294086455935693040
def w150 : Nat := 18085043209519168250
def w151 : Nat := 4919131752989213764
def w152 : Nat := 1080880403494997760
def w153 : Nat := 17364456273855836410
def w154 : Nat := 14920368394347727872
def w155 : Nat := 1085311212017667276
def w156 : Nat := 18446740762289765628
def w157 : Nat := 18446518678120772352
def w158 : Nat := 1085099281151364108
def w159 : Nat := 14974412466062085324
def w160 : Nat := 12297791853048793224
def w161 : Nat := 17578658688232845552
def w162 : Nat := 3689345503322124336
def w163 : Nat := 17149894301426122752
def w164 : Nat := 281470681784320
def w165 : Nat := 11040929262250
def w166 : Nat := 6149091298860072960
def w167 : Nat := 18446650250148907530
def w168 : Nat := 18446650250148948650
def w169 : Nat := 14757320200119156864
def w170 : Nat := 18374873400926576640
def w171 : Nat := 14757395258967608396
def w172 : Nat := 18374966859414920960
def w173 : Nat := 17216886076041068544
def w174 : Nat := 18422724877111787520
def w175 : Nat := 17072205730937610400
def w176 : Nat := 2314885530818486432
def w177 : Nat := 18374892092624220928
def w178 : Nat := 18419910084405534880
def w179 : Nat := 45036683478999200
def w180 : Nat := 57496538226412748
def w181 : Nat := 14757320492176900300
def w182 : Nat := 3472398939849814256
def w183 : Nat := 18446612720724672512
def w184 : Nat := 18446743665687634080
def w185 : Nat := 18374790937554476800
def w186 : Nat := 18398892595913728000
def w187 : Nat := 14757395257687572608
def w188 : Nat := 18374966857821102080
def w189 : Nat := 18446743343565045760
def w190 : Nat := 18420003541300060320
def w191 : Nat := 75058848517324
def w192 : Nat := 93458488426240
def w193 : Nat := 12297829379609766400
def w194 : Nat := 18446650250148905130
def w195 : Nat := 12249977906276597760
def w196 : Nat := 6124988953138364160
def w197 : Nat := 5787213829741015280
def w198 : Nat := 18446612720724707464
def w199 : Nat := 9838263503687778304
def w200 : Nat := 8608480565726806016
def w201 : Nat := 14719114078010526788
def w202 : Nat := 187647121162240
def w203 : Nat := 4919131755279862988
def w204 : Nat := 2497847057451721386
def w205 : Nat := 12297829380182385186
def w206 : Nat := 18446744069414649600
def w207 : Nat := 225176545394688
def w208 : Nat := 18446744073692839680
def w209 : Nat := 11719107999768421026
def w210 : Nat := 16204198715729174752
def w211 : Nat := 15914838024376868060
def w212 : Nat := 17506321826814554866
def w213 : Nat := 17149969068787297792
def w214 : Nat := 13474975696904305408
def w215 : Nat := 16496937158342403312
def w216 : Nat := 1224997790627664128
def w217 : Nat := 4899991162510656512
def w218 : Nat := 18422818335611355050
def w219 : Nat := 14770906264011328764
def w220 : Nat := 18229498378649874480
def w221 : Nat := 868346987639799036
def w222 : Nat := 18226067696211984384
def w223 : Nat := 278107722415344
def w224 : Nat := 3746767223218188528
def w225 : Nat := 3689517697150995660
def w226 : Nat := 3689557434188427504
def w227 : Nat := 5787218242272515156
def w228 : Nat := 12153113714985830536
def w229 : Nat := 18158738002157816832
def w230 : Nat := 1085350949055099120
def w231 : Nat := 18446674533894045888
def w232 : Nat := 4557361348983324672
def w233 : Nat := 217017207094444032
def w234 : Nat := 18446475848706886668
def w235 : Nat := 17578393774649966592
def w236 : Nat := 18446515585744318512
def w237 : Nat := 14974187289516638208
def w238 : Nat := 3526372316402430192
def w239 : Nat := 3746713415867891712
def w240 : Nat := 17577817561837401072
def w241 : Nat := 14771525306237779968
def w242 : Nat := 18229710309516177648
def w243 : Nat := 6148895926524396612
def w244 : Nat := 71776995251257548
def w245 : Nat := 17361429550272098352
def w246 : Nat := 18446726485818470400
def w247 : Nat := 1152640029898506240
def w248 : Nat := 868294004923223244
def w249 : Nat := 18374950366740541440
def w250 : Nat := 14757448241684217084
def w251 : Nat := 12659524727630441130
def w252 : Nat := 18442505391958978800
def w253 : Nat := 17361657973812822000
def w254 : Nat := 48038393173158570
def w255 : Nat := 57421481525411976
def w256 : Nat := 18410902747709735040
def w257 : Nat := 9165715994280394752
def w258 : Nat := 16126510144670162688
def w259 : Nat := 14757320200119158920
def w260 : Nat := 18374873400937062560
def w261 : Nat := 6872222596056719520
def w262 : Nat := 17005776914863923200
def w263 : Nat := 18446744069425111200
def w264 : Nat := 71776849222369450
def w265 : Nat := 9187108126875123712
def w266 : Nat := 12948872173303562240
def w267 : Nat := 6917259279535636480
def w268 : Nat := 18422818335611313920
def w269 : Nat := 6872316422312140960
def w270 : Nat := 18398892597513134080
def w271 : Nat := 12297829379609725450
def w272 : Nat := 104865921474720
def w273 : Nat := 18398893280424140960
def w274 : Nat := 723401730907218080
def w275 : Nat := 18446744071014645760
def w276 : Nat := 11574521474957967360
def w277 : Nat := 11574502712940752108
def w278 : Nat := 11574427654092234784
def w279 : Nat := 11574521112580652960
def w280 : Nat := 11574427654092226720
def w281 : Nat := 93826255462560
def w282 : Nat := 281470681767680
def w283 : Nat := 18374966859414937600
def w284 : Nat := 48027398056878250
def w285 : Nat := 18374967542331515040
def w286 : Nat := 11038065994410
def w287 : Nat := 18432388630313754572
def w288 : Nat := 281473376624800
def w289 : Nat := 12297652773417779200
def w290 : Nat := 6872316418017222400
def w291 : Nat := 281062659891360
def w292 : Nat := 18446463290222551200
def w293 : Nat := 687194808480
def w294 : Nat := 17361641477096079360
def w295 : Nat := 18432388630850568192
def w296 : Nat := 18446744070694653004
def w297 : Nat := 104453604663040
def w298 : Nat := 17072280788506026144
def w299 : Nat := 2314885532974358688
def w300 : Nat := 11574251045037056160
def w301 : Nat := 14757395258967606340
def w302 : Nat := 18446743197536157696
def w303 : Nat := 71777218556133120
def w304 : Nat := 14757170958595522560
def w305 : Nat := 18446744071705233544
def w306 : Nat := 2290649224
def w307 : Nat := 18446744069425725610
def w308 : Nat := 43690
def w309 : Nat := 14757395256676992068
def w310 : Nat := 18446462603027786410
def w311 : Nat := 18446744072837188608
def w312 : Nat := 3746770585305219072
def w313 : Nat := 18446463479201071308
def w314 : Nat := 18446744069427953868
def w315 : Nat := 18389322297992282112
def w316 : Nat := 52428
def w317 : Nat := 2459565878785256106
def w318 : Nat := 18446687779573137408
def w319 : Nat := 18446462603027795148
def w320 : Nat := 14757394382794312704
def w321 : Nat := 18446742974197923840
def w322 : Nat := 4294967040
def w323 : Nat := 18446463693949501440
def w324 : Nat := 14757395258954271744
def w325 : Nat := 281470681808640
def w326 : Nat := 14757395255545037004
def w327 : Nat := 18446462603027808000
def w328 : Nat := 14699973487545339084
def w329 : Nat := 18446463698244403200
def w330 : Nat := 12297641735351872170
def w331 : Nat := 14757170082422246604

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,3,1]]
def s0_d_1 : List (List Nat) := [[w209,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w5,w1],[w65,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w5,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w81,w1],[w5,w81],[w82,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w210],[w211,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w66,w6],[w127,w1,w6],[w4,w1,w6],[w128,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w1,w212]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w66,w6],[w65,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w150,w20],[w65,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w5,w6,w20],[w65,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12306]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 503847896420845310
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s6_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,3,0,4,1]]
def s6_d_4 : List (List Nat) := [[w5,w1,w66,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [2]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 14 [2167322265482445362,480]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 2013139751509433328
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[2,3,0],false),(6148914691236517205,3,[2,3,1],false),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(2,0,2)]),(2,[]),(3,[]),(1,[]),(0,[]),(0,[(3,0,2)]),(1,[(2,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s8_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[4,2,3,8,9,10,11,5,6,7,0,1,12,13,14]]
def s8_d_1 : List (List Nat) := [[w213,w83],[w84,w214],[w215,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 3 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w66,w83,w0],[w151,w84,w0],[w216,w83,w0],[w217,w84,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 3) (nx := s8_x_1) (decHints s8_P 6 [4535619]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w5,w1,w83,w0],[w84,w5,w1,w0],[w67,w1,w83,w0],[w67,w84,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [25923]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w1,w6,w150,w0],[w128,w5,w1,w6,w0],[w62,w1,w6,w0],[w67,w5,w1,w6,w0],[w67,w1,w6,w0],[w5,w1,w98,w6,w0],[w152,w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 23 [1838655030175011002,571565449]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 7 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (decHints s8_P 23 [13119638004920485632,4063621508609]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 12163282290579646668
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s9_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9836126502050132208
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,0,4),(3,19,27),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,15,23,27],[0,11,19,20,21,22,25,26])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32768,8388608,134217728]
def s10_QM : List Nat := [1,2048,524288,1048576,2097152,4194304,33554432,67108864]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 4 8 256 16843009 4294967295 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 2170205185142300190
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16]
def s11_QM : List Nat := [1,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,1,2,5]]
def s11_d_1 : List (List Nat) := [[w66,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w5,w66,w6],[w66,w6],[w127,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 3 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w5,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 3) (nx := s11_x_2) (decHints s11_P 5 [274960]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 574780672900204538
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(0,[]),(1,[(1,0,2)]),(2,[]),(1,[(2,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s12_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s12_d_2 : List (List Nat) := [[w21,w153,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [4]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w5,w1,w153,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 1 [3]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w62,w5,w1,w6,w0],[w5,w1,w6,w0,w218],[w24,w5,w1,w6,w0],[w67,w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 12 [2616442619168]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 4 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 18 [144282808805761504,1970782]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3241515293398019324
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s13_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 215613122155512574
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512]
def s14_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16918030148870662856
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 4539134736135503614
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s16_QM : List Nat := [1,256,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 12 4 16 18764998447377 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 263464598351905704
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,256,512]
def s17_QM : List Nat := [1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1248]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 243098705243121916
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1229782938247303441,3,[4,2,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3472328296227680304,3,[4,3,0],true) := mkSlice (w := 4) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (1080880403494997760,4,[0,4,1],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (6148914691236517205,4,[4,1,2,3],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (71777214294589695,5,[1,2,4,0],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(1229782938247303441,3,[4,2,3],false),(3472328296227680304,3,[4,3,0],true),(14355442858917939,4,[2,4,0],false),(723401728380766730,4,[1,4,3],false),(14757395258967641292,4,[4,3,2,0],true),(3689348814741910323,6,[0,3,4,2],false),(3674993371882992384,4,[0,4,2],false),(1085102592571150095,5,[0,4,1,3],false),(1080880403494997760,4,[0,4,1],false),(6148914691236517205,4,[4,1,2,3],false),(12297829382473034410,6,[1,3,2,4],false),(18446462603027742720,4,[2,3,1,0],true),(71777214294589695,5,[1,2,4,0],false),(18374966859414961920,5,[0,1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_13
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,7,11,13,16,18,19,22,24,25],[0,9,10,12,23,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,128,2048,8192,65536,262144,524288,4194304,16777216,33554432]
def s18_QM : List Nat := [1,512,1024,4096,8388608,67108864,134217728,268435456,536870912]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 14 14 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[7,3,5,10,1,4,2,6,12,13,0,15,14,8,11,9],[16,17,18,19]]
def s18_d_4 : List (List Nat) := [[w129,w20,w0,w2],[w54,w5,w6,w46,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 7 [105163338]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 2 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w85,w6,w20,w0,w2],[w41,w5,w20,w0,w2],[w5,w6,w46,w20,w2],[w5,w6,w86,w20,w0,w2],[w54,w5,w6,w20,w0,w2],[w129,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 2) (nx := s18_x_4) (decHints s18_P 57 [1446030693364732321,4806485479915987483,13075711899957805748,12800554711921082880,273]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 6 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w5,w6,w20,w0,w2],[w5,w1,w6,w0,w2,w58],[w41,w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 6) (nx := s18_x_5) (decHints s18_P 86 [9616196006580704,7737948825969188359,13846224930494389,10995603377248817746,12850221853573320960,3100695813789699,944]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 3 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 3) (nx := s18_x_6) (decHints s18_P 19 [12718324287819361763,2560121600]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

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
def s19_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9867537350239750384
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,128,2048,32768]
def s20_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9845019008500271264
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [32,128,2048,32768]
def s21_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 9870352142957185274
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s22_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9838377958266957984
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(47851476196393130,3,[1,2,4],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(71777214294589695,4,[0,1,2,4],false),(17361641481138401520,4,[0,1,3,4],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,12,14,15,23,27],[1,3,4,6,8,11,21,25,26,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,4096,16384,32768,8388608,134217728]
def s23_QM : List Nat := [2,8,16,64,256,2048,2097152,33554432,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[5,4,1,2,3,0,6]]
def s23_d_3 : List (List Nat) := [[w72,w5,w73,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w5,w73,w6,w0,w2],[w72,w5,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (decHints s23_P 2 [0]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 12 [74084178215717]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 264590515438879660
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,3,2],false),(3689348814741910323,4,[0,3,2],false),(71777214294589695,3,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,2)]),(2,[]),(1,[(1,1,2)]),(1,[]),(0,[]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128,256,512]
def s24_QM : List Nat := [1,2,16,64,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[4,2,0,1,7,5,8,9,6,3]]
def s24_d_2 : List (List Nat) := [[w24,w20,w130]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [2]) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 1 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w5,w20,w0,w130],[w131,w5,w20,w0],[w5,w219,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 1) (nx := s24_x_2) (decHints s24_P 3 [548]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 3 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w5,w6,w20,w0],[w5,w1,w6,w0,w130],[w131,w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 3) (nx := s24_x_3) (decHints s24_P 22 [5806900319974728499,6386948]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 18 [5626140526274172640,34664]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 2301374525774766064
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096]
def s25_QM : List Nat := [1,2,4,8,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2784]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 12465028069888666876
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s26_QM : List Nat := [1,2,256,512,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 243116297429170428
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (6124988953138320640,4,[2,4,1],false) := mkSlice (w := 8) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (18374966859414961920,6,[0,2,1,4],false) := mkSlice (w := 8) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1080880403494997760,4,[0,4,1],false) := mkSlice (w := 8) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (6148914691236517205,6,[2,4,1,3],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (71777214294589695,5,[1,2,4,0],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SliceProp true s27_R s27_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_19 : SliceProp true s27_R s27_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_20 : SliceProp true s27_R s27_T (361700864190383365,3,[4,1,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(1229782938247303441,4,[2,4,3],false),(14757395258967641292,4,[4,3,2,0],true),(14355442858917939,4,[2,4,0],false),(17361641481138401520,4,[4,3,1,0],true),(6124988953138320640,4,[2,4,1],false),(723401728380766730,4,[1,4,3],false),(47851476196393130,4,[1,2,4],false),(3689348814741910323,5,[0,3,2,4],false),(18374966859414961920,6,[0,2,1,4],false),(1085102592571150095,5,[0,4,1,3],false),(13889313184910721216,3,[4,3,0],true),(1080880403494997760,4,[0,4,1],false),(6148914691236517205,6,[2,4,1,3],false),(12297829382473034410,6,[1,3,2,4],false),(71777214294589695,5,[1,2,4,0],false),(93823560602965,3,[2,1,3],false),(12249977906276641280,4,[1,2,4],false),(281470681808895,4,[0,2,1,3],false),(18446462603027742720,4,[2,3,1,0],true),(280375465148160,3,[0,2,1],false),(361700864190383365,3,[4,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_20
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(3,[]),(4,[(1,0,2)]),(5,[]),(6,[(2,0,2)]),(2,[]),(7,[]),(8,[]),(9,[]),(0,[(0,0,2)]),(6,[(1,0,1)]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(4,[]),(15,[]),(6,[]),(16,[]),(8,[(1,1,2),(1,2,3)]),(17,[]),(18,[]),(5,[(2,0,2)]),(19,[]),(8,[(1,1,2)]),(6,[(1,0,2)]),(8,[(1,2,3)]),(20,[]),(2,[(0,1,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(13,[(2,0,3)]),(12,[(1,0,1)]),(13,[(1,0,3)]),(13,[(3,0,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,11,12,13,15,16,17,18,19,20,22,24,25],[0,1,8,9,10,14,21,23,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,2048,4096,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s27_QM : List Nat := [1,2,256,512,1024,16384,2097152,8388608,67108864,134217728,268435456,536870912,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 38 38 8191 18 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,2199291723780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[8,10,9,7,0,17,1,5,15,16,3,14,20,13,24,23],[18,21,19,26,39,40,46,29,38,45,42,43,44,47,50,53],[54,55,56,77,35,11,41,48,49,51,52,60,27,69,70,71],[74,80,36,83,106,2,12,57,58,59,61,62,63,65,68,72],[73,75,76,78,79,81,4,64,28,66,67,30,32,84,92,93],[94,95,97,103,104,107,110,111,6,22,25,31,33,34,82,85],[86,87,88,89,90,91,96,37,98,99,100,101,102,105,108,109],[112,113,114,115,116]]
def s27_d_4 : List (List Nat) := [[w5,w154,w20,w0,w2],[w155,w5,w20,w0,w2],[w5,w43,w20,w74,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 3 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w85,w1,w43,w20,w0,w2],[w85,w1,w6,w46,w2],[w54,w85,w1,w6,w0,w2],[w19,w99,w6,w20,w0,w2],[w99,w1,w6,w86,w0,w2],[w54,w99,w1,w6,w0,w2],[w5,w6,w20,w0,w2,w132],[w41,w5,w30,w20,w0,w2],[w5,w30,w6,w0,w2,w156],[w54,w5,w30,w6,w0,w2],[w5,w6,w20,w0,w2,w157],[w54,w100,w5,w6,w0,w2],[w5,w43,w20,w0,w2,w39],[w5,w6,w46,w2,w39],[w5,w6,w20,w74,w2],[w5,w6,w220,w20,w0,w2],[w19,w5,w43,w20,w0,w2],[w19,w41,w5,w20,w0,w2],[w19,w133,w5,w6,w20,w2],[w221,w5,w1,w20,w0,w2],[w5,w1,w43,w46,w20,w2],[w5,w1,w6,w46,w86,w2],[w54,w5,w1,w6,w46,w2],[w54,w133,w5,w1,w6,w2],[w5,w87,w0,w2,w39],[w5,w1,w222,w87,w0,w2],[w223,w5,w1,w87,w0,w2],[w158,w5,w30,w6,w0,w2],[w224,w5,w1,w6,w0,w2],[w5,w1,w154,w6,w0,w2],[w5,w30,w159,w6,w0,w2],[w225,w5,w6,w0,w2],[w226,w5,w1,w6,w0,w2],[w160,w1,w6,w74,w2],[w155,w5,w1,w6,w0,w2],[w5,w1,w43,w6,w74,w2],[w5,w1,w43,w101,w0,w2],[w227,w1,w101,w0,w2],[w19,w5,w6,w161,w0,w2],[w19,w5,w6,w88,w0,w2],[w228,w6,w88,w0,w2],[w5,w6,w229,w88,w2],[w162,w5,w1,w43,w0,w2],[w230,w5,w1,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 3) (nx := s27_x_4) (decHints s27_P 114 [15129644003837259108,13186823441798898791,15219408299558095545,50432034777490107,3702815620232157995,1020965484443159094,12691911393741374131,3146668803999099405,12819064442418054208,21099843891378]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 44 = s27_d_5.length := rfl
def s27_d_6_0 : List (List Nat) := [[w5,w1,w6,w0,w2,w231],[w232,w5,w1,w6,w0,w2],[w85,w1,w6,w20,w0,w2],[w99,w1,w6,w20,w0,w2],[w5,w30,w6,w20,w0,w2],[w100,w5,w6,w20,w0,w2],[w5,w6,w20,w0,w2,w39],[w19,w5,w6,w20,w0,w2],[w5,w1,w43,w20,w0,w2],[w41,w5,w1,w20,w0,w2],[w5,w1,w6,w46,w20,w2],[w5,w1,w6,w46,w2],[w133,w5,w1,w6,w20,w2],[w5,w1,w6,w86,w20,w0,w2],[w5,w1,w6,w86,w0,w2],[w5,w1,w6,w0,w2,w156],[w54,w5,w1,w6,w20,w0,w2],[w54,w5,w1,w6,w0,w2],[w233,w5,w1,w6,w0,w2],[w5,w1,w6,w20,w0,w2],[w5,w1,w6,w0,w2,w234],[w5,w1,w6,w235,w0,w2],[w82,w5,w6,w0,w2,w39],[w5,w1,w6,w0,w2,w236],[w5,w1,w237,w6,w0,w2],[w41,w134,w5,w1,w0,w2],[w5,w1,w6,w87,w0,w2],[w5,w1,w87,w0,w2],[w238,w5,w1,w0,w2],[w5,w1,w6,w0,w2,w132],[w239,w5,w1,w6,w0,w2],[w5,w30,w6,w0,w2,w39],[w5,w30,w1,w6,w0,w2,w58],[w41,w5,w30,w1,w6,w0,w2],[w5,w1,w6,w240,w0,w2],[w5,w1,w6,w0,w2,w157],[w5,w1,w241,w6,w0,w2],[w100,w5,w6,w0,w2,w39],[w5,w1,w6,w242,w0,w2],[w89,w5,w1,w6,w0,w2],[w5,w73,w6,w0,w2,w39],[w5,w73,w1,w6,w0,w2,w58],[w72,w5,w73,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 44) (nx := s27_x_5) (decHints s27_P 1072 [5932332859327551556,2473005189512658946,5292543274282926085,13479172823423862596,13140196830249408173,8391477435294985063,13161622871650778487,14338083986841448881,1224983822375060576,12901461632655491248,806931249165909680,9326131498153843,3652616316644508620,8603078584799994034,1590531316282753142,1252394645362492262,77089234229380662,14064754573866709068,1690174443146655429,13884792333730348468,12735575088020919747,765623620116038579,13740793244542873776,14604107319469327026,12912694663082384234,809202273611363120,1954093716235710162,5995395233256432414,3522010508405902142,13093753712585696563,1011956088433980854,8894563684264916934,7389260453976080891,5431705094511958168,9684184346357929547,12266510622931913094,1157534722039109206,10981742976451783499,5853272156552630409,13448793494793905442,2763633920466065027,9516181562373527074,7133984384402164100,5917925989481000960,16154579643127805515,9224025504218487459,338579535236974985,229689226103757328,1669478950831325958,7354827445078007345,12754476735070822496,7351573927909544531,4695880112582693126,13407515916712034999,6093855771093754899,13066349905430192608,12850276117758942544,12890461062740358432,69770739864388945,13905445444401385472,6777917507943603802,4748304744347226592,2305874421422326916,2690121590193655840,1322203937258277,4923560645432615202,3102152409733924016,14643648024614535183,12580765777924027,4733934926182785050,16940943121398296816,2185137661184022680,14742701209169887776,145621630977180467,5922273857074988370,16501787283384650547,2464791927706530609,4613412469491516454,12911820317395618180,7537202860217476516,433541854929185296,3259205365290187584,2975134122931]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w160,w1,w6,w0,w2,w39],[w243,w1,w6,w0,w2,w39],[w89,w5,w6,w0,w2,w39],[w5,w1,w43,w6,w0,w2,w39],[w158,w5,w1,w6,w0,w2],[w5,w1,w6,w74,w2,w39],[w5,w1,w6,w74,w2],[w244,w5,w1,w6,w2,w39],[w5,w1,w6,w101,w0,w2],[w5,w1,w101,w0,w2],[w5,w1,w245,w0,w2],[w5,w1,w6,w0,w2,w39],[w19,w89,w5,w6,w0,w2],[w19,w5,w1,w43,w6,w0,w2],[w19,w41,w5,w1,w6,w0,w2],[w5,w1,w6,w161,w0,w2],[w72,w89,w5,w1,w6,w0,w2],[w5,w1,w6,w0,w2,w246],[w247,w5,w1,w6,w0,w2],[w5,w1,w6,w88,w0,w2],[w5,w6,w88,w0,w2],[w248,w5,w6,w0,w2],[w41,w5,w1,w6,w0,w2],[w5,w1,w43,w0,w2,w58],[w162,w5,w1,w6,w0,w2],[w41,w5,w1,w0,w2,w58],[w5,w1,w6,w102,w0,w2,w58],[w5,w1,w6,w249,w0,w2,w58],[w5,w1,w250,w6,w0,w2],[w5,w1,w6,w0,w2,w58],[w72,w41,w5,w1,w0,w2],[w41,w251,w1,w6,w0,w2],[w41,w129,w1,w6,w0,w2],[w5,w1,w159,w6,w0,w2],[w5,w1,w6,w0,w252,w2],[w5,w1,w6,w253,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 44) (nx := s27_x_5) (decHints s27_P 698 [17745946450286175300,13140181413287126529,17489311631526878053,12877875348955154128,12990270746334534497,17294357225990533986,5832508142574921473,5919249462823852043,2250571324447920129,13122189368587580337,7145917570290541409,3683411362339468082,1089398195778434044,5997869045103440821,7735894825231429935,6968869845637752502,12216441157633387275,11797844558086368777,17502147042508624421,15123964973719872608,16437595344226368421,9530148279776448517,432348864530975108,671055678674454,231010757565754699,4680284276356666032,7604757625120632602,6506406721961199110,218857256128677154,9300586706860318995,1522869857512786073,10995652970251621201,1624784280715780503,21200923637669904,837135062829309462,16192283874366109967,3882487990810902017,1875292434923616286,1258494004498092581,11597808772289608523,477494301649079051,13174074159087505957,13386687296583899810,2168915910432858288,369947180170349323,1586966404902486966,1101993304210938385,13440888723262739130,8582571622651276194,12296131779053987706,8267055836208782171,7138106893982518138,12754217381839373899,12818704897962186833,10995723350216877472,5816995210584078619,19010850]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (s27_d_6_0 ++ s27_d_6_1)
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append s27_l_6_0 s27_l_6_1)
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 79 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w5,w81,w1,w6,w0,w2],[w5,w1,w6,w20,w0,w2],[w82,w5,w1,w6,w0,w2],[w134,w5,w1,w6,w0,w2],[w5,w30,w1,w6,w0,w2],[w100,w5,w1,w6,w0,w2],[w5,w73,w1,w6,w0,w2],[w5,w1,w6,w0,w2,w39],[w19,w5,w1,w6,w0,w2],[w89,w5,w1,w6,w0,w2],[w5,w1,w98,w6,w0,w2],[w152,w5,w1,w6,w0,w2],[w5,w1,w43,w6,w0,w2],[w5,w1,w6,w0,w2,w58],[w72,w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 79) (nx := s27_x_6) (decHints s27_P 929 [16437595346143580288,1409582496820741,6780697073469620443,4703011553089421795,5136844208943368888,18087266443858495303,1947242709697283,14563158035822399665,2466858931142904882,8964069557270277203,16177088811812729011,15924733788563705042,4702901504142397440,3659393205002334,10484694642389619472,1301839362913304977,4611951077989881106,524466252975038724,1252106456490049808,9226521807240421643,5972369324135973008,148549457806500324,1085086043857809694,279786194227891968,4398642605856926976,6455162749618113803,6143179362849555801,6725375142892012053,1964099519204557888,207730950891831732,804749182483063027,2164269930810303019,281505297205732,580821453000475138,16378304939210957598,3782258238645355521,10847499714186984260,937247940281990532,580683293348015366,17567182294643805536,1606766005101214497,5977750820894289707,16151930457652618799,3423567911821807745,5773649909394775561,1058356787792781056,13051183454354277214,10851344420299731891,7723439260291356292,16164305443843287932,3786203677601301569,3472381279398558532,4085524907759818240,8409217987757681483,2171264510429593886,16308165439422206439,2102918320312426033,9592142607151935249,16286517313669535125,8192247099053920785,1977560921126934299,3323975259322921751,10484694881967739057,17505774731714990465,1995623585665844209,5427385242176326417,4474360389028619233,8266247293911308575,8338305243030493041,12957324629296904348,3110645094650392752,12757310431971396768,15573352790533206288,816065274951999993,9336403489529574818,2387999622137377025,6805468032964432209,8211104143413129697,129046280161]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w41,w5,w1,w6,w0,w2],[w5,w1,w6,w102,w0,w2],[w47,w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 79) (nx := s27_x_6) (decHints s27_P 185 [9673586415657809802,15709320530378272936,1552370445626028537,13221186907183479569,1088231331973254000,7057902245604537553,17373156804293341515,9610148391246580673,1968885118932456853,2676633872301679390,2689027481487401758,6783868755158960926,6003395444059165221,2675513495437529173,2175768249119939358,12732714849555853794,3024168]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := (s27_d_7_0 ++ s27_d_7_1)
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append s27_l_7_0 s27_l_7_1)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 18 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 18) (nx := s27_x_7) (decHints s27_P 40 [10995706271387654296,2021028797380008923,17022722733566114795,166469586172]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 211109453807616750
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,512]
def s28_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 12154367656457993468
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[2,4,10,18,21,27],[0,8,20,26])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,16,1024,262144,2097152,134217728]
def s29_QM : List Nat := [1,256,1048576,67108864]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 15 6 4 16 1118481 16777215 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 3238137542137097456
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(1,[]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s30_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s30_d_2 : List (List Nat) := [[w127,w6,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [4]) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 1 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w5,w1,w6,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 1) (nx := s30_x_2) (decHints s30_P 1 [3]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w5,w81,w1,w6,w0],[w5,w1,w6,w20,w0],[w82,w5,w1,w6,w0],[w134,w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 12 [35597245875458]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 4 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 4) (nx := s30_x_4) (decHints s30_P 15 [1839494145993736704,126]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 12666288055582700
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,5,7,8,18,19,21],[0,1,4,20,22,23,24,27,29])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,32,128,256,262144,524288,2097152]
def s31_QM : List Nat := [1,2,16,1048576,4194304,8388608,16777216,134217728,536870912]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [135136]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 7704087667619293930
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s32_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2272]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 4534842174020189934
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s33_B s32_B s32_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,2,9,12,14,15,21,23,27,29],[0,4,8,20,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,512,4096,16384,32768,2097152,8388608,134217728,536870912]
def s33_QM : List Nat := [1,16,256,1048576,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2784]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 3080743345937514432
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,5,[3,1,2,4],false) := mkSlice (w := 1) s34_B s32_B s32_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,5,[3,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[6,10,12,15,27,29],[2,4,21,26,28,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [64,1024,4096,32768,134217728,536870912]
def s34_QM : List Nat := [4,16,2097152,67108864,268435456,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 6 6 64 1090785345 68719476735 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2272]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 3237011625050123500
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s35_B s0_B s0_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s35_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [1504]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 2013389409368473344
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,26,27),(1,24,26),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s36_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (3689348814741910323,5,[3,2,4,0],false) := mkSlice (w := 0) s36_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (6148914691236517205,5,[2,3,4,1],false) := mkSlice (w := 0) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (5787213827046133840,4,[3,4,1],false) := mkSlice (w := 4) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (3689292520605548544,4,[2,3,0],false) := mkSlice (w := 16) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s36_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (6148820867675914240,3,[2,3,1],false) := mkSlice (w := 16) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (3472328296227680304,4,[3,4,0],false) := mkSlice (w := 4) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_13 : SliceProp true s36_R s36_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s36_B s25_B s25_L (by decide +kernel)
def s36_Z : List SliceD := [(4919131752989213764,4,[2,3,4],false),(2459565876494606882,4,[3,2,4],false),(18374686483949813760,3,[2,1,0],true),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,5,[3,2,4,0],false),(6148914691236517205,5,[2,3,4,1],false),(5787213827046133840,4,[3,4,1],false),(3689292520605548544,4,[2,3,0],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,4,[4,2,1,0],true),(6148820867675914240,3,[2,3,1],false),(9838263505978427528,4,[3,2,4],false),(3472328296227680304,4,[3,4,0],false),(17361641481138401520,5,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_13
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[(0,0,3)]),(9,[]),(10,[]),(8,[(3,0,3)]),(11,[]),(12,[]),(8,[(0,2,3)]),(3,[(0,1,2)]),(13,[]),(8,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[10,11,12,15,20,22,23,24,25,27,28],[2,4,7,16,18,19,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [1024,2048,4096,32768,1048576,4194304,8388608,16777216,33554432,134217728,268435456]
def s36_QM : List Nat := [4,16,128,65536,262144,524288,67108864,536870912,1073741824,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 18 18 1023 11 10 1024 (ofL [1127000493261825,1100586419201]) (ofL [1152921504606846975,1125899906842623]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[1,5,4,6,3,17,16,9,13,0,2,7,14,11,8,18],[19,12,10,15,20,21,22,23]]
def s36_d_5 : List (List Nat) := [[w62,w30,w6,w0,w2],[w67,w1,w98,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 12 [187606598483977]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 2 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w151,w5,w6,w0,w2],[w62,w1,w6,w0,w2],[w67,w1,w6,w0,w2],[w5,w30,w6,w0,w2],[w5,w1,w98,w6,w0,w2],[w131,w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 2) (nx := s36_x_5) (decHints s36_P 187 [1165897039589811268,12818101257431289902,10416891007141286368,16400149667214562480,1269460371876230066,7723117793501720065,8803193886046647131,3315971901366477434,805621258327810059,86445850955395816,9851697036564738817,7450672685876930331,4919937483414115867,3905529440593408552,1871808932842039]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 6 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 6) (nx := s36_x_6) (decHints s36_P 29 [12686740274950746852,2181200492894633561,33913878203]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 575047854225816314
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s37_B s12_B s12_L (by decide +kernel)
def s37_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[1,4,11,13,14,19,21,22,25,26],[0,27,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,16,2048,8192,16384,524288,2097152,4194304,33554432,67108864]
def s37_QM : List Nat := [1,134217728,536870912,1073741824]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 15 10 4 16 73300775185 1099511627775 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [155616]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 12154274953883855020
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide)) (by decide +kernel)
def s38_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s38_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := []
def s38_d_3 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 12385087956713516
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s39_B s5_B s5_L (by decide +kernel)
def s39_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,8,32]
def s39_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 8191 3 13 8192 67117057 549755813887 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [2016]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 2228752873664945902
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s40_B s1_B s1_L (by decide +kernel)
def s40_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096]
def s40_QM : List Nat := [1,16,256,8192,16384,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [2016]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 3080509149960743616
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s41_B s1_B s1_L (by decide +kernel)
def s41_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [64,128,512,2048,8192]
def s41_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[w5,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [1248]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T : Nat := 263650432996912300
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (6124988953138320640,4,[1,4,2],false) := mkSlice (w := 8) s42_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s42_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s42_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s42_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s42_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s42_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s42_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (6148914691236517205,5,[3,1,4,2],false) := mkSlice (w := 0) s42_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s42_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_13 : SliceProp true s42_R s42_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s42_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_14 : SliceProp true s42_R s42_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s42_B s41_B s41_L (by decide +kernel)
def s42_Z : List SliceD := [(6124988953138320640,4,[1,4,2],false),(12249977906276641280,4,[1,2,4],false),(361700864190383365,4,[3,1,4],false),(3689292520605548544,4,[0,3,2],false),(71777214294589695,4,[0,1,2,4],false),(1095216660735,3,[0,1,2],false),(12297641735351828480,4,[1,2,3],false),(18446462603027742720,5,[0,1,2,3],false),(3674993371882992384,4,[0,4,2],false),(1085086035472220160,4,[0,3,1],false),(18374966859414961920,6,[0,1,2,4],false),(6148914691236517205,5,[3,1,4,2],false),(12297829382473034410,5,[1,2,3,4],false),(1085102592571150095,6,[0,3,1,4],false),(3689348814741910323,5,[0,3,4,2],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_14
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(3,[(2,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[2,3,7,13,19,21,24,25],[0,1,6,12,16,18,27,29])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [4,8,128,8192,524288,2097152,16777216,33554432]
def s42_QM : List Nat := [1,2,64,4096,65536,262144,134217728,536870912]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 16 16 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[14,7,11,0,1,9,10,8,12,13,2,6,4,5,16,15],[3]]
def s42_d_5 : List (List Nat) := [[w254,w1,w6,w102,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 16 [13405856112300405571,53653681]) s42_cfg (LevelN_nil true s42_T 4) rfl rfl (by decide +kernel)
def s42_x_5 := toC16 s42_d_5
theorem s42_n_5 : 1 = s42_d_5.length := rfl
def s42_d_6 : List (List Nat) := [[w5,w1,w6,w102,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := levelStep_fast (nl := 1) (nx := s42_x_5) (decHints s42_P 39 [4878255204891575107,8167092473828950753,600758032425441]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_x_6 := toC16 s42_d_6
theorem s42_n_6 : 1 = s42_d_6.length := rfl
def s42_d_7 : List (List Nat) := [[w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 1) (nx := s42_x_6) (decHints s42_P 26 [16183852516140685464,4262059276732407331,482]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 8 := lowSearch s42_B s42_l_7 (by decide +kernel)

def s43_T : Nat := 6859931624255234208
def s43_R : List Nat := [0,1,2,3,4,5]
def s43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,18,26),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (37529424241186,4,[2,5,3],false) := mkSlice (w := 1) s43_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (3422604288,4,[4,0,2],false) := mkSlice (w := 10) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (876173328588,4,[2,5,0],false) := mkSlice (w := 2) s43_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (56075093029632,4,[5,0,2],false) := mkSlice (w := 8) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (2449995581255328256,4,[4,2,5],false) := mkSlice (w := 9) s43_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_5 : SliceProp true s43_R s43_T (67555025218437360,6,[0,5,4,1],false) := mkSlice (w := 4) s43_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_6 : SliceProp true s43_R s43_T (2290649224,4,[3,2,4],false) := mkSlice (w := 3) s43_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_7 : SliceProp true s43_R s43_T (150117696964744,4,[3,2,5],false) := mkSlice (w := 3) s43_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_8 : SliceProp true s43_R s43_T (2852170240,4,[2,4,1],false) := mkSlice (w := 9) s43_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_9 : SliceProp true s43_R s43_T (187647121205930,6,[3,1,2,5],false) := mkSlice (w := 1) s43_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_10 : SliceProp true s43_R s43_T (3458817291183992832,4,[4,0,5],false) := mkSlice (w := 12) s43_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_11 : SliceProp true s43_R s43_T (18446462603027742720,5,[0,2,1,5,3],true) := mkSlice (w := 16) s43_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_12 : SliceProp true s43_R s43_T (1030792151280,4,[0,5,1],false) := mkSlice (w := 4) s43_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_13 : SliceProp true s43_R s43_T (12249977906276641280,6,[4,1,5,2],false) := mkSlice (w := 9) s43_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_14 : SliceProp true s43_R s43_T (52982716575792,4,[0,5,3],false) := mkSlice (w := 4) s43_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_15 : SliceProp true s43_R s43_T (12297829382473034410,8,[3,4,5,1,2],false) := mkSlice (w := 1) s43_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_16 : SliceProp true s43_R s43_T (18446744069414584320,6,[0,2,1,4,3],true) := mkSlice (w := 32) s43_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_17 : SliceProp true s43_R s43_T (9799982325021313024,4,[4,5,2],false) := mkSlice (w := 11) s43_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_18 : SliceProp true s43_R s43_T (13889313184910721216,6,[3,5,4,0],false) := mkSlice (w := 6) s43_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_19 : SliceProp true s43_R s43_T (54044020174749888,4,[0,5,4],false) := mkSlice (w := 6) s43_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_20 : SliceProp true s43_R s43_T (4026593280,4,[0,4,1],false) := mkSlice (w := 12) s43_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_21 : SliceProp true s43_R s43_T (17361641481138401520,9,[3,4,5,1,0],false) := mkSlice (w := 4) s43_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_22 : SliceProp true s43_R s43_T (17294086455919964160,6,[4,1,5,0],false) := mkSlice (w := 12) s43_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_23 : SliceProp true s43_R s43_T (3233857728,4,[3,0,4],false) := mkSlice (w := 6) s43_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_24 : SliceProp true s43_R s43_T (1085102592571150095,5,[3,5,4,0,1],false) := mkSlice (w := 0) s43_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_25 : SliceProp true s43_R s43_T (225176545447116,6,[3,2,5,0],false) := mkSlice (w := 2) s43_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_26 : SliceProp true s43_R s43_T (71777214294589695,7,[2,5,0,4,1],false) := mkSlice (w := 0) s43_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_27 : SliceProp true s43_R s43_T (3689348814741910323,6,[4,5,0,2,3],false) := mkSlice (w := 0) s43_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_28 : SliceProp true s43_R s43_T (4294967295,6,[3,0,2,4,1],false) := mkSlice (w := 0) s43_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_29 : SliceProp true s43_R s43_T (281470681808895,8,[3,1,2,5,0],false) := mkSlice (w := 0) s43_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_30 : SliceProp true s43_R s43_T (224300372118528,4,[5,0,2],false) := mkSlice (w := 10) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_31 : SliceProp true s43_R s43_T (18374966859414961920,7,[4,1,5,0,2],false) := mkSlice (w := 8) s43_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_32 : SliceProp true s43_R s43_T (14757395258967641292,8,[3,5,4,2,0],false) := mkSlice (w := 2) s43_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_33 : SliceProp true s43_R s43_T (13835269164735971328,4,[4,5,0],false) := mkSlice (w := 14) s43_B s11_B s11_L (by decide +kernel)
def s43_Z : List SliceD := [(37529424241186,4,[2,5,3],false),(3422604288,4,[4,0,2],false),(876173328588,4,[2,5,0],false),(56075093029632,4,[5,0,2],false),(2449995581255328256,4,[4,2,5],false),(67555025218437360,6,[0,5,4,1],false),(2290649224,4,[3,2,4],false),(150117696964744,4,[3,2,5],false),(2852170240,4,[2,4,1],false),(187647121205930,6,[3,1,2,5],false),(3458817291183992832,4,[4,0,5],false),(18446462603027742720,5,[0,2,1,5,3],true),(1030792151280,4,[0,5,1],false),(12249977906276641280,6,[4,1,5,2],false),(52982716575792,4,[0,5,3],false),(12297829382473034410,8,[3,4,5,1,2],false),(18446744069414584320,6,[0,2,1,4,3],true),(9799982325021313024,4,[4,5,2],false),(13889313184910721216,6,[3,5,4,0],false),(54044020174749888,4,[0,5,4],false),(4026593280,4,[0,4,1],false),(17361641481138401520,9,[3,4,5,1,0],false),(17294086455919964160,6,[4,1,5,0],false),(3233857728,4,[3,0,4],false),(1085102592571150095,5,[3,5,4,0,1],false),(225176545447116,6,[3,2,5,0],false),(71777214294589695,7,[2,5,0,4,1],false),(3689348814741910323,6,[4,5,0,2,3],false),(4294967295,6,[3,0,2,4,1],false),(281470681808895,8,[3,1,2,5,0],false),(224300372118528,4,[5,0,2],false),(18374966859414961920,7,[4,1,5,0,2],false),(14757395258967641292,8,[3,5,4,2,0],false),(13835269164735971328,4,[4,5,0],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_33
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[(0,0,2)]),(3,[(0,1,2)]),(4,[(1,0,2)]),(0,[(0,1,2)]),(5,[(0,0,1),(1,4,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(2,0,1)]),(10,[(1,0,1)]),(11,[(0,0,1)]),(5,[]),(5,[(3,0,1)]),(5,[(0,0,1),(1,0,1)]),(4,[]),(12,[]),(13,[]),(14,[]),(9,[(1,2,3)]),(15,[]),(16,[(0,0,1),(1,0,3)]),(9,[(0,0,3)]),(9,[(3,0,3)]),(6,[(2,0,1)]),(7,[(0,0,2)]),(3,[]),(17,[]),(18,[]),(19,[]),(9,[(2,2,3)]),(20,[]),(21,[]),(9,[(3,2,3)]),(22,[(1,0,3)]),(22,[]),(16,[(0,0,1)]),(4,[(1,0,1)]),(13,[(1,0,3)]),(22,[(2,0,3)]),(5,[(1,0,1)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(23,[]),(21,[(3,1,4),(1,1,4)]),(21,[(1,1,4),(1,1,2)]),(21,[(1,1,4),(1,5,2)]),(21,[(1,1,4),(2,5,2)]),(21,[(3,1,4),(1,5,2)]),(21,[(3,2,4),(2,5,1)]),(21,[(1,2,4),(3,2,4)]),(21,[(1,2,4),(2,5,1)]),(21,[(3,2,4),(1,5,1)]),(21,[(1,1,2),(3,2,4)]),(21,[(1,1,2),(0,5,4)]),(9,[(0,2,3)]),(15,[(1,1,2),(1,5,4)]),(15,[(1,1,2),(3,5,4)]),(15,[(3,2,4),(1,1,2)]),(24,[]),(23,[(2,0,1)]),(21,[(1,1,2),(2,5,4)]),(15,[(1,1,2),(0,5,4)]),(15,[(1,1,2),(0,5,3)]),(10,[]),(15,[(1,1,2),(0,5,0)]),(15,[(1,1,2),(2,5,4)]),(18,[(2,2,3)]),(12,[(0,1,2)]),(2,[]),(11,[]),(1,[]),(20,[(0,1,2)]),(23,[(0,0,2)]),(6,[(0,0,2)]),(25,[]),(16,[]),(26,[]),(27,[]),(28,[]),(21,[(1,2,4)]),(21,[(1,2,4),(0,3,4)]),(13,[(3,0,3)]),(9,[(0,0,2)]),(8,[(0,0,2)]),(21,[(3,1,4)]),(21,[(1,1,4)]),(21,[(3,2,4)]),(21,[(1,1,2)]),(21,[(1,1,4),(0,1,4)]),(21,[(1,1,4),(3,2,4)]),(21,[(1,1,4),(0,2,4)]),(21,[(2,1,2),(3,5,4)]),(21,[(1,2,4),(0,1,4)]),(21,[(2,2,4),(0,1,4)]),(21,[(0,2,4),(1,2,4)]),(15,[(3,2,4)]),(15,[(3,2,4),(1,2,4)]),(21,[(1,2,4),(3,1,4)]),(15,[(1,2,4)]),(15,[(3,2,4),(3,5,0)]),(21,[(1,1,2),(0,2,4)]),(15,[(1,1,2)]),(21,[(0,2,4),(1,5,1)]),(21,[(0,2,4),(2,1,4)]),(21,[(0,2,4),(3,5,1)]),(21,[(0,2,3),(1,5,4)]),(13,[(2,0,3)]),(13,[(0,0,3)]),(8,[(0,1,2)]),(21,[(1,1,2),(3,5,4)]),(21,[(3,1,2),(1,5,4)]),(29,[]),(30,[]),(31,[]),(32,[]),(26,[(0,1,2),(1,5,3)]),(16,[(2,2,3)]),(16,[(0,1,4)]),(14,[(0,1,2)]),(29,[(0,1,3),(0,0,3)]),(33,[]),(16,[(1,3,4)]),(21,[(0,3,4),(1,5,2)]),(32,[(0,3,4)]),(21,[(0,1,4)]),(21,[(0,2,4)]),(26,[(0,1,2)]),(21,[(3,1,3),(3,2,4)]),(21,[(3,1,2),(3,2,4)]),(29,[(3,0,1)]),(29,[(0,1,3)]),(21,[(3,1,3),(1,1,2)]),(21,[(0,2,3),(3,5,4)]),(29,[(0,0,3)]),(21,[(1,1,2),(0,5,3)]),(21,[(1,1,2),(2,5,3)]),(21,[(1,1,2),(0,5,0)]),(21,[(1,1,2),(2,5,0)]),(29,[(3,0,3)]),(21,[(3,1,2),(3,5,4)]),(21,[(0,3,4)]),(21,[(3,1,3)]),(21,[(0,2,3)]),(21,[(3,2,3)]),(21,[(3,1,2)])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[5,7,13,15,16,17,20,21,24,25,27,28,29,30,32,33,34,36,37,38,41,42,43,44,46,48,49,53,57,58,59,60,62],[1,2,3,4,6,8,11,12,14,19,22,23,31,35,39,45,47,50,54,55,61,63])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [32,128,8192,32768,65536,131072,1048576,2097152,16777216,33554432,134217728,268435456,536870912,1073741824,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,281474976710656,562949953421312,9007199254740992,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904]
def s43_QM : List Nat := [2,4,8,16,64,256,2048,4096,16384,524288,4194304,8388608,2147483648,34359738368,549755813888,35184372088832,140737488355328,1125899906842624,18014398509481984,36028797018963968,2305843009213693952,9223372036854775808]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 148 148 4194303 33 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304,274877972480,17592190238721]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,63]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[10,17,7,9,19,0,14,79,78,77,116,81,80,22,29,8],[114,71,117,18,30,37,34,38,13,45,31,1,20,3,28,61],[33,21,73,24,72,32,66,35,65,6,40,104,5,43,67,4],[44,87,90,56,57,23,89,149,115,2,150,160,88,82,148,42],[162,166,152,158,161,181,70,126,151,153,157,163,175,176,182,39],[222,274,84,133,15,154,155,156,159,167,27,177,178,180,200,205],[209,221,226,233,235,98,136,165,172,173,174,179,183,188,198,201],[206,223,224,227,232,254,270,271,285,287,101,105,16,164,168,169],[170,171,185,186,187,189,190,191,196,214,217,225,228,229,231,234],[236,248,255,256,257,258,260,273,275,281,282,283,102,26,184,51],[192,193,199,202,204,207,58,219,241,242,243,252,253,262,263,265],[266,272,284,311,337,341,342,353,356,358,362,373,137,25,55,194],[195,197,210,213,215,216,218,220,230,237,239,240,245,259,261,264],[267,268,269,276,68,300,302,304,310,322,343,354,357,360,368,369],[370,371,375,74,379,75,119,128,12,203,208,211,212,238,244,246],[247,251,277,278,288,290,293,295,298,299,303,306,307,309,313,314],[315,316,317,319,329,331,335,338,339,355,378]]
def s43_d_3 : List (List Nat) := [[w4,w103,w26,w8],[w4,w11,w26,w8],[w255,w135,w4,w8],[w135,w4,w16,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 0 []) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
def s43_x_3 := toC16 s43_d_3
theorem s43_n_3 : 4 = s43_d_3.length := rfl
def s43_d_4 : List (List Nat) := [[w4,w1,w15,w7,w104],[w4,w1,w256,w7,w3],[w22,w1,w0,w7,w36],[w257,w4,w0,w7,w3],[w105,w1,w0,w10,w3],[w17,w1,w0,w7,w36],[w4,w106,w1,w48,w2],[w105,w1,w0,w63,w3],[w4,w258,w0,w7,w3],[w107,w4,w11,w0,w3],[w4,w9,w11,w0,w37],[w44,w4,w11,w0,w3],[w28,w9,w16,w0,w10],[w49,w27,w1,w0,w7],[w49,w32,w1,w0,w7],[w32,w9,w11,w0,w12],[w49,w4,w11,w0,w7],[w49,w4,w1,w15,w7],[w4,w103,w26,w2,w3],[w13,w4,w103,w0,w8],[w4,w11,w26,w2,w3],[w4,w11,w26,w7,w3],[w4,w259,w26,w8],[w135,w4,w1,w8],[w13,w4,w68,w0,w8],[w13,w4,w11,w0,w8],[w4,w1,w260,w7,w3],[w4,w9,w11,w15,w8],[w4,w11,w163,w7,w3],[w261,w4,w1,w0,w3],[w32,w4,w11,w15,w3],[w4,w11,w262,w7,w3],[w4,w11,w108,w7,w3],[w4,w11,w15,w7,w50],[w4,w11,w108,w7,w50],[w109,w4,w11,w15,w7],[w4,w1,w15,w7,w263],[w28,w4,w11,w0,w3],[w264,w28,w4,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LevelN true s43_T 4 s43_d_4 := levelStep_fast (nl := 4) (nx := s43_x_3) (decHints s43_P 28 [16055557920417444623,17492755901487169740,13967020091388005584,89252544]) s43_cfg s43_l_3 s43_n_3 rfl (by decide +kernel)
def s43_x_4 := toC16 s43_d_4
theorem s43_n_4 : 39 = s43_d_4.length := rfl
def s43_d_5_0 : List (List Nat) := [[w45,w21,w4,w26,w2,w3],[w21,w4,w110,w26,w2,w3],[w90,w4,w9,w1,w2,w12],[w90,w4,w1,w7,w3],[w4,w1,w0,w7,w104],[w265,w4,w1,w0,w7,w3],[w75,w4,w1,w15,w7,w3],[w4,w266,w1,w0,w7,w3],[w45,w4,w1,w15,w7,w3],[w4,w9,w1,w0,w76,w8],[w4,w23,w1,w0,w76,w3],[w164,w4,w9,w1,w0,w2],[w22,w1,w0,w10,w7,w3],[w22,w9,w1,w0,w10,w8],[w22,w9,w1,w0,w2,w37],[w22,w9,w1,w0,w2,w36],[w25,w22,w1,w0,w7,w3],[w49,w22,w1,w0,w2,w12],[w34,w22,w9,w1,w0,w2],[w18,w22,w1,w0,w38,w3],[w13,w136,w5,w1,w0,w2],[w267,w4,w1,w0,w7,w3],[w22,w1,w0,w7,w63,w3],[w59,w22,w1,w0,w7,w3],[w22,w4,w11,w0,w7,w3],[w136,w4,w9,w1,w0,w2],[w24,w55,w4,w2,w3,w12],[w55,w4,w9,w0,w2,w12],[w13,w24,w55,w4,w2,w3],[w55,w4,w48,w2,w3],[w55,w4,w0,w7,w3],[w4,w9,w1,w0,w91,w8],[w17,w1,w0,w10,w7,w3],[w17,w9,w1,w0,w10,w8],[w17,w9,w1,w0,w2,w37],[w106,w5,w1,w0,w10,w3],[w17,w9,w1,w0,w2,w36],[w25,w17,w1,w0,w7,w3],[w4,w1,w0,w137,w2,w12],[w49,w17,w1,w0,w2,w12],[w34,w17,w9,w1,w0,w2],[w18,w17,w1,w0,w38,w3],[w17,w4,w1,w48,w2,w8],[w17,w4,w1,w92,w2,w3],[w24,w4,w106,w1,w2,w3],[w4,w1,w0,w137,w2,w8],[w4,w105,w1,w0,w2,w3],[w4,w105,w1,w0,w7,w3],[w17,w1,w0,w7,w63,w3],[w59,w17,w1,w0,w7,w3],[w17,w4,w11,w0,w7,w3],[w4,w1,w0,w268,w2,w3],[w4,w9,w1,w0,w10,w36],[w4,w111,w1,w0,w10,w3],[w77,w4,w1,w0,w10,w8],[w77,w4,w1,w0,w2,w37],[w269,w4,w5,w1,w0,w2],[w34,w4,w9,w1,w0,w10],[w18,w4,w1,w26,w10,w3],[w4,w5,w1,w26,w10,w8],[w4,w78,w1,w0,w10,w8],[w4,w9,w1,w0,w79,w10],[w4,w1,w0,w48,w10,w8],[w4,w1,w0,w270,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_5_0 : LevelN true s43_T 5 s43_d_5_0 := levelStep_fast (nl := 39) (nx := s43_x_4) (decHints s43_P 90 [1091368697624184076,3530484374158225603,17438852348941980851,18284565274045493261,1591170481748160525,931348975073373201,17919871780882615532,2246219388225982432,5429968076432012314,2297103931675901635,4042588]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_d_5_1 : List (List Nat) := [[w18,w138,w4,w1,w0,w3],[w107,w4,w1,w0,w7,w3],[w4,w9,w11,w0,w10,w3],[w4,w11,w0,w10,w3],[w107,w4,w9,w1,w0,w8],[w19,w4,w9,w1,w0,w37],[w4,w9,w16,w0,w10,w3],[w27,w9,w1,w0,w10,w8],[w28,w9,w1,w0,w10,w8],[w4,w9,w16,w0,w10,w8],[w35,w4,w9,w0,w10,w8],[w4,w9,w1,w14,w10,w8],[w29,w4,w9,w1,w10,w8],[w56,w4,w1,w0,w10,w8],[w138,w4,w5,w1,w0,w8],[w4,w69,w1,w0,w10,w8],[w27,w5,w16,w0,w10,w3],[w29,w27,w5,w1,w10,w3],[w28,w23,w1,w0,w10,w3],[w28,w5,w16,w0,w10,w3],[w4,w23,w16,w0,w10,w3],[w35,w4,w23,w0,w10,w3],[w4,w23,w1,w14,w10,w3],[w29,w4,w23,w1,w10,w3],[w4,w5,w16,w14,w10,w3],[w165,w4,w1,w0,w10,w8],[w4,w271,w1,w0,w10,w8],[w165,w4,w1,w0,w2,w37],[w272,w4,w5,w1,w0,w2],[w166,w4,w1,w0,w2,w36],[w4,w9,w1,w0,w7,w36],[w4,w1,w0,w7,w36],[w4,w1,w0,w273,w2,w3],[w4,w111,w1,w0,w7,w3],[w93,w4,w80,w1,w0,w2],[w274,w93,w4,w1,w0,w2],[w18,w93,w4,w1,w0,w2],[w34,w77,w4,w1,w0,w2],[w77,w28,w4,w1,w0,w2],[w77,w4,w16,w0,w2,w8],[w77,w4,w1,w14,w2,w8],[w34,w4,w78,w1,w0,w2],[w4,w68,w0,w2,w3,w12],[w4,w11,w0,w2,w3,w12],[w32,w1,w0,w7,w3,w12],[w4,w11,w0,w7,w3,w12],[w4,w1,w15,w7,w3,w12],[w32,w9,w1,w0,w2,w12],[w4,w9,w11,w0,w2,w12],[w4,w9,w1,w15,w2,w12],[w34,w4,w9,w1,w0,w7],[w27,w9,w1,w0,w7,w12],[w32,w9,w1,w0,w7,w12],[w49,w4,w1,w0,w7,w12],[w4,w9,w11,w0,w7,w12],[w4,w9,w1,w15,w7,w12],[w112,w49,w4,w1,w0,w12],[w34,w49,w4,w1,w0,w2],[w4,w9,w51,w0,w2,w12],[w4,w1,w26,w2,w167,w3],[w13,w4,w103,w0,w2,w3],[w18,w4,w1,w94,w38,w3],[w13,w24,w113,w4,w2,w3],[w18,w4,w1,w26,w38,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_5_1 : LevelN true s43_T 5 s43_d_5_1 := levelStep_fast (nl := 39) (nx := s43_x_4) (decHints s43_P 46 [3183060869602668784,13898125066521916389,422050007322001361,1083414144053589467,14048995688904065525,2260162764000642575,366]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_d_5_2 : List (List Nat) := [[w13,w139,w113,w4,w2,w3],[w4,w1,w26,w2,w7,w3],[w4,w1,w26,w7,w3],[w4,w1,w26,w168,w8],[w13,w4,w68,w0,w2,w3],[w13,w4,w1,w0,w70,w8],[w13,w4,w11,w0,w2,w3],[w13,w32,w1,w0,w7,w3],[w13,w4,w11,w0,w7,w3],[w13,w4,w1,w15,w7,w3],[w28,w4,w78,w1,w0,w2],[w4,w68,w0,w3,w8],[w4,w9,w11,w15,w2,w3],[w27,w80,w1,w0,w7,w3],[w4,w9,w11,w0,w63,w3],[w4,w9,w169,w0,w7,w3],[w4,w9,w1,w170,w7,w3],[w4,w9,w171,w0,w7,w3],[w4,w9,w1,w172,w7,w3],[w32,w80,w1,w0,w7,w3],[w32,w4,w9,w11,w0,w3],[w4,w80,w11,w0,w7,w3],[w4,w11,w173,w0,w7,w3],[w4,w9,w11,w0,w7,w50],[w4,w9,w11,w15,w7,w3],[w4,w80,w1,w15,w7,w3],[w4,w1,w15,w174,w7,w3],[w4,w9,w1,w15,w7,w114],[w27,w4,w11,w0,w2,w3],[w60,w27,w4,w1,w2,w3],[w4,w11,w15,w0,w2,w3],[w4,w11,w15,w2,w3],[w4,w140,w1,w0,w7,w3],[w141,w4,w1,w0,w7,w3],[w4,w51,w0,w7,w3],[w32,w27,w4,w1,w0,w3],[w27,w4,w1,w0,w63,w3],[w27,w4,w11,w0,w7,w3],[w64,w27,w4,w0,w7,w3],[w27,w4,w1,w15,w7,w3],[w60,w27,w4,w1,w7,w3],[w4,w11,w0,w63,w3],[w4,w169,w0,w7,w3],[w4,w1,w170,w7,w3],[w4,w171,w0,w7,w3],[w4,w1,w172,w7,w3],[w59,w32,w4,w1,w0,w3],[w32,w4,w1,w0,w7,w275],[w32,w4,w276,w1,w0,w7],[w32,w4,w11,w0,w7,w3],[w64,w32,w4,w0,w7,w3],[w32,w4,w1,w15,w7,w3],[w60,w32,w4,w1,w7,w3],[w4,w1,w175,w0,w7,w3],[w176,w4,w1,w0,w7,w3],[w4,w11,w1,w15,w7,w3],[w4,w11,w175,w0,w7,w3],[w176,w4,w11,w0,w7,w3],[w4,w11,w0,w7,w3,w50],[w4,w11,w0,w7,w50],[w109,w4,w11,w0,w7],[w4,w11,w15,w0,w7,w3],[w4,w11,w15,w7,w3],[w60,w4,w11,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_5_2 : LevelN true s43_T 5 s43_d_5_2 := levelStep_fast (nl := 39) (nx := s43_x_4) (decHints s43_P 239 [17009034573489386737,4085799678438851663,18073848343832791947,12478501933235778342,5697848444344855827,5891921126240509363,6151124397008813615,17428285500236677826,6147906439806390033,2254978852944092956,2561476297770291394,14821871599906143669,2674534602004099536,12671962889891876059,15788526120814303997,6186779672506605326,17128514415133711323,2674014211956470577,14000315409085050652,14244900959387987768,13852821817632535870,13992485151461126592,13063628654617828944,6103878135710589172,868090769907129429,13925025528739344347,13892954904879542464,886377950294703536,11308]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_d_5_3 : List (List Nat) := [[w4,w277,w1,w0,w7,w3],[w278,w4,w1,w0,w7,w3],[w4,w1,w177,w7,w3],[w64,w4,w15,w7,w3],[w4,w1,w0,w178,w7,w3],[w179,w4,w1,w0,w7,w3],[w4,w1,w15,w178,w7,w3],[w179,w4,w1,w15,w7,w3],[w180,w4,w1,w15,w7,w3],[w4,w1,w15,w7,w3,w114],[w4,w279,w1,w0,w7,w3],[w280,w4,w1,w0,w7,w3],[w4,w181,w0,w7,w3],[w19,w28,w4,w9,w1,w0],[w19,w4,w9,w1,w14,w8],[w28,w4,w9,w16,w0,w2],[w35,w28,w4,w9,w0,w2],[w28,w4,w9,w1,w14,w2],[w29,w28,w4,w9,w1,w2],[w28,w9,w80,w1,w0,w2],[w4,w9,w1,w14,w31,w8],[w281,w4,w115,w1,w0,w2],[w56,w4,w16,w0,w2,w8],[w116,w4,w16,w0,w2,w3],[w116,w35,w4,w0,w2,w3],[w116,w4,w1,w14,w2,w3],[w29,w116,w4,w1,w2,w3],[w28,w4,w16,w0,w168,w3],[w4,w23,w1,w14,w31,w3],[w57,w4,w16,w0,w2,w3],[w57,w4,w16,w14,w2,w3],[w4,w5,w16,w14,w31,w3],[w9,w5,w11,w6,w15,w8],[w5,w11,w163,w6,w7,w3],[w4,w11,w71,w0,w2,w3],[w4,w11,w6,w15,w2,w3],[w182,w4,w11,w0,w7,w3],[w4,w11,w6,w0,w7,w50],[w4,w11,w71,w0,w7,w3],[w4,w11,w6,w15,w7,w3],[w5,w11,w6,w108,w7,w3],[w5,w11,w6,w15,w7,w50],[w5,w11,w6,w108,w7,w50],[w109,w5,w11,w6,w15,w7],[w4,w5,w11,w15,w7,w3],[w65,w5,w11,w15,w7,w3],[w128,w11,w6,w15,w7,w3],[w4,w1,w71,w15,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_5_3 : LevelN true s43_T 5 s43_d_5_3 := levelStep_fast (nl := 39) (nx := s43_x_4) (decHints s43_P 42 [12736405905276454219,15801815197932768701,4057590385372827404,4333292205019099423,12771993297480191804,3517]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_d_5 : List (List Nat) := ((s43_d_5_0 ++ s43_d_5_1) ++ (s43_d_5_2 ++ s43_d_5_3))
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := (LevelN_append (LevelN_append s43_l_5_0 s43_l_5_1) (LevelN_append s43_l_5_2 s43_l_5_3))
def s43_x_5 := toC16 s43_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_n_5 : 240 = s43_d_5.length := by decide +kernel
def s43_d_6_0 : List (List Nat) := [[w95,w4,w1,w0,w10,w3],[w95,w4,w1,w0,w2,w3,w12],[w13,w95,w4,w1,w0,w2,w3],[w4,w1,w0,w183,w3],[w45,w21,w4,w0,w2,w3,w12],[w13,w45,w21,w4,w0,w2,w3],[w21,w4,w1,w0,w2,w3,w117],[w21,w22,w1,w0,w2,w3,w12],[w13,w21,w22,w1,w0,w2,w3],[w21,w4,w1,w0,w2,w3,w142],[w17,w21,w1,w0,w2,w3,w12],[w13,w17,w21,w1,w0,w2,w3],[w25,w21,w4,w1,w0,w10,w3],[w21,w4,w1,w0,w10,w3,w8],[w21,w4,w1,w0,w2,w3,w37],[w44,w21,w4,w1,w0,w2,w3],[w21,w4,w1,w0,w2,w3,w36],[w59,w21,w4,w1,w0,w2,w3],[w13,w21,w4,w1,w0,w2,w12],[w34,w21,w4,w1,w0,w2,w3],[w13,w21,w4,w110,w0,w2,w3],[w13,w21,w4,w1,w94,w2,w3],[w13,w21,w4,w1,w26,w2,w3],[w21,w4,w1,w26,w2,w3],[w21,w4,w1,w0,w2,w38,w3],[w13,w21,w4,w1,w0,w2,w8],[w21,w27,w4,w1,w0,w2,w3],[w28,w21,w4,w1,w0,w2,w3],[w21,w4,w1,w14,w2,w3,w8],[w21,w4,w1,w14,w2,w3],[w90,w4,w5,w1,w2,w3,w12],[w90,w4,w9,w1,w2,w3],[w4,w9,w1,w0,w2,w104],[w75,w4,w9,w1,w0,w2,w12],[w75,w4,w1,w0,w7,w3],[w45,w4,w9,w1,w0,w2,w12],[w45,w4,w5,w1,w26,w2,w3],[w45,w4,w1,w0,w7,w3],[w18,w4,w1,w0,w76,w3],[w4,w9,w1,w0,w2,w76,w3],[w4,w5,w1,w0,w76,w3,w8],[w18,w4,w1,w0,w2,w3,w117],[w4,w9,w1,w0,w2,w117],[w164,w4,w5,w1,w0,w2,w3],[w18,w22,w4,w1,w0,w10,w3],[w18,w22,w1,w0,w10,w3],[w22,w9,w1,w0,w2,w10,w3],[w22,w5,w1,w0,w10,w3,w8],[w22,w5,w1,w0,w2,w3,w37],[w44,w22,w5,w1,w0,w2,w3],[w22,w5,w1,w0,w2,w3,w36],[w25,w22,w9,w1,w0,w2,w3],[w22,w4,w9,w1,w0,w2,w12],[w18,w22,w1,w0,w2,w3,w12],[w22,w9,w1,w0,w2,w12],[w34,w22,w5,w1,w0,w2,w3],[w22,w5,w1,w0,w2,w38,w3],[w13,w18,w22,w1,w0,w2,w3],[w13,w22,w5,w1,w0,w2,w8],[w22,w4,w1,w0,w2,w7,w3],[w22,w4,w1,w0,w7,w3],[w22,w4,w9,w1,w0,w2,w8],[w136,w4,w5,w1,w0,w2,w3],[w22,w4,w23,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_0 : LevelN true s43_T 6 s43_d_6_0 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 391 [13042473089348862037,6778159250436475668,2187026857325371877,3761544937546595227,13020668841897735089,18130109754799969620,4727400493426152372,13605826483954199547,5539345970567920403,12915992159755907942,8065379507243790591,15327079604595965362,4304070818917958158,17434224843243129265,14969880732606606476,12884727833639989954,936016645703155647,2473902630585568273,15228110792026968593,1084335288330007855,6156687141275818845,6974421218092208674,13045893846543970547,17461904165698215773,15780660558730890433,1081651096381038815,3689047171419570431,3229629304537074635,10028406461151576203,10445272026077728764,10036465417965335583,3553211553113501727,10043296614628208446,12696579606382245391,1121974599343345085,6103702626741462256,2536165396763821036,3513711848635417395,3443862898206625071,5693723843501199614,15208512140075763]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_1 : List (List Nat) := [[w55,w4,w5,w0,w2,w3,w12],[w13,w55,w4,w5,w0,w2,w3],[w24,w55,w4,w2,w3],[w55,w4,w9,w0,w2,w3],[w4,w5,w1,w0,w91,w10,w3],[w4,w9,w1,w0,w2,w91,w3],[w4,w5,w1,w0,w91,w3,w8],[w18,w4,w1,w0,w2,w3,w142],[w282,w4,w5,w1,w0,w2,w3],[w25,w17,w5,w1,w0,w10,w3],[w24,w17,w4,w1,w2,w10,w3],[w18,w17,w4,w1,w0,w10,w3],[w18,w17,w1,w0,w10,w3],[w17,w9,w1,w0,w2,w10,w3],[w17,w5,w1,w0,w10,w3,w8],[w17,w5,w1,w0,w2,w3,w37],[w44,w17,w5,w1,w0,w2,w3],[w25,w24,w17,w4,w1,w2,w3],[w17,w5,w1,w0,w2,w3,w36],[w59,w17,w5,w1,w0,w2,w3],[w25,w17,w9,w1,w0,w2,w3],[w13,w17,w5,w1,w0,w2,w12],[w24,w17,w4,w1,w2,w3,w12],[w17,w4,w9,w1,w0,w2,w12],[w18,w17,w1,w0,w2,w3,w12],[w17,w9,w1,w0,w2,w12],[w34,w17,w5,w1,w0,w2,w3],[w13,w24,w17,w4,w1,w2,w3],[w17,w5,w1,w0,w2,w38,w3],[w13,w18,w17,w1,w0,w2,w3],[w13,w17,w5,w1,w0,w2,w8],[w17,w4,w1,w48,w2,w3],[w24,w17,w4,w1,w2,w3,w8],[w4,w1,w0,w137,w2,w3],[w17,w4,w1,w0,w2,w7,w3],[w17,w4,w1,w0,w7,w3],[w17,w4,w9,w1,w0,w2,w8],[w4,w106,w5,w1,w0,w2,w3],[w17,w4,w23,w1,w0,w2,w3],[w4,w5,w1,w0,w10,w3,w36],[w25,w24,w4,w1,w0,w10,w3],[w25,w4,w9,w1,w0,w10,w3],[w4,w5,w1,w0,w96,w10,w3],[w18,w40,w4,w1,w0,w10,w3],[w40,w4,w5,w1,w0,w10,w8],[w40,w4,w5,w1,w0,w2,w37],[w18,w4,w1,w0,w10,w3,w12],[w4,w9,w1,w0,w2,w10,w12],[w34,w4,w5,w1,w0,w10,w3],[w4,w5,w1,w26,w2,w10,w3],[w13,w18,w4,w1,w0,w10,w3],[w13,w4,w5,w1,w0,w10,w8],[w4,w5,w1,w0,w79,w10,w3],[w18,w52,w4,w1,w0,w10,w3],[w52,w4,w9,w1,w0,w2,w10],[w44,w52,w4,w5,w1,w0,w2],[w4,w1,w0,w48,w2,w10,w3],[w24,w4,w1,w143,w2,w10,w3],[w24,w4,w1,w0,w10,w3,w8],[w24,w4,w1,w0,w2,w3,w37],[w44,w24,w4,w1,w0,w2,w3],[w18,w4,w1,w143,w0,w10,w3],[w18,w4,w1,w33,w0,w10,w3],[w42,w18,w4,w1,w0,w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_1 : LevelN true s43_T 6 s43_d_6_1 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 360 [1355972032590967823,17789533408827930070,2449728451408158978,1292864484646446348,1536060971806690316,17499822376963346625,3164776058457419779,13063775954350776543,137556338158570248,3409164168974614464,17361954851325540530,4625442606509854483,1005758552137294623,3961114262326439715,3427789360239855439,17621200992859227391,16366698211541304084,4553687969512527090,2248530138080606386,4105681190879694322,10515956914851681347,17560929418072998595,4877775486077695156,15795025779698664692,15782103166355188699,10048922953472389339,17720621254752678721,3627928491238091794,3690295089452805155,2769488640471154444,4558522023911093579,8037613568546486481,12988155870798198999,15794953699121565170,3082836733135336155,12856724638479613615,18205509252246862781,2029393281594021183,13361941247782769394,13310264650335818238,3659051397083427944,12998427614417980914,13668577738518224712,7513789624]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_2 : List (List Nat) := [[w18,w4,w1,w0,w118,w10,w3],[w44,w18,w4,w1,w0,w10,w3],[w4,w9,w1,w0,w10,w7,w3],[w4,w1,w0,w10,w7,w3],[w107,w4,w9,w1,w0,w2,w3],[w19,w4,w9,w1,w0,w10,w3],[w4,w9,w1,w0,w10,w3,w8],[w4,w9,w1,w0,w10,w8],[w4,w9,w1,w0,w2,w10,w37],[w4,w9,w1,w0,w2,w37],[w144,w4,w9,w1,w0,w2,w10],[w19,w4,w5,w1,w0,w3,w37],[w44,w19,w4,w5,w1,w0,w3],[w56,w4,w1,w0,w2,w10,w3],[w4,w5,w1,w0,w10,w31,w3],[w4,w5,w1,w0,w2,w184,w3],[w138,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w33,w0,w10,w8],[w4,w69,w1,w0,w2,w10,w3],[w42,w4,w5,w1,w0,w10,w8],[w27,w5,w1,w0,w10,w3,w8],[w28,w5,w1,w0,w10,w3,w8],[w4,w23,w1,w0,w10,w3,w8],[w4,w23,w1,w0,w10,w3],[w4,w5,w16,w0,w10,w3,w8],[w4,w5,w16,w0,w10,w3],[w35,w4,w5,w0,w10,w3,w8],[w4,w5,w1,w14,w10,w3,w8],[w29,w4,w5,w1,w10,w3,w8],[w4,w5,w1,w0,w118,w10,w8],[w44,w4,w5,w1,w0,w10,w8],[w4,w5,w1,w0,w2,w118,w37],[w4,w5,w1,w283,w2,w10,w3],[w44,w144,w4,w5,w1,w0,w2],[w4,w145,w1,w0,w2,w3,w36],[w4,w145,w1,w0,w2,w146,w3],[w25,w166,w4,w1,w0,w2,w3],[w25,w284,w4,w1,w0,w2,w3],[w25,w24,w4,w1,w185,w2,w3],[w25,w4,w9,w1,w0,w2,w36],[w25,w4,w111,w1,w0,w2,w3],[w24,w4,w1,w0,w2,w3,w36],[w4,w9,w1,w0,w2,w36],[w59,w24,w4,w1,w0,w2,w3],[w25,w4,w9,w1,w0,w2,w146],[w25,w4,w9,w1,w0,w2,w12],[w25,w52,w4,w9,w1,w0,w2],[w25,w4,w1,w0,w48,w2,w3],[w4,w9,w111,w1,w0,w2,w3],[w25,w4,w9,w1,w0,w7,w3],[w25,w4,w1,w0,w7,w3],[w4,w5,w1,w0,w285,w2,w3],[w25,w56,w4,w1,w0,w2,w3],[w25,w4,w5,w1,w0,w31,w3],[w25,w4,w69,w1,w0,w2,w3],[w18,w4,w1,w0,w96,w3],[w286,w4,w1,w0,w96,w3],[w93,w4,w5,w1,w0,w2,w12],[w93,w4,w5,w1,w0,w2],[w18,w40,w4,w1,w0,w2,w12],[w34,w40,w4,w5,w1,w0,w2],[w28,w40,w4,w5,w1,w0,w2],[w40,w4,w23,w1,w0,w2,w8],[w40,w4,w5,w16,w0,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_2 : LevelN true s43_T 6 s43_d_6_2 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 347 [8011428236747287984,6754748539550625835,17067333687245583691,12839126688593558963,10342783410977385181,3138742580617689946,18198983353490706674,3827887014037589942,17456793016453784563,12424506668623273808,14751190852064734411,13487646807675392758,12879650885514321734,6884722837983472491,4576778387308104480,18198806337851683384,3428348568387411928,18117793285114119672,4567482584138756877,17590868564304551769,2187499395828868417,5041286319065866059,2275152612575622495,11527238960592883508,204630867634077104,17590007735564378802,2525953916620616242,2793128106903179764,13458663130673243890,14154642189642548940,17454818693531618742,3292587774028291097,4446542993935230706,15792912351882849987,8426884910639181741,6925457807233571803,2516363435647394844,16999681365192616755,4831792705805890338,17451979530615858367,12614002697259343717,2571597824028]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_3 : List (List Nat) := [[w40,w4,w5,w1,w14,w2,w8],[w13,w24,w4,w1,w0,w2,w12],[w13,w18,w4,w1,w0,w2,w12],[w13,w34,w4,w5,w1,w0,w2],[w4,w1,w0,w2,w70,w3,w12],[w4,w1,w0,w186,w2,w3,w12],[w4,w1,w0,w186,w2,w3],[w34,w24,w4,w1,w0,w2,w3],[w4,w1,w0,w2,w7,w3,w12],[w4,w1,w0,w7,w3,w12],[w34,w4,w9,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w7,w12],[w4,w9,w1,w0,w7,w12],[w112,w4,w9,w1,w0,w12],[w49,w4,w9,w1,w0,w2,w12],[w49,w4,w1,w0,w2,w12],[w19,w4,w9,w1,w0,w2,w12],[w4,w9,w187,w1,w0,w2,w12],[w47,w4,w9,w1,w0,w2,w12],[w4,w9,w1,w188,w0,w2,w12],[w34,w4,w9,w1,w0,w2,w12],[w34,w4,w9,w1,w0,w2],[w4,w119,w1,w0,w2,w3,w12],[w4,w5,w51,w0,w2,w3,w12],[w4,w78,w1,w26,w2,w3],[w4,w78,w1,w0,w2,w38,w3],[w13,w4,w1,w0,w2,w167,w3],[w4,w5,w110,w1,w26,w2,w3],[w4,w5,w1,w94,w2,w38,w3],[w13,w18,w4,w1,w94,w2,w3],[w13,w139,w4,w1,w0,w2,w3],[w13,w24,w4,w1,w26,w2,w3],[w13,w113,w4,w5,w0,w2,w3],[w4,w5,w1,w26,w2,w38,w3],[w13,w139,w4,w1,w26,w2,w3],[w13,w18,w4,w1,w26,w2,w3],[w13,w4,w5,w26,w287,w2,w3],[w13,w113,w4,w5,w26,w2,w3],[w13,w53,w4,w5,w1,w26,w2],[w18,w4,w1,w26,w2,w3],[w4,w9,w1,w26,w2,w3],[w4,w5,w1,w26,w2,w8],[w53,w4,w5,w1,w26,w2],[w13,w18,w4,w1,w0,w38,w3],[w24,w4,w1,w0,w2,w38,w3],[w18,w4,w1,w0,w38,w3],[w4,w9,w1,w0,w2,w38,w3],[w19,w4,w5,w1,w0,w38,w3],[w13,w4,w5,w1,w0,w2,w79],[w13,w18,w52,w4,w1,w0,w2],[w13,w4,w1,w0,w2,w70,w3],[w13,w24,w4,w1,w0,w2,w8],[w13,w4,w1,w0,w2,w7,w3],[w13,w4,w1,w0,w7,w3],[w13,w19,w4,w5,w1,w0,w8],[w13,w4,w119,w1,w0,w2,w3],[w13,w4,w5,w51,w0,w2,w3],[w13,w28,w4,w5,w1,w0,w2],[w13,w288,w4,w5,w1,w0,w2],[w13,w4,w115,w5,w1,w0,w2],[w4,w289,w1,w0,w2,w79,w3],[w4,w9,w1,w0,w2,w79],[w4,w68,w0,w2,w3],[w4,w1,w0,w70,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_3 : LevelN true s43_T 6 s43_d_6_3 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 463 [17488656988047454335,10516823065540312855,12939390053701061666,17667866962442866109,4233433887340413813,10804736583019133651,16367107941226730018,12396952762560048162,12424351637483402944,7793474135213943647,3324957487559004844,6339996110973725731,2795381731118766578,5184322609733659756,18208661665962141343,11463053287841812345,6986996974482500791,2262709715333214783,16094840651515343865,15191545119400713776,3223661108186696882,3926895585801289564,12746810674971368621,17713842840786486776,14111455622006386017,5028471978562108597,6706657900323454303,4087226526127736991,14068319871925829406,873197772825899728,17116958395932592941,10047845197641649133,13599954779219213491,2806740422673744104,963706483767479091,3147131334539227359,12690258645837815595,12999062993220863692,10080729977305876664,12717025422021816459,14055158249714093501,17558741328618803746,18073845448409198731,17569653168280359430,16961135496307852045,16996899425825664356,3226491330329521840,13971676850979741698,215628283639735280,16569619182381842261,14034541018710536901,2504620713599774208,148516]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_4 : List (List Nat) := [[w4,w1,w0,w2,w189,w3],[w4,w1,w0,w48,w2,w8],[w4,w1,w0,w92,w2,w3,w8],[w4,w1,w0,w92,w2,w3],[w24,w27,w4,w1,w0,w2,w3],[w24,w28,w4,w1,w0,w2,w3],[w24,w4,w1,w14,w2,w3,w8],[w120,w4,w1,w0,w2,w3],[w18,w4,w1,w0,w190,w2,w3],[w18,w147,w4,w1,w0,w2,w3],[w18,w4,w1,w0,w31,w3],[w27,w4,w9,w1,w0,w2,w3],[w4,w9,w11,w0,w2,w7,w3],[w4,w9,w11,w0,w2,w3],[w4,w9,w1,w15,w2,w7,w3],[w4,w9,w1,w15,w2,w3],[w27,w4,w9,w1,w0,w7,w3],[w4,w9,w1,w0,w7,w63,w3],[w59,w4,w9,w1,w0,w7,w3],[w32,w4,w9,w1,w0,w7,w3],[w4,w9,w11,w0,w7,w3],[w4,w9,w1,w15,w7,w3],[w27,w4,w1,w0,w2,w7,w3],[w32,w4,w1,w0,w2,w7,w3],[w19,w4,w1,w0,w7,w3],[w4,w11,w0,w2,w7,w3],[w4,w11,w0,w2,w3],[w64,w4,w0,w2,w7,w3],[w47,w4,w1,w0,w7,w3],[w4,w1,w15,w0,w2,w7,w3],[w4,w1,w15,w2,w7,w3],[w60,w4,w1,w2,w7,w3],[w27,w4,w1,w0,w7,w3],[w4,w1,w0,w7,w63,w3],[w59,w4,w1,w0,w7,w3],[w32,w4,w1,w0,w7,w3],[w4,w11,w1,w0,w7,w3],[w4,w11,w0,w7,w3],[w191,w4,w1,w0,w7,w3],[w64,w4,w0,w7,w3],[w4,w1,w15,w0,w7,w3],[w4,w1,w15,w7,w3],[w192,w4,w1,w0,w7,w3],[w60,w4,w1,w7,w3],[w19,w4,w9,w1,w0,w8],[w4,w140,w9,w1,w0,w2,w3],[w141,w4,w9,w1,w0,w2,w3],[w4,w9,w51,w0,w2,w3],[w28,w4,w9,w1,w0,w2,w3],[w4,w9,w16,w0,w2,w3],[w4,w9,w1,w14,w2,w3],[w27,w4,w9,w1,w0,w2,w8],[w28,w4,w9,w1,w0,w2,w8],[w28,w4,w9,w1,w0,w2],[w4,w9,w16,w0,w2,w8],[w35,w4,w9,w0,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_4 : LevelN true s43_T 6 s43_d_6_4 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 1044 [13912234085861502171,17529168786455535154,3657534355322408884,13988956844979424307,16124280031282999490,13312943057261162544,4928136605562843826,10149711060817394470,3538628314261539011,255451577733778244,2478683731892689851,13669025967504929251,16126206229762554040,3297087873233342528,13111637622319202837,6044145562996268562,15279759128490499522,10091497189070310451,2561484702049209395,14087168452761616896,2157842275806185713,13772464006943404866,2314853399463583547,9375915826039159999,12390097436748491167,2679007713739416031,11470315454486069772,15140525072381231306,17513426665913400639,3515797502860772281,15788496730985855987,2306441225646677774,17921301619184294875,6103785193514308109,2038816393944937803,17715994699287016732,6148736088368946377,15785626708632525580,16236904225502993841,17723739472494392662,16480172816239885842,16130569898006615377,12951706774628775232,4261727183207379139,14208009874819767099,4756040856472593584,5598200502067405875,4446051464221085492,14468016906792974531,15842287990141406640,4090345103684787084,2953725505229261950,2368853005768405471,881319806686585033,5430705307330536251,2999265405119153483,15600429370078786048,17784535660028033754,11461339457894829908,13104098863922400697,15793478159013453309,4446138294196759771,16130498437616242395,16095219321161863232,16135512578087301185,17748676213597909313,5428224853869845352,4674604466500977995,2612614449999240992,8036108105280096242,4746543440267702720,5891209972824677878,13962603970953083343,1500511456154961,5919227798770463925,14131720951392170578,3742703277840351711,14213888032745829327,2654041103744458529,2157888119907415330,14919540513596604165,17430580770829503533,3699104929402930461,13858895791029947477,2645109200540488129,2647485608509092427,16130727613879599691,2441179280044860993,2159566043508067134,5428163476976364693,3692301648980095756,910277859177865218,5899615585126063884,3981709680943365835,14203773570635790943,11460775999776149260,10148050264377789503,15845103839449201971,6752217776735080927,229739919116886495,882199600819801307,16394261519182253854,6104597538128326849,9220263396781327691,16121585671793758220,12967660819007824945,5842679030419153164,3155227899834010549,6186910277218032527,4090046077131379169,161201372181813443,14685051951892950988,7839614601591783119,18216159680799908352,18209569504957877401,14684919815733632236,18209378339545369381,13599943646069961431,36]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_5 : List (List Nat) := [[w4,w9,w1,w14,w0,w2,w8],[w4,w9,w1,w14,w2,w8],[w29,w4,w9,w1,w2,w8],[w4,w115,w9,w1,w0,w2],[w19,w28,w4,w5,w1,w0,w3],[w19,w4,w23,w1,w0,w3,w8],[w19,w4,w5,w1,w14,w3,w8],[w290,w4,w5,w1,w0,w2,w3],[w4,w193,w1,w0,w2,w3],[w291,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w292,w3],[w147,w4,w5,w1,w0,w2,w8],[w56,w4,w1,w0,w2,w8],[w4,w5,w1,w0,w31,w184,w3],[w293,w4,w5,w1,w0,w31,w3],[w120,w4,w1,w0,w31,w3],[w4,w23,w1,w33,w0,w2,w8],[w4,w5,w16,w33,w0,w2,w8],[w4,w1,w0,w2,w194,w3],[w4,w69,w1,w0,w2,w8],[w27,w4,w5,w16,w0,w2,w3],[w35,w27,w4,w5,w0,w2,w3],[w27,w4,w5,w1,w14,w2,w3],[w29,w27,w4,w5,w1,w2,w3],[w28,w4,w23,w1,w0,w2,w3],[w28,w4,w5,w16,w0,w2,w3],[w35,w28,w4,w5,w0,w2,w3],[w28,w4,w5,w1,w14,w2,w3],[w29,w28,w4,w5,w1,w2,w3],[w4,w23,w16,w0,w2,w3],[w35,w4,w23,w0,w2,w3],[w4,w23,w1,w14,w0,w2,w3],[w4,w23,w1,w14,w2,w3],[w29,w4,w23,w1,w2,w3],[w4,w195,w23,w1,w0,w2,w3],[w196,w4,w23,w1,w0,w2,w3],[w4,w5,w16,w14,w0,w2,w3],[w4,w5,w16,w14,w2,w3],[w35,w4,w5,w14,w2,w3],[w57,w4,w1,w0,w2,w3,w8],[w57,w4,w1,w14,w2,w3,w8],[w4,w5,w1,w14,w31,w3,w8],[w5,w68,w6,w0,w3,w8],[w9,w5,w11,w6,w15,w2,w3],[w5,w11,w173,w6,w0,w7,w3],[w9,w5,w11,w6,w0,w7,w50],[w9,w5,w11,w6,w15,w7,w3],[w5,w1,w6,w15,w174,w7,w3],[w9,w5,w1,w6,w15,w7,w114],[w4,w11,w6,w0,w2,w7,w3],[w5,w11,w71,w6,w0,w2,w3],[w5,w11,w6,w15,w0,w2,w3],[w5,w11,w6,w15,w2,w3],[w5,w51,w6,w0,w7,w3],[w4,w1,w6,w15,w2,w7,w3],[w5,w1,w71,w6,w15,w2,w3],[w5,w11,w1,w6,w15,w7,w3],[w4,w11,w6,w0,w7,w3],[w182,w5,w11,w6,w0,w7,w3],[w5,w11,w6,w0,w7,w3,w50],[w5,w11,w6,w0,w7,w50],[w109,w5,w11,w6,w0,w7],[w5,w11,w71,w6,w0,w7,w3],[w5,w11,w6,w15,w0,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_5 : LevelN true s43_T 6 s43_d_6_5 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 489 [15109519078684046082,14684843073674463427,14639222442136842927,14684844259059908223,2157829806584095283,5430354897919197846,1277820715785712432,14029605828109288260,2504602327116332465,12896042013296031923,12927070023537341240,12817960451256510008,17866629310001494205,869717072370816178,3106976538037029683,12738625073900437291,3126024954444987580,4423061690768102901,12682905875405234655,6132720483936491772,6033062976236155743,14171450307915907019,16238080011316755634,13063628677061565889,4268088097771205812,3693016820296131762,10100497045265998627,3689485064000291795,1236512080852104004,17380881088079217379,6853828773472382026,15842356108875448789,6844149180661698251,2520885269162491679,10104040401770164020,17526587734158718383,14001231916692667242,15692040602729755073,5425672019026877425,11465424401295982735,17926212435451518458,13575852543525475323,14926743217955126491,2097864851544964128,15692733318013222044,8979092807729327953,14930670598832572335,6824391718368721098,12676391731036975583,16995437090649984696,17662144643630808754,14347893085858400029,14221188496301942140,17644384118962959703,18352702068227958557,9004698916802069789,2090336207]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6_6 : List (List Nat) := [[w5,w11,w6,w15,w7,w3],[w60,w5,w11,w6,w7,w3],[w5,w1,w6,w177,w7,w3],[w64,w5,w6,w15,w7,w3],[w4,w1,w6,w15,w7,w3],[w180,w5,w1,w6,w15,w7,w3],[w5,w1,w71,w6,w15,w7,w3],[w5,w1,w6,w15,w7,w3,w114],[w5,w181,w6,w0,w7,w3],[w19,w9,w5,w1,w6,w14,w8],[w40,w5,w16,w6,w0,w2,w8],[w197,w5,w16,w6,w0,w2,w8],[w4,w9,w16,w6,w0,w2,w8],[w40,w5,w1,w6,w14,w2,w8],[w197,w5,w1,w6,w14,w2,w8],[w4,w9,w1,w6,w14,w2,w8],[w9,w5,w1,w6,w14,w31,w8],[w19,w65,w5,w1,w14,w3,w8],[w19,w5,w1,w294,w6,w14,w8],[w5,w16,w6,w0,w31,w3],[w56,w23,w1,w6,w0,w2,w8],[w56,w5,w16,w6,w0,w2,w8],[w27,w5,w16,w6,w0,w2,w3],[w121,w5,w16,w6,w0,w2,w3],[w4,w23,w16,w6,w0,w2,w3],[w35,w27,w5,w6,w0,w2,w3],[w35,w121,w5,w6,w0,w2,w3],[w35,w4,w23,w6,w0,w2,w3],[w57,w23,w1,w6,w0,w2,w3],[w27,w5,w1,w6,w14,w2,w3],[w121,w5,w1,w6,w14,w2,w3],[w4,w23,w1,w6,w14,w2,w3],[w57,w23,w1,w6,w14,w2,w3],[w23,w5,w1,w6,w14,w31,w3],[w29,w27,w5,w1,w6,w2,w3],[w29,w121,w5,w1,w6,w2,w3],[w29,w4,w23,w1,w6,w2,w3],[w57,w5,w16,w6,w0,w2,w3],[w4,w5,w16,w6,w14,w2,w3],[w65,w5,w16,w14,w2,w3],[w57,w5,w16,w6,w14,w2,w3],[w5,w16,w6,w14,w295,w2,w3],[w5,w16,w6,w14,w31,w3],[w5,w1,w148,w14,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_6_6 : LevelN true s43_T 6 s43_d_6_6 := levelStep_fast (nl := 240) (nx := s43_x_5) (decHints s43_P 147 [1737822999822762463,16129393540496261599,14044407104082005873,15338644101613995977,12633656642472757188,17998569080110823418,12320353218812953613,17349490613828156540,2158858945367289754,3690072912567163960,4418558141541405151,11262189096897841909,3652255932553849724,9885259806437454371,7186383507947240604,4231636196028282310,14677507229248932600,17777307852331753245,13452554666977726314,53724618]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_d_6 : List (List Nat) := ((s43_d_6_0 ++ (s43_d_6_1 ++ s43_d_6_2)) ++ ((s43_d_6_3 ++ s43_d_6_4) ++ (s43_d_6_5 ++ s43_d_6_6)))
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := (LevelN_append (LevelN_append s43_l_6_0 (LevelN_append s43_l_6_1 s43_l_6_2)) (LevelN_append (LevelN_append s43_l_6_3 s43_l_6_4) (LevelN_append s43_l_6_5 s43_l_6_6)))
def s43_x_6 := toC16 s43_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_n_6 : 420 = s43_d_6.length := by decide +kernel
def s43_d_7_0 : List (List Nat) := [[w4,w1,w0,w2,w198,w3],[w95,w4,w1,w0,w2,w3],[w5,w1,w6,w0,w183,w3],[w199,w4,w1,w0,w2,w3],[w200,w4,w1,w0,w2,w3],[w45,w21,w4,w0,w2,w3],[w21,w22,w4,w1,w0,w2,w3],[w17,w21,w4,w1,w0,w2,w3],[w21,w4,w1,w0,w2,w10,w3],[w25,w21,w4,w1,w0,w2,w3],[w21,w4,w1,w0,w2,w3,w12],[w13,w21,w4,w1,w0,w2,w3],[w42,w21,w4,w1,w0,w2,w3],[w21,w4,w1,w0,w2,w3,w8],[w21,w5,w1,w6,w14,w2,w3,w8],[w21,w5,w1,w6,w14,w2,w3],[w90,w4,w5,w1,w2,w3],[w4,w5,w1,w0,w2,w3,w104],[w75,w4,w5,w1,w0,w2,w3,w12],[w75,w4,w9,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w3,w296],[w45,w4,w5,w1,w0,w2,w3,w12],[w13,w45,w4,w5,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_0 : LevelN true s43_T 7 s43_d_7_0 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 909 [12817309484688061361,5312969334477539,1418915542284829360,1419781446674014267,13059031553081868603,1224981001779876323,423702501159605268,2167073428165636336,12817277601619776480,16193503697857221089,2184774813675610545,1995400164703018507,2093982379655029179,7931369038693874494,4260673200601800213,4700397999710449934,12817541662298225473,6103702660290646963,1419673175774335458,1418980313403560881,13381519083569893691,4702058081837322937,16217070067787042833,6188278006838074973,11217247423891616030,4257101975590659174,1131177904929050267,14966662313056903666,4256433932283802306,1461903724249168795,12880382556193594171,12771722984216916495,14034418183951331603,18103081948986441970,3526406491894469812,6033615804112255899,263894648310603,12797845925909255344,17298050171174237369,11190057498747805840,1517320871163794702,17460209469000798129,5426843370667684546,6102377559557850443,11178722775868027392,4261453853988442335,2742448635456221426,13041187680629998366,2405189253229244495,1052471368134364827,6121592856641606479,6985297414723096571,1090486639607868194,14060842833227530750,12817590970236153642,2382701737729588031,1419166485478093572,14142467974108525489,5765176334276184866,5420948228764552021,17509484218180520763,5764700642753049871,4158152528432010576,5743218663746120736,9708001586629837868,14466160077184421663,18115442751833853875,12914216098160689079,12821660384277315519,16509651562935599030,1548695591089009857,5485872659656934385,1310302656436744859,3103747270483163569,5788610165118448353,13406972080502280528,12869908615037956377,94579926136790553,1340835884691550737,6138957292943052561,12869918615880946145,12766556963549294105,7833619136504736530,3364493507930887268,1438635277715968715,3365155524212101531,3599]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_1 : List (List Nat) := [[w45,w4,w9,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w76,w3],[w4,w5,w1,w0,w2,w3,w117],[w22,w4,w5,w1,w0,w2,w10,w3],[w22,w5,w1,w0,w2,w10,w3],[w25,w22,w5,w1,w0,w2,w3],[w22,w4,w5,w1,w0,w2,w3,w12],[w22,w5,w1,w0,w2,w3,w12],[w13,w22,w5,w1,w0,w2,w3],[w18,w22,w4,w1,w0,w2,w3],[w22,w4,w9,w1,w0,w2,w3],[w22,w4,w5,w1,w0,w2,w3,w8],[w55,w4,w5,w0,w2,w3],[w4,w5,w1,w0,w2,w91,w3],[w4,w5,w1,w0,w2,w3,w142],[w17,w4,w5,w1,w0,w2,w10,w3],[w17,w5,w1,w0,w2,w10,w3],[w25,w17,w4,w5,w1,w0,w2,w3],[w25,w17,w5,w1,w0,w2,w3],[w17,w4,w5,w1,w0,w2,w3,w12],[w17,w5,w1,w0,w2,w3,w12],[w13,w17,w4,w5,w1,w0,w2,w3],[w13,w17,w5,w1,w0,w2,w3],[w24,w17,w4,w1,w2,w3],[w18,w17,w4,w1,w0,w2,w3],[w17,w4,w9,w1,w0,w2,w3],[w17,w4,w5,w1,w0,w2,w3,w8],[w25,w4,w5,w1,w0,w10,w3],[w40,w4,w5,w1,w0,w2,w10,w3],[w4,w5,w1,w0,w2,w10,w3,w12],[w13,w4,w5,w1,w0,w2,w10,w3],[w52,w4,w5,w1,w0,w2,w10,w3],[w24,w4,w1,w0,w2,w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_1 : LevelN true s43_T 7 s43_d_7_1 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 1066 [1340693569506751409,13380777303152346129,5715663940079395097,4631047002553128279,17924265737617326784,12361161805755296644,1851333458451320619,2932476015869847195,2243958424085892043,12915003439644370490,12766353346155691194,5696121444592163609,5515655190848337516,12684591484334654831,7419891225646392008,13819506307529140406,17921387851107549688,5515655019082715092,17921163494901451588,3182928625973037937,14348340259424509579,17535968233742667573,4895944623357305664,1096173576563224371,4910264907780277300,14179987275105131556,13975290602397588532,12921939337473618403,12730457153487285000,12773390648163601256,13280987255331820467,12989552005899880632,4897867688460375800,12946506091130827823,5693725391545543466,7071561051242889945,17829549657563620195,12030033870306341682,6644268780472188847,10338284298124263999,861646807540650997,1614002151875820308,17748931452853347934,17731488004611542811,7053086652647741156,290687301021749614,12876293505288422084,2302732176626995896,17754426022024026903,2579267536750283704,3691948073932616740,1851308418580343644,4373916931283379867,6102675490329267376,17739550887530990223,17922270174208474961,39277862077927184,10087090695260880964,17921665042731498510,5238846950748257285,13199877853355229124,5435009889147519992,16767678077591926965,2032809599788315712,3170567721854012299,10660276191191862060,1091876118861051679,17586352337116577570,1095296403308306306,3751255558749032244,3845861017292784674,8012860591216781555,3656786503293530930,14451817911882102831,4918834330719978228,6715773244759121757,4404276570644405203,4498871028151054142,1505966233373001284,12948163803050176079,5040525403100252947,4256940940086820751,13173181749750610931,3595017543985333976,5875855333142500419,2935343242709501067,13310177091626747019,2613367114197587448,2571767739858940717,16091084587504053563,4918729271366857218,1386703211050823775,4914372725129208881,17675358616094519492,18010140567860457656,17526869966404349810,317701347777503077,18136001589177943232,1080972713906687083,1004329095251095552,6911661344991887301,1092684427855828472,16077969471506345985,2880567358752017744,332986833593433778,17462706121816942272,6164051374076013657,12809381867676254688,13051199222432581819,12766584884844556296,3190314875670772499,7492933289728048900,2]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_2 : List (List Nat) := [[w18,w4,w1,w0,w10,w3],[w4,w9,w1,w0,w2,w10,w3],[w19,w4,w5,w1,w0,w10,w3],[w4,w5,w1,w143,w0,w2,w10,w3],[w297,w4,w5,w1,w0,w2,w10,w3],[w4,w5,w1,w33,w0,w2,w10,w3],[w42,w4,w5,w1,w0,w2,w10,w3],[w4,w5,w1,w0,w10,w3,w8],[w4,w5,w1,w0,w2,w118,w10,w3],[w4,w5,w1,w0,w2,w10,w3,w37],[w4,w5,w1,w0,w2,w3,w37],[w44,w4,w5,w1,w0,w2,w10,w3],[w44,w4,w5,w1,w0,w2,w3],[w144,w4,w5,w1,w0,w2,w10,w3],[w25,w4,w145,w1,w0,w2,w3],[w25,w4,w5,w1,w185,w0,w2,w3],[w25,w4,w5,w1,w0,w2,w3,w36],[w4,w5,w1,w0,w2,w3,w36],[w59,w4,w5,w1,w0,w2,w3],[w25,w4,w5,w1,w0,w2,w146,w3],[w25,w4,w5,w1,w0,w2,w3,w12],[w25,w52,w4,w5,w1,w0,w2,w3],[w25,w24,w4,w1,w0,w2,w3],[w25,w4,w9,w1,w0,w2,w3],[w25,w4,w5,w1,w33,w0,w2,w3],[w42,w25,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w96,w3],[w4,w5,w1,w0,w96,w3],[w40,w4,w5,w1,w0,w2,w12],[w18,w40,w4,w1,w0,w2,w3],[w40,w4,w5,w1,w0,w2,w8],[w13,w4,w5,w1,w0,w2,w12],[w24,w4,w1,w0,w2,w3,w12],[w18,w4,w1,w0,w2,w3,w12],[w4,w9,w1,w0,w2,w3,w12],[w4,w9,w1,w0,w2,w12],[w4,w5,w30,w1,w0,w2,w3,w12],[w19,w4,w5,w1,w0,w2,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_2 : LevelN true s43_T 7 s43_d_7_2 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 1062 [193657772740506848,18187494003693630750,6878667890614484988,5428162786033084410,15851762443241608373,13303629820325142524,6866003443423345661,6160688926036586496,31839591345603269,12808818917733895666,1419168176561790459,17721690854383693115,14687360674827337839,1082354115275526623,6105109479655022083,3170622116303335452,4560910139022242240,17591305372923829246,17306330357439422329,14296885600714050320,5432574738798938303,2440778520190823413,3906417607522907236,10308494217646067039,16090297108573221621,17296372964135323681,31514133785477299,5425523638545530624,17526777597191498229,1377534825102884795,17294469230719274226,17339983034070200457,7844087621588030237,3593673834919067611,3521582575832661956,14757053497464911552,1039421078679916491,13527893774407909323,12818360280576867250,5101287262217411356,5827377459519343430,17379636893929589773,13599694397801220876,7033385799420522722,1006216624336537156,17699088355780701203,13599404978692992001,17301823357856774860,17501302606698081353,16768391574616924204,5537726370901066945,5765945128508065919,10052911717366745269,5545003202588462180,14942084073222045087,18270879348178345734,14001445089609280619,3593814290475054790,2029967905297327822,5063905365673602091,12406938050305748076,5503703038410670477,14322795661435913284,14713062397849160388,9208677805578844874,16070002287468881608,17780331262028599120,7367032376064214541,3197902335267586502,9003259152244208708,6164051771295279311,6858009388535431648,17446387847643728050,2075003901429538668,9164055777163587874,18212048780392198657,10662112810703651869,6190744428013950960,450886651386735660,13134269424875244350,3893871315614031624,17636918075722690614,3612455075070168227,2500108171074982626,11176158830724935643,16943105083739234787,3014256423826502370,143600899551273918,2607829522651685347,16351413689552854818,17969117738185847349,12702106555202536733,4258768272837717694,2498646573677027643,15141872678419243520,3624073033102963241,11350745530413089312,3013508699388377439,5899490308720307407,6980322196644291124,4831787130942702785,17537262556453285708,13510576840799893005,3689027678976471276,3761669214048297484,6860008205570924340,4256759413676647220,17348974374177653681,14762432408879084829,492124772014891830,14582468625966743580,12770821108663500022,11742784648580384947,3220675381750082431,3265637242524279630,4256940815910161198,12693057665795040050,14696356963509460748,4066525000266588402,4746558672276001523,18397731294795409089,11741077501928146461,17498721423431093967,2158323679118537242,17783940646482785142,12745400529776140074,5409611803953182281,250622546277553]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_3 : List (List Nat) := [[w4,w5,w187,w1,w0,w2,w3,w12],[w47,w4,w5,w1,w0,w2,w3,w12],[w4,w5,w1,w188,w0,w2,w3,w12],[w34,w4,w5,w1,w0,w2,w3,w12],[w34,w4,w5,w1,w0,w2,w3],[w13,w4,w78,w1,w0,w2,w3],[w13,w4,w5,w110,w1,w0,w2,w3],[w13,w4,w5,w1,w94,w2,w3],[w13,w4,w5,w1,w26,w0,w2,w3],[w13,w4,w5,w1,w26,w2,w3],[w4,w5,w1,w26,w2,w3],[w13,w4,w5,w1,w0,w2,w38,w3],[w4,w5,w1,w0,w2,w38,w3],[w13,w52,w4,w5,w1,w0,w2],[w13,w24,w4,w1,w0,w2,w3],[w13,w18,w4,w1,w0,w2,w3],[w13,w4,w9,w1,w0,w2,w3],[w13,w4,w5,w30,w1,w0,w2,w3],[w13,w19,w4,w5,w1,w0,w2,w3],[w13,w47,w4,w5,w1,w0,w2,w3],[w13,w4,w5,w1,w0,w2,w8],[w13,w53,w4,w5,w1,w0,w2],[w4,w5,w1,w0,w2,w79,w3],[w18,w52,w4,w1,w0,w2,w3],[w52,w4,w9,w1,w0,w2],[w4,w201,w1,w0,w2,w3],[w4,w1,w0,w2,w70,w3],[w4,w1,w0,w48,w2,w3],[w24,w4,w30,w1,w2,w3],[w24,w4,w1,w0,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_3 : LevelN true s43_T 7 s43_d_7_3 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 991 [1340695832753819871,3198337170875283442,2158845180591238783,12610718932369946230,1125738052817456626,12877694275057201186,14751052815511785922,12640569573453360134,11458597772725267454,16630476069034320383,13170435582496939504,6695483666868348620,14727297843986809692,16135074392892120564,5487009212774097248,16998306774123459307,2157542650048924450,1568198470256487414,5492971827657521979,5706988845443271724,7231721842030878260,17397223882549375539,17397207668675703402,4567177770476291613,14750635358195518275,17676405082148386260,8858984430689152790,14670227264082267083,7165222588906893263,5533578916182067998,16579707338484557555,17526231937963735219,13309234310053873437,12924877708344671967,16133897121938480636,16070185701680545121,7137627941565575025,144762027497844652,2210150441986739503,13741250758580470239,16117446454753279677,14178567931983238017,16079188549543181492,5486725660912266817,17451979530595065634,2469158308946401309,7379979513202193329,15220617566461894128,3927665687370349531,874727411530281762,48603050396302019,12770866117618618032,697929827466103544,12442346387558855135,4237850672722837248,3081165656271298083,15144139633037540223,12989563384955517739,914936469296111420,14637598377688429259,10961190304767685346,7233823024698143202,2211631677791322717,12114105741195993069,13267026590164107974,6980487935909436914,2159683540062876855,17297407733137191127,13457740741446970424,14613670393414548668,12448809165637819898,14685015856686873778,2463048841579711283,17581194453043819243,14636188073839355677,17504273643602129643,5196576503155969097,656947394715464226,10511157623967066908,5063791572268686881,146033540086104802,4257804774501706731,9160887667276390715,17578150057435344068,2418960276435118882,3228693183122760622,1851289170125980926,16438350579867182110,4277878347317068466,12948163757919310820,12758464837357528083,7502425584789735608,2962791040922164803,304859051449848123,16441308206626768100,14033832166356283396,3418001499898974770,4746629023631810802,1418935029154587331,4877744827182814129,17449166572335940276,10511157731868690717,4280155656279040549,4759192245941180006,16527667362143798852,257231857720309713,3761689146120352544,4556503149534679519,14121197020599153419,13020680946555156687,3475384985319451668,3775259562393939968,33685508]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_4 : List (List Nat) := [[w202,w4,w1,w0,w2,w3],[w18,w4,w1,w33,w0,w2,w3],[w42,w18,w4,w1,w0,w2,w3],[w203,w4,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w7,w3],[w4,w9,w1,w0,w7,w3],[w4,w1,w0,w2,w7,w3],[w4,w1,w0,w7,w3],[w112,w4,w9,w1,w0,w3],[w19,w4,w9,w1,w0,w2,w3],[w47,w4,w9,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w3,w8],[w4,w9,w1,w0,w2,w8],[w53,w4,w9,w1,w0,w2],[w204,w4,w1,w0,w2,w3],[w19,w4,w5,w1,w0,w3,w8],[w4,w5,w1,w298,w0,w2,w3],[w299,w4,w5,w1,w0,w2,w3],[w4,w205,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_4 : LevelN true s43_T 7 s43_d_7_4 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 912 [1534402652349315874,13042425414757393442,5427367644466730164,2441033825222788277,2936382283527086110,2460171225323508191,2272983937216975327,4772498478972213430,4612300172436381762,15958909877766324,1419673164640367408,2180048314459435074,1240939902174846754,1518016626574340507,2442461807291476766,356380674714558750,378829635798467039,6980522063370883551,2532513152352198138,16073384857241255939,154161679660085409,3763353366556520499,3108046749210641460,16077937677742289632,16089705543471344001,17449093262200403361,2585121308725610013,11105299841899683630,5425518137250292195,1287748038838953717,15828496757081366279,2157818757156548879,21203760298713029,11664064653048016928,11664124114752904701,12816966363133594463,12984636247453331456,2306462189870773309,12682183838265298944,13777631625147986418,7718595480687156725,10961195596167754207,11177363293039960258,17429699245176987122,4517637357299551005,2729195814725333471,5918493031332044813,2462482880777243467,9608779575020373,2172060255447763792,5409127378180576433,11190060449592000768,17303358828855582619,13969919753815378461,13969934167911354368,4254795690343083042,2613217814987854770,17308530821643526707,9007274297550441245,17950770646868882930,14997608347243367371,16126005659615518208,2536092985717929409,2162911120801529011,5965991933649100834,17295616093002746699,13636841930639802374,5425528865311956476,6103853043181364005,13969972582098788427,13523726184961210,17567202674381430256,2520922817210412061,2687324410347696130,16380916434640838686,2306373337627303425,13503583907031502848,2167404886191532982,2442391658398683451,16527724516210773004,6102911081389577393,9358233857935776667,2318228255307457530,6147445505778565599,5561134095159499675,1007593633133739008,1230240449607482310,6126659563826123045,12807141956508592560,2493592661517539769,1235444328212577435,2171268687723568049,1237101570307474913,2083142898353]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_5 : List (List Nat) := [[w4,w140,w5,w1,w0,w2,w3],[w141,w4,w5,w1,w0,w2,w3],[w4,w119,w1,w0,w2,w3],[w4,w5,w51,w0,w2,w3],[w4,w5,w1,w0,w2,w3,w206],[w4,w5,w1,w0,w190,w2,w3],[w147,w4,w5,w1,w0,w2,w3],[w56,w4,w1,w0,w2,w3],[w122,w4,w5,w0,w2,w3],[w4,w5,w1,w0,w2,w31,w3],[w4,w5,w1,w0,w31,w3],[w4,w5,w1,w33,w0,w2,w8],[w4,w69,w1,w0,w2,w3],[w42,w4,w5,w1,w0,w2,w8],[w27,w4,w5,w1,w0,w2,w3,w8],[w27,w4,w5,w1,w0,w2,w3],[w28,w4,w5,w1,w0,w2,w3,w8],[w28,w4,w5,w1,w0,w2,w3],[w4,w23,w1,w0,w2,w3,w8],[w4,w23,w1,w0,w2,w3],[w4,w5,w16,w0,w2,w3,w8],[w4,w5,w16,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_5 : LevelN true s43_T 7 s43_d_7_5 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 903 [13118470506137437158,4899991168275389371,14035013877378001952,12767262256469384690,14749856402587523513,14295202317564241444,13145550873975190210,16149417036447725163,12948152085165080369,13994060816600809747,12770820822617174722,7053031062001041475,18114005424149751070,1433901835854268445,2189278542195397918,14034560462555604449,3687381994481458676,3112747291025208003,3658053203542088113,3151224643946692672,14492005445590037174,2157301490574274850,1361848659810049842,2157336802323700635,2766167176393018477,16079577835478607390,4256301555414083537,17429566849464668475,16434677039040215325,10053193189690411874,12770822819777233378,10168549778231933715,6117680574803874338,1301911795142877726,18068313500745590302,2933183807576837020,12839359976978654818,16297323214947887906,5072798304714201875,2766969407495627590,15122978825785435678,15122839213273131194,16587573669529013803,10031717451284815393,2533505547146673087,5414649246046653218,2319967137463936178,3767458122255048706,4268035542168789540,11825878821889580609,4904766594059809419,3692619501058307115,12770820840015282868,15122861454177418003,5475565650989232703,4085895434909786699,2932742977825062079,5238597572915409867,18212592216790999604,17312082488541807133,2157472572047719453,1030266713110863646,451593183593525149,11334469555226550860,16082157230405492044,10511293355241896409,2440753223917750751,2159689187428723897,16099838659789835342,3521653055145506785,1995854108669230015,14708793793304435611,1066494453010132992,13916065502674598271,13969900841031564492,15047053084676857332,14667603642490286535,936980948503879627,6103698909941642976,16126065717998116811,16275951660171279073,16126049633685077179,13319624604990311905,861677690744790203,2306102425421930291,2157598831533018059,58564257943602158,6103832149015846925,3611329127896965195,13677250233665445923,6188473429361827324,2160801301604412501,5859638441816708524,15933160770373365329,12762952840128880587,13552829167213595420,14638200524771776225,16238887277682365131,1986703]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_6 : List (List Nat) := [[w35,w4,w5,w0,w2,w3,w8],[w4,w5,w1,w14,w0,w2,w3,w8],[w4,w5,w1,w14,w2,w3,w8],[w4,w5,w1,w14,w2,w3],[w29,w4,w5,w1,w2,w3,w8],[w4,w115,w5,w1,w0,w2,w3],[w300,w4,w5,w1,w0,w2,w3],[w62,w5,w16,w6,w0,w2,w3,w8],[w5,w68,w6,w0,w2,w3],[w5,w1,w6,w0,w70,w3,w8],[w5,w1,w6,w0,w2,w189,w3],[w5,w1,w6,w0,w48,w2,w8],[w5,w1,w6,w0,w92,w2,w3,w8],[w5,w1,w6,w0,w92,w2,w3],[w24,w5,w1,w6,w14,w2,w3,w8],[w5,w301,w6,w0,w2,w3],[w120,w5,w1,w6,w0,w2,w3],[w18,w5,w1,w6,w0,w31,w3],[w9,w5,w11,w6,w0,w2,w7,w3],[w9,w5,w11,w6,w0,w2,w3],[w9,w5,w1,w6,w15,w2,w7,w3],[w9,w5,w1,w6,w15,w2,w3],[w9,w5,w11,w6,w0,w7,w3],[w9,w5,w1,w6,w15,w7,w3],[w19,w5,w1,w6,w0,w7,w3],[w5,w11,w6,w0,w2,w7,w3],[w5,w11,w6,w0,w2,w3],[w64,w5,w6,w0,w2,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_6 : LevelN true s43_T 7 s43_d_7_6 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 922 [13519608079436820043,2160809393415768868,2370215340355111790,12546461973606023647,12847375810809252667,4322113340944727996,17317788290467052491,13969948967321747229,214782028548021756,10055190210279584770,16275951076056289215,14466159579596897458,10104041099762802168,18210530204282118091,16108404771722087965,17428872412421468881,16082105765749112753,10031966303445267953,18157138648355091251,14643657360895239709,16612723163544470475,3945680158933661875,4591648212269829171,9095226926580354043,18208942783857018571,3659423048551579165,12912924169979812638,13030272942580047356,3728052165338247484,14065563118233072323,1661250985037801158,11176723380813151163,9126410472153499,2792849840583220722,12820392114382446066,2307191836785383865,2535004093533055746,13945514472536548012,18140800435066983357,16509666139394091293,6265034114392517569,6558085727697354837,4347928431364792411,3687891483651492683,11581581744250530460,3324942815814746298,1980206294550884907,8206469723810687867,6583033266790967196,5629695408644025130,4359694105408447129,12733277835354489651,4353043434424221877,11939236906607065309,13198768354742891971,6663950289176085298,3654437420381461691,6603878701617767228,17926722956327242331,16221433286058879261,16725896096636411531,8897735341875142161,7758074381388712731,13339091117414163063,10028995972239074082,2462192923240270694,16108004441645561643,7719929209009876625,17428713997585437267,2427741126595370007,2188121757181719228,16222494835053867281,2159116219924202066,4090180265089031978,4091340380581395230,3690337825462010679,4090267222803603292,16946678515499922722,11664300095024408514,17482725204317852200,3689958561204186909,17428708196129162108,16094795478436383803,17525699615116900769,13063627366525554461,8886929934282738516,16134990868633058059,8979134750791830689,6746919866151033691,13066485456715206990,6614041617451932110,207056727415561340,1322304728746531856,16869916585847009621,2442391427789995745,13066592153093979324,18022841335835611620,5470724882221846091,5439359114137017323,4286366895579045115,268408046779413067]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_7 : List (List Nat) := [[w47,w5,w1,w6,w0,w7,w3],[w5,w1,w6,w15,w0,w2,w7,w3],[w5,w1,w6,w15,w2,w7,w3],[w60,w5,w1,w6,w2,w7,w3],[w5,w11,w1,w6,w0,w7,w3],[w5,w11,w6,w0,w7,w3],[w191,w5,w1,w6,w0,w7,w3],[w64,w5,w6,w0,w7,w3],[w5,w1,w6,w15,w0,w7,w3],[w5,w1,w6,w15,w7,w3],[w192,w5,w1,w6,w0,w7,w3],[w60,w5,w1,w6,w7,w3],[w19,w9,w5,w1,w6,w0,w8],[w9,w5,w51,w6,w0,w2,w3],[w9,w5,w16,w6,w0,w2,w3],[w9,w5,w1,w6,w14,w2,w3],[w9,w5,w16,w6,w0,w2,w8],[w35,w9,w5,w6,w0,w2,w8],[w9,w5,w1,w6,w14,w0,w2,w8],[w9,w5,w1,w6,w14,w2,w8],[w29,w9,w5,w1,w6,w2,w8],[w61,w19,w5,w1,w6,w0,w8],[w61,w5,w51,w6,w0,w2,w3],[w5,w30,w1,w149,w2,w3],[w5,w1,w6,w0,w302,w3],[w19,w23,w5,w1,w6,w0,w3,w8],[w19,w5,w16,w6,w0,w3,w8],[w19,w5,w1,w6,w14,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_7 : LevelN true s43_T 7 s43_d_7_7 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 941 [16094111013434839520,11578761027490529538,17708166048687110707,17558018156264426269,795747076232125213,3312612425588772000,14095194710019792672,13967854629216820280,18130642851531337209,11268853850965826700,10132029586384996550,14065719960629111603,2196704681399098869,16556278706264021441,379204235506862770,12890862469361362181,363467035276340062,5931894172694918400,8953206577998996818,12817051222981592037,14230352060953193305,3311811851928837213,206974415162295648,10014038403865128439,13388843263728516331,207077819277896494,14394296254878828492,14219271528914731559,17853767786467552093,18353581676178038829,5428381935907220253,15862281185735782958,13524837356953449035,2644258552199557668,13970833358727721547,13020999568231247351,3472331648477912116,16103802976502854942,3877236228630235906,3678033568782206403,17569619101701432220,15221423735629087021,17502004323293148115,17854081877923364010,13847992722410705197,8970113839387155580,1359907782721474035,17501934128001041858,14509826319855917,1359904313828932691,3692170791253620164,11255598407638778672,6673828667327749244,206935220916564447,10944624900432848845,2355581939345873227,16134990118756493712,14394932534210199745,1670103720040405783,1843468695256942961,5871601084390124817,2212037220025612421,16940318127668144414,9620112702321312223,4091340380514286392,4050625795651650359,9454050139921571676,1359912462578123651,16093711768594331319,6147837789772576786,9592187379088119752,9626808319745110664,4287959815296117579,1038924930580237180,13166417765696586207,15052923394755472886,1359960131566483651,10103882442757381627,4049792893123367647,3690070109491588664,16423534882497707115,11066672737291846721,6582897829415063589,841891977654219232,12759174366755484853,1825531325215827409,12251196460020890654,7055651744716136042,5931844487668163102,2676586364510818898,2175767150728754469,801147822254268155,12618274672023918942,6456285657963386267,13164516224364597737,7724208493356632518,15123082514941031275,7762786369139715570,18307941090096553067,118108313250746]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_8 : List (List Nat) := [[w19,w29,w5,w1,w6,w3,w8],[w5,w97,w1,w6,w14,w2,w3],[w5,w16,w6,w0,w123,w3,w8],[w5,w1,w6,w14,w123,w3,w8],[w5,w1,w6,w0,w31,w3,w8],[w193,w5,w1,w6,w0,w2,w3],[w56,w5,w1,w6,w0,w2,w8],[w122,w5,w6,w0,w2,w3,w8],[w120,w5,w1,w6,w0,w31,w3],[w303,w5,w1,w6,w2,w3],[w5,w16,w6,w33,w0,w2,w3],[w23,w5,w1,w6,w33,w0,w2,w8],[w5,w16,w6,w33,w0,w2,w8],[w29,w5,w1,w6,w33,w2,w8],[w5,w1,w6,w0,w2,w194,w3],[w69,w5,w1,w6,w0,w2,w8],[w5,w1,w149,w0,w2,w3,w8],[w5,w304,w6,w0,w2,w3],[w23,w5,w16,w6,w0,w2,w3],[w35,w23,w5,w6,w0,w2,w3],[w23,w5,w1,w6,w14,w0,w2,w3],[w23,w5,w1,w6,w14,w2,w3],[w29,w23,w5,w1,w6,w2,w3],[w195,w23,w5,w1,w6,w0,w2,w3],[w196,w23,w5,w1,w6,w0,w2,w3],[w5,w16,w1,w6,w14,w2,w3],[w207,w5,w16,w6,w0,w3,w8],[w5,w16,w6,w14,w0,w2,w3],[w5,w16,w6,w14,w2,w3],[w29,w5,w16,w6,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_8 : LevelN true s43_T 7 s43_d_7_8 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 936 [4265871380224131555,15335010378606424891,15254734028884203460,4072348538581481421,3941611983915711334,6112742812536518328,12645150713699424197,2788791095380064664,10550791731811889771,12928598914049457721,3996583197171463864,12850227829698340531,16936681603371867168,3509248982854317803,13164215994512799415,13958827543991071200,4915036511076596660,16081565607894824371,13371381578798937297,10025642082596259880,157047790712181215,7724577924307612386,12805170850987815091,1519209174291075507,8289811218506193931,16191860177473312619,16391051404608957265,10025208624024352433,7719775258054218207,2175773067290156611,12770820847895986663,12961674236725944499,13985947960238379665,3392019120714689483,803919506261416338,2315659230485547836,16099155897160249419,4353739187901571362,13166705279229239915,2414360539481684374,4050621948776115000,7740337409764918350,13310585766887850369,4051044793322810250,3130766168945713035,8893337247132916763,3131892023700470667,9419422321177473719,13092867584805255576,2458472617222025221,12817951010941594475,12771101003802100256,13740692189375249171,9731705058843093870,2164890064019236518,1144389362576661308,6778687905354554896,2462890350557561317,10858485135207021756,17678187200746735068,6379417427932824109,3312540345228282747,12952271314237496146,11063456745722650547,16481734136125322424,2158195327232931971,18103494352636342462,11686267539513359611,3689531954890750151,14763327009865646568,9816098705444303080,9815646215474062047,18066961912130941873,16083629995661259309,9816090047258947634,17158137830640332282,15221320245193430202,9808027708820241457,18118943895170541116,14318008003009164139,5829549537890854579,2997477960628554133,1089301098034086428,4353592374972562191,4340462414498327356,7763274453097035883,3312035483951512636,16086413157728695025,16085763980460460656,3313258568611656242,13165203544563457331,14631979816157039046,12953815838365257203,7740331540642776758,7754244643607345935,7740389433630175720,3350695583391838431,16987910421960625377,24193]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7_9 : List (List Nat) := [[w35,w5,w6,w14,w2,w3],[w29,w35,w5,w6,w2,w3],[w57,w5,w1,w6,w0,w2,w3,w8],[w29,w5,w1,w6,w14,w2,w3],[w57,w5,w1,w6,w14,w2,w3,w8],[w5,w1,w6,w14,w31,w3,w8],[w5,w1,w148,w0,w2,w3,w8],[w29,w5,w1,w148,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_7_9 : LevelN true s43_T 7 s43_d_7_9 := levelStep_fast (nl := 420) (nx := s43_x_6) (decHints s43_P 252 [3395150833673895675,9651128136979144443,9227844531930463006,2199977296248322862,794237096996597983,4045040877510525626,12969027958956176095,9832252957664895798,3707340485358434163,7726791238815531843,4216402292513650795,12936734689492351534,16091112947971230854,16083474960222833698,8133431855152674289,11254050414688087548,13814439698626917087,3690337825507205352,4963929322457314155,4256958488519064643,14068220887073412017,8133270281747347637,3729888938156043768,1005115652001971230,16412300452583104391,14104662366148084016,3723171408010556357,63038268]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
def s43_d_7 : List (List Nat) := (((s43_d_7_0 ++ s43_d_7_1) ++ (s43_d_7_2 ++ (s43_d_7_3 ++ s43_d_7_4))) ++ ((s43_d_7_5 ++ s43_d_7_6) ++ (s43_d_7_7 ++ (s43_d_7_8 ++ s43_d_7_9))))
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := (LevelN_append (LevelN_append (LevelN_append s43_l_7_0 s43_l_7_1) (LevelN_append s43_l_7_2 (LevelN_append s43_l_7_3 s43_l_7_4))) (LevelN_append (LevelN_append s43_l_7_5 s43_l_7_6) (LevelN_append s43_l_7_7 (LevelN_append s43_l_7_8 s43_l_7_9))))
def s43_x_7 := toC16 s43_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_n_7 : 259 = s43_d_7.length := by decide +kernel
def s43_d_8_0 : List (List Nat) := [[w5,w1,w6,w0,w2,w198,w3],[w95,w5,w1,w6,w0,w2,w3],[w199,w5,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w3,w305],[w306,w5,w1,w6,w0,w2,w3],[w200,w5,w1,w6,w0,w2,w3],[w21,w4,w1,w0,w2,w3],[w42,w21,w5,w1,w6,w0,w2,w3],[w21,w5,w1,w6,w0,w2,w3,w8],[w75,w4,w5,w1,w0,w2,w3],[w45,w4,w5,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_0 : LevelN true s43_T 8 s43_d_8_0 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 826 [3100655639059350496,10583563104944850864,12694248427891109888,4259846356613589255,16149393352532145077,4256950681742701489,12732714086089994241,1954009186945219459,13194222115787356942,1016407998236072865,16198810409207128504,2162256817560772254,12817277601620675522,1998221350683742641,1977566339232373692,13092493805773069147,18140800435054817717,1971135941023818192,12817559047575298334,4256943648556561888,16734110931158753595,4259045734519375794,1951098448910170907,9345453128330976059,4286163170176281371,1005121117363714833,1418981034234198231,9561960769137439464,12767172004821895259,13194176623336469473,13050124518666410913,16221433151681310945,2168731371946319499,8866284203329618405,3106211655899097867,1011949938303269643,11580738070948547515,813756643332373003,4268034832197180174,2167270713647894507,1948716263988769083,5411938829579524923,1948681067539667771,6103702660290644763,5421783180606381579,13383494933486308875,15073815890349002978,12785987284643148044,17602917144517656825,2270080358697529521,1153373406488314157,4615980997602292123,8336509744829206768,12804907105306915185,11212831791105763251,7008798680672306211,9273950925044216758,2179759791500705976,13042434582702728113,145622942061251412,5407513120081294768,4259140502092363035,16181699268229217099,11065502615619699380,2025537610005852597,5836584517776383131,2314850499536044063,4702903022971165440,1225279613230708241,13551083455404688113,2649822069008503017,2170472623150701329,1851431456473193262,12892031007009124763,13480033108266433467,1247780088976597473,1052471295707517185,16509661579483978513,13695183762289348385,12889694595124697529,11176159230005713689,1988065]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_1 : List (List Nat) := [[w22,w4,w5,w1,w0,w2,w3],[w17,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w10,w3],[w25,w4,w5,w1,w0,w2,w3],[w40,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w3,w12],[w13,w4,w5,w1,w0,w2,w3],[w52,w4,w5,w1,w0,w2,w3],[w24,w4,w1,w0,w2,w3],[w18,w4,w1,w0,w2,w3],[w4,w9,w1,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_1 : LevelN true s43_T 8 s43_d_8_1 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 883 [7617446683922948580,7351676497985685057,4268027492237239030,17636412744174812737,285065084088322849,11597967713209294659,4256940940056617700,2180739691230151601,13526071872439665851,17394761499185716843,6946348805275280403,12948207654666719078,17964723642292266003,8053838351318011683,4940323769546925813,12783156195620130606,16456966930749799187,5426856174911131441,9583606960439358795,17829520041261795663,17717374172875996978,193860395184021738,3387464187226337323,6048862388683611652,5429569499579068752,18083355937860355253,71064734051291078,17445801464540693311,213070577047326600,13020292936087867166,5496396387830052025,14479719328775587572,490934412783175215,5508450035489354933,13835115161178141247,6777652458489148404,6103817890742273839,6853920859603722315,15141630202198585841,1340711158868156971,18270859606899180130,3666751561251545653,2972140272943582238,16357634770130052046,17357452553152839201,17523839314810577504,2794271581928181684,2886594232784202047,14003366845445259042,18392457787172929318,1149529459463786283,13484044133804866482,7792107648290386610,14671357486890669810,17452332524543712033,2795805471346538043,13770301686150901868,13808865637780151476,11180663352327129845,3767807404751459935,342413650959470068,14630723077686948223,5702203704390777135,5505357452453082309,17479310945930232895,17454315129660187253,3432572647677227938,18027665398767457786,12406901711191552553,12862222408540699123,13527443430634127148,12831524046033265330,171772588674161449,3327792758929902066,3327245741239091683,2172000756441163615,13494013883159815551,17600316613452516276,16434677040041813097,6193301814951037170,88666699447154783,882430528869569457,4819077004308230147,13050875912711745566,7998490744315663540,5186281900094717961,4632889778550125637,12619614222646271808,5702368549354732476,9508276447496937718,2701924893132504864,17307865726482263311,9162311618732212105,2612299863858208518,2663303043584253728,954517345532838964]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_2 : List (List Nat) := [[w4,w5,w30,w1,w0,w2,w3],[w19,w4,w5,w1,w0,w2,w3],[w4,w5,w97,w1,w0,w2,w3],[w124,w4,w5,w1,w0,w2,w3],[w47,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w33,w0,w2,w3],[w42,w4,w5,w1,w0,w2,w3],[w4,w5,w1,w0,w2,w3,w8],[w53,w4,w5,w1,w0,w2,w3],[w18,w62,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_2 : LevelN true s43_T 8 s43_d_8_2 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 861 [12782969891785689524,716668627778279865,17745355997238796959,5422208887320535325,6945847354427983150,4280218130909128251,12797851016705455076,5409124303201775177,12682893895160606993,12709511372475335346,698140478976102665,1476644889541041,16147058399058581234,2728554368394741,16221413566250483867,1229739640410599425,11212574462549367231,2093911120256324321,11212574573963841835,1446805973578635745,11173687617916309526,3006633904002111921,2382719032061827857,1237103081341133073,99432415849720817,1853707604086296913,16256757777746224430,1851280280016523609,6188264650566119835,2159025436807816734,17610248008391320642,1615022881328195259,14697046714083582431,2180088819555247718,16441590256000512480,4256429818505020427,12773969825261175729,2159056136570278835,1582223119796692626,4806514317430219403,4955639524342218596,7020002865869889090,12770820840977297087,11485874798508194579,5052546208867950074,7377497321613051486,4806514166502483555,4713499263574720326,1468705669635245638,2735813126321683259,7060487533580464779,1418980313364579140,2578859592832443451,3688999273528065283,12997142234186909327,12740422890192108732,3593622866790966524,949710037721878276,17496288871460565984,5427594199665127641,6103702467786966197,5441225727914888011,54311268517615003,14928481909338144771,17597476084448087908,2458965534020863100,9151887078494974431,5410230712760544006,7080294553216568219,16380916434382020640,6773979228823232001,13063626269700288003,16162094514930261508,12988381462777765409,11836689099235023781,7723182841553159332,5022327615053279716,2162260346534080798,13309014317282825137,128947848248]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_3 : List (List Nat) := [[w62,w5,w1,w6,w0,w2,w3,w8],[w5,w201,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w70,w3],[w5,w1,w6,w0,w2,w3,w307],[w5,w1,w6,w0,w48,w2,w3],[w24,w5,w30,w1,w6,w2,w3],[w24,w5,w1,w6,w0,w2,w3,w8],[w202,w5,w1,w6,w0,w2,w3],[w308,w5,w1,w6,w0,w2,w3],[w18,w5,w1,w6,w33,w0,w2,w3],[w42,w18,w5,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_3 : LevelN true s43_T 8 s43_d_8_3 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 790 [6557295772840858883,4065355413941388035,3780899999453744008,12694290565093858820,296658456166466898,7545978243442742193,8824441949550478987,3118531644345027130,3334246657507374196,13524567768436720106,3144280530166135738,12745665996274120634,2209872197374239157,16888123800806339562,11737623054315167317,16441313216467100734,4331075120931138225,8879720878904000991,2162266835568917308,2210065713840459435,13428505633778625034,3459021730904419234,16897013991694941195,16911777961764949569,9345787517178289825,13324658068181596283,8803314127833459387,9635601329383441082,11737640646501247651,13250763588692636702,8866210025981518314,809262211037600523,12748208063751776798,11725818907727358651,3755422327441451660,2157418537278967307,12086156863810177860,8587088123536861819,8824713633065067563,6189738168835534958,25950412948701982,3509911252369343323,9485605842994280584,450886990086514856,3099239468067733340,1418981417227108437,458353162143391035,12080752197494833155,792827049002664099,800245981889891099,13189894369299905294,16144560996998581152,6103867740834496182,135985446848345419,3315177855295294238,9834603434437883912,10068003162062708507,538332483608347759,6103867697157307912,5112487653853487179,12817278082656141792,8253803489603596614,11851064763836269063,12973612733545540522,7729350425966855672,2027791164809745476,3044960474366222987,7728814980984059314,12984782653847202674,4769808345119933106,12948208143744545627,811908692850412307,5094103762968251272,14684537412]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_4 : List (List Nat) := [[w61,w9,w1,w6,w0,w2,w3],[w203,w5,w1,w6,w0,w2,w3],[w9,w5,w1,w6,w0,w2,w7,w3],[w9,w5,w1,w6,w0,w7,w3],[w5,w1,w6,w0,w2,w7,w3],[w5,w1,w6,w0,w7,w3],[w112,w9,w5,w1,w6,w0,w3],[w19,w9,w5,w1,w6,w0,w2,w3],[w47,w9,w5,w1,w6,w0,w2,w3],[w9,w5,w1,w6,w0,w2,w3,w8],[w9,w5,w1,w6,w0,w2,w8],[w53,w9,w5,w1,w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_4 : LevelN true s43_T 8 s43_d_8_4 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 892 [9260606065731112491,12685308014841703176,2612899284307869920,13740539925978874400,4662363897701731086,12876039483647099056,13482575784880222897,13194317354008424987,3106176484148098481,2169375042538535707,1205524159443046833,16216228722412466353,1202990013416676945,5407416536544620721,806353999622092043,25664803369058307,12106399883067056,14131726972994322443,17199506371513659707,16437572674331357953,3671269509968948,12732435577864653579,1011938690706836256,16191300529678060523,2450523346361647152,144680475062419435,13616319013264752642,801336298636882402,15267398325387522846,12695612766217530880,6103867684995923970,5767280444391601483,12805276681258192667,13063547768186730420,356042756041422272,5736666643437735680,209726218157744,4033527310665285379,3678218590275992010,792634427771125771,144725441462862512,16046449845720780045,792862288720891136,16078738812765646880,17488917655952685393,16947991025610900765,16999694322469089359,2158320563407413003,795785881601307637,794320188755533837,1011991296968024240,16191300529678060316,13465904851665215536,13021396724802605056,1948681354495275488,3101022538790835385,1244142148762206251,13238244999700185264,17304432727119600417,16572877194349183127,56279602196128224,12732647512540475575,17560163301171342144,6695704051569465357,1842327439377384512,12101231261699655267,16498363033250913024,11027908868532601905,12901459153099276469,12961460173973291189,12694240527464269566,9866533634360521218,16972073630505314363,5209960544748440323,9223384134447128648,6980310424521846960,7713388589281754807,12682150868761129139,16174668582161876405,5428162786002731710,9807420572573762741,16077303882623909707,2157224427915872096,12684777436819402614,409874856678895616,49730958214048512,4470826179523969200,193904941861867,5429899501864476763,135985419321562293,94]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_5 : List (List Nat) := [[w5,w309,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w310,w3],[w61,w5,w30,w1,w6,w0,w2,w3],[w61,w19,w5,w1,w6,w0,w2,w3],[w61,w47,w5,w1,w6,w0,w2,w3],[w61,w5,w1,w6,w0,w2,w8],[w61,w53,w5,w1,w6,w0,w2],[w204,w5,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w132,w3],[w5,w1,w6,w0,w2,w3,w311],[w312,w5,w1,w6,w0,w2,w3],[w125,w5,w30,w1,w6,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_5 : LevelN true s43_T 8 s43_d_8_5 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 836 [16263256578611416603,13492251325905312529,1991073840022403867,12745667549532484026,12804492071611642293,1216455800929313207,5874996371033023774,193654968761058696,16162104825378813214,6319871570123365201,7137627195146718088,2440995539985247154,36031580864981543,2715717865853099528,13218488783923279748,5127833841296717745,4806542110552959658,1418980309921293355,1460304858102971140,11045952316071224413,8897735184659192216,12817571892013621019,1152968968290807813,13294819688200843595,1116646417283162112,4861398563117234048,411985303543028113,4277597396713883056,13742131051391996850,3765212151401416158,9910179776193365060,409945413610585737,3098523847064485896,12682893565502696283,16162104825378813186,4103680375786633201,281474989597557216,9626607721510985856,155413229070418143,12694242929706795099,12829383912561095856,6103867677474848800,8601314413297055051,13503597367440132679,13198769265315310518,1202842715617843991,2158981523285153816,16653860503037338849,2193564256305877427,7184963867483469286,12876137934730946334,8208113447782257587,16824210809417951518,13143398610931097201,8626464180945755755,809409435244226395,1950369848685213755,9312058309326300086,8207295236237966126,13266227068023806782,8901957830863192497,10267000327870767591,16750993092067687288,8637206687974657491,12948045400672100535,7379741154687519649,13236896772249073339,8607980742092305840,12819248277939228955,12819248270063778579,12803929117396415409,795868803998052529,13449902718001744861,2210249129247538087,4282494947212281063,2730973655020828791,30]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_6 : List (List Nat) := [[w5,w30,w1,w6,w0,w2,w3,w8],[w5,w1,w6,w0,w2,w313,w3],[w5,w1,w6,w0,w2,w3,w314],[w5,w1,w6,w0,w315,w2,w3],[w124,w126,w5,w6,w0,w2,w3],[w126,w5,w1,w6,w33,w2,w3],[w126,w5,w1,w6,w0,w2,w3,w8],[w207,w5,w1,w6,w0,w2,w3],[w316,w5,w1,w6,w0,w2,w3],[w19,w5,w1,w6,w0,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_6 : LevelN true s43_T 8 s43_d_8_6 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 736 [10756079518883316997,11059879005558428101,9065945647849102171,10645897879380048757,8905790726539045209,12856531855668358684,11070914936333346486,13034576927960672553,10514249891996976194,3357355978643691374,1057144209223356906,13437516109630581691,6363785416426552229,4807843422534896472,12948326022761884484,8194329326954591153,10280344280106121144,8424689997622193083,3668317856811613096,9100273156086072760,6792189392904798698,827267539496738475,4281546086032652059,12803928017851267867,12374500529246613681,12080829560181734158,17775902023631759995,13450663683999651357,13218313056132968624,13382923144450153329,12806433239689444289,13382924450113501585,13033902322664662961,16253800422106050832,3005479410743229378,6421590017555674011,16895942203874077273,4748938375611461554,8609606742456032839,2571876106318321591,11954627533995457313,2042757365855578914,6573383380037636549,9630286656091751691,6426171985926400168,5192073029468050517,13365443108663808745,4157325696336867783,11792578229212459577,1957673974719130009,13524557866141293355,11653657161069870001,12819916446857139995,801238179322434016,11065548320640461086,1986398782600449563,1998221349878465017,1991077713908538300,2204478338909173531,16725966461670953448,6598301419695513233,10427215273293900046,1004461698229967227,7711993107655311208,16073205373878797248,11484706603053878881,2433001282969770363,17467226542311899359,12954237214125746189,17565925049648228022,940874]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_7 : List (List Nat) := [[w317,w5,w1,w6,w0,w2,w3],[w124,w5,w97,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w318,w3],[w5,w97,w1,w6,w0,w2,w3,w8],[w205,w5,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w319,w3],[w5,w320,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w123,w3,w8],[w5,w1,w6,w0,w2,w321,w3],[w322,w5,w1,w6,w0,w2,w3],[w119,w5,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_7 : LevelN true s43_T 8 s43_d_8_7 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 866 [17373509859322965531,11633098807795873805,818270920420454817,1953290151292744059,12758892065322638097,12761813421445460144,16216084646143832337,1202990013416676945,16695373442711597233,13371998431417056176,12759227369235517873,1954012006147037625,1986335586232540059,11212188026877229339,13335608955929409973,5860624097021235680,5958637900048969237,5769085882498493205,13568949550713640991,5892321662605048849,11065794032431795131,11027962038570033525,6599384769341090075,6344328692470167481,800527048846127496,12734222158993633459,13301675200444587669,11176949901805983665,1767011408147986872,3322417425067645208,1995412510205481649,1563155484686487995,1709251859838604561,16938349476582202155,1274829933255727807,1950534843437355291,3319865554485776824,1536102537756168584,5958637425517521198,4510277620695208328,2718860610350354876,8476184747855850421,2204680361409544865,3117693504992033115,12276322110191875140,12302351742803176122,8753757127381990011,796604424447834489,16870081460369793513,10937438002815377041,217020712593458073,217020712592879619,3717655056021178684,10649160389185739065,10042054497285038972,8301385217703349851,8110827945505894883,2208984892556654387,16911548950232872164,800245707149745825,16869933877271661435,16914307347738061489,6604429598772587425,12733659050125865962,3317863245669249205,1982783077537303210,13524567730018813880,11941958137608321978,16477164398402100103,12762816423460609703,16888123800739658515,13237119105543384711,7402628843654813619,4806567250568639927,4052258628389521994,4892930423029752843,1288062967969890334,16653856087274139963,503441218]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_8 : List (List Nat) := [[w5,w51,w1,w6,w0,w2,w3],[w5,w51,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w3,w206],[w5,w1,w6,w0,w2,w323,w3],[w56,w5,w1,w6,w0,w2,w3],[w122,w5,w1,w6,w0,w2,w3],[w122,w5,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w31,w3],[w5,w1,w6,w0,w31,w3],[w5,w1,w6,w33,w2,w3,w208],[w5,w1,w6,w33,w0,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_8 : LevelN true s43_T 8 s43_d_8_8 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 744 [1986845759846944283,2202795810429711081,7402628843660866017,10932870140156147127,12745670791165352602,13180169660787168912,16581851301916940689,16096341232756285041,790752896669869601,13083492510162361841,7390943529183943569,16110643464792120937,2192337554759730304,8205328187278143975,12819248273684966278,9779596477628596150,7380195712869840923,16750957907662268347,8609340665817170882,801115060249453026,7052833488433261326,8866210025973081886,7054640375956970251,3667933869487078222,13092164122042660279,12952546841418468256,12950016829291393248,8603770209433950999,14925533563492987575,16475340902326623017,805656043539251043,12770826740157014500,16671870515523334323,12829391596616279874,7455447167318274273,13221292481573206886,6561211744880015223,1991074484193442331,8207271676603379982,16671869184177725726,2369373951166046645,13107549015066218011,16653855240951477584,17729294189660426673,2381020008444716779,2157424226836014859,8207434245461816711,3044960474311125790,3110245076868445874,7740313859105956363,13236672401748224802,7054619582148583862,13179536282493565838,7735908132335366902,7740290240185677031,11580362908424080907,12819248318401962466,16576380284802555686,802215944455396977,12819411620666958311,16437707511276701936,4256940954552245925,11954275735510326795,2165102198561040158,144311070647822010,13333830570258991906,801123444018165136,12863327862194768776,7976077802933760448,795156573054307176,3941714061524949771,8824927405601765406,2320018938313354]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_9 : List (List Nat) := [[w5,w1,w6,w33,w0,w2,w8],[w53,w5,w1,w6,w33,w0,w2],[w5,w324,w1,w6,w0,w2,w3],[w325,w5,w1,w6,w0,w2,w3],[w69,w5,w1,w6,w0,w2,w3],[w5,w326,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w327,w3],[w42,w125,w5,w1,w6,w2,w3],[w42,w5,w1,w6,w0,w2,w8],[w42,w53,w5,w1,w6,w0,w2],[w5,w328,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_9 : LevelN true s43_T 8 s43_d_8_9 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 785 [804102208319173090,2788346304117285483,3364902260381460146,10427718347643728619,7721059488592194411,13164735118259434091,12913703289052116656,10284120101791643326,7740292940556864392,3705173025686772571,2160101265725141867,13405909483228543719,12817449098602919344,837142530117828134,828144521783064843,12732220069338934046,3941594352196455216,12097842071200875550,12374500531595764766,1980227759085693883,8870784007180852059,16870109799406221083,1016548741126218163,9592282577581552106,12804090168184423512,13478898867616593843,6570371127542791083,9098875952168647338,4256440540286829034,11955563780387640241,12948325530257490846,13505088457258021815,3869567533333313382,5351037611064390111,16658339755123288906,1418948832142057027,6806599430305251643,3102447097023160194,1592886554268905755,7455454658536829414,13221292481573206886,6561211744880015223,16607898432284883739,1982060702740463219,6378529630216906510,3120486460531368419,12819248277169025843,1961233092357570486,7761081076327921587,13220135761084857190,12153063869572664949,7958263511764137395,71573220544653171,6800963974683365862,9910179904751148555,3352288269639040649,7735877564375611483,16396351960863422131,3344800697159988914,16623690795879131955,12144012930721717890,3711590835544427144,16191346892997232936,12829383928267889536,13416420150579694368,3617273622869607328,3617212036522586674,7776426959024367282,4806541654930613227,12748206936114195070,12892252856508988091,13092212278662902199,16913017141169167217,16911555410565742241,48671448741]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_10 : List (List Nat) := [[w5,w1,w149,w0,w2,w3],[w5,w1,w6,w0,w2,w329,w3],[w125,w5,w1,w6,w0,w2,w3,w8],[w23,w5,w1,w6,w0,w2,w3,w8],[w23,w5,w1,w6,w0,w2,w3],[w5,w16,w1,w6,w0,w2,w3,w8],[w5,w16,w1,w6,w0,w2,w3],[w5,w16,w6,w0,w2,w3,w8],[w5,w16,w6,w0,w2,w3],[w35,w5,w6,w0,w2,w3,w8],[w5,w1,w6,w14,w0,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_10 : LevelN true s43_T 8 s43_d_8_10 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 864 [16114419008645539812,4254559228743560289,12370093083409162417,16432293739670582762,16441309917973061287,4256248067556240049,12788880610335900081,798175862016422833,13524567772908663274,12295888788466213354,16192327150437329499,51522408009120880,13245579844266822432,12733940144600428720,12731875917865141685,5206865620689977526,4288474136542151138,12732207470142732299,795915197184674688,2057399101405913272,14991739250568563996,13092064172419952640,15123136995866116101,2157233575421292032,5442661851048753382,4096174324758093304,2159572907075247600,576469006685538408,13022075522904489992,10212912414535261015,9358378473195954061,3106921686503698553,15267250040219566768,13063623655875992056,15328147695729986388,2440995537349563192,2186942942858314376,5892146858235025497,6560501752426752851,6438273568228662169,17734605345360812377,14526672330727987593,7748083879449730177,10995979950731304440,3106095827171522968,9304040873273495993,13482575578730182936,8194892853329771547,13094664214447822777,1988780936289409941,10500398835964164505,9809377778748431134,10312770258305359506,296662637960595441,12648394281977467845,2040463248530026113,17678915056772600261,1799104391757281309,1799348312623299612,12627138716659938024,3354462502336304070,9308533068762218975,9365385618137186783,2157663042901088664,17965301884042068355,1277827931442350316,11061394957091049755,1799501122503777225,10486802127578053768,16105426459968413592,13438987489746156160,9915001773449590452,4264491590496456319,9286283798345804651,13297048918981291658,18099552079857568153,10511264859742019064,10037672107335761552,2159694480962089067,9358347405125446516,13166342142409652357,7780970804006739846,10046276824693771036,10334471810806474936,6587371435681591472,17776670524277372344,13288911898128631581,7721735988024139398,143145096]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8_11 : List (List Nat) := [[w5,w1,w6,w14,w2,w3,w8],[w5,w1,w6,w14,w2,w3],[w29,w5,w1,w6,w0,w2,w3,w8],[w29,w5,w1,w6,w2,w3,w8],[w29,w5,w1,w6,w2,w3],[w53,w5,w1,w6,w0,w3,w8],[w330,w5,w1,w6,w0,w2,w3],[w5,w331,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_8_11 : LevelN true s43_T 8 s43_d_8_11 := levelStep_fast (nl := 259) (nx := s43_x_7) (decHints s43_P 573 [14967728723702756623,10118335709954226357,13385781964967219679,7502419633236390646,7749406022073631464,16747544470609407806,10196676817320904370,10055249306433682222,13262529618462337899,7739585942982095592,13308971113407176555,16747631932705025670,10158989370236383987,18099803205929430262,16653863682639358898,18124836754681738929,12896205657394274791,3710152674895015939,4349170163473571676,12902350590825246899,4343796087219828400,9491478606674541619,13306831243253603387,8205419859059880906,9847299332649463438,14068170156337039416,10511221470235941939,8205328189542875958,17572258253051649934,4359730026460989453,16759616015160849212,15941696531153296882,17565108925059882300,9358340996827987018,6646197174415339150,1005121612782517404,4504664691356383432,12322128133194653315,16912063890887782686,11028764760965613621,4493200494509994507,144680475062502075,2963509844212976395,10991475492245809449,2197959057331861656,12686177524354915851,1970242063101441280,8224341665891487218,12694290563758989986,12700116155699833605,5428162786036620800,2162258933919560160,50138494194622987,10570424530659842846,12758893360741214491,13524797524345953168,13362666197224987425,8905790840861568663,1972173897325042585,10426432035808482281,43226857450048286]) s43_cfg s43_l_7 s43_n_7 rfl (by decide +kernel)
def s43_d_8 : List (List Nat) := (((s43_d_8_0 ++ (s43_d_8_1 ++ s43_d_8_2)) ++ (s43_d_8_3 ++ (s43_d_8_4 ++ s43_d_8_5))) ++ ((s43_d_8_6 ++ (s43_d_8_7 ++ s43_d_8_8)) ++ (s43_d_8_9 ++ (s43_d_8_10 ++ s43_d_8_11))))
theorem s43_l_8 : LevelN true s43_T 8 s43_d_8 := (LevelN_append (LevelN_append (LevelN_append s43_l_8_0 (LevelN_append s43_l_8_1 s43_l_8_2)) (LevelN_append s43_l_8_3 (LevelN_append s43_l_8_4 s43_l_8_5))) (LevelN_append (LevelN_append s43_l_8_6 (LevelN_append s43_l_8_7 s43_l_8_8)) (LevelN_append s43_l_8_9 (LevelN_append s43_l_8_10 s43_l_8_11))))
def s43_x_8 := toC16 s43_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_n_8 : 129 = s43_d_8.length := by decide +kernel
def s43_d_9_0 : List (List Nat) := [[w21,w5,w1,w6,w0,w2,w3],[w4,w5,w1,w0,w2,w3],[w62,w5,w1,w6,w0,w2,w3],[w24,w5,w1,w6,w0,w2,w3],[w18,w5,w1,w6,w0,w2,w3],[w9,w5,w1,w6,w0,w2,w3],[w61,w5,w1,w6,w0,w2,w3],[w5,w30,w1,w6,w0,w2,w3],[w126,w5,w1,w6,w0,w2,w3],[w19,w5,w1,w6,w0,w2,w3],[w5,w97,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_9_0 : LevelN true s43_T 9 s43_d_9_0 := levelStep_fast (nl := 129) (nx := s43_x_8) (decHints s43_P 886 [13799274565826476843,2015376173726022585,12902596719586986567,13623173356090756305,13236610085745815793,13754760858411332066,5460024868428531175,9286311518882433460,17314967561821227455,1135187546234101953,10443848585138110716,6988512557466060047,3327001195930328875,5701041753427194703,3388483459734369349,5705850450544148733,1364593918018011423,8392378171541075755,6589015519640664951,13003990505480484679,7125451346126011362,1418916710634874654,4820855325500499771,12262020523607654887,12374390534527756218,3601291598592916155,8046420979068811946,13204039407070601907,12296884696023481058,8838097749497953031,12078784679209118560,13092723914986650234,490892887793388802,13189436127511818427,12682768770017460450,12699937829501195234,4925065897211966178,13174232709285930425,17628480810269463013,804953505061516468,17344891756146569981,13596344988643093450,10333216533251400816,7561707536044218612,3117894672445037403,14045371207922765806,802215792197248071,12731899341815104604,4846071622043483838,17489851245999895280,17472708379783211972,8700158127563856106,4578312703863596196,16338020431056034562,17438575761462995922,13622214920031969363,9521919079112777917,3132100911136700420,4994318159540877559,14147098858008037019,13508397237251878727,862258394146700215,10337856536809158519,10908254302891272120,5723646001632884379,3144280731255672734,12374409267786513226,12297799674442447787,8915151074541349467,16463658610770175924,16086430652458252213,12301437001645143168,12365665886963210154,17990326665051875227,13371943942562068834,13527037092057036215,16696984132258470841,16697542293356617616,10439232912666201585,4540542248927953152,11221965847594433285,16112482047345670577,12784336920540459152,12825437062298858933,1004838946551652114,16220010899165753113,8284284318402564498,13383494889952451451,11653652390926482379,13353720143769090417,13199872917400840117,12810974690834892727,834223222067671225,794937592625]) s43_cfg s43_l_8 s43_n_8 rfl (by decide +kernel)
def s43_d_9_1 : List (List Nat) := [[w124,w5,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w123,w3],[w47,w5,w1,w6,w0,w2,w3],[w5,w1,w6,w33,w0,w2,w3],[w5,w1,w6,w0,w2,w3,w208],[w42,w5,w1,w6,w0,w2,w3],[w125,w5,w1,w6,w0,w2,w3],[w5,w1,w6,w0,w2,w3,w8],[w53,w5,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_9_1 : LevelN true s43_T 9 s43_d_9_1 := levelStep_fast (nl := 129) (nx := s43_x_8) (decHints s43_P 809 [2734013844477644571,11180482881744482171,1664969627127225275,17419236532085170618,3398262739338377571,5878008030116297150,4502411011943401513,13374311812626364207,10646960012236796361,13234522276814723202,2180510409640157669,6891041481855429035,12283877048336415651,13522809649365116343,8279224831001147051,13348488268924435066,8837293555378528485,8871661560661486455,8610477136965777275,8600593144817104827,7247484740347309047,8006937373871329071,16551264739515854663,16581791064465904577,16551264154412967345,8607617217697424417,17612204245808445227,8896704822661657764,16680064662207690679,12835455111286737137,16581826905674315632,16662192100596194933,8625223313128797617,7736045886301434271,11953814170744807179,8842372234256984996,18031155151267108778,8838168766626569997,12302262664908420779,1871098836676160187,13450663995018242679,8266123188412407717,8106329484224329407,17823873444479482743,18107601530868168471,17612204253043105636,13164557303502091444,8495511228636968639,12132478000486301566,13437521537271475114,12374409338501554087,11718266939005860538,16463655548612991914,1705367065297578677,8838044972934738235,1006390374533084843,13420576988623174360,9009745857003435504,9579194823709884463,4553967042529965488,3099179380417165316,11022979653994292216,6871213139262268153,17617881577463318929,13087314927403120983,15602676730550151127,13095262479191867879,9825716113455682549,12968008983871092575,6612962656074561704,1034528247355154238,13645663535987511051,831462218866971120,18355459026683400415,6589787401421011213,4111206536693790239,217021127810810159,12705483616802250331,801178473183439774,12818861591290811033,12939087933792128496,13285393938689156528,15785647990192]) s43_cfg s43_l_8 s43_n_8 rfl (by decide +kernel)
def s43_d_9 : List (List Nat) := (s43_d_9_0 ++ s43_d_9_1)
theorem s43_l_9 : LevelN true s43_T 9 s43_d_9 := (LevelN_append s43_l_9_0 s43_l_9_1)
def s43_x_9 := toC16 s43_d_9
theorem s43_n_9 : 20 = s43_d_9.length := rfl
def s43_d_10 : List (List Nat) := [[w5,w1,w6,w0,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_10 : LevelN true s43_T 10 s43_d_10 := levelStep_fast (nl := 20) (nx := s43_x_9) (decHints s43_P 48 [16986693455167271695,1093067578314768337,16983841787810476727,17849374716762763761,13509622369103084528,17658433342003960734,17705355871840784129,225]) s43_cfg s43_l_9 s43_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 11 := lowSearch s43_B s43_l_10 (by decide +kernel)

def T_raw : Nat := 11586812449454317407
def wit : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s43_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 18) (p3 := 26) (by decide +kernel) (by decide +kernel) s43_B (by change LowN true s43_R s43_T 11; exact s43_L) h hlt

end PEqualNP.Outside.V_meta_127863__k13

theorem PEqualNP.Outside.V_meta_127863__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586812449454317407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586812449454317407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127863__k13.upper, PEqualNP.Outside.V_meta_127863__k13.lower⟩
