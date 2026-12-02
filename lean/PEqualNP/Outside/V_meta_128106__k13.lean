import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128106__k13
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
def w1 : Nat := 18374966859414961920
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18446462603027742720
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 17361641477096079360
def w7 : Nat := 6144129543616877892
def w8 : Nat := 18446727516610560000
def w9 : Nat := 18422818335611355050
def w10 : Nat := 18442521884617670400
def w11 : Nat := 15982393049595305420
def w12 : Nat := 18446742978492890880
def w13 : Nat := 18432388630850633676
def w14 : Nat := 6148914689804861440
def w15 : Nat := 18442521884633399280
def w16 : Nat := 47851476196393130
def w17 : Nat := 18446650250148948650
def w18 : Nat := 1085097073538173450
def w19 : Nat := 67555025218437360
def w20 : Nat := 280375465148160
def w21 : Nat := 6124988953138320640
def w22 : Nat := 18432388626559008768
def w23 : Nat := 18229723554386857164
def w24 : Nat := 1085102528146640640
def w25 : Nat := 18446473641093696010
def w26 : Nat := 18394107449893519172
def w27 : Nat := 15982393045874114560
def w28 : Nat := 281251638476748
def w29 : Nat := 71776119077928960
def w30 : Nat := 18085043208171727530
def w31 : Nat := 4919131752989213764
def w32 : Nat := 264913582878960
def w33 : Nat := 17361376567555522560
def w34 : Nat := 6144129542186336256
def w35 : Nat := 18085043209519168250
def w36 : Nat := 17721934948970067440
def w37 : Nat := 1080880403494997760
def w38 : Nat := 187647121205930
def w39 : Nat := 11574427654092267680
def w40 : Nat := 12249977906276641280
def w41 : Nat := 17361640450346250240
def w42 : Nat := 17216961135462248174
def w43 : Nat := 723401728380766730
def w44 : Nat := 18446727516610621680
def w45 : Nat := 5787213827046133840
def w46 : Nat := 12288259087233755784
def w47 : Nat := 18374686483949813760
def w48 : Nat := 17294086455919964160
def w49 : Nat := 1085086035472220160
def w50 : Nat := 18432372086636544000
def w51 : Nat := 243868243123660
def w52 : Nat := 3674993371882992384
def w53 : Nat := 3688504376923534080
def w54 : Nat := 18441958924659370666
def w55 : Nat := 3689348813882916864
def w56 : Nat := 2459565876494606882
def w57 : Nat := 1080880407521591040
def w58 : Nat := 12302614527228248064
def w59 : Nat := 3472328296227680304
def w60 : Nat := 3684563667122271010
def w61 : Nat := 18229723555195321596
def w62 : Nat := 71776849222369450
def w63 : Nat := 18422724877122972330
def w64 : Nat := 18062524867779689130
def w65 : Nat := 17723060863361111364
def w66 : Nat := 1084258158795096012
def w67 : Nat := 1083695196212432650
def w68 : Nat := 18374873400926579200
def w69 : Nat := 18446479095702163200
def w70 : Nat := 18442505391958978800
def w71 : Nat := 17361553176610775200
def w72 : Nat := 6148820867675914240
def w73 : Nat := 18394107445610807296
def w74 : Nat := 70932776476213452
def w75 : Nat := 3617008641634345506
def w76 : Nat := 6144129543331660868
def w77 : Nat := 12297641735351828480
def w78 : Nat := 13889313184910721216
def w79 : Nat := 9838263505978427528
def w80 : Nat := 14757170082422194176
def w81 : Nat := 12659524727630441130
def w82 : Nat := 11596945995831746800
def w83 : Nat := 6076574518128952388
def w84 : Nat := 18397485201154441040
def w85 : Nat := 281105609588650
def w86 : Nat := 281406257299440
def w87 : Nat := 768438411859724970
def w88 : Nat := 18379188984066604800
def w89 : Nat := 6148914326164296960
def w90 : Nat := 15982378704404480000
def w91 : Nat := 6148633211963725124
def w92 : Nat := 18445899635891175372
def w93 : Nat := 12302614530091559594
def w94 : Nat := 15914838024376868060
def w95 : Nat := 3688504376926679856
def w96 : Nat := 18422812838053214890
def w97 : Nat := 18442520853841248000
def w98 : Nat := 18446463333172183210
def w99 : Nat := 18374967589559402410
def w100 : Nat := 72056494543077120
def w101 : Nat := 18446649520004508160
def w102 : Nat := 18446556061516125440
def w103 : Nat := 18374403900601986798
def w104 : Nat := 6147507294877799760
def w105 : Nat := 14699973487531969536
def w106 : Nat := 18420003542893920160
def w107 : Nat := 12297922840961417130
def w108 : Nat := 18374967890207113200
def w109 : Nat := 18446463633819894000
def w110 : Nat := 18446743708637331370
def w111 : Nat := 940140771125550540
def w112 : Nat := 1085102592318504960
def w113 : Nat := 1082006324612759364
def w114 : Nat := 17651002169526338628
def w115 : Nat := 18301782248221629900
def w116 : Nat := 70369817930629290
def w117 : Nat := 17361658021310169036
def w118 : Nat := 18432107379212156928
def w119 : Nat := 17339123139398922400
def w120 : Nat := 70369817935872250
def w121 : Nat := 2459715994191571626
def w122 : Nat := 57421771435671756
def w123 : Nat := 18442256971050520320
def w124 : Nat := 18374779942438196480
def w125 : Nat := 18379172491392184320
def w126 : Nat := 17361657973812822000
def w127 : Nat := 275951648832250
def w128 : Nat := 17361652519204354810
def w129 : Nat := 71777149870080240
def w130 : Nat := 12297828652328593920
def w131 : Nat := 730144440490
def w132 : Nat := 18014673391583296000
def w133 : Nat := 17940362861956597896
def w134 : Nat := 18441958921796059136
def w135 : Nat := 15982149181352181760
def w136 : Nat := 15987178193492639744
def w137 : Nat := 6147507294872556800
def w138 : Nat := 6196766165990113280
def w139 : Nat := 18432388629994982604
def w140 : Nat := 70932776479359228
def w141 : Nat := 18388477864458649392
def w142 : Nat := 12320347724212513530
def w143 : Nat := 18446463676769566970
def w144 : Nat := 18429010879589711808
def w145 : Nat := 3684788551609941930
def w146 : Nat := 71776162027601930
def w147 : Nat := 18379189027016277770
def w148 : Nat := 1085097030588500480
def w149 : Nat := 49258851080274090
def w150 : Nat := 6845575888801652480
def w151 : Nat := 12321754755499010730
def w152 : Nat := 17654379923751630080
def w153 : Nat := 18446550907555369040
def w154 : Nat := 18082228416801733360
def w155 : Nat := 18374702976624234240
def w156 : Nat := 67818908009165040
def w157 : Nat := 17364456273855836410
def w158 : Nat := 12297917687000660730
def w159 : Nat := 12321567108377804800
def w160 : Nat := 12658122850304700330
def w161 : Nat := 6148909172203540560
def w162 : Nat := 18398892232440938240
def w163 : Nat := 48038393173158570
def w164 : Nat := 18374950366740541440
def w165 : Nat := 18446744009285042160
def w166 : Nat := 18446727512315658240
def w167 : Nat := 18446744072277895850
def w168 : Nat := 4294901760
def w169 : Nat := 18432372082344984576
def w170 : Nat := 361419386265032004
def w171 : Nat := 281251638463692
def w172 : Nat := 280667522924356
def w173 : Nat := 8608480565726806016
def w174 : Nat := 18441958926089912302
def w175 : Nat := 13474975696904305408
def w176 : Nat := 18398892593229332480
def w177 : Nat := 13527612320434006698
def w178 : Nat := 9857404096456984780
def w179 : Nat := 17577817558600397568
def w180 : Nat := 18158790777910643712
def w181 : Nat := 216176081504318208
def w182 : Nat := 14973571340471959500
def w183 : Nat := 71777214277877760
def w184 : Nat := 16204198715729174752
def w185 : Nat := 1012762419733073422
def w186 : Nat := 66992066674950382
def w187 : Nat := 18445336677350834170
def w188 : Nat := 14738254668489084040
def w189 : Nat := 17348130476094714048
def w190 : Nat := 1084258154755919628
def w191 : Nat := 14754017507706719424
def w192 : Nat := 18384537154654240546
def w193 : Nat := 18442251473492380160
def w194 : Nat := 18374697479066094080
def w195 : Nat := 724809103264647690
def w196 : Nat := 18446639212082995360
def w197 : Nat := 18446738554676574970
def w198 : Nat := 18446743021442563850
def w199 : Nat := 12610271374108307200
def w200 : Nat := 6172840429334713770
def w201 : Nat := 1085102571096313610
def w202 : Nat := 18084954904991541930
def w203 : Nat := 1081144286285725440
def w204 : Nat := 270411141019120
def w205 : Nat := 18085032171453214960
def w206 : Nat := 17723336826295808240
def w207 : Nat := 12250071364765024000
def w208 : Nat := 275608051448490
def w209 : Nat := 18446726485818470400
def w210 : Nat := 1148435428713435120
def w211 : Nat := 17365863605790044400
def w212 : Nat := 1030792151280
def w213 : Nat := 3688517571063119616
def w214 : Nat := 14757382013288448000
def w215 : Nat := 18441942371855368192
def w216 : Nat := 12299518258091960832
def w217 : Nat := 1430541636
def w218 : Nat := 18394090940039168000
def w219 : Nat := 13524516048719624960
def w220 : Nat := 3544386989253988608
def w221 : Nat := 12176793295083309260
def w222 : Nat := 18070969244585601672
def w223 : Nat := 18446462598732840960
def w224 : Nat := 6126114870229488964
def w225 : Nat := 17506321823311208994
def w226 : Nat := 11578931322440163504
def w227 : Nat := 18082228415443806720
def w228 : Nat := 17364456269824000170
def w229 : Nat := 17721934946269943040
def w230 : Nat := 18226345803113352192
def w231 : Nat := 17365019228369584332
def w232 : Nat := 14754017507694136320
def w233 : Nat := 12321755117702348800
def w234 : Nat := 12321755120565660330
def w235 : Nat := 18445336677345591210
def w236 : Nat := 2464351023540469760
def w237 : Nat := 723401731075648170
def w238 : Nat := 14771750698387243008
def w239 : Nat := 14355442855575552
def w240 : Nat := 12731870419501494448
def w241 : Nat := 16927600444109941482
def w242 : Nat := 5497853135693827148
def w243 : Nat := 18378907569219370766
def w244 : Nat := 18080539541171272426
def w245 : Nat := 10127624197330734220
def w246 : Nat := 22518341739479120
def w247 : Nat := 6076574518398440532
def w248 : Nat := 13455272147882261178
def w249 : Nat := 15924971278159633664
def w250 : Nat := 9847833801217706154
def w251 : Nat := 3617008641903833650
def w252 : Nat := 18445899635894321148
def w253 : Nat := 14770906264011328764
def w254 : Nat := 18429010896769580996
def w255 : Nat := 18428987789845523136
def w256 : Nat := 15046755950319947984
def w257 : Nat := 3399982604356626986
def w258 : Nat := 6849798013453295360
def w259 : Nat := 17721933918177916160
def w260 : Nat := 18379177988950324480
def w261 : Nat := 18378919646667409930
def w262 : Nat := 14177547959176053952
def w263 : Nat := 13889317600137102532
def w264 : Nat := 17339128636957062560
def w265 : Nat := 1130133757017131690
def w266 : Nat := 1085190489076883200
def w267 : Nat := 17361645947904390400
def w268 : Nat := 18424220212937095850
def w269 : Nat := 45047721544911530
def w270 : Nat := 14757382013288497344
def w271 : Nat := 67817877217013760
def w272 : Nat := 4238617326063360
def w273 : Nat := 6148915056308737450
def w274 : Nat := 1085103258291081130
def w275 : Nat := 17361641180490690730
def w276 : Nat := 1085103558938791920
def w277 : Nat := 14757394382794312704
def w278 : Nat := 18446743665687658400
def w279 : Nat := 281062659915680
def w280 : Nat := 18446567056632405760
def w281 : Nat := 71776806272696480
def w282 : Nat := 6872222596056680970
def w283 : Nat := 6868094230541131600
def w284 : Nat := 18419899089289257120
def w285 : Nat := 6872316011595390720
def w286 : Nat := 11574532107696930720
def w287 : Nat := 11601167776886005920
def w288 : Nat := 18037191733322775120
def w289 : Nat := 18446737480934750720
def w290 : Nat := 281449206972410
def w291 : Nat := 1073741824250
def w292 : Nat := 18446468100585882880
def w293 : Nat := 71777192819753210
def w294 : Nat := 18374967933156786170
def w295 : Nat := 70644695842880250
def w296 : Nat := 18085042135777344000
def w297 : Nat := 18084768331612160250
def w298 : Nat := 18014674465325120250
def w299 : Nat := 280418414821130
def w300 : Nat := 18446731983376610560
def w301 : Nat := 269380348867840
def w302 : Nat := 17699416607230588320
def w303 : Nat := 18377512271783528970
def w304 : Nat := 17723341293061797120
def w305 : Nat := 723671108729634570
def w306 : Nat := 792363097690933770
def w307 : Nat := 18446743322090274640
def w308 : Nat := 280719062531920
def w309 : Nat := 18446655017562648320
def w310 : Nat := 71776462675312720
def w311 : Nat := 18397292786619535440
def w312 : Nat := 12659529495044140800
def w313 : Nat := 5787406241581039440
def w314 : Nat := 5836471947981967440
def w315 : Nat := 275908699159280
def w316 : Nat := 17361552489416007680
def w317 : Nat := 6192543978356758000
def w318 : Nat := 12317532931495078640
def w319 : Nat := 18082139425079339520
def w320 : Nat := 6196760605450260720
def w321 : Nat := 12250066897999035120
def w322 : Nat := 12614488001201809920
def w323 : Nat := 6196765072216249600
def w324 : Nat := 12321754025354570240
def w325 : Nat := 18422630688490149120
def w326 : Nat := 1128731879691390890
def w327 : Nat := 17341937932116357290
def w328 : Nat := 18446479138651836170
def w329 : Nat := 1083959766197927850
def w330 : Nat := 18422801799987261600
def w331 : Nat := 18422553765625859850
def w332 : Nat := 17339139675023015850
def w333 : Nat := 48131851661541290
def w334 : Nat := 18422537960146206890
def w335 : Nat := 264956532551930
def w336 : Nat := 18398798773952555520
def w337 : Nat := 17364192047467724970
def w338 : Nat := 18398876083363901520
def w339 : Nat := 48115702584504570
def w340 : Nat := 1130122761900851370
def w341 : Nat := 17721664537829048320
def w342 : Nat := 17361646978696541680
def w343 : Nat := 17721757996317431040
def w344 : Nat := 12321744061030441200
def w345 : Nat := 6125165905790957040
def w346 : Nat := 6849787018337015040
def w347 : Nat := 70369774986199280
def w348 : Nat := 18062513142518968320
def w349 : Nat := 6147694899049332720
def w350 : Nat := 12320160764286075120
def w351 : Nat := 12657946198299774720
def w352 : Nat := 1152651755159227050
def w353 : Nat := 18442428082547632800
def w354 : Nat := 18379095568527895050
def w355 : Nat := 17365775344212091050
def w356 : Nat := 1085273682593426090
def w357 : Nat := 17294091953478104320
def w358 : Nat := 67555068168110330
def w359 : Nat := 18442510889517118960
def w360 : Nat := 17294098181180684970
def w361 : Nat := 18442334280461866320
def w362 : Nat := 67741985144875770
def w363 : Nat := 1081057055499923370
def w364 : Nat := 68962400102318320
def w365 : Nat := 17678299799219466240
def w366 : Nat := 12295108391841366000
def w367 : Nat := 6193857894752256240
def w368 : Nat := 6869413300897386240
def w369 : Nat := 18062249259728240640
def w370 : Nat := 1152656522572926720
def w371 : Nat := 17365862574997893120
def w372 : Nat := 18446556405113509200
def w373 : Nat := 67835400683585520
def w374 : Nat := 18442241509168251120
def w375 : Nat := 187990718589690
def w376 : Nat := 193144679346090
def w377 : Nat := 70369474338488490
def w378 : Nat := 18398892576038322000
def w379 : Nat := 47862471312673450
def w380 : Nat := 47851819793776890
def w381 : Nat := 12610265876550167040
def w382 : Nat := 17339035178468679840
def w383 : Nat := 1083689698654292490
def w384 : Nat := 12295003594639319200
def w385 : Nat := 6147501797319659600
def w386 : Nat := 17361641137541017760
def w387 : Nat := 17361641524088074490
def w388 : Nat := 17361640793943634000
def w389 : Nat := 12659530225188581290
def w390 : Nat := 11574427697041940650
def w391 : Nat := 360293467831665920
def w392 : Nat := 18084767257870336000
def w393 : Nat := 18377781652132396810
def w394 : Nat := 17723071912712929280
def w395 : Nat := 18422537230001766400
def w396 : Nat := 93458488382720
def w397 : Nat := 18422817605466914560
def w398 : Nat := 6125175870115086080
def w399 : Nat := 12295014589755599520
def w400 : Nat := 18442240478376099840
def w401 : Nat := 11577242446809702570
def w402 : Nat := 16492674420480
def w403 : Nat := 17365598692207165440
def w404 : Nat := 12297818344407081120
def w405 : Nat := 11574438692158220970
def w406 : Nat := 17294102948594384640
def w407 : Nat := 12297642465496268970
def w408 : Nat := 17361377598347673840
def w409 : Nat := 868082074056920076
def w410 : Nat := 18446727515178926080
def w411 : Nat := 18446727515180040192
def w412 : Nat := 18432372085206024192
def w413 : Nat := 18446462601596108800
def w414 : Nat := 18446462601597222912
def w415 : Nat := 3689345503322112000
def w416 : Nat := 4291559424
def w417 : Nat := 14355434265575424
def w418 : Nat := 18441942373285888000
def w419 : Nat := 17361657986950430532
def w420 : Nat := 17361655822286904780
def w421 : Nat := 15620973663330273416
def w422 : Nat := 17723060861930569728
def w423 : Nat := 287108857980531660
def w424 : Nat := 1084821117340680174
def w425 : Nat := 1229501458974511360
def w426 : Nat := 18446729724223758882
def w427 : Nat := 15987163847729152000
def w428 : Nat := 3689067335469118242
def w429 : Nat := 18446727559560233130
def w430 : Nat := 18398876083363840000
def w431 : Nat := 15042252281972052160
def w432 : Nat := 17351508223329042636
def w433 : Nat := 12659248768738066414
def w434 : Nat := 16544214089676
def w435 : Nat := 11578931322439114912
def w436 : Nat := 723683207652444682
def w437 : Nat := 18446517793357505058
def w438 : Nat := 14829735428352901120
def w439 : Nat := 14771469222553767150
def w440 : Nat := 12321473641298438894
def w441 : Nat := 15986896717942152652
def w442 : Nat := 13527330841447545770
def w443 : Nat := 228475080343500
def w444 : Nat := 14973571336180334592
def w445 : Nat := 17348130475289395392
def w446 : Nat := 11578931322708603056
def w447 : Nat := 18393826782370594816
def w448 : Nat := 18378344610688466892
def w449 : Nat := 2464351024113132066
def w450 : Nat := 1229782937960972288
def w451 : Nat := 13527612317570695168
def w452 : Nat := 23925738092625920
def w453 : Nat := 15987178196928613580
def w454 : Nat := 18398892597507587840
def w455 : Nat := 3746770585305219072
def w456 : Nat := 18389322297992282112
def w457 : Nat := 18432388630837264128
def w458 : Nat := 3674993371027341312
def w459 : Nat := 18389322302270537472
def w460 : Nat := 868082077290777804
def w461 : Nat := 14771750701823216844
def w462 : Nat := 12297829379609722880
def w463 : Nat := 14757395255531667456
def w464 : Nat := 18374966855136706560

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w42,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w42,w4],[w42,w4],[w56,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16918030148870662856
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12163282290579646668
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s2_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9845019008500271264
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [32,128,2048,32768]
def s3_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 4095 4 12 4096 68736258049 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12144221105456476352
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(18374966859414961920,4,[0,2,1,4],false),(71777214294589695,4,[1,0,2,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[6,12,23,27,29],[2,4,8,11,21,22,25,26,28])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [64,4096,8388608,134217728,536870912]
def s4_QM : List Nat := [4,16,256,2048,2097152,4194304,33554432,67108864,268435456]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 511 5 9 512 68853957121 35184372088831 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,2,3,0]]
def s4_d_4 : List (List Nat) := [[w77,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_P 6 [69682]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16]
def s5_QM : List Nat := [1,4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w2,w240],[w241,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w2,w42,w4],[w31,w2,w4],[w2,w78,w4],[w59,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w242,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w79,w0,w4],[w31,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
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
def s7_d_2 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 854008110469745626
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[2,1,3],false),(71777214294589695,4,[1,0,2],false),(14757395258967641292,3,[0,2,3],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(1,[(3,1,2)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(0,[(1,0,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,6,7,8,9,11],[0,2,5,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,64,128,256,512,2048]
def s8_QM : List Nat := [1,4,32,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 9 9 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2,13,10,14,15,16,9,11,12,40,21,17,8],[25,33,4,5,6,7,18,19,20,22,23,24,26,27,28,29],[30,31,32,34,35,36,37,38,39,41]]
def s8_d_3 : List (List Nat) := [[w2,w0,w4,w243],[w94,w4,w35,w1],[w60,w4,w35,w1],[w0,w119,w35,w1],[w19,w60,w2,w4],[w19,w67,w2,w0],[w0,w4,w244,w1],[w19,w95,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 8 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w42,w4,w35,w1],[w2,w0,w184,w4,w1],[w185,w2,w0,w4,w1],[w186,w2,w0,w4,w1],[w45,w0,w4,w35,w1],[w0,w4,w35,w1,w9],[w2,w0,w4,w1,w187],[w120,w2,w0,w4,w1],[w45,w2,w94,w4,w1],[w2,w94,w4,w1],[w45,w245,w2,w4,w1],[w2,w0,w4,w1,w84],[w246,w2,w0,w4,w1],[w2,w188,w4,w1,w9],[w60,w2,w4,w1,w9],[w60,w2,w4,w1],[w19,w2,w0,w4,w9],[w2,w0,w119,w4,w1],[w67,w2,w0,w4,w1],[w247,w2,w0,w4,w1],[w140,w2,w0,w4,w1],[w2,w248,w0,w4,w1],[w2,w0,w4,w1,w141],[w7,w2,w0,w4,w1],[w19,w2,w0,w4,w13],[w2,w0,w189,w4,w1],[w190,w2,w0,w4,w1],[w104,w2,w0,w4,w1],[w2,w191,w4,w1,w15],[w95,w2,w4,w1,w15],[w95,w2,w4,w1],[w19,w2,w0,w4,w15],[w2,w142,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 8) (nx := s8_x_3) (decHints s8_P 48 [5787691819610640640,5312200399034262139,2319758576031839809,135834496]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 33 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w0,w42,w4,w1],[w2,w0,w4,w35,w1],[w45,w2,w0,w4,w1],[w2,w0,w4,w1,w9],[w2,w0,w4,w61,w1],[w59,w2,w0,w4,w1],[w2,w0,w4,w1,w13],[w2,w0,w4,w1,w15],[w19,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 33) (nx := s8_x_4) (decHints s8_P 184 [2666729187162784017,1603635379411034922,2571577619909779488,1381438714488337083,5418695796600803604,2043280524545494704,16908367139357367,6634730389254578208,144153837463142930,224619763317350912,13938922992282921779,1960153032106753034,3468335951184507363,230162103491310003]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 9 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 9) (nx := s8_x_5) (decHints s8_P 24 [289093156183540113,222133683974]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 3182967604875373612
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32]
def s9_QM : List Nat := [1,2,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w0,w184],[w94,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w42,w4],[w56,w0,w4],[w39,w0,w4],[w45,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 628824693074954426
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,4,5,7,11],[0,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,128,2048]
def s10_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_4 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3093457196460944110
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s11_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12172289627275438316
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12442509728149187756
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128]
def s13_QM : List Nat := [1,2,16,64]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 255020220199601034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,256,512]
def s14_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1]]
def s14_d_3 : List (List Nat) := [[w16,w0,w4,w1],[w2,w0,w61,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [12816]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 255222667778112426
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(1085102592571150095,4,[0,3,4,1],false),(18374966859414961920,4,[4,1,2,0],true),(1085086035472220160,3,[0,3,1],false),(12297829382473034410,4,[4,3,2,1],true),(18446462603027742720,5,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,7,8,11,12,15,17,23,24,25],[4,14,16,21,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,128,256,2048,4096,32768,131072,8388608,16777216,33554432]
def s15_QM : List Nat := [16,16384,65536,2097152,67108864,134217728,268435456,536870912,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,5,4,2,1,7,8,6,9,3,10,11]]
def s15_d_4 : List (List Nat) := [[w2,w0,w249,w4,w3],[w59,w2,w105,w1,w3],[w59,w52,w2,w1,w3],[w250,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w79,w2,w0,w4,w1,w3],[w56,w2,w0,w4,w1,w3],[w40,w2,w0,w4,w1,w3],[w59,w2,w0,w1,w3],[w2,w105,w0,w4,w1,w3],[w52,w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 16 [7504475159101731648]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 6 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 6) (nx := s15_x_5) (decHints s15_P 28 [16149365321396921639,16146214033810471554,7697]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 277538561939080154
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[2,1,3],false),(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false),(71777214294589695,4,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(1,[(1,0,1)]),(3,[]),(0,[]),(4,[]),(1,[(3,1,2)]),(0,[(2,0,1)]),(4,[(3,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,64,128,256,512]
def s16_QM : List Nat := [1,4,32,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,6,2,5,0,4,9,13,7,10,11,12,3,8,19,35],[14,15,16,17,18,20,23,24,30,31,32,33,34,38,21,22],[25,26,27,28,29,36,37,39,40,41,42,43,44]]
def s16_d_3 : List (List Nat) := [[w140,w0,w4,w9],[w0,w4,w141,w9],[w60,w4,w192,w9],[w67,w60,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [4]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w185,w2,w0,w4,w1],[w186,w2,w0,w4,w1],[w2,w0,w35,w61,w1],[w59,w2,w0,w35,w1],[w251,w2,w0,w4,w1],[w120,w2,w0,w4,w1],[w2,w0,w94,w4,w1],[w2,w94,w4,w1],[w2,w0,w4,w1,w84],[w45,w2,w0,w61,w1],[w60,w2,w0,w4,w1],[w60,w2,w4,w1],[w67,w2,w0,w4,w1],[w0,w4,w61,w1,w9],[w59,w0,w4,w1,w9],[w188,w4,w1,w9],[w60,w0,w4,w1,w9],[w60,w4,w1,w9],[w0,w119,w4,w1,w9],[w67,w0,w4,w1,w9],[w16,w0,w4,w61,w1],[w16,w59,w0,w4,w1],[w2,w4,w61,w1,w13],[w2,w0,w61,w1,w15],[w19,w2,w0,w61,w1],[w2,w0,w4,w1,w252],[w140,w2,w0,w4,w1],[w2,w0,w4,w1,w141],[w59,w2,w0,w1,w15],[w190,w2,w0,w4,w1],[w2,w191,w4,w1,w15],[w95,w2,w0,w4,w1],[w95,w2,w4,w1,w15],[w95,w2,w4,w1],[w2,w0,w253,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 62 [1369687082972224288,12183389452634432576,4662426350327578177,7163703296399012388,1635]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 35 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w2,w0,w42,w4,w1],[w2,w0,w4,w35,w1],[w45,w2,w0,w4,w1],[w2,w0,w4,w1,w9],[w0,w4,w1,w9],[w16,w0,w4,w1],[w2,w0,w4,w61,w1],[w59,w2,w0,w4,w1],[w2,w0,w4,w1,w13],[w2,w0,w4,w1,w15],[w19,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 35) (nx := s16_x_4) (decHints s16_P 232 [2964775938319986688,8120027520637737505,2522603695309697827,83792682499083131,2314885531683528706,3076841604746580704,2068484012502033724,2168420282761745438,3160166957968007820,2314915127355630059,14065862396504955835,3697492684652089792,3698558977573239827,2179656466348452963,144417814781579569,18224999739159658690,2103218431356899597,77991778838712629]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 11 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 11) (nx := s16_x_5) (decHints s16_P 26 [7711771150533013648,12948151961059031857,26]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 211109453807616750
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512]
def s17_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 13499434401789354
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (12297829382473034410,4,[4,3,1,2],true) := mkSlice (w := 1) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(4919131752989213764,4,[3,2,4],false),(1229782938247303441,4,[3,2,4],false),(868082074056920076,4,[0,4,3],false),(217020518514230019,4,[0,4,3],false),(3689348814741910323,7,[0,2,3,4],false),(14757395258967641292,7,[0,2,3,4],false),(17361641481138401520,4,[0,3,1,4],false),(56294136361779,4,[2,0,3],false),(9838263505978427528,3,[4,3,2],true),(3472328296227680304,3,[0,3,4],false),(12297829382473034410,4,[4,3,1,2],true),(225176545447116,4,[2,0,3],false),(71777214294589695,4,[0,4,1,2],false),(57421771435671756,3,[0,4,2],false)]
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
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[(0,1,2),(1,3,0)]),(2,[(1,0,1)]),(0,[(1,0,1)]),(3,[(1,0,1)]),(2,[(2,0,1)]),(0,[]),(1,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[]),(7,[(0,0,1)]),(8,[]),(9,[]),(10,[]),(7,[]),(11,[]),(11,[(3,0,2)]),(1,[(3,1,2)]),(12,[]),(7,[(3,0,1)]),(1,[(0,1,2)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(3,[(2,0,1)]),(7,[(3,0,2)]),(13,[]),(7,[(0,0,2)]),(7,[(0,0,2),(3,3,1)]),(4,[(1,0,1),(1,0,2)]),(4,[(1,0,1),(0,4,2)]),(4,[(1,0,1),(2,4,2)]),(5,[(1,0,1),(2,4,2)]),(4,[(3,0,2),(1,4,1)]),(4,[(1,0,1),(2,4,3)]),(4,[(1,0,3),(2,4,1)]),(5,[(1,0,1),(2,4,3)]),(3,[(3,0,1)]),(4,[(3,0,2),(1,0,2)]),(4,[(1,0,2),(1,0,3)]),(5,[(1,0,2),(1,1,2)]),(5,[(3,1,2),(1,0,2)]),(5,[(1,0,2),(2,4,1)]),(4,[(1,0,2),(2,4,3)]),(4,[(1,2,3),(1,4,0)]),(4,[(1,0,3),(2,4,2)]),(5,[(1,0,2),(2,4,3)]),(5,[(3,0,2),(1,4,1)]),(4,[(3,0,2),(3,4,1)]),(5,[(3,0,2),(1,4,3)]),(4,[(3,0,2),(1,4,3)]),(4,[(3,0,2),(2,4,3)]),(5,[(3,0,2),(1,1,2)]),(5,[(1,1,2),(1,0,3)]),(5,[(3,1,2),(1,0,3)]),(4,[(1,0,3),(0,4,1)]),(5,[(1,0,3),(0,4,1)]),(5,[(1,0,3),(2,4,1)]),(4,[(2,2,3),(1,0,3)]),(5,[(1,0,3),(0,4,2)]),(4,[(1,0,3),(0,4,2)]),(5,[(1,0,3),(2,4,2)]),(5,[(2,0,3),(1,1,2)]),(5,[(2,0,3),(3,1,2)]),(4,[(1,1,2),(2,4,0)]),(5,[(1,1,2),(1,1,3)]),(5,[(1,1,2),(1,2,3)]),(5,[(2,2,3),(1,1,2)]),(4,[(1,1,2),(2,4,3)]),(5,[(1,2,3),(1,4,1)]),(4,[(1,2,3),(2,4,1)]),(4,[(1,1,3),(2,4,2)]),(5,[(1,1,2),(2,4,3)]),(4,[(3,1,2),(1,4,0)]),(5,[(3,1,2),(1,4,3)]),(4,[(3,1,2),(1,4,3)]),(5,[(3,1,2),(1,2,3)]),(4,[(1,1,3),(2,4,0)]),(4,[(2,2,3),(1,1,3)]),(4,[(1,1,3),(0,4,2)]),(5,[(1,1,3),(2,4,2)]),(4,[(1,2,3),(2,4,0)]),(4,[(1,2,3),(0,4,1)]),(5,[(1,2,3),(0,4,1)]),(5,[(1,2,3),(2,4,1)]),(4,[(2,2,3),(1,2,3)]),(4,[(2,2,3),(1,4,0)]),(5,[(2,2,3),(1,4,1)]),(4,[(1,0,1)]),(5,[(1,0,1)]),(4,[(3,0,2)]),(4,[(1,0,2)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(4,[(1,0,3)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(4,[(3,1,2)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(5,[(3,1,2)]),(4,[(1,1,3)]),(5,[(1,1,3)]),(4,[(2,2,3)]),(4,[(1,2,3)]),(5,[(1,2,3)]),(5,[(2,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,7,8,10,12,13,14,15,16,18,19,21],[0,2,4,6,9,11,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,128,256,1024,4096,8192,16384,32768,65536,262144,524288,2097152]
def s18_QM : List Nat := [1,4,16,64,512,2048,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 109 109 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[7,8,17,16,11,9,10,6,12,21,18,15,14,4,20,27],[13,19,28,29,72,2,23,24,25,0,22,86,37,35,59,112],[26,33,36,45,47,51,70,73,76,110,117,120,49,114,121,39],[84,116,118,119,122,5,123,131,109,3,115,126,128,141,169,63],[90,92,93,96,99,100,103,105,106,111,113,124,127,132,137,140],[142,144,150,154,155,156,157,158,165,168,34,38,48,52,342,357],[358,74,77,82,85,97,125,130,134,139,143,152,153,30,160,161],[162,163,164,166,167,170,171,174,175,188,216,229,230,231,264,270],[271,284,288,292,296,299,308,329,91,94,95,101,102,104,107,108],[129,133,135,138,145,146,147,148,159,172,173,32,176,177,179,181],[184,186,190,193,194,195,198,200,203,204,206,214,218,222,223,224],[225,227,228,232,233,234,235,237,238,239,44,249,255,257,46,259],[260,262,263,268,272,276,277,278,280,285,287,289,290,294,297,298],[300,301,310,330,336,338,339,57,359,62,365,366,66,71,75,79],[81,83,480,87,88,89,1,136,149,151,31,178,180,182,183,185],[187,189,196,197,199,201,202,205,207,208,213,215,219,220,221,226],[41,236,240,241,243,245,246,248,250,251,252]]
def s18_d_3 : List (List Nat) := [[w121,w4,w1,w143],[w36,w9,w144,w3],[w145,w36,w1,w3],[w18,w9,w144,w3],[w18,w9,w254,w3],[w18,w145,w1,w3],[w4,w9,w255,w3],[w145,w4,w68,w3],[w256,w1,w69,w17],[w257,w1,w25,w17],[w62,w18,w192,w3],[w20,w18,w121,w1],[w20,w62,w121,w4],[w4,w96,w144,w3],[w20,w24,w121,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 15 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w18,w0,w1,w106,w3],[w258,w2,w0,w1,w3],[w2,w80,w4,w1,w143],[w2,w0,w259,w1,w3],[w2,w0,w1,w260,w3],[w0,w33,w1,w9,w25],[w2,w0,w1,w193,w3],[w2,w0,w1,w97,w25],[w0,w4,w1,w63,w25],[w107,w0,w4,w1,w25],[w0,w1,w9,w15,w25],[w19,w0,w1,w9,w25],[w18,w0,w1,w9,w25],[w0,w4,w194,w9,w25],[w146,w0,w4,w9,w25],[w2,w0,w1,w193,w25],[w2,w0,w1,w261,w25],[w2,w0,w1,w147,w25],[w148,w0,w1,w9,w3],[w78,w36,w1,w9,w3],[w262,w36,w1,w9,w3],[w80,w36,w1,w9,w3],[w18,w0,w33,w1,w9],[w18,w78,w1,w9,w3],[w18,w263,w1,w9,w3],[w18,w0,w264,w1,w3],[w122,w18,w1,w9,w3],[w18,w80,w1,w9,w3],[w78,w4,w68,w9,w3],[w80,w4,w68,w9,w3],[w85,w24,w2,w0,w1],[w2,w0,w41,w1,w98],[w16,w18,w0,w33,w1],[w18,w265,w0,w1,w3],[w16,w195,w0,w1,w3],[w2,w0,w1,w123,w17],[w86,w56,w4,w1,w17],[w56,w4,w1,w69,w17],[w266,w2,w0,w1,w3],[w18,w56,w1,w25,w17],[w62,w18,w56,w1,w3],[w149,w18,w0,w1,w3],[w2,w0,w267,w1,w3],[w20,w18,w2,w80,w1],[w20,w62,w2,w80,w4],[w24,w2,w0,w99,w3],[w24,w2,w0,w124,w3],[w24,w0,w64,w1,w3],[w87,w0,w1,w88,w3],[w87,w24,w0,w1,w3],[w0,w1,w125,w268,w3],[w269,w0,w1,w125,w3],[w270,w4,w1,w96,w3],[w78,w4,w1,w96,w3],[w80,w4,w1,w96,w3],[w100,w2,w0,w41,w1],[w100,w24,w2,w0,w1],[w271,w100,w2,w0,w1],[w272,w100,w2,w0,w1],[w273,w0,w4,w1,w3],[w274,w2,w0,w1,w3],[w2,w0,w275,w1,w3],[w276,w2,w0,w1,w3],[w20,w24,w2,w277,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 15) (nx := s18_x_3) (decHints s18_P 25 [14898680363956035051,13177482890185597182,15049009842033963234,711123]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w20,w24,w2,w80,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 15) (nx := s18_x_3) (decHints s18_P 1 [189]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ s18_d_4_1)
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 s18_l_4_1)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 65 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w0,w4,w1,w106,w3,w17],[w2,w0,w4,w47,w106,w3],[w29,w2,w0,w4,w106,w3],[w2,w0,w4,w1,w3,w278],[w279,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w280],[w49,w150,w2,w0,w1,w3],[w29,w150,w2,w0,w4,w3],[w2,w0,w1,w15,w3,w196],[w281,w2,w0,w4,w1,w3],[w282,w0,w4,w1,w3,w17],[w39,w0,w1,w15,w3,w17],[w18,w39,w0,w1,w3,w17],[w18,w39,w0,w1,w3],[w283,w2,w0,w1,w15,w3],[w39,w81,w0,w1,w3],[w39,w2,w0,w1,w88,w3],[w2,w0,w4,w1,w284,w3],[w39,w0,w4,w1,w63,w3],[w39,w2,w0,w1,w70,w3],[w285,w2,w0,w4,w1,w3],[w24,w39,w2,w0,w1,w3],[w286,w2,w0,w4,w1,w3],[w39,w2,w0,w126,w1,w3],[w287,w2,w0,w4,w1,w3],[w39,w151,w0,w4,w1,w3],[w127,w0,w4,w1,w9,w3],[w0,w4,w288,w35,w1,w3],[w16,w0,w4,w1,w3,w197],[w127,w16,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w289],[w290,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w143],[w291,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w292],[w293,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w294,w3],[w295,w2,w0,w4,w1,w3],[w2,w0,w4,w296,w1,w3],[w2,w0,w4,w297,w1,w3],[w2,w0,w4,w298,w1,w3],[w2,w0,w4,w1,w3,w198],[w299,w2,w0,w4,w1,w3],[w2,w0,w33,w152,w1,w3],[w49,w2,w0,w152,w1,w3],[w2,w0,w4,w1,w3,w300],[w0,w4,w1,w9,w3,w25],[w2,w0,w1,w15,w3,w25],[w19,w2,w0,w1,w3,w25],[w2,w0,w33,w1,w25],[w18,w2,w0,w1,w3,w25],[w2,w0,w4,w47,w1,w25],[w2,w0,w4,w1,w25,w12],[w20,w2,w0,w4,w1,w25],[w29,w2,w0,w4,w1,w25],[w146,w2,w0,w4,w1,w3],[w0,w4,w1,w9,w25],[w2,w0,w1,w15,w25],[w19,w2,w0,w1,w25],[w18,w2,w0,w1,w25],[w2,w0,w4,w194,w1,w25],[w2,w0,w4,w1,w25,w198],[w301,w2,w0,w4,w1,w25],[w146,w2,w0,w4,w1,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 65) (nx := s18_x_4) (decHints s18_P 261 [388460002617122167,13215069130017473637,4845504526401516210,795988332787731230,13092442617825935851,5001856663363174837,1608828097185278731,7306263933740971364,1609304941629165654,15492775377206252899,13813313974798694706,12876560661470165682,12876990587679716026,194788448139263664,13186587264705954487,976560320672695890,846004929367452459,811786946522877387,12988912063067991021,3146849617206555378,804811729264749355,18224672462903917883,564123614090131920,208094235898887]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w0,w4,w302,w1,w9,w3],[w43,w0,w1,w9,w15,w3],[w19,w43,w0,w1,w9,w3],[w43,w0,w33,w1,w9,w3],[w43,w49,w0,w1,w9,w3],[w43,w2,w0,w1,w97,w3],[w43,w2,w0,w1,w88,w3],[w2,w0,w4,w1,w303,w3],[w43,w0,w4,w1,w63,w3],[w2,w0,w4,w304,w1,w3],[w305,w2,w0,w4,w1,w3],[w43,w107,w0,w4,w1,w3],[w306,w2,w0,w4,w1,w3],[w0,w4,w1,w84,w3,w17],[w38,w0,w4,w1,w84,w3],[w2,w0,w4,w84,w3,w12],[w20,w2,w0,w4,w84,w3],[w2,w0,w4,w1,w3,w307],[w308,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w309],[w2,w199,w0,w4,w3,w12],[w2,w0,w4,w47,w1,w153],[w20,w2,w0,w4,w1,w153],[w310,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w311,w3],[w45,w2,w0,w1,w70,w3],[w2,w312,w0,w4,w1,w3],[w24,w45,w2,w0,w1,w3],[w313,w2,w0,w4,w1,w3],[w314,w2,w0,w4,w1,w3],[w0,w4,w154,w1,w9,w3],[w32,w2,w0,w154,w1,w3],[w315,w2,w0,w4,w1,w3],[w0,w4,w1,w9,w3,w101],[w2,w0,w33,w4,w1,w101],[w32,w2,w0,w4,w1,w101],[w2,w0,w316,w1,w3,w101],[w148,w2,w0,w1,w3,w101],[w148,w2,w0,w1,w3],[w200,w0,w4,w1,w9,w3],[w200,w0,w4,w1,w3],[w29,w40,w0,w4,w9,w3],[w317,w2,w0,w4,w1,w3],[w2,w318,w0,w4,w1,w3],[w2,w0,w4,w319,w1,w3],[w40,w2,w0,w4,w97,w3],[w320,w2,w0,w4,w1,w3],[w321,w2,w0,w4,w1,w3],[w2,w322,w0,w4,w1,w3],[w40,w81,w0,w4,w1,w3],[w323,w2,w0,w4,w1,w3],[w40,w2,w0,w41,w1,w3],[w24,w40,w2,w0,w1,w3],[w2,w324,w0,w4,w1,w3],[w0,w4,w36,w1,w9,w3],[w0,w36,w1,w9,w3],[w0,w4,w1,w9,w3,w102],[w0,w33,w4,w1,w9,w17],[w32,w0,w4,w1,w9,w17],[w18,w0,w4,w1,w9,w3],[w18,w0,w1,w9,w3],[w0,w4,w68,w9,w3],[w0,w4,w128,w1,w9,w3],[w0,w4,w1,w325,w9,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 65) (nx := s18_x_4) (decHints s18_P 179 [17786055426667547955,1608625274265938106,455275893812430176,6923810619511952740,13138513825750133285,12732036856235029867,13741521635730210382,6269141553366610096,6207480189917685046,17588334140334690980,14047634960674659088,12834988513220507931,4454890600595772081,4259221018563779533,13285394158445523763,377745]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w326,w2,w0,w4,w1,w3],[w19,w67,w2,w0,w1,w3],[w2,w0,w327,w4,w1,w3],[w2,w0,w4,w1,w3,w328],[w67,w2,w0,w33,w1,w3],[w329,w2,w0,w4,w1,w3],[w85,w2,w0,w4,w1,w44],[w2,w0,w4,w1,w330,w3],[w2,w0,w4,w108,w9,w3],[w2,w0,w4,w155,w9,w3],[w2,w0,w4,w1,w331,w3],[w2,w0,w332,w4,w1,w3],[w85,w49,w2,w0,w4,w1],[w2,w0,w1,w9,w70,w3],[w156,w2,w0,w1,w9,w3],[w333,w2,w0,w4,w1,w3],[w2,w0,w41,w1,w9,w3],[w24,w2,w0,w1,w9,w3],[w85,w2,w0,w4,w1,w12],[w2,w0,w4,w1,w334,w3],[w85,w29,w2,w0,w4,w1],[w201,w2,w0,w1,w3],[w19,w2,w0,w157,w1,w3],[w2,w0,w33,w157,w1,w3],[w335,w2,w0,w4,w1,w3],[w2,w0,w33,w4,w1,w98],[w32,w2,w0,w4,w1,w98],[w2,w0,w4,w1,w98,w12],[w29,w2,w0,w4,w1,w98],[w16,w0,w4,w36,w1,w3],[w16,w0,w36,w1,w3],[w16,w0,w4,w1,w3,w102],[w0,w4,w1,w336,w3,w17],[w16,w0,w33,w4,w1,w17],[w32,w16,w0,w4,w1,w17],[w16,w0,w71,w1,w3,w17],[w16,w18,w0,w4,w1,w3],[w16,w18,w0,w1,w3,w17],[w16,w18,w0,w1,w3],[w16,w0,w4,w64,w1,w3],[w16,w104,w0,w4,w1,w3],[w16,w142,w0,w4,w1,w3],[w2,w0,w4,w337,w1,w3],[w16,w0,w4,w202,w1,w3],[w16,w2,w0,w4,w97,w3],[w16,w203,w2,w0,w4,w3],[w2,w0,w4,w1,w338,w3],[w339,w2,w0,w4,w1,w3],[w16,w158,w0,w4,w1,w3],[w340,w2,w0,w4,w1,w3],[w16,w81,w0,w4,w1,w3],[w16,w0,w4,w1,w63,w3],[w16,w2,w0,w1,w70,w3],[w16,w156,w2,w0,w1,w3],[w16,w89,w0,w4,w1,w3],[w16,w2,w0,w41,w1,w3],[w16,w24,w2,w0,w1,w3],[w20,w16,w29,w2,w0,w4],[w16,w151,w0,w4,w1,w3],[w82,w2,w0,w36,w1,w3],[w2,w0,w36,w1,w3,w102],[w2,w159,w0,w36,w1,w3],[w19,w2,w0,w36,w1,w3],[w2,w0,w33,w36,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 65) (nx := s18_x_4) (decHints s18_P 147 [455731503941621328,13264878270168846437,5067362076447782576,387311426344170292,4016286988747677486,17490423755298028723,12947896393365430304,12877233804705210622,16942809751491916723,12616982075068332859,11690115813088780427,12011303289959317922,12732151926170369839,7259402417]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w32,w2,w0,w36,w1,w3],[w204,w2,w0,w4,w1,w3],[w2,w0,w341,w36,w1,w3],[w204,w2,w0,w36,w1,w3],[w2,w0,w36,w1,w3,w12],[w29,w2,w0,w36,w1,w3],[w82,w2,w0,w1,w3,w102],[w82,w2,w159,w0,w1,w3],[w82,w2,w0,w1,w3,w12],[w29,w82,w2,w0,w1,w3],[w2,w0,w342,w1,w3],[w2,w0,w4,w343,w1,w3],[w2,w344,w0,w4,w1,w3],[w345,w2,w0,w4,w1,w3],[w21,w2,w0,w4,w108,w3],[w346,w2,w0,w4,w1,w3],[w21,w2,w0,w41,w1,w3],[w24,w21,w2,w0,w1,w3],[w19,w2,w0,w205,w1,w3],[w347,w2,w0,w4,w1,w3],[w2,w0,w4,w348,w1,w3],[w77,w0,w4,w64,w1,w3],[w349,w2,w0,w4,w1,w3],[w2,w350,w0,w4,w1,w3],[w77,w2,w0,w4,w1,w109],[w2,w351,w0,w4,w1,w3],[w352,w2,w0,w4,w1,w3],[w18,w2,w0,w48,w1,w3],[w32,w2,w0,w1,w15,w17],[w86,w2,w0,w4,w1,w17],[w2,w0,w4,w1,w353,w3],[w2,w0,w4,w1,w354,w3],[w19,w18,w2,w0,w1,w3],[w2,w0,w4,w1,w69,w17],[w2,w0,w4,w355,w1,w3],[w37,w2,w0,w33,w1,w17],[w356,w2,w0,w4,w1,w17],[w18,w2,w0,w33,w1,w17],[w18,w2,w0,w33,w1],[w32,w18,w2,w0,w1,w3],[w32,w18,w2,w0,w1,w17],[w18,w2,w0,w71,w1,w3],[w2,w0,w71,w68,w1,w3],[w62,w2,w0,w71,w1,w3],[w2,w0,w71,w1,w3,w12],[w20,w2,w0,w71,w1,w3],[w2,w0,w4,w1,w147,w3],[w18,w2,w0,w1,w25,w17],[w18,w2,w0,w68,w1,w3],[w62,w18,w2,w0,w1,w3],[w18,w81,w0,w1,w3],[w18,w2,w0,w1,w147,w3],[w18,w2,w0,w357,w1,w3],[w18,w2,w0,w1,w3,w12],[w20,w18,w2,w0,w1,w3],[w2,w0,w41,w1,w3,w17],[w24,w2,w0,w1,w3,w17],[w2,w0,w4,w68,w3,w12],[w62,w2,w0,w4,w3,w12],[w20,w62,w2,w0,w4,w3],[w2,w0,w48,w128,w1,w3],[w32,w2,w0,w128,w1,w3],[w358,w2,w0,w4,w1,w3],[w2,w0,w4,w99,w15,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 65) (nx := s18_x_4) (decHints s18_P 219 [12732152994034223899,13943567874468921776,12734372463479625758,9319637807668737617,5865094874439357633,12337136624324667414,771349122588586795,12876730466587461983,13481051208251715762,840865996409058847,2377015155791946923,4230018160795527947,1743809707923680024,17488416442141475201,4254524181857373125,3688980482817465099,12898575073970075423,16930169110777606578,12322957651430546187,17684240919131566465,27308961811]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w37,w2,w0,w4,w99,w3],[w2,w0,w4,w99,w3,w12],[w20,w2,w0,w4,w99,w3],[w2,w0,w1,w359,w3],[w2,w0,w4,w124,w15,w3],[w2,w0,w4,w124,w3,w12],[w2,w0,w360,w4,w1,w3],[w38,w0,w4,w64,w1,w3],[w2,w0,w4,w1,w361,w3],[w38,w104,w0,w4,w1,w3],[w362,w2,w0,w4,w1,w3],[w38,w2,w0,w4,w1,w109],[w363,w2,w0,w4,w1,w3],[w38,w160,w0,w4,w1,w3],[w38,w161,w0,w4,w1,w3],[w38,w158,w0,w4,w1,w3],[w38,w89,w0,w4,w1,w3],[w38,w2,w0,w41,w1,w3],[w38,w24,w2,w0,w1,w3],[w38,w107,w0,w4,w1,w3],[w19,w2,w0,w206,w1,w3],[w364,w2,w0,w4,w1,w3],[w2,w0,w4,w162,w15,w3],[w37,w2,w0,w4,w162,w3],[w207,w2,w0,w4,w15,w3],[w2,w0,w4,w365,w1,w3],[w366,w2,w0,w4,w1,w3],[w32,w72,w2,w0,w1,w15],[w86,w72,w2,w0,w4,w1],[w367,w2,w0,w4,w1,w3],[w368,w2,w0,w4,w1,w3],[w72,w2,w0,w4,w1,w69],[w208,w2,w0,w4,w1,w3],[w0,w4,w369,w64,w1,w3],[w208,w0,w4,w64,w1,w3],[w0,w4,w64,w1,w3,w12],[w29,w0,w4,w64,w1,w3],[w87,w0,w1,w15,w3],[w87,w49,w0,w1,w3],[w87,w0,w4,w1,w3,w12],[w29,w87,w0,w4,w1,w3],[w2,w0,w1,w15,w3,w209],[w210,w2,w0,w1,w15,w3],[w210,w2,w0,w1,w3],[w2,w0,w1,w125,w3],[w2,w0,w48,w1,w88,w3],[w370,w2,w0,w4,w1,w3],[w24,w2,w0,w48,w1,w3],[w2,w0,w4,w371,w1,w3],[w2,w0,w4,w1,w3,w372],[w2,w0,w1,w15,w3,w69],[w2,w0,w1,w123,w15,w3],[w2,w0,w1,w123,w3],[w0,w4,w1,w63,w15,w3],[w163,w0,w4,w1,w15,w3],[w373,w2,w0,w4,w1,w3],[w86,w2,w0,w4,w1,w12],[w2,w0,w4,w1,w374,w3],[w86,w29,w2,w0,w4,w1],[w375,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w109,w12],[w29,w2,w0,w4,w1,w109],[w19,w2,w0,w1,w3,w69],[w2,w0,w1,w125,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 65) (nx := s18_x_4) (decHints s18_P 176 [811807469687112176,7309770324769370491,9360545651828871284,8554903610116717265,1542013064514117989,11669250689934142806,16302768424018805121,9300566213967483824,12844010003112593425,17877057997064640696,6102931724134727637,5865106647163739974,1262334042003543222,6207742690814732312,34707124561]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w19,w0,w4,w1,w63,w3],[w163,w19,w0,w4,w1,w3],[w19,w2,w0,w1,w70,w3],[w19,w24,w2,w0,w1,w3],[w19,w2,w0,w211,w1,w3],[w376,w2,w0,w4,w1,w3],[w24,w2,w0,w1,w3,w69],[w37,w2,w0,w1,w123,w3],[w37,w2,w0,w1,w97,w3],[w37,w2,w0,w1,w88,w3],[w377,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w378,w3],[w2,w0,w4,w164,w3,w12],[w129,w2,w0,w4,w3,w12],[w20,w129,w2,w0,w4,w3],[w0,w4,w1,w96,w3,w44],[w379,w0,w4,w1,w3,w44],[w0,w4,w1,w96,w3],[w380,w2,w0,w4,w1,w3],[w2,w0,w4,w108,w3,w12],[w20,w2,w0,w4,w108,w3],[w2,w0,w4,w155,w3,w12],[w32,w24,w2,w0,w1,w3],[w32,w2,w0,w126,w1,w3],[w149,w2,w0,w4,w1,w3],[w381,w81,w0,w4,w1,w3],[w149,w81,w0,w4,w1,w3],[w24,w2,w0,w1,w88,w3],[w0,w382,w4,w1,w63,w3],[w383,w0,w4,w1,w63,w3],[w384,w2,w0,w1,w70,w3],[w385,w2,w0,w1,w70,w3],[w2,w0,w41,w47,w1,w12],[w24,w2,w0,w47,w1,w12],[w100,w2,w0,w4,w1,w12],[w100,w2,w0,w4,w1],[w130,w0,w4,w1,w3,w110],[w130,w2,w0,w41,w1,w3],[w24,w130,w2,w0,w1,w3],[w2,w0,w41,w1,w3,w110],[w24,w2,w0,w1,w3,w110],[w2,w0,w386,w1,w3,w12],[w201,w2,w0,w1,w3,w12],[w2,w0,w387,w1,w3,w12],[w2,w0,w388,w1,w3,w12],[w131,w89,w0,w4,w1,w3],[w131,w2,w0,w41,w1,w3],[w131,w24,w2,w0,w1,w3],[w89,w2,w0,w41,w1,w3],[w24,w89,w2,w0,w1,w3],[w2,w0,w41,w1,w3,w165],[w24,w2,w0,w41,w1,w3],[w20,w2,w0,w41,w1,w12],[w20,w2,w0,w41,w1,w3],[w212,w24,w2,w0,w1,w3],[w20,w24,w2,w0,w1,w12],[w20,w24,w2,w0,w1,w3],[w24,w2,w389,w0,w1,w3],[w24,w390,w2,w0,w1,w3],[w195,w2,w0,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 65) (nx := s18_x_4) (decHints s18_P 155 [816993674287280290,4563367316565334123,3718033014756147636,2643813854040143423,12258999083328481893,15128918530170433474,10662342086339542946,1635009104246907554,9359314214528692472,4715340759602762817,7723941777672080927,12968133503861923595,822949206765013784,13164232125738378740,12808007762208634544,110768]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := ((s18_d_5_0 ++ (s18_d_5_1 ++ s18_d_5_2)) ++ (s18_d_5_3 ++ (s18_d_5_4 ++ s18_d_5_5)))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append s18_l_5_0 (LevelN_append s18_l_5_1 s18_l_5_2)) (LevelN_append s18_l_5_3 (LevelN_append s18_l_5_4 s18_l_5_5)))
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 380 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w2,w0,w4,w1,w106,w3],[w150,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w196],[w39,w0,w4,w1,w3,w17],[w39,w2,w0,w1,w15,w3],[w49,w39,w2,w0,w1,w3],[w39,w2,w0,w4,w47,w1,w3],[w39,w2,w0,w4,w1,w3,w12],[w20,w39,w2,w0,w4,w1,w3],[w29,w39,w2,w0,w4,w1,w3],[w0,w4,w35,w1,w9,w3],[w16,w0,w4,w35,w1,w3],[w2,w0,w4,w132,w35,w1,w3],[w2,w0,w4,w132,w1,w3],[w2,w0,w4,w1,w187,w3],[w120,w2,w0,w4,w35,w1,w3],[w120,w2,w0,w4,w1,w3],[w391,w2,w0,w4,w1,w3],[w2,w0,w4,w392,w35,w1,w3],[w2,w0,w4,w1,w3,w197],[w127,w2,w0,w4,w35,w1,w3],[w127,w2,w0,w4,w1,w3],[w2,w0,w4,w35,w47,w1,w3],[w2,w0,w4,w35,w1,w3,w12],[w20,w2,w0,w4,w35,w1,w3],[w29,w2,w0,w4,w35,w1,w3],[w2,w0,w4,w1,w393,w3],[w2,w0,w4,w152,w1,w3],[w2,w0,w4,w1,w3,w25],[w2,w0,w4,w1,w25],[w2,w0,w4,w394,w1],[w43,w0,w4,w1,w9,w3],[w43,w2,w0,w1,w15,w3],[w19,w43,w2,w0,w1,w3],[w43,w2,w0,w33,w1,w3],[w43,w49,w2,w0,w1,w3],[w43,w2,w0,w4,w47,w1,w3],[w43,w2,w0,w4,w1,w3,w12],[w20,w43,w2,w0,w4,w1,w3],[w29,w43,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w84,w3],[w2,w199,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w153]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 380) (nx := s18_x_5) (decHints s18_P 1042 [33503222522839296,13836150353099580677,8439185985660707070,3251602098790663782,1807913807363891241,6269141995744787729,16238606003236918864,15207035295201269171,8101983909622980109,3124138231724714765,15100869996430835012,9302408287892873163,3467549272664904065,1230627383211399259,2887235851644918781,504719399962283786,1658836511772250383,11678430898814782511,2716075252206691824,17416318883323568378,3680302920188769274,1360216774826726201,31533376891570928,500026009017589657,112879920022252667,6239270749060305689,4900199497465435737,12804934283460538931,14069721007524303696,7798387444396536374,7302235025129193247,2374016097412607775,14068609439538881823,4968023197705302518,10604925255814624563,835774604862812914,3761389132415397915,1948663475504099827,4115221627839800629,3421711111340974579,8963957864650572592,3716911796453376341,4062095087356620668,213859135559759811,3053214133989278532,231125295741104290,17452135350422157575,389390975524446938,8210625350649278565,8070612025465646767,14501995452171642725,5612179165559058,16181981773849788914,7450472232705197943,3119903805491247647,4547744968021319604,17974421795524002803,8782250102140625011,17489798708670105344,18311427954027181203,431798418478350128,5556914176473378311,6848008006960039124,8072544005909978895,17397177975635197808,3189732241581342758,14122356819879764468,17080820829748671691,12773019097421380369,13348583523847602463,1261316703073607101,2304641260112165656,1061467362460154812,2036824471666497553,4922350915534721332,17559729647497004083,17305920542987729702,1443127080974753819,8082818328397365034,1443128180049965121,4715271335031684906,230188332014255914,9678659004601398019,17370666341955424598,214780763603124195,383200041562018563,9300655338525102097,217078889333200913,1623079623083524371,10912110226206425345,71615]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w45,w0,w4,w1,w3,w17],[w38,w45,w0,w4,w1,w3],[w45,w2,w0,w4,w47,w1,w3],[w45,w2,w0,w4,w1,w3,w12],[w20,w45,w2,w0,w4,w1,w3],[w29,w45,w2,w0,w4,w1,w3],[w2,w0,w4,w154,w1,w3],[w2,w0,w4,w1,w3,w101],[w40,w0,w4,w1,w9,w3],[w40,w2,w0,w4,w1,w15,w3],[w19,w40,w2,w0,w4,w1,w3],[w40,w2,w0,w33,w4,w1,w3],[w40,w2,w0,w4,w1,w3,w44],[w32,w40,w2,w0,w4,w1,w3],[w49,w40,w2,w0,w4,w1,w3],[w40,w2,w0,w4,w1,w3,w12],[w29,w40,w2,w0,w4,w1,w3],[w21,w0,w4,w1,w9,w3],[w0,w4,w1,w9,w3,w17],[w38,w0,w4,w1,w9,w3],[w2,w0,w48,w4,w1,w9,w3],[w2,w0,w4,w1,w9,w15,w3],[w19,w2,w0,w4,w1,w9,w3],[w37,w2,w0,w4,w1,w9,w3],[w2,w0,w119,w4,w1,w9,w3],[w67,w2,w0,w4,w1,w9,w3],[w67,w2,w0,w4,w1,w3],[w2,w0,w33,w4,w1,w9,w3],[w2,w0,w4,w1,w9,w3,w44],[w32,w2,w0,w4,w1,w9,w3],[w49,w2,w0,w4,w1,w9,w3],[w2,w0,w4,w47,w1,w9,w3],[w2,w0,w4,w1,w9,w3,w12],[w20,w2,w0,w4,w1,w9,w3],[w29,w2,w0,w4,w1,w9,w3],[w2,w0,w4,w1,w395,w9,w3],[w2,w0,w4,w1,w3,w110],[w85,w2,w0,w4,w1,w9,w3],[w85,w2,w0,w4,w1,w3],[w2,w0,w4,w157,w1,w3],[w2,w0,w4,w1,w3,w98],[w16,w21,w0,w4,w1,w3],[w16,w0,w4,w1,w3,w17],[w16,w2,w0,w48,w4,w1,w3],[w16,w2,w0,w4,w1,w15,w3],[w16,w19,w2,w0,w4,w1,w3],[w16,w37,w2,w0,w4,w1,w3],[w16,w2,w0,w33,w4,w1,w3],[w16,w2,w0,w4,w1,w3,w44],[w32,w16,w2,w0,w4,w1,w3],[w16,w49,w2,w0,w4,w1,w3],[w16,w2,w0,w4,w47,w1,w3],[w16,w2,w0,w4,w1,w3,w12],[w20,w16,w2,w0,w4,w1,w3],[w16,w29,w2,w0,w4,w1,w3],[w21,w2,w0,w4,w36,w1,w3],[w21,w2,w0,w36,w1,w3],[w2,w0,w4,w36,w1,w3],[w2,w0,w36,w1,w3],[w21,w82,w2,w0,w4,w1,w3],[w21,w82,w2,w0,w1,w3],[w82,w2,w0,w1,w3],[w21,w2,w0,w4,w1,w3,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 380) (nx := s18_x_5) (decHints s18_P 1095 [2464352346122189427,1957705858442535475,414331389914852147,6655178820631593024,2417290789584859170,4551480537084275055,17397576821917189886,10862447036224762310,3057947525982005871,8527091279079077344,1269574485229895798,8494060407920260131,18284446697331716103,15050820227611619819,17428969219495366130,8069312335296266454,574490910382321679,1761175696497918232,18136295441127446673,288583908196811483,17402032186244661711,2877839533903966694,9182901155482665072,4109519984153024500,5715595913770467123,1005210439855955760,6697329515296725890,17522154967832082291,42770486709604116,2531641131724865337,218089269547758048,2307467842711314551,17513443179029884978,220729439359705613,972522558425477232,3474556940525760627,17344224676061413744,6144711188185887735,9154450786616344883,5728309397071086399,94319338127687039,4093511412047091735,4850110690274773008,16074222073789050931,17452019217647073264,10389961725529190348,2526466532755612167,10317448640662992650,11673363152703193857,10316093626315206659,17429814069781606450,3826714927110495032,2158140325978400101,10102144817837612064,7377229686109319471,10102453582424003980,14465895236620202287,2950296499617993464,8072534542269118944,2408354075562800128,8277747429475884532,4717791705446049029,703180086382382913,2159765399057201408,687062867219963808,2319401130549248119,5724198303647669744,17370910643478025460,17874797448298176797,1166454847890427879,17875075819604865227,9351722113692135752,10308863920454043536,310672566222491413,290510840032992759,1607511289414488543,6121087850372983024,1121137377073503728,8103365520383949575,216793980977744368,2440815719502438146,11241723138130640117,513937199715033632,5706917373734461296,12913930315409075225,10599590277409878481,1958101442895231475,235254931154218137,3188753053384176387,15440123292636420932,17628483754468094129,2158385378877895769,4373871665759761122,12947881899937708340,10507377604425927484,12804508592108150043,17446369520818180528,16109712178411675124,1006276979975537201,9813681329587559203,13038821549901287736,1007004415375323359,4446057237426805539,16111731124379431899,17451356218418238769,123296485072697]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w2,w0,w4,w1,w3,w102],[w396,w2,w0,w4,w1,w3],[w21,w2,w159,w0,w4,w1,w3],[w21,w2,w0,w4,w1,w15,w3],[w19,w21,w2,w0,w4,w1,w3],[w21,w2,w0,w33,w4,w1,w3],[w21,w2,w0,w4,w1,w3,w44],[w32,w21,w2,w0,w4,w1,w3],[w49,w21,w2,w0,w4,w1,w3],[w21,w2,w0,w4,w1,w3,w12],[w29,w21,w2,w0,w4,w1,w3],[w2,w0,w4,w205,w1,w3],[w2,w0,w4,w1,w397,w3],[w398,w2,w0,w4,w1,w3],[w77,w2,w0,w48,w4,w1,w3],[w77,w2,w0,w4,w1,w15,w3],[w19,w77,w2,w0,w4,w1,w3],[w37,w77,w2,w0,w4,w1,w3],[w2,w0,w48,w4,w1,w3,w17],[w2,w0,w4,w1,w15,w3,w17],[w19,w2,w0,w4,w1,w3,w17],[w37,w2,w0,w4,w1,w3,w17],[w2,w0,w33,w4,w1,w17],[w2,w0,w4,w1,w3,w17,w44],[w32,w2,w0,w4,w1,w3,w17],[w32,w2,w0,w4,w1,w17],[w2,w0,w71,w4,w1,w3,w17],[w2,w0,w71,w1,w3,w17],[w2,w0,w71,w1,w3],[w18,w2,w0,w4,w1,w3,w17],[w18,w2,w0,w4,w1,w3],[w18,w2,w0,w1,w3,w17],[w18,w2,w0,w1,w3],[w2,w0,w4,w1,w3,w17,w12],[w20,w2,w0,w4,w1,w3,w17],[w2,w0,w4,w68,w1,w3,w17],[w2,w0,w4,w68,w1,w3],[w62,w2,w0,w4,w1,w3,w17],[w62,w2,w0,w4,w1,w3],[w2,w0,w4,w128,w1,w3],[w2,w0,w4,w1,w99,w3],[w2,w0,w4,w124,w1,w3],[w38,w2,w0,w48,w4,w1,w3],[w38,w2,w0,w4,w1,w15,w3],[w38,w19,w2,w0,w4,w1,w3],[w38,w37,w2,w0,w4,w1,w3],[w38,w2,w0,w4,w1,w3,w44],[w38,w32,w2,w0,w4,w1,w3],[w38,w2,w0,w4,w1,w3,w12],[w38,w20,w2,w0,w4,w1,w3],[w2,w0,w4,w206,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 380) (nx := s18_x_5) (decHints s18_P 1082 [217079393958937135,12403742610306114291,10670178346838860533,6140207520292143625,14092626571644761137,16111939185425331002,3120794373386777904,446102601927329539,17372664489596423415,1448030518365094685,11753816068313707331,1630048644967106353,1447914990517558770,346587084396551978,8086211146129022455,394593256730648362,2158350602577864037,2383037804495577843,8527091250996717024,5899783819083650822,2170736412319573607,2157366206418875104,1477469859030700052,4908343533605089344,3593733024683880449,12358166567922298911,3131160562684200707,216409387022163441,4746664205850310679,14131716400396387131,275878398830652331,17590483125018943239,3036061228349272287,1509475193514492426,17450087509549524047,12246486651734005021,3470939889278692255,12876400469194769168,194411544831928346,13414816100812729131,2473868517173865386,13569252404195175211,3107672124948759218,12876919988099348227,11749312754839908658,14551661851957998379,9309252459092187931,16076781047486579585,2167282026102863697,4301882381045542424,2158831576612439521,1297160000024731541,12246343681174617404,4765441944353853919,5899507933206963280,4268298727367907659,12759224994327968212,12732735818544979008,4959622025667539904,4410225930057523195,3688353521010154523,12907630937543226161,14058860469311708735,17527255344025285425,12967303632725468445,16087351224279189971,16284276562061115489,3729458899745111988,18100830977807348539,1953448691151614899,16139559776460413963,730439638625153633,5052460859156405751,8084809113102644271,2160087559699444480,1006662129595572133,5899570281570304723,558058447863881207,16857987702898360978,13735866050080761211,671865376836162583,2158367284980061954,6467206462229831557,158492682742927205,1099152925865778208,9664159235838691780,391825808808755936,7052356022646039909,5431868132998116425,6230255608390581297,1450053278291658320,2937243479376064516,7450484306320855520,512839992037827845,4233947224362402193,248224652171091442,8090468218689691121,104110308405285248,17350966447373934340,1734016827009296157,12477347972106685873,11462813617257050331,9313689250735185823,8121993372316664129,17487941475592374208,2157416819125700381,8131000571734798375,11747851795588608479,11560749168300793330,6220133141772974626,4765232676634535590,90353622815995026]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_3 : List (List Nat) := [[w2,w0,w4,w1,w162,w3],[w207,w2,w0,w4,w1,w3],[w72,w2,w0,w48,w4,w1,w3],[w72,w2,w0,w4,w1,w15,w3],[w19,w72,w2,w0,w4,w1,w3],[w37,w72,w2,w0,w4,w1,w3],[w32,w72,w2,w0,w4,w1],[w2,w0,w4,w64,w1,w3],[w0,w4,w64,w1,w3],[w87,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w209],[w2,w0,w48,w1,w15,w3],[w49,w2,w0,w48,w1,w3],[w2,w0,w48,w4,w1,w3,w12],[w29,w2,w0,w48,w4,w1,w3],[w399,w2,w0,w4,w1,w15,w3],[w104,w2,w0,w4,w1,w15,w3],[w104,w2,w0,w4,w1,w3],[w37,w2,w0,w1,w15,w3],[w2,w0,w1,w15,w3,w44],[w32,w2,w0,w1,w15,w3],[w2,w0,w4,w47,w1,w15,w3],[w2,w0,w4,w1,w15,w3,w12],[w20,w2,w0,w4,w1,w15,w3],[w29,w2,w0,w4,w1,w15,w3],[w2,w0,w4,w1,w400,w15,w3],[w2,w0,w4,w1,w3,w165],[w86,w2,w0,w4,w1,w15,w3],[w86,w2,w0,w4,w1,w3],[w2,w142,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w109],[w19,w37,w2,w0,w1,w3],[w19,w2,w0,w1,w3,w44],[w19,w2,w0,w4,w47,w1,w3],[w19,w2,w0,w4,w1,w3,w12],[w20,w19,w2,w0,w4,w1,w3],[w19,w29,w2,w0,w4,w1,w3],[w37,w2,w160,w0,w4,w1,w3],[w2,w160,w0,w4,w1,w3],[w37,w401,w2,w0,w4,w1,w3],[w37,w2,w0,w4,w1,w3,w69],[w2,w0,w4,w1,w3,w69],[w402,w2,w0,w4,w1,w3],[w37,w2,w0,w4,w403,w1,w3],[w37,w2,w0,w33,w1,w3],[w37,w49,w2,w0,w1,w3],[w37,w2,w0,w4,w1,w3,w12],[w29,w37,w2,w0,w4,w1,w3],[w2,w0,w4,w202,w1,w3],[w2,w0,w4,w1,w97,w3],[w203,w2,w0,w4,w1,w3],[w404,w2,w0,w4,w1,w3,w44],[w161,w2,w0,w4,w1,w3,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_3 : LevelN true s18_T 6 s18_d_6_3 := levelStep_fast (nl := 380) (nx := s18_x_5) (decHints s18_P 1085 [7289817214573622178,2158211441795343722,3674974687420563784,153478720674753104,2157825285594685474,3541660952044906840,16084638991177273456,2159202800723305857,2425221322815435400,2157871909052553328,16075647806203176120,12817983421197030529,9808262376148058658,12174237913973907789,5842091335588519411,10380823604639454801,1769372423027892992,17557550989543072129,10511282749169723421,8072427445591072656,16095322535990752736,1554269175615034257,6219849392578560776,4474521811481917062,14632618574924585355,4720195824828095985,7574483453710245361,10511147205973815569,4256325035199372793,10034443385126329841,17875530817406049777,10511262756096817437,3051503145891891997,4617342387348521345,6009599961739669315,16077869362268881669,16085607948359974545,1941525445327124081,17950773199307060251,12760862357552869556,4674539271005080388,1244176631538663603,12759018948876443209,1881924797334098204,9302334692702257473,4187770005571637633,4903844545345921560,2396295561402745250,11696989485116899608,8799456024856695937,17344008421402518145,17343558630836809770,14743453003116004650,4927777754031082436,6177925377911960324,17739604458034304065,14280741776972177289,2158809576691137483,5893227375637893498,14051515615493384293,9302203896545882630,3472423875441188737,1623079623085398033,13997937637539831614,12772509298810491164,9339236231719476116,14564061895113933080,1734323177491370463,11664158236895943064,11682233937990131197,2157647676314329567,14707112688348159755,12817105084624118305,4819838116379505681,6224930519916606265,2500024674277196848,3581398796387595183,2159247170464319296,18286636769389724921,8282967491917898781,8283769475949386972,11664315467003880805,2158372434119771323,229758490084219707,13674217389813032517,4952068089623889840,10068839585351392298,5409133343353282033,17875210322023776587,4270619385239001885,5094098180785836356,11867179316916826388,17588841608677760498,1736156529536645405,5859484577070911793,3463286908518827606,17402225629032734521,1238543297357643531,1735722411687483521,2716197508026064657,1614123765199675665,11609709747382772053,4040328202954506513,1966652674704896004,77]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_4 : List (List Nat) := [[w161,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w44,w12],[w20,w2,w0,w4,w1,w3,w44],[w2,w0,w4,w164,w1,w3,w44],[w2,w0,w4,w164,w1,w3],[w129,w2,w0,w4,w1,w3,w44],[w129,w2,w0,w4,w1,w3],[w2,w158,w0,w4,w1,w3],[w2,w0,w4,w1,w108,w3],[w2,w0,w4,w155,w1,w3],[w32,w2,w0,w4,w1,w3,w12],[w32,w20,w2,w0,w4,w1,w3],[w2,w81,w0,w4,w1,w3],[w81,w0,w4,w1,w3],[w405,w0,w4,w1,w3],[w2,w0,w4,w1,w88,w3],[w2,w0,w406,w4,w1,w3],[w2,w0,w4,w1,w63,w3],[w0,w4,w1,w63,w3],[w163,w0,w4,w1,w3],[w2,w0,w4,w1,w70,w3],[w2,w0,w1,w70,w3],[w156,w2,w0,w1,w3],[w2,w0,w4,w47,w1,w12],[w130,w2,w0,w4,w1,w3,w12],[w2,w0,w4,w1,w3,w12,w110],[w131,w2,w0,w4,w1,w3,w12],[w89,w2,w0,w4,w1,w3,w12],[w89,w2,w0,w4,w1,w3],[w2,w0,w41,w4,w1,w3,w12],[w2,w0,w41,w1,w3,w12],[w2,w0,w41,w1,w3],[w2,w0,w4,w1,w3,w12,w165],[w212,w2,w0,w4,w1,w3,w12],[w24,w2,w0,w4,w1,w3,w12],[w24,w2,w0,w4,w1,w3],[w24,w2,w0,w1,w3,w12],[w24,w2,w0,w1,w3],[w20,w2,w0,w4,w1,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_4 : LevelN true s18_T 6 s18_d_6_4 := levelStep_fast (nl := 380) (nx := s18_x_5) (decHints s18_P 951 [17510593851526886707,17528910254322191133,12631173850456897309,2158376621983453620,1243420194013044635,13483207333681951044,13091709971169325535,555542839074439463,8888684034795888531,1708464707026119013,4939194564476474002,14493007572969136402,7303924021035565820,2383041997491824687,14756096418712661964,13483208501279097596,14347892169708241169,16084905142061131089,1734309239317348273,9300781002066472184,16095328602401703505,581734294009802945,5861019647951565571,12759140716816896390,3067727460333003028,2144066555341750751,16080737695520907032,11809023995823034817,2878718460780294818,3847945816411207923,1395022916510040880,3034901346301649152,2158338155440250667,11685273281851421548,16297152817263720162,6662477995523309058,3474240344644797892,2478428308831380016,2157623472883929567,1432878657557501097,5933112434570699042,2455061323116096038,8012219478026626113,2678134219922684212,218777736190780773,16331708809850265602,2159997318460465043,17526072593879085980,16172433984205480564,16329667279016819061,16298580613793910694,10531287668331031203,1302693946915954164,16109551638526176801,16331146040079305665,6786821143770948261,2961678397425602529,2461830897223602462,16130800891260477994,945192704955461313,2159194671403999778,4103655699946528557,16095053580622340635,11536249306950268625,5695639358557462002,18145530048686190643,7708704468714048797,3833668420890648347,13835656272308156006,8205333266663944250,1975662618489875197,2292859186061467042,2158017929637386159,3413127213465329485,9321634494947365625,2159961694876020609,2157480072206846940,9164288809173638958,10075429743687044596,9647145701560574431,3323082411182491105,13041613056095751051,6713201979535597049,16075621522058822111,12613468805127119841,7378110269578403655,798505000095728980,5310882809706721036,16072233312253132980,2158432862651501713,14533500255257805884,14780239833842130416,12731897945948869087,17014019678083789033,6781841478967746379,16275805514267681247,13969965592410327879,5423373948904660808,1005849777210825483,3408067260842106863,796181706959166964,885814171060116379,12619830206931114827,2729708238327654328,34]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_5 : List (List Nat) := [[w20,w2,w0,w4,w1,w12],[w20,w2,w107,w0,w4,w1,w3],[w2,w107,w0,w4,w1,w3],[w20,w407,w2,w0,w4,w1,w3],[w20,w2,w0,w4,w126,w1,w3],[w2,w0,w4,w126,w1,w3],[w20,w2,w0,w408,w4,w1,w3],[w20,w29,w2,w0,w4,w1],[w2,w151,w0,w4,w1,w3],[w2,w0,w4,w211,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_5 : LevelN true s18_T 6 s18_d_6_5 := levelStep_fast (nl := 380) (nx := s18_x_5) (decHints s18_P 198 [8902199986038629017,16275760692399222681,3331020706443137572,3915088785422128495,631350572343301478,3583088058564721071,11679118865163487120,6071700038910390027,12613188010285356628,1301862182379885642,2157956672685349828,12259536620121631245,8222995938766136034,4841672336273134114,2449994052483473887,7288409899827061418,2457590956244494949,8877362241]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := ((s18_d_6_0 ++ (s18_d_6_1 ++ s18_d_6_2)) ++ (s18_d_6_3 ++ (s18_d_6_4 ++ s18_d_6_5)))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append (LevelN_append s18_l_6_0 (LevelN_append s18_l_6_1 s18_l_6_2)) (LevelN_append s18_l_6_3 (LevelN_append s18_l_6_4 s18_l_6_5)))
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 259 = s18_d_6.length := by decide +kernel
def s18_d_7_0 : List (List Nat) := [[w39,w2,w0,w4,w1,w3],[w2,w0,w4,w35,w1,w3],[w43,w2,w0,w4,w1,w3],[w45,w2,w0,w4,w1,w3],[w40,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w9,w3],[w16,w2,w0,w4,w1,w3],[w21,w2,w0,w4,w1,w3],[w77,w2,w0,w4,w1,w3],[w2,w0,w4,w1,w3,w17],[w38,w2,w0,w4,w1,w3],[w72,w2,w0,w4,w1,w3],[w2,w0,w48,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 259) (nx := s18_x_6) (decHints s18_P 928 [1154335888978039520,16208456072519602176,6774759504725680128,6782156131509760007,22782422033497389,10173682204501085519,17800285044736012496,5721630256336425172,5832290224953061485,1446803439258760967,17560361916180321236,14048239139055279872,2165439110735449379,5832167358701395973,17429153690072510464,1864739775245213489,8493912075238907648,1509534104298852161,14266101411084198388,5838484127879597841,8210363227718090757,576478486523998481,284574512891040000,1190922208906777584,10518191418721202439,6946239826927680031,4504432582612224,11385662865374447119,17975520259489006399,18239424517339692867,31790050737125763,17294739495449529935,220501504378994739,8103962563054707699,17656205044065177167,1082804507605628272,14123112397875933303,17469203182886780223,12372182046043915,6626606273753201648,3315273227390828338,1004303062212304981,16068851231464882427,17789233225525100736,16172434362354040966,13814502408308027253,16644582650987661049,8432725530200439999,17380892959439220559,3661671812934057947,13768859617999056911,17578407997621862415,1103100850075193567,607704684953612336,17802535196454486787,5724204933308281076,17568310119839661983,3316196976400498471,5543931486601764949,8642408131332149248,16172434430963352064,16323281795895283573,733992383293165317,17339970172692214976,8651136578889974678,540696538004467568,8467036723550910479,18050312917076047110,18338613687140929463,4165599917274624636,13617424361751392527,15920797514608406751,16140055811681369807,5766303382370127344,281539147399173,9290926039301620111,5616168594175200,16172434156078107455,6409905537759219573,5726593173628657138,465667866265330211,2387515840474981714,793160347220565794,217020518474187294,752284786816451104,14996415627932409970,1360818202071069775,2157524516782282782,6887095856251601185,10315769270431753982,6779629469361902872,10309048575016328728,14481009836291133722,931897875961]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w2,w0,w4,w1,w15,w3],[w19,w2,w0,w4,w1,w3],[w37,w2,w0,w4,w1,w3],[w2,w0,w33,w4,w1,w3],[w2,w0,w4,w1,w3,w44],[w32,w2,w0,w4,w1,w3],[w49,w2,w0,w4,w1,w3],[w2,w0,w4,w47,w1,w3],[w2,w0,w4,w1,w3,w12],[w20,w2,w0,w4,w1,w3],[w29,w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 259) (nx := s18_x_6) (decHints s18_P 823 [4967735441614217457,1727060045205541391,11609699622901584351,2314281207258091999,1179680431014740447,9628965489446290936,9334289764942513430,17610468799879909471,16221387415688204176,1869169170211344660,17663644975648416223,76968141565010985,17501359125758563601,9358797860049588640,10087006895166583521,1463468648925819343,17371403276743743582,16098668409028415817,4625724523263577633,7016473048553222159,11598545049604789894,4841896416319258897,17908861964593789775,17993847810667319573,1805685406138027911,1770179730215100177,1607575134867130639,8295054457468697073,9358923257602055673,3404176073030570001,2462617695920996127,7012493096674012287,2158316611571147105,3319735405044109747,12750005150922381215,2015148714495205256,2666658572955090031,3593595498525438431,2733985900461759998,1779187432366956417,7516903993366357496,1244294350662361695,1449578820792099090,5210457244086574578,2167711222825089871,6995515261763837712,1675865994097137174,9358956050193178385,2485894585668203233,6780608109761855103,2801767961916366360,4746549924938630386,2108211299778567675,12750294529534747269,17590481951249003042,7058339981857137121,2171719890530960369,1738813981497299233,1257381655124439336,10807759301618307362,2400945446221522975,3014865004687695648,2748643993358510702,4980403643386159778,5762629649072779794,16299355957609357978,17446783480152903923,9216323547033051045,17326788068626976548,2157388177562633501,6891260660493180837,3246860933262604835,11900381382257631010,6482737535875692022,17493371018321342943,18325674465170670877,2157512422276986141,7052415043733937942,17501642310631501604,2161058258603478850,18037489773546043782,16075974632064837189,7052554526080760417,17496754135669809692,13111772901682424512,17334119446733625887,18024636760919581236,6855090026464735813,17384421405590855572,3431502325996462729,7085606981293765122,2519233967087052322,3421937807123227154,17795533993972581885,15633932342587696511,7937930655858291103,12191]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7 : List (List Nat) := (s18_d_7_0 ++ s18_d_7_1)
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append s18_l_7_0 s18_l_7_1)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 24 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 24) (nx := s18_x_7) (decHints s18_P 37 [1102503393778557413,5825643474117972703,13663144352361567790,17370122010544500767,145976209237]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 3334655559063770
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,4,7,11,14,16,19],[0,5,9,10,18,20,23,24,27])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,16,128,2048,16384,65536,524288]
def s19_QM : List Nat := [1,32,512,1024,262144,1048576,8388608,16777216,134217728]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [102368]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 7668058320836127338
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64]
def s20_QM : List Nat := [1,4,16,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,1,2,5]]
def s20_d_1 : List (List Nat) := [[w2,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 1 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[w2,w78,w0],[w2,w78],[w409,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 1) (nx := s20_x_1) (decHints s20_P 1 [0]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 3 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 3) (nx := s20_x_2) (decHints s20_P 5 [274960]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 1941081057943100144
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,512,2048,4096]
def s21_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s21_d_2 : List (List Nat) := [[w42,w4,w132]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [4]) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w2,w0,w4,w132]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 1 [3]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w39,w2,w0,w4,w1],[w2,w0,w4,w35,w1],[w43,w2,w0,w4,w1],[w45,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 12 [35597245875458]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 20 [3315741795555475968,504507906]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12080239767907050
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s22_B s17_B s17_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,6,9,17],[0,2,4,10,12,22,25])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,64,512,131072]
def s22_QM : List Nat := [1,4,16,1024,4096,4194304,33554432]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 127 4 7 128 2113665 268435455 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 16918047947215141624
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[3,4,5,6,9,22,29],[1,2,8,17,21,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,512,4194304,536870912]
def s23_QM : List Nat := [2,4,256,131072,2097152,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 63 7 6 64 69810262081 4398046511103 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_4 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 4471490452906700
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,9,13,14,15,16],[0,1,5,8,10,11,12,20,24,25,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,512,8192,16384,32768,65536]
def s24_QM : List Nat := [1,2,32,256,1024,2048,4096,1048576,16777216,33554432,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 6 11 2048 36046397799139329 (ofL [1152921504606846975,63]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [126944]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 845509778938256042
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,7,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,5,9,12,15,16,19,23,27],[0,4,8,13,18,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,32,512,4096,32768,65536,524288,8388608,134217728]
def s25_QM : List Nat := [1,16,256,8192,262144,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 9 6 64 285942833483841 18014398509481983 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [114656]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 168600195374185724
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,18,26),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,3,4,10,13,18,20,25],[0,19,21,24,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,1024,8192,262144,1048576,33554432]
def s26_QM : List Nat := [1,524288,2097152,16777216,67108864,134217728,268435456,536870912]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [139232]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 12379549854082072320
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,26,27),(1,16,18),(2,24,28),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[8,10,12,23,24,27,29],[0,2,7,21,26,28])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [256,1024,4096,8388608,16777216,134217728,536870912]
def s27_QM : List Nat := [1,4,128,2097152,67108864,268435456]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 7 6 64 69810262081 4398046511103 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [151520]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 8902333335314592
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[5,15,16,17,18,20],[0,1,4,11,14,21,22,24,25,26,28,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [32,32768,65536,131072,262144,1048576]
def s28_QM : List Nat := [1,2,16,2048,16384,2097152,4194304,16777216,33554432,67108864,268435456,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4095 6 12 4096 (ofL [281543712968705,1]) (ofL [1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w2,w0,w4,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [143328]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 2463520898557476676
def s29_R : List Nat := [0,1,2,3,4,5]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,32,36),(3,0,8),(4,11,27),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (5787125522518507520,4,[1,3,5],false) := mkSlice (w := 20) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (88304527626320,4,[1,3,5],false) := mkSlice (w := 4) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (18374966859414961920,6,[1,4,5,2,0],true) := mkSlice (w := 8) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (264913582878960,7,[3,0,5,1],false) := mkSlice (w := 4) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (1229764173535182848,4,[2,3,5],false) := mkSlice (w := 16) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (1229782937960972288,4,[2,4,3],false) := mkSlice (w := 32) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (52982716575792,4,[0,3,5],false) := mkSlice (w := 4) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (1085102592571150095,7,[3,0,5,1,4],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (23925373025976320,4,[2,1,5],false) := mkSlice (w := 16) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (1095216660480,4,[2,0,1],false) := mkSlice (w := 32) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (67553994426286080,4,[5,0,1],false) := mkSlice (w := 20) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (1030792151280,4,[5,0,1],false) := mkSlice (w := 4) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (281470681743360,7,[3,0,2,1],false) := mkSlice (w := 32) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (56294136348672,4,[0,2,3],false) := mkSlice (w := 32) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (17361376567555522560,7,[3,0,5,1],false) := mkSlice (w := 20) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_15 : SliceProp true s29_R s29_T (3472275313511104512,4,[0,3,5],false) := mkSlice (w := 20) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_16 : SliceProp true s29_R s29_T (23925738092625920,4,[2,4,1],false) := mkSlice (w := 32) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_17 : SliceProp true s29_R s29_T (93823560581120,4,[1,3,2],false) := mkSlice (w := 32) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_18 : SliceProp true s29_R s29_T (17361641481138401520,9,[3,4,0,5,1],false) := mkSlice (w := 4) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_19 : SliceProp true s29_R s29_T (18446744069414584320,8,[3,0,2,4,1],false) := mkSlice (w := 32) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_20 : SliceProp true s29_R s29_T (1229782938247303441,6,[2,4,3,5],false) := mkSlice (w := 0) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_21 : SliceProp true s29_R s29_T (18764712120593,4,[3,2,5],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_22 : SliceProp true s29_R s29_T (12297829382473034410,5,[3,2,5,4,1],false) := mkSlice (w := 1) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_23 : SliceProp true s29_R s29_T (23925738098196565,6,[2,4,1,5],false) := mkSlice (w := 0) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_24 : SliceProp true s29_R s29_T (14757395258967641292,5,[5,4,0,2,3],true) := mkSlice (w := 2) s29_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_25 : SliceProp true s29_R s29_T (365072220245,4,[1,2,5],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_26 : SliceProp true s29_R s29_T (18446462603027742720,8,[2,3,0,5,1],false) := mkSlice (w := 16) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_27 : SliceProp true s29_R s29_T (281470681808895,8,[3,0,2,5,1],false) := mkSlice (w := 0) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_28 : SliceProp true s29_R s29_T (6148914691236517205,7,[2,1,3,4,5],false) := mkSlice (w := 0) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_29 : SliceProp true s29_R s29_T (3689348814741910323,7,[0,2,4,3,5],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_30 : SliceProp true s29_R s29_T (71777214294589695,7,[2,4,5,0,1],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(5787125522518507520,4,[1,3,5],false),(88304527626320,4,[1,3,5],false),(18374966859414961920,6,[1,4,5,2,0],true),(264913582878960,7,[3,0,5,1],false),(1229764173535182848,4,[2,3,5],false),(1229782937960972288,4,[2,4,3],false),(52982716575792,4,[0,3,5],false),(1085102592571150095,7,[3,0,5,1,4],false),(23925373025976320,4,[2,1,5],false),(1095216660480,4,[2,0,1],false),(67553994426286080,4,[5,0,1],false),(1030792151280,4,[5,0,1],false),(281470681743360,7,[3,0,2,1],false),(56294136348672,4,[0,2,3],false),(17361376567555522560,7,[3,0,5,1],false),(3472275313511104512,4,[0,3,5],false),(23925738092625920,4,[2,4,1],false),(93823560581120,4,[1,3,2],false),(17361641481138401520,9,[3,4,0,5,1],false),(18446744069414584320,8,[3,0,2,4,1],false),(1229782938247303441,6,[2,4,3,5],false),(18764712120593,4,[3,2,5],false),(12297829382473034410,5,[3,2,5,4,1],false),(23925738098196565,6,[2,4,1,5],false),(14757395258967641292,5,[5,4,0,2,3],true),(365072220245,4,[1,2,5],false),(18446462603027742720,8,[2,3,0,5,1],false),(281470681808895,8,[3,0,2,5,1],false),(6148914691236517205,7,[2,1,3,4,5],false),(3689348814741910323,7,[0,2,4,3,5],false),(71777214294589695,7,[2,4,5,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_30
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,2,3),(1,5,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,0,3),(2,5,1)]),(8,[(0,0,2)]),(9,[(3,1,2)]),(10,[]),(11,[]),(9,[]),(12,[]),(13,[(3,0,2)]),(3,[(1,0,3),(2,4,1)]),(2,[(1,1,3),(0,5,2)]),(14,[(1,0,3),(3,4,2)]),(13,[]),(15,[]),(12,[(1,0,3),(0,4,2)]),(16,[]),(7,[(3,1,2),(0,1,3)]),(17,[]),(7,[]),(14,[]),(18,[]),(19,[]),(2,[(0,2,3)]),(12,[(1,0,1),(1,4,3)]),(2,[]),(7,[(2,1,3),(3,5,2)]),(4,[(0,0,2)]),(7,[(2,1,3),(3,5,4)]),(7,[(3,1,3),(1,5,0)]),(20,[]),(21,[]),(2,[(3,0,4)]),(6,[(3,0,1)]),(22,[(0,1,2)]),(21,[(0,1,2)]),(2,[(2,2,3)]),(7,[(3,1,3),(3,1,2)]),(7,[(0,0,1),(3,5,2)]),(16,[(1,0,1)]),(23,[]),(14,[(1,0,3),(2,4,1)]),(24,[]),(25,[]),(7,[(2,0,1),(1,5,3)]),(11,[(3,1,2)]),(8,[]),(10,[(3,1,2)]),(22,[]),(25,[(0,1,2)]),(9,[(1,0,1)]),(7,[(1,0,1)]),(7,[(0,0,1)]),(19,[(1,0,4),(2,5,1)]),(12,[(1,0,3),(2,4,1)]),(18,[(1,0,4),(2,5,2)]),(14,[(3,1,2),(1,1,2)]),(7,[(3,1,2)]),(5,[(3,1,2)]),(6,[(3,0,2)]),(7,[(1,0,3),(0,5,1)]),(12,[(1,0,3),(0,4,1)]),(18,[(2,3,4),(2,5,0)]),(7,[(1,0,3)]),(12,[(1,0,3),(1,0,2)]),(14,[(1,0,3),(1,0,2)]),(7,[(1,0,3),(0,5,2)]),(12,[(1,0,2),(1,4,3)]),(7,[(2,0,3)]),(14,[(1,2,3),(1,4,0)]),(14,[(1,0,3),(0,4,2)]),(12,[(1,0,3),(2,4,2)]),(7,[(1,0,3),(0,5,4)]),(14,[(1,0,3)]),(7,[(1,0,3),(2,5,4)]),(12,[(1,0,3)]),(26,[]),(7,[(0,0,3)]),(7,[(2,1,3)]),(12,[(1,2,3),(2,4,0)]),(14,[(1,2,3),(2,4,0)]),(12,[(1,0,2),(2,4,3)]),(14,[(1,0,2),(2,4,3)]),(7,[(0,1,3)]),(18,[(1,2,4),(1,5,0)]),(27,[]),(7,[(1,1,3)]),(12,[(1,1,3)]),(14,[(1,1,3)]),(28,[]),(29,[]),(30,[]),(18,[(3,2,4),(2,0,2)]),(7,[(3,1,3)]),(18,[(3,0,3),(1,5,2)]),(7,[(3,0,1)]),(14,[(1,0,1)]),(12,[(1,0,1)]),(27,[(1,0,4),(2,5,1)]),(26,[(1,1,4),(2,5,2)]),(7,[(2,0,1)]),(14,[(3,1,2)]),(12,[(1,1,2)]),(5,[(1,0,1)]),(18,[(1,0,4),(0,5,2)]),(14,[(1,1,2)]),(14,[(1,2,3)]),(19,[(1,0,4),(1,0,2)]),(3,[(1,0,3),(1,0,2)]),(19,[(1,0,4),(1,5,2)]),(3,[(1,2,3),(1,4,0)]),(18,[(1,0,4),(2,5,3)]),(18,[(1,0,4)]),(18,[(1,0,4),(0,5,3)]),(19,[(1,0,4)]),(27,[(1,0,4)]),(26,[(1,1,4),(0,5,3)]),(7,[(3,0,3)]),(18,[(1,2,3),(0,3,4)]),(18,[(1,2,3),(2,5,4)]),(12,[(1,1,2),(2,4,3)]),(18,[(1,2,3),(0,0,3)]),(18,[(1,2,3),(2,5,0)]),(13,[(3,0,1)]),(12,[(1,2,3)]),(18,[(3,0,3)]),(19,[(1,2,4),(2,5,0)]),(3,[(1,2,3),(2,4,0)]),(18,[(2,3,4)]),(19,[(1,0,2),(2,5,4)]),(3,[(1,0,2),(2,4,3)]),(14,[(1,0,2)]),(12,[(1,0,2)]),(18,[(0,2,4),(3,5,3)]),(18,[(3,2,3),(0,2,4)]),(18,[(1,2,4),(3,5,3)]),(18,[(1,2,4)]),(7,[(3,0,2)]),(18,[(2,2,4),(3,5,3)]),(18,[(3,2,4),(1,5,0)]),(18,[(3,2,4),(3,5,0)]),(18,[(3,2,4),(3,5,3)]),(18,[(3,2,4),(3,2,3)]),(18,[(0,0,2),(3,5,3)]),(7,[(2,2,3)]),(18,[(1,0,2)]),(18,[(3,0,3),(2,5,2)]),(18,[(3,0,2),(3,5,3)]),(18,[(2,0,2),(1,5,4)]),(18,[(2,0,2),(3,5,4)]),(18,[(2,0,2),(3,5,3)]),(18,[(3,2,3),(1,0,4)]),(26,[(3,2,3)]),(18,[(3,2,3)]),(26,[(2,3,4)]),(3,[(1,0,3)]),(26,[(1,1,4)]),(18,[(2,0,4),(3,5,3)]),(18,[(2,3,4),(1,5,2)]),(19,[(1,1,2)]),(3,[(1,1,2)]),(19,[(1,2,4)]),(3,[(1,2,3)]),(19,[(1,0,2)]),(3,[(1,0,2)]),(18,[(0,0,3),(1,5,4)]),(18,[(0,2,4)]),(18,[(2,2,4)]),(18,[(3,2,4)]),(18,[(0,0,2)]),(18,[(3,0,2)]),(18,[(2,0,2)]),(18,[(0,0,4)]),(18,[(3,0,4)]),(18,[(2,0,4)]),(26,[(2,1,4)]),(18,[(0,3,4)]),(18,[(0,0,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,6,8,9,11,12,15,18,22,24,25,26,29,34,36,37,40,41,42,43,45,52,53,57,61],[0,3,4,5,7,16,17,19,20,21,27,31,32,33,35,38,39,44,46,47,48,49,50,54,55,56,58,59,60])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,64,256,512,2048,4096,32768,262144,4194304,16777216,33554432,67108864,536870912,17179869184,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,4503599627370496,9007199254740992,144115188075855872,2305843009213693952]
def s29_QM : List Nat := [1,8,16,32,128,65536,131072,524288,1048576,2097152,134217728,2147483648,4294967296,8589934592,34359738368,274877906944,549755813888,17592186044416,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,1152921504606846976]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 183 183 536870911 25 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,31]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[5,35,21,30,45,95,94,27,96,24,36,4,0,13,3,26],[19,28,25,1,10,18,48,6,81,90,47,8,51,11,23,12],[2,60,32,68,80,53,58,62,59,39,119,7,14,104,117,111],[73,103,56,105,46,183,49,91,136,186,192,118,184,187,50,188],[40,78,185,189,190,193,15,38,191,195,201,158,161,196,197,206],[218,133,194,198,200,203,207,231,243,245,248,83,98,9,202,204],[205,209,214,221,222,244,246,251,287,71,76,199,211,212,215,217],[223,54,229,238,252,277,282,70,289,74,292,75,93,101,110,120],[153,164,208,210,29,37,213,216,219,220,224,226,227,230,232,237],[241,242,247,249,250,255,259,264,266,270,280,284,286,297,303,109],[122,130,166,168,42,225,233,235,236,239,240,57,253,254,256,257],[258,261,265,267,274,276,279,281,283,285,288,291,293,299,300,100],[141,149,150,20,34,228,234,260,262,263,268,269,271,273,275,278],[290,294,295,296,85,301,302,304,92,102,305,330,129,137,144,41],[44,52,65,272,79,298,82,88,89,97,99,106,307,309,310,311],[313,318,331,112,355,61,64,67,69,77,87,107,306,308,314,315],[316,320,321,322,323,324,325,326,327,328,329]]
def s29_d_2 : List (List Nat) := [[w213,w7,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 1 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w90,w65,w1,w5],[w7,w90,w10,w5],[w7,w0,w10,w410],[w7,w0,w10,w411],[w213,w7,w8,w5],[w7,w214,w10,w166],[w2,w0,w412,w10],[w2,w0,w215,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 2 [44461]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 8 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w53,w31,w14,w1,w8],[w2,w0,w27,w10,w8],[w2,w0,w90,w10,w5],[w11,w65,w1,w8,w5],[w7,w11,w10,w8,w5],[w7,w90,w6,w1,w5],[w111,w2,w27,w10,w3],[w2,w27,w11,w10,w8],[w2,w90,w11,w10,w5],[w34,w2,w0,w10,w8],[w7,w14,w0,w10,w8],[w14,w2,w0,w50,w10],[w7,w0,w10,w8,w167],[w7,w0,w6,w10,w413],[w34,w7,w0,w10,w8],[w7,w216,w0,w8,w5],[w7,w0,w6,w10,w414],[w217,w7,w0,w10,w8],[w168,w7,w0,w10,w8],[w7,w214,w10,w8,w5],[w415,w7,w10,w8,w5],[w7,w0,w10,w166,w8],[w2,w0,w50,w10,w167],[w2,w0,w169,w50,w10],[w416,w2,w0,w50,w10],[w2,w0,w54,w10,w8],[w2,w0,w169,w10,w8],[w417,w2,w0,w10,w8],[w2,w0,w6,w1,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 8) (nx := s29_x_3) (decHints s29_P 15 [8138302567237095341,4680382547134174991,38915864591]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 29 = s29_d_4.length := rfl
def s29_d_5_0 : List (List Nat) := [[w14,w0,w133,w1,w8],[w2,w0,w6,w1,w418,w5],[w2,w0,w6,w1,w134,w8],[w53,w2,w42,w1,w8,w5],[w2,w0,w6,w1,w218,w5],[w2,w0,w6,w1,w73,w8],[w7,w135,w11,w4,w26,w5],[w51,w7,w11,w4,w26,w5],[w7,w11,w6,w26,w3,w5],[w112,w7,w11,w26,w3,w5],[w113,w7,w0,w4,w3,w5],[w113,w7,w0,w6,w3,w5],[w7,w0,w6,w26,w8,w5],[w113,w2,w0,w6,w73,w3],[w2,w0,w6,w218,w26,w5],[w2,w0,w6,w73,w26,w8],[w2,w0,w6,w419,w26,w5],[w21,w0,w114,w1,w8,w5],[w31,w21,w0,w10,w8,w5],[w53,w31,w14,w6,w1,w3],[w31,w14,w0,w1,w10,w8],[w2,w219,w0,w1,w8,w5],[w53,w31,w2,w1,w8,w5],[w7,w0,w27,w6,w1,w3],[w51,w2,w0,w27,w6,w1],[w2,w0,w27,w4,w10,w3],[w0,w27,w6,w30,w1,w3],[w2,w27,w6,w23,w1,w3],[w2,w0,w27,w6,w10,w3],[w2,w0,w27,w6,w1,w8],[w2,w11,w23,w1,w8,w5],[w2,w0,w115,w1,w8,w5],[w2,w0,w11,w10,w8,w5],[w2,w0,w90,w6,w1,w5],[w51,w7,w11,w6,w1,w5],[w7,w27,w11,w6,w1,w3],[w11,w4,w65,w1,w3,w5],[w11,w6,w65,w1,w3,w5],[w170,w11,w6,w1,w3,w5],[w7,w11,w6,w10,w3,w5],[w7,w11,w6,w1,w8,w5],[w51,w2,w27,w11,w6,w1],[w2,w11,w6,w420,w1,w5],[w51,w11,w6,w30,w1,w5],[w51,w2,w11,w6,w10,w5],[w2,w27,w11,w4,w10,w3],[w27,w11,w6,w30,w1,w3],[w2,w27,w6,w115,w1,w3],[w111,w2,w27,w6,w1,w3],[w2,w27,w11,w6,w10,w3],[w2,w27,w11,w6,w1,w8],[w421,w11,w6,w1,w3,w5],[w116,w11,w6,w30,w3,w5],[w91,w11,w6,w1,w3,w5],[w2,w11,w115,w1,w8,w5],[w111,w2,w11,w10,w3,w5],[w2,w11,w10,w8,w5],[w2,w90,w11,w6,w1,w5],[w220,w2,w0,w1,w8,w5],[w221,w2,w0,w1,w8,w5],[w28,w34,w2,w0,w6,w1],[w34,w2,w0,w6,w10,w3],[w34,w2,w0,w6,w1,w8],[w28,w7,w14,w0,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 29) (nx := s29_x_4) (decHints s29_P 61 [809341968065530651,14617225157265896896,14101809537200749269,3418500058968027344,11178202624373620434,3211333479677622287,886119445205850924,1093419562696293647,278434103227076]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w14,w0,w6,w65,w1,w3],[w7,w14,w0,w6,w10,w3],[w7,w14,w0,w6,w1,w8],[w14,w0,w6,w222,w1,w3],[w14,w2,w0,w13,w10,w8],[w14,w2,w0,w1,w92,w8],[w14,w2,w0,w6,w1,w50],[w83,w14,w0,w23,w1,w8],[w74,w14,w2,w0,w1,w8],[w53,w14,w2,w0,w1,w8],[w46,w0,w6,w1,w50,w5],[w46,w0,w6,w1,w22,w8],[w46,w0,w6,w117,w1,w5],[w2,w0,w65,w1,w8,w5],[w75,w7,w6,w1,w3,w5],[w7,w0,w6,w10,w3,w167],[w7,w2,w0,w10,w8,w5],[w28,w7,w11,w6,w1,w5],[w7,w11,w6,w1,w22,w3],[w28,w34,w7,w0,w6,w1],[w28,w57,w7,w0,w6,w5],[w57,w7,w0,w6,w22,w3],[w7,w0,w6,w1,w50,w5],[w7,w0,w6,w1,w22,w8],[w7,w0,w6,w117,w1,w5],[w34,w0,w6,w65,w1,w3],[w34,w7,w0,w6,w10,w3],[w57,w34,w7,w0,w6,w3],[w34,w7,w0,w6,w1,w8],[w7,w0,w65,w1,w8,w5],[w7,w0,w23,w1,w8,w5],[w7,w216,w0,w6,w3,w5],[w217,w7,w0,w6,w10,w3],[w7,w0,w10,w3,w8,w5],[w7,w0,w10,w8,w5],[w7,w0,w6,w10,w223,w3],[w168,w7,w0,w6,w10,w3],[w2,w0,w23,w1,w50,w5],[w2,w0,w23,w1,w22,w8],[w2,w0,w50,w10,w5],[w2,w0,w22,w10,w8],[w2,w0,w6,w54,w10,w3],[w28,w57,w2,w0,w6,w22],[w91,w0,w6,w1,w223,w3],[w168,w91,w0,w6,w1,w3],[w66,w2,w0,w117,w1,w5],[w2,w0,w6,w1,w50,w22],[w2,w0,w6,w1,w169,w50],[w2,w0,w6,w1,w54,w8],[w2,w0,w6,w117,w1,w22],[w28,w2,w0,w6,w1,w54],[w93,w0,w4,w422,w1,w3],[w74,w52,w2,w0,w8,w5],[w91,w0,w23,w1,w8,w5],[w423,w2,w0,w6,w3,w5],[w224,w11,w6,w1,w3,w5],[w171,w76,w0,w4,w26,w5],[w172,w76,w0,w4,w26,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 29) (nx := s29_x_4) (decHints s29_P 71 [8212893418932730383,13098919398930325291,17352327248344052664,2283595223941124064,2283595279730979059,17298572394794779640,14492357067649322016,18378982246354974149,17710158500984717581,18435291225387897101,2259588051644206946,39146974675006900]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := (s29_d_5_0 ++ s29_d_5_1)
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append s29_l_5_0 s29_l_5_1)
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 122 = s29_d_5.length := by decide +kernel
def s29_d_6_0 : List (List Nat) := [[w173,w2,w0,w6,w1,w8],[w14,w0,w6,w133,w1,w3],[w14,w79,w0,w6,w1,w8],[w2,w0,w133,w1,w8,w5],[w424,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w1,w174,w8,w5],[w2,w0,w6,w1,w134,w3],[w2,w0,w6,w4,w1,w134,w3],[w75,w42,w6,w30,w1,w3,w5],[w83,w0,w6,w103,w1,w3,w5],[w75,w2,w6,w103,w1,w3,w5],[w53,w2,w42,w6,w1,w3,w5],[w425,w2,w0,w6,w1,w3,w5],[w2,w0,w42,w1,w10,w8,w5],[w0,w136,w6,w30,w1,w3],[w2,w0,w136,w6,w1,w8],[w2,w0,w6,w225,w1,w426,w5],[w2,w0,w427,w6,w1,w5],[w113,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w1,w26,w8,w5],[w2,w0,w6,w1,w73,w3],[w2,w0,w6,w4,w1,w73,w3],[w7,w11,w4,w26,w3,w5],[w7,w226,w0,w4,w26,w3,w5],[w7,w58,w0,w4,w26,w3,w5],[w7,w0,w6,w4,w26,w3,w5],[w7,w0,w6,w26,w3,w5],[w112,w7,w0,w26,w3,w5],[w113,w2,w0,w6,w26,w3,w5],[w2,w0,w6,w26,w8,w5],[w172,w2,w0,w6,w26,w5],[w2,w0,w6,w73,w26,w3],[w2,w0,w6,w4,w73,w26,w3],[w2,w175,w0,w6,w8,w5],[w21,w0,w6,w114,w1,w3,w5],[w31,w21,w0,w6,w10,w3,w5],[w31,w21,w0,w6,w1,w8,w5],[w14,w0,w6,w114,w1,w3],[w31,w14,w0,w6,w1,w10,w3],[w31,w14,w0,w6,w1,w8],[w2,w0,w114,w1,w8,w5],[w2,w219,w0,w6,w1,w3,w5],[w31,w137,w0,w6,w1,w3,w5],[w53,w31,w2,w6,w1,w3,w5],[w31,w2,w0,w1,w10,w8,w5],[w138,w0,w6,w30,w1,w3],[w138,w2,w0,w6,w1,w8],[w2,w0,w227,w1,w8,w5],[w2,w0,w23,w1,w9,w8,w5],[w2,w0,w9,w10,w8,w5],[w428,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w1,w176,w8],[w2,w0,w6,w228,w1,w429,w5],[w2,w0,w6,w1,w430,w5],[w7,w0,w27,w4,w1,w3,w5],[w7,w0,w11,w6,w1,w3,w5],[w112,w7,w0,w11,w1,w3,w5],[w177,w11,w4,w1,w3,w5],[w51,w2,w0,w27,w4,w1,w5],[w51,w2,w0,w11,w6,w1,w5],[w2,w0,w27,w11,w6,w1,w3],[w2,w0,w27,w6,w4,w1,w3],[w2,w0,w27,w6,w1,w3],[w0,w11,w6,w30,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 122) (nx := s29_x_5) (decHints s29_P 468 [10023670864821300011,2873449991581227867,4340374571180953074,1215720846128782107,14605396494756461270,12736656615226781888,16406825414629245665,13237126803135967664,3130274080861457780,13353015616482732800,13100653351510160307,13452731263855042057,4286437404800053938,4255491581778008891,12763446926139685659,12948887695652274401,8879700679623493809,17968404794571212619,5415209127616936736,13020948516333424459,1121669050534600212,837936756302348253,17775967214194639098,64933587381522289,13902613136521757967,2447459061948265647,14606780794354273371,2242453522295678391,12700093068787971507,13165904903198784693,772011904829077450,9363581123097750318,13597330085564317867,12820822031326621898,10516150387232341173,17523236466675552015,13362086752339831713,1057027562620043754,6582921511260790652,13243602943837020028,12818288825456769434,3401051933185608885,11673065539433510341,12876859101625058607,13959102430490898866,11212692569751424503,11068456435436981131,11208082040192437819,11028290871649635483,14029470131209309708,13310586283039442887,13957138694050199729,13310586283039442887,297128848378513585,70926197724135664,5526472892792643515,17632924184163393282,12719555269490761844,5486494938574337204,25328]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w2,w11,w6,w23,w1,w3,w5],[w2,w0,w6,w115,w1,w3,w5],[w111,w2,w0,w6,w1,w3,w5],[w2,w0,w11,w6,w10,w3,w5],[w2,w0,w11,w6,w1,w8,w5],[w7,w226,w11,w4,w1,w3,w5],[w7,w58,w11,w4,w1,w3,w5],[w7,w431,w11,w4,w1,w3,w5],[w7,w135,w11,w4,w1,w5],[w51,w7,w11,w4,w1,w5],[w7,w27,w11,w4,w1,w3,w5],[w7,w11,w6,w4,w1,w3,w5],[w7,w11,w6,w1,w3,w5],[w112,w7,w11,w1,w3,w5],[w51,w2,w27,w11,w4,w1,w5],[w51,w2,w11,w6,w1,w5],[w2,w27,w11,w6,w4,w1,w3],[w2,w27,w11,w6,w1,w3],[w93,w11,w4,w1,w3,w5],[w11,w6,w30,w1,w3,w5],[w2,w11,w6,w115,w1,w3,w5],[w111,w2,w11,w6,w1,w3,w5],[w2,w11,w6,w10,w3,w5],[w2,w11,w6,w1,w8,w5],[w178,w2,w6,w1,w8,w5],[w220,w2,w0,w6,w1,w3,w5],[w2,w0,w229,w1,w8,w5],[w116,w21,w0,w6,w30,w3,w5],[w221,w2,w0,w6,w1,w3,w5],[w83,w21,w0,w6,w1,w3,w5],[w21,w2,w0,w23,w1,w8,w5],[w21,w2,w0,w10,w8,w5],[w34,w2,w0,w6,w1,w13,w3],[w28,w34,w2,w0,w4,w1,w5],[w34,w2,w0,w6,w4,w1,w3],[w34,w2,w0,w6,w1,w3],[w7,w14,w0,w6,w1,w13,w3],[w28,w7,w14,w0,w4,w1,w5],[w7,w14,w0,w6,w4,w1,w3],[w7,w14,w0,w6,w1,w3],[w14,w0,w6,w30,w1,w13,w3],[w14,w2,w0,w6,w13,w10,w3],[w14,w2,w0,w6,w1,w92,w3],[w66,w14,w2,w0,w6,w1,w3],[w14,w2,w0,w6,w1,w13,w8],[w28,w14,w2,w0,w6,w1,w13],[w75,w14,w0,w6,w30,w1,w3],[w116,w14,w0,w6,w30,w1,w3],[w83,w14,w0,w6,w23,w1,w3],[w83,w14,w0,w6,w1,w3],[w14,w2,w0,w23,w1,w8],[w74,w14,w2,w0,w6,w1,w3],[w53,w14,w2,w0,w6,w1,w3],[w14,w2,w0,w1,w10,w8],[w2,w0,w230,w1,w8,w5],[w66,w46,w0,w6,w1,w3,w5],[w46,w0,w6,w1,w13,w8,w5],[w28,w46,w0,w6,w1,w5],[w46,w0,w6,w1,w22,w3],[w46,w0,w6,w4,w1,w22,w3],[w46,w0,w6,w1,w8,w5],[w28,w2,w58,w0,w4,w1,w5],[w2,w58,w0,w4,w1,w22,w3],[w28,w7,w2,w0,w6,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 122) (nx := s29_x_5) (decHints s29_P 489 [12949871393171328912,17776399011527423159,3440104636768534291,17527775708229422999,2214395234086791728,3526934213854999311,4895616269212695483,5741197774245000879,3451147110412131402,2252910523077153016,2526276352700133157,3526596685261121087,16841895992028886703,13891828865879503040,16341787745761685700,16151948209774831857,17650957273724478145,18134870988338176863,17811982279909516027,2372221337933922053,18261817642509846258,9435044284652085029,3398036021041732396,17638418022148352985,13722357826245058325,13642512412990162121,18146233305002711820,16643540420544928758,6582904325069904795,14653339672417864875,13372699615816893791,7738856271973560803,13247820299953879887,11171162287428809721,14177549120063687694,13627853697492109744,5404898740806688571,11741143714292760651,12897676821559828978,8105290489616515251,30449938494062624,66670562368418028,2245659779773942111,3140133465940345599,14852619971548171035,14741403286354636995,14929678857546084735,18212623602261619120,13543133831832288427,8983462546638834623,14757214024197911823,6857622849452997756,886167029872004810,3390098509173671343,13892704090562228428,10787732513963029168,626484943822906297,9158993396312595469,12856369896731571141,4087212653533460664,12736399406968977587,2259570385432457704,196803047770813]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w7,w2,w0,w6,w1,w22,w3],[w2,w0,w6,w65,w1,w3,w5],[w170,w2,w0,w6,w1,w3,w5],[w7,w0,w6,w30,w1,w3,w5],[w7,w2,w0,w6,w10,w3,w5],[w7,w2,w0,w6,w1,w8,w5],[w7,w11,w189,w4,w1,w3,w5],[w7,w11,w6,w1,w13,w3,w5],[w112,w7,w11,w1,w13,w3,w5],[w7,w11,w4,w1,w118,w5],[w28,w7,w11,w4,w1,w5],[w7,w11,w4,w1,w22,w3,w5],[w34,w7,w0,w6,w1,w13,w3],[w28,w34,w7,w0,w4,w1,w5],[w28,w7,w58,w0,w4,w1,w5],[w7,w58,w0,w4,w1,w22,w3],[w57,w7,w0,w6,w13,w3,w5],[w66,w7,w0,w6,w1,w3,w5],[w7,w0,w6,w1,w13,w8,w5],[w28,w7,w0,w6,w1,w5],[w7,w0,w6,w1,w22,w3],[w7,w0,w6,w4,w1,w22,w3],[w34,w7,w0,w6,w4,w1,w3],[w34,w7,w0,w6,w1,w3],[w7,w0,w6,w65,w1,w3,w5],[w170,w7,w0,w6,w1,w3,w5],[w7,w0,w6,w23,w1,w3,w5],[w7,w0,w6,w10,w3,w5],[w57,w7,w0,w6,w3,w5],[w7,w0,w6,w1,w8,w5],[w75,w2,w6,w1,w13,w3,w5],[w2,w0,w6,w222,w1,w3,w5],[w2,w0,w6,w30,w1,w22,w3],[w66,w2,w0,w23,w1,w3,w5],[w2,w0,w23,w1,w13,w8,w5],[w2,w0,w6,w23,w1,w22,w3],[w2,w0,w13,w10,w8,w5],[w2,w0,w6,w22,w10,w3],[w2,w0,w432,w6,w13,w3,w5],[w28,w57,w2,w0,w6,w13,w5],[w57,w2,w0,w6,w22,w13,w3],[w57,w2,w0,w6,w22,w3],[w91,w2,w0,w6,w1,w3,w5],[w91,w0,w6,w1,w3,w5],[w2,w0,w1,w92,w8,w5],[w28,w66,w2,w0,w6,w1,w5],[w66,w2,w0,w6,w1,w22,w3],[w2,w433,w0,w6,w1,w3,w5],[w434,w66,w2,w0,w6,w1,w5],[w2,w0,w6,w1,w50,w13,w5],[w2,w0,w6,w1,w50,w5],[w2,w0,w6,w1,w22,w13,w8],[w2,w0,w6,w1,w22,w8],[w2,w0,w6,w117,w1,w13,w5],[w28,w2,w0,w6,w1,w22],[w2,w0,w6,w1,w13,w54,w3],[w2,w0,w6,w1,w22,w54,w3],[w2,w0,w6,w1,w54,w3],[w34,w2,w0,w6,w1,w22,w3],[w28,w2,w0,w4,w1,w54,w5],[w2,w0,w6,w4,w1,w54,w3],[w435,w93,w0,w4,w1,w3,w5],[w436,w93,w0,w4,w1,w3,w5],[w2,w0,w231,w1,w8,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 122) (nx := s29_x_5) (decHints s29_P 474 [8500187843369529346,14496743375529884815,17305696361603563278,6601309053610041304,10341951153700519455,3526361937966411534,13524815158462555823,13524815162993746683,9181428275495628976,2031318927578759687,15145481885916798303,962745693179922897,14542580442856018079,14798683699780385245,12860026309560497853,7812893192015100934,16628192589081595487,18356932031577767936,17360510745085657168,10015530428602613545,486951848960768639,11487320559130167343,17352974880483518964,18104271425477836789,16200177875892175063,984019773562437408,15049411319909830159,2093344554269858265,17323081521059073309,6578434745050068885,17703772837137497980,17709773044035070951,13383624814518820072,17710858807295722953,15849799037842714563,17869227532373839151,15852159562723801647,3260474181034376495,16353175746437762959,5400063145476066124,17888543307689686431,1034952695512587667,4268255707872049979,4556371667168738140,7711564127112181695,4608294813374823275,12347755224066357182,17910684814151474268,1654455761821003543,4277359205486083932,17910650747118115675,17489102180912619351,3452007050546007832,4315281654586073854,358804401340788815,13780903747334303823,5731384958317622202,15273603127769348544,12857659249991383931,12896056158669422284,4268168870364838072,2808799124277836780,6600443805637294923,57239605675330590]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_3 : List (List Nat) := [[w2,w0,w179,w23,w1,w3,w5],[w2,w0,w179,w1,w8,w5],[w52,w2,w0,w23,w1,w8,w5],[w74,w52,w2,w0,w6,w3,w5],[w52,w2,w0,w10,w8,w5],[w75,w2,w0,w6,w1,w437,w5],[w75,w2,w0,w438,w6,w1,w3],[w2,w0,w439,w6,w1,w3,w5],[w2,w0,w23,w103,w1,w8,w5],[w83,w2,w0,w23,w1,w8,w5],[w2,w0,w180,w23,w1,w8,w5],[w2,w0,w23,w1,w92,w8,w5],[w74,w2,w0,w23,w1,w8,w5],[w74,w2,w0,w1,w8,w5],[w181,w2,w0,w23,w1,w8,w5],[w2,w0,w6,w180,w92,w3,w5],[w91,w0,w6,w23,w1,w3,w5],[w74,w181,w2,w0,w6,w3,w5],[w2,w440,w0,w6,w1,w3,w5],[w224,w0,w6,w1,w3,w5],[w137,w2,w0,w1,w10,w8,w5],[w2,w0,w441,w6,w1,w3,w5],[w2,w232,w0,w1,w10,w8,w5],[w53,w2,w0,w1,w10,w8,w5],[w2,w442,w0,w6,w1,w3,w5],[w53,w2,w0,w1,w8,w5],[w443,w2,w0,w182,w6,w1,w5],[w2,w0,w444,w182,w6,w1,w3],[w76,w0,w4,w26,w139,w3,w5],[w76,w0,w445,w4,w1,w3,w5],[w171,w76,w0,w4,w1,w5],[w76,w446,w0,w4,w1,w3,w5],[w76,w0,w4,w26,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 122) (nx := s29_x_5) (decHints s29_P 135 [2178503471824391243,12736900102305361051,5480489023912331705,13212183872786861132,4104967024516725941,11050895994528685149,5827425487815478364,10096676681677579764,837399734686228364,13903123120043125760,8879809135750697200,16557936326014113675,6614569153696894656,14087089270060740043,8414329114952725957,8051059781165734859,11465320356509499843,12]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := ((s29_d_6_0 ++ s29_d_6_1) ++ (s29_d_6_2 ++ s29_d_6_3))
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append s29_l_6_0 s29_l_6_1) (LevelN_append s29_l_6_2 s29_l_6_3))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 225 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w173,w2,w0,w6,w1,w3],[w14,w79,w0,w6,w1,w3],[w2,w0,w6,w133,w1,w3,w5],[w79,w2,w0,w6,w1,w8,w5],[w2,w0,w6,w1,w174,w3,w5],[w2,w0,w4,w1,w134,w3,w5],[w0,w42,w6,w30,w1,w3,w5],[w2,w0,w6,w103,w1,w3,w5],[w2,w0,w42,w6,w1,w10,w3,w5],[w2,w0,w42,w6,w1,w8,w5],[w2,w0,w136,w6,w1,w3],[w2,w0,w6,w225,w1,w3,w5],[w56,w0,w6,w30,w1,w3,w5],[w56,w2,w0,w6,w1,w8,w5],[w2,w0,w6,w1,w26,w3,w5],[w2,w0,w4,w1,w73,w3,w5],[w7,w0,w4,w26,w3,w5],[w2,w0,w6,w26,w3,w5],[w2,w0,w4,w447,w26,w5],[w172,w2,w0,w4,w26,w5],[w2,w0,w4,w73,w26,w3,w5],[w2,w175,w0,w6,w3,w5],[w31,w233,w0,w4,w1,w3,w5],[w31,w21,w0,w6,w1,w3,w5],[w31,w14,w0,w6,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 225) (nx := s29_x_6) (decHints s29_P 783 [4468890567736493824,12817819575549689915,12806183214984647096,211107396586440881,10023729579131265614,10417635776121244476,40690726605021216,627057798441381666,8576177192062661090,6561211431330822327,1988650517228351929,1016541909576522508,1971199692756422187,13093951192748985358,1954152992064516293,2788291148399173771,15778729909826852537,13237970137144274944,5694643914783765431,13330733267285378825,8174042184346979220,3315562735327949617,16150067250706582799,18230660346668969169,7719186034954661888,13219388407881642603,481927728069628148,1034450617522847247,15546902791646596557,17994640068925396220,1510878172178775104,14758893949786701215,6773782265914831811,5407695066946891783,2171772960363119792,13309201989433760651,656972529902596529,16287465690391248905,4268071104754742193,39207809597272139,224966684915468688,10016158661135564832,10497943081966481547,1043457544046709787,12745945272285076251,12695465990729888705,12819691918292664545,16171418207332993201,3454535154606500647,16198081931203361459,13238250529789033137,6974676627579930291,17634208897933267040,3821114441985028162,17371297172351267587,1450067549877244242,1954281504732396049,3419632942427792350,11581708172057964550,11020466482071789579,6567362872412695403,6583044168911727563,16198091093157133135,9124824590523285153,16877857446339326435,11578959841292066353,12253065197650124299,11581637770737330699,837866218913315339,13095547765992075450,4986330316237845948,4596936055874060357,4182449473651683075,13682039161897365566,914419614262556092,4928627118226410672,19124769628636160,2149609355977170946,4469548851854773935,2985749054299704911,12333868212779199292,962]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w2,w0,w6,w114,w1,w3,w5],[w31,w2,w0,w6,w1,w10,w3,w5],[w31,w2,w0,w6,w1,w8,w5],[w31,w234,w0,w4,w1,w3,w5],[w138,w2,w0,w6,w1,w3],[w2,w0,w6,w227,w1,w3,w5],[w40,w0,w6,w30,w1,w3,w5],[w40,w2,w0,w6,w1,w8,w5],[w2,w0,w6,w23,w1,w9,w3,w5],[w2,w0,w6,w9,w10,w3,w5],[w2,w0,w6,w1,w235,w3,w5],[w2,w0,w6,w1,w9,w8,w5],[w2,w0,w6,w1,w176,w3],[w2,w0,w6,w228,w1,w3,w5],[w16,w2,w0,w6,w1,w8,w5],[w7,w0,w11,w4,w1,w3,w5],[w55,w2,w11,w4,w1,w3,w5],[w2,w0,w135,w11,w4,w1,w5],[w51,w2,w0,w11,w4,w1,w5],[w2,w0,w27,w11,w4,w1,w3,w5],[w2,w0,w27,w4,w1,w3,w5],[w236,w2,w0,w4,w1,w3,w5],[w2,w0,w11,w6,w1,w3,w5],[w7,w11,w4,w1,w3,w5],[w2,w135,w11,w4,w1,w5],[w51,w2,w11,w4,w1,w5],[w2,w27,w11,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 225) (nx := s29_x_6) (decHints s29_P 975 [5700998846936551904,4565263469423165454,4262294973186749877,12739358946682960763,12029204761690943526,2003357559034939439,10787727764941551899,13093567476157232569,3124191352420287737,5727552999159212843,10590979555058890173,1962509589683314267,18083152277300534043,5071091526361428992,337852770550226436,760930231979621182,1978190436906436094,10376446490004110475,12853021582480367760,8897770538530288577,10037199256901667643,10312682415327907840,12691716268005211658,13356299339523885240,12806427207792527345,12745944378908324281,12803873911627576257,12747914729685629361,2789613565373428200,2965944376195293218,10385555635735133474,155006823088400649,7719748641882566763,4560870212646959931,17460190339684571942,1106616405371821860,9042442935090595252,5701024123824478169,17488249893762348978,504539360888246249,13019911676720448254,12817311107659657656,265712631563792824,10313979828059572480,13578136900485034948,13220040401029939431,1980473445409141944,12805934658408216923,1953391196951865265,12745674644298337835,16767148531826942393,2283683319815647665,12763688503875813883,15779238840982548703,12683367603473723574,2170575660436653055,2341920252247875704,5481438272356551592,7974672761665092603,11730237295426170363,15783890507826707131,5485000357601001962,12258247520635595563,12734523929407458283,845282180605873056,845281570143800108,836397926635473740,7349791874109909515,14410155516588130971,434035316025742836,10715392952056119943,17364732117777089880,3692870468037111970,16961460633922503264,16211810679476116475,4470719198212317222,698093267224846082,2164408426721042476,13238250150884490060,10804266381800952307,13911903748324377330,1248328642173087994,1725488661585316785,13479631005346148991,2630026556361263711,9203981173185728434,13106821761811527157,13455554120656859595,12302614530109384187,13527155280364419771,13527594728517516203,12302632545366551482,2174196472490958412,2020725054631517883,2020914514195323915,9159207957522226187,13524503958482174131,14533609342176571568,7489680457990779586,11221593806262193228,12811537742524763535,13627334466548666827,11578959705598143532,16789331460241015547,31639026]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w236,w2,w11,w4,w1,w3,w5],[w2,w11,w6,w1,w3,w5],[w178,w2,w6,w1,w3,w5],[w21,w177,w0,w4,w1,w3,w5],[w2,w0,w6,w229,w1,w3,w5],[w21,w0,w6,w30,w1,w3,w5],[w21,w2,w0,w6,w23,w1,w3,w5],[w21,w2,w0,w6,w10,w3,w5],[w21,w2,w0,w6,w1,w8,w5],[w34,w2,w0,w4,w1,w13,w3,w5],[w34,w2,w0,w4,w1,w3,w5],[w7,w14,w0,w4,w1,w13,w3,w5],[w7,w14,w0,w4,w1,w3,w5],[w14,w2,w0,w6,w1,w13,w3],[w28,w14,w2,w0,w4,w1,w13,w5],[w14,w2,w0,w6,w30,w1,w3],[w14,w0,w6,w30,w1,w3],[w237,w14,w0,w6,w1,w3],[w14,w2,w0,w6,w23,w1,w3],[w14,w2,w0,w6,w1,w10,w3],[w14,w2,w0,w6,w1,w8],[w2,w0,w6,w230,w1,w3,w5],[w2,w105,w0,w6,w1,w8,w5],[w46,w0,w6,w1,w13,w3,w5],[w46,w0,w4,w1,w118,w5],[w28,w46,w0,w4,w1,w5],[w46,w0,w4,w1,w22,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 225) (nx := s29_x_6) (decHints s29_P 930 [14965462739235844017,2020985557324911298,13839476098015579147,17438536037567545268,2306406105420341429,17906238588618547232,11212639449133530616,11465636938839674255,14035959031511392800,2306619401927011364,1870608692430568962,3315179344852929371,16282466635484422347,10561539273444974593,10168609740987236898,689088971580546971,3191775925926329147,2995501931750436642,16776626721932708242,17466083889746223648,18050149813749489781,2995492571942363811,481930055944118399,3192096977923396322,18171913838714888898,10203909494360742885,13380671378600604319,17349205737413916599,5520036121268817364,11189749321486188300,6353623715036282011,14942904771382616197,9893084109914776842,12460294531645986128,2743537370837545696,503784678734087217,8075342561050850220,291256971658533575,17359108382879621860,12969099190133383190,16200274700986528480,17866344870779541494,11243506536415493314,17578027301294218240,2031334206167105307,8001520993190494047,12713784930730046448,147704872585180344,16302129317897321474,57453892168954545,144802161397334220,17005816548084138044,58267575825567488,17060693998263337020,17022523159857644480,14474635313980621007,13601355423777226252,2447176679803057,17645327640622653643,13838647737409118073,12669737138135693260,2504601911305120554,3226880956825120802,17353477875975594018,4103004394714047016,16335032704678677708,4380943358859921345,14244670169090300731,861244922676579315,1986922797007834907,1948963305156234444,17060321263821396748,1953291256457654464,16334816173148130428,651172570660450496,12347649676247245342,12950021235950559435,6564854192139450228,11509781974149172395,13237690869879256506,12746799597007254967,13092505874171540921,7719208108600077836,16084319781320882930,10046165931140772416,484344351488154428,2176903302353915807,12964207694249343466,16874488755164591048,2165000726787436722,3511131154400981475,16360346792272902686,13591612016907914145,4702039511823954401,130476274492092160,795909191104466847,826]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_3 : List (List Nat) := [[w46,w0,w6,w1,w3,w5],[w2,w58,w0,w4,w1,w13,w3,w5],[w7,w2,w0,w6,w1,w13,w3,w5],[w7,w2,w0,w4,w1,w118,w5],[w28,w7,w2,w0,w4,w1,w5],[w7,w2,w0,w4,w1,w22,w3,w5],[w7,w2,w58,w0,w4,w1,w3,w5],[w2,w58,w0,w4,w1,w3,w5],[w7,w2,w0,w6,w1,w3,w5],[w7,w11,w4,w1,w13,w3,w5],[w34,w7,w0,w4,w1,w13,w3,w5],[w7,w58,w0,w4,w1,w13,w3,w5],[w7,w0,w6,w1,w13,w3,w5],[w7,w0,w4,w1,w118,w5],[w28,w7,w0,w4,w1,w5],[w7,w0,w4,w1,w22,w3,w5],[w34,w7,w0,w4,w1,w3,w5],[w7,w58,w0,w4,w1,w3,w5],[w55,w7,w0,w4,w1,w3,w5],[w7,w0,w6,w1,w3,w5],[w55,w2,w0,w4,w1,w22,w3],[w2,w0,w6,w30,w1,w13,w3,w5],[w2,w0,w6,w23,w1,w13,w3,w5],[w2,w0,w6,w13,w10,w3,w5],[w57,w2,w0,w6,w13,w3,w5],[w2,w0,w6,w1,w92,w3,w5],[w66,w2,w0,w6,w1,w13,w3,w5],[w66,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w1,w13,w8,w5],[w28,w2,w0,w6,w1,w13,w5],[w2,w0,w6,w1,w22,w13,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_3 : LevelN true s29_T 7 s29_d_7_3 := levelStep_fast (nl := 225) (nx := s29_x_6) (decHints s29_P 1050 [12807986149584883680,12804218283977066673,8555715805340970504,17428965931053210643,15563244503103054007,13455527739527512028,16406881395773778603,14029484484805440418,12326259886343830189,14604551393317610403,2165015020490603981,11358272537716967987,12391077830708788091,17501183593118093227,13885128763527465904,8143398540635730109,13811443573505310470,14609715755980948084,6919286060228526970,15842514925555856569,9042412349467883,4273363387031871376,8577021862687243131,228960191389696,846676854730399746,7844246846715293440,1459695852780015856,18428656222132239134,5354518217844244272,9003205492541996027,145260121971806139,15858072600463657423,16171061491952057295,14946077309742652657,14830300714612732125,13673446054244124358,13816035864355915446,18134814599717895175,1135183151089039055,15898505869095317756,11665444191992552733,11666251708202941230,16419210486497664220,3245808519843033809,16369752509235539211,9007112061816328369,11362857904334703388,13533278245624001251,863295978117054384,1143030345144329211,120474763840600539,18157178070972038081,18143949426615217165,12734547057683774587,13912257286757168032,4900217301075936970,13847091920886608058,18144230902664834058,150852998497362973,15130723703147203359,795906999858939584,1175351867355089610,11578959439768563963,76596039303428881,2157455130595180288,445692676811120628,4746719368717278464,937120215887233038,12834697981403989696,2104621327882460662,16631162101608603612,994101448670341920,3964064940952374208,17568260810977276747,7286251017947967698,17532298717049088875,5899593817698366749,12333543633399913976,14946157582305320781,17868241528936068788,2480244010649038882,13767095820438224780,2159686089979238664,17397650944001010629,6617228155061133451,11033294971659416546,16133334177191578764,12691920144220237649,7052473284221233926,13314529310219374066,1004558670109079750,8893337383497263911,13219955290208418683,12362418845308620276,7740540950015686159,17681659104277245836,10531955523192746226,12948903564621220971,8133284853592759799,17506819408380867764,2201252569150256543,17417609714560200495,18227702782812602166,14506621104380203487,1108150394900035000,14523137607882623174,12370135389348558280,7052462161395662427,2158930094396078009,12878538719499361446,6988568334801369538,14271797524257528667,7767010275512271040,13780904955679588123,16509623048705784245,2187419138525673903,14607929781092588651,828633872714574281,8932525643480932203,12961168272612532256,2158739208601796860,13598338272500685990,2159975997557619148,43990]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_4 : List (List Nat) := [[w2,w0,w6,w1,w22,w3],[w28,w2,w0,w4,w1,w22,w5],[w2,w0,w4,w1,w13,w54,w3,w5],[w2,w0,w4,w1,w22,w54,w3,w5],[w2,w0,w4,w1,w54,w3,w5],[w34,w2,w0,w4,w1,w22,w3,w5],[w2,w93,w0,w4,w1,w3,w5],[w93,w0,w4,w1,w3,w5],[w2,w0,w6,w231,w1,w3,w5],[w122,w2,w0,w6,w1,w8,w5],[w55,w2,w0,w238,w4,w1,w3],[w2,w0,w6,w179,w1,w3,w5],[w52,w2,w0,w6,w23,w1,w3,w5],[w52,w2,w0,w6,w10,w3,w5],[w52,w2,w0,w6,w1,w8,w5],[w55,w93,w0,w4,w1,w3,w5],[w2,w0,w6,w30,w103,w1,w3,w5],[w75,w2,w0,w6,w30,w1,w3,w5],[w75,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w30,w1,w235,w3,w5],[w116,w2,w0,w6,w30,w1,w3,w5],[w116,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w23,w103,w1,w3,w5],[w83,w2,w0,w6,w23,w1,w3,w5],[w83,w2,w0,w6,w1,w3,w5],[w2,w0,w23,w1,w8,w5],[w2,w0,w6,w180,w23,w1,w3,w5],[w2,w0,w6,w23,w1,w92,w3,w5],[w74,w2,w0,w6,w23,w1,w3,w5],[w74,w2,w0,w6,w1,w3,w5],[w181,w2,w0,w6,w23,w1,w3,w5],[w2,w0,w6,w1,w448,w3,w5],[w137,w2,w0,w6,w1,w10,w3,w5],[w137,w2,w0,w6,w1,w3,w5],[w2,w232,w0,w6,w1,w10,w3,w5],[w53,w2,w0,w6,w1,w10,w3,w5],[w53,w2,w0,w6,w1,w3,w5],[w2,w0,w1,w10,w8,w5],[w2,w0,w182,w6,w1,w3,w5],[w76,w0,w4,w1,w139,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_4 : LevelN true s29_T 7 s29_d_7_4 := levelStep_fast (nl := 225) (nx := s29_x_6) (decHints s29_P 1053 [2315099730853360352,8205277535181086192,11897930407976416241,12691420835714491120,17468272312170228490,1111064200476558877,12365958916713657520,13455262876747940508,15800032341096253891,18025408995687004618,13380190076544338677,15428762502803725047,7052432146620980380,11705382737395384718,1007318634851909643,13351928748086837399,1657332488037932532,15842446174761757719,12406280091304686571,12396935192476327408,6919250909032350179,15842514925555856569,8205294303774732523,13966194248788081348,12752798589777530314,2175767463901273663,13547035195271339037,688500712493409212,2158831086542200329,13360927273044892519,915558336122304435,17706283856842947611,14247583503845810006,12876554076681647544,13381010020413523386,915833729459799477,515521456223520542,10797223834808229922,8205447870332393868,8879701604954327480,2157835874099477371,16080509149553400183,2502579284252699249,8205447870397030912,12838737084709915067,6745152858955034817,13093575561546592735,13025169583063414713,6583584385134805193,13506822615844215707,12883023809308441017,230263783749059087,1085016969697014011,17310769275533525002,17296653918869108493,10378837875953288973,16698346721966995122,17831721504003788272,16068895276566370077,10161544630666986833,3815122744130609900,7739991762345521212,11709159144742690,12856527929701462495,8224614941742053043,2788409033911069559,216120169823528079,16103166912073506288,12866794072073818241,535993757191579318,580384531077476096,364511062005510624,14947974363423210587,11815136583026744823,12803640815999736653,16094626547558125050,6579015335258995025,18065550752580586766,17996146745066774298,5573237474859104285,12338540522784906043,12631852977539996507,12347547796926806705,7502423796517657421,16106312584080252674,15337767655341683329,613016675895079428,10378837330444779999,8534105220424895595,2159118333093212871,2159932692134587303,9286202589188550472,17926422046715678196,17777361979337496605,11009261016262420509,6557255053555059084,8897823665819462491,2362990609028901691,174435449344584457,11027383168238649823,17477193774231172016,2755957681316597158,10581240242938535209,17878710975456143024,689211450134826511,18210153494809901883,15407534952261115761,15029039704766330549,1006414738752401637,908343873638435944,890600338173772639,13892999817285304799,6672989900738669300,16120386349530042847,18339184746475933057,14028675024687008029,16842857572597429444,12631641806308228560,13678475271751318994,14537019073645622467,14466373451321556436,43220206822277672,8870153890791929033,8586054563941792635,2158422878746626242,2161652787595985977,2183062483038370633,10511151920152624123,67378072501]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_5 : List (List Nat) := [[w76,w0,w4,w1,w3,w5],[w171,w2,w0,w4,w1,w139,w5],[w449,w2,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_5 : LevelN true s29_T 7 s29_d_7_5 := levelStep_fast (nl := 225) (nx := s29_x_6) (decHints s29_P 113 [5085091384927110116,12808742790321741300,2184158936578394827,2070281721998934464,16482255447621679900,13528456745482980277,18424719420224028859,8906989336004352285,845282255459613595,6931954306581728156,18152711809121171714,3316743809148915419,11778]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := ((s29_d_7_0 ++ (s29_d_7_1 ++ s29_d_7_2)) ++ (s29_d_7_3 ++ (s29_d_7_4 ++ s29_d_7_5)))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append (LevelN_append s29_l_7_0 (LevelN_append s29_l_7_1 s29_l_7_2)) (LevelN_append s29_l_7_3 (LevelN_append s29_l_7_4 s29_l_7_5)))
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_7 : 153 = s29_d_7.length := by decide +kernel
def s29_d_8_0 : List (List Nat) := [[w173,w2,w0,w4,w1,w3,w5],[w14,w79,w0,w4,w1,w3,w5],[w79,w2,w0,w6,w1,w3,w5],[w2,w0,w4,w1,w174,w3,w5],[w450,w2,w0,w4,w1,w3,w5],[w2,w0,w42,w6,w1,w3,w5],[w183,w2,w0,w42,w4,w1,w3,w5],[w2,w0,w136,w4,w1,w3,w5],[w56,w2,w0,w6,w1,w3,w5],[w2,w0,w4,w1,w26,w3,w5],[w2,w0,w4,w26,w3,w5],[w2,w175,w0,w4,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_0 : LevelN true s29_T 8 s29_d_8_0 := levelStep_fast (nl := 153) (nx := s29_x_7) (decHints s29_P 690 [6157957075150730854,9431809274889416848,16639584222858755770,795907759802306687,9098081231052005130,4473769924348653754,1361952618225484256,16469123144237874150,1084101830747294625,5620696894148980225,562988608589577,2162766288524425986,11385906945966764151,13308667473407377679,13308289747248070353,18307660848615174577,16455612082953831168,795910850338306353,2139169072385874682,3736649304605320209,3978706035886250971,648800989829794723,12106523556347949131,18311278584894524395,13415239088652284439,2164554715526897840,4602820629866717370,2373397622109040785,4253562415464062976,14037105351391735808,10308070205623702771,981553837465989637,2315152917853914654,11818161804730761987,3171730681974360843,12690065697182060016,7002644697722156802,1256786863669536614,337852474082713969,854289661083666505,795907761504172763,16442090349377150730,513139113167817639,16609222682740992,2162769814692592507,16210390890592628855,1984713221694578656,13308289747248067103,2184774182628798897,14056123532627927377,5180658363899665942,12939768863427609412,12683015313769040804,4847073059457547004,15798274219730813764,3978964624947796787,16235791463714890551,12912857926059754486,12684704163629304748,17524333755684764412,16509774820534322081,840455274428210705,18208057893789235723,49941190925]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8_1 : List (List Nat) := [[w2,w451,w0,w4,w1,w3,w5],[w31,w21,w0,w4,w1,w3,w5],[w31,w14,w0,w4,w1,w3,w5],[w31,w2,w0,w6,w1,w3,w5],[w183,w31,w2,w0,w4,w1,w3,w5],[w138,w2,w0,w4,w1,w3,w5],[w40,w2,w0,w6,w1,w3,w5],[w55,w2,w0,w4,w1,w9,w3,w5],[w2,w0,w6,w1,w9,w3,w5],[w452,w2,w0,w4,w1,w3,w5],[w2,w0,w4,w1,w176,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_1 : LevelN true s29_T 8 s29_d_8_1 := levelStep_fast (nl := 153) (nx := s29_x_7) (decHints s29_P 711 [71514319622312305,5405639586975413605,12735821855977406608,14636769045688201405,11808614903862956255,1228252044616928011,16232346786795187265,3417746571629093195,16931857893641477653,13429257656333239327,7377203054058212256,2162538169284787937,1614154197358608452,12734565185851487454,4819047246593912992,16144174010031449099,3598904486333313172,8864122293171652895,1144037931694622640,3399620348740649456,4349216055974040310,12889368266132992171,6125743354754047500,3409230854706426918,4945146704839620785,4651797160432518208,535975642218923075,8531581328070730756,337928657694713462,13743447263874158667,16579411503140093360,11666713450077097999,161853131872406283,49744152504035374,12691153645724436894,536456374770498307,3316671731392774151,3742975839462948354,1953307732827999003,1180248895598551179,3676134128166154365,2513466747949155120,7565117260177937697,8575610913425526786,2318826051106513888,563166489029509152,5693148072165507586,10512039187465649154,15344414000101347826,2305886505129688189,12860916807336329262,2309958627920118307,12939777633466663746,4446155866597706548,8722891961818592219,842203924771966448,156414057978651678,8999911694815609376,1518018111992133222,11867143670069322910,1031052258001423115,858966952612492334,11581682017504005083,11]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8_2 : List (List Nat) := [[w16,w2,w0,w6,w1,w3,w5],[w2,w0,w11,w4,w1,w3,w5],[w2,w11,w4,w1,w3,w5],[w178,w2,w4,w1,w3,w5],[w2,w233,w0,w4,w1,w3,w5],[w55,w21,w2,w0,w4,w1,w3,w5],[w21,w2,w0,w6,w1,w3,w5],[w2,w0,w453,w4,w1,w3,w5],[w2,w0,w4,w1,w454,w3,w5],[w14,w2,w0,w4,w1,w13,w3,w5],[w14,w2,w0,w6,w1,w3],[w455,w2,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_2 : LevelN true s29_T 8 s29_d_8_2 := levelStep_fast (nl := 153) (nx := s29_x_7) (decHints s29_P 853 [144273519947061728,12947857383257473083,16205341243863408131,3394459705667477547,12806179651538432441,1445956611468036273,16243450250941830750,13912050832519536257,1279322866811080978,5761494879185255185,9694555973175946389,12735826504196720005,1584909572316197053,11666702376827816591,17491983561177828107,4702902302127024212,4702181454016420895,16741272633190859073,18139214090687871921,2025699672289387192,9605945058351468475,1166402740073315166,795907778543740958,1007873949455420922,4919972285729073321,9097807938972503623,2644336805460189776,16986285286183440971,615000541203585820,12690019949071953964,3148510695115988491,9231254141484015618,4544246924927180296,3711118962936144152,5697705681189800872,3103377010234577183,1234286496520538891,2734283117299765505,8009973402729327983,12860912408298332718,9045065567714087,2449995646973788656,6846034521029214720,16157800215156395269,15130322069510025761,2450026516299136155,1591760126860197932,11390234646030456583,218434497669695744,53393103887837187,2744687881677888475,795909944324962846,8389330944476716554,4918850113757279332,4121326295174034259,842667685949182795,4521248109401162814,5135878959457317851,14218165359876113991,3389104143976155912,837669749787779578,1591483836764396043,14718118591383075631,1089603451212254347,6848615124652044560,8576947348977873080,337804379037834759,17310445171567690242,878085313370521616,17302314235379972415,2441709726003413015,16337475237252481663,384872317193164308,9765924439046769417,6826009029199522728,71589069452337486,12098988611786744296,47627]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8_3 : List (List Nat) := [[w2,w105,w0,w6,w1,w3,w5],[w46,w0,w4,w1,w13,w3,w5],[w46,w0,w4,w1,w3,w5],[w7,w2,w0,w4,w1,w13,w3,w5],[w7,w2,w0,w4,w1,w3,w5],[w7,w0,w4,w1,w13,w3,w5],[w7,w0,w4,w1,w3,w5],[w55,w2,w0,w4,w1,w13,w3,w5],[w2,w0,w6,w1,w13,w3,w5],[w2,w0,w4,w1,w118,w13,w5],[w28,w2,w0,w4,w1,w13,w5],[w2,w0,w4,w1,w22,w13,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_3 : LevelN true s29_T 8 s29_d_8_3 := levelStep_fast (nl := 153) (nx := s29_x_7) (decHints s29_P 912 [40532636905574368,1038467386587906,13596897918280664839,16288588204189894645,14051510190135258625,2181397264155606550,18017507553409451763,1230730948644273990,12818289050633782084,3675838242419362032,16491636683386364090,12685953260378065825,5850380475144881912,9713345989511841924,11578959568155268433,1445959022517684783,16231273503182821057,17418822546423157553,6875927271132172722,807120674730612428,1590106226614549855,14174738619395741828,1247872104898413754,14896459561447451558,1227793364967023098,4819251896915583297,1255678643620889057,11665693126756998081,7812620441268914955,4728774183021684196,15480629021332368449,1341998731951002322,18091773415858876923,7796913272266629041,1233542747833942755,7868690372742099777,4554047966093915039,3273322451210875706,3755558166979367921,11487887897618616383,3561246426614451140,5719320569356407105,3755558745303073843,16225745074358858804,9237780590387770625,839788508762048520,6194138023447583243,14657234712745288997,3146620907947084795,12880172746956016427,144150404399841039,17294385656641935344,18185253961923923799,48142944610910181,39406973734551804,2441139060428644354,7753159441688461163,11289349985245121839,250524548515231,12330858715823064258,12722559527060978588,10375435921380784055,11289395052209243905,13451049958806125568,3596720487681548204,11790203368855265082,3331041647372389035,2178258616136184298,1005327804453420218,14671773464142263050,17790082683647085483,12942284002574578449,6560437810387692338,2237140236128628915,2020721072878514353,16360229509596384011,9168589068585349298,818260427195138234,13812736991029146459,12912800028714483632,6986694655657074935,154030322804717027,3704196443600822035,2907165038148008063,71134883544547251,14974257637610229555,12047185749183137167,11255512152841784075,219850618527]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8_4 : List (List Nat) := [[w2,w0,w4,w1,w22,w3,w5],[w239,w2,w0,w4,w1,w3,w5],[w2,w0,w4,w1,w456,w3,w5],[w122,w2,w0,w6,w1,w3,w5],[w2,w0,w238,w4,w1,w3,w5],[w52,w55,w2,w0,w4,w1,w3,w5],[w52,w2,w0,w6,w1,w3,w5],[w2,w0,w4,w1,w457,w3,w5],[w2,w177,w0,w4,w1,w3,w5],[w458,w55,w2,w0,w4,w1,w3,w5],[w2,w0,w4,w1,w459,w3,w5],[w239,w55,w2,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_4 : LevelN true s29_T 8 s29_d_8_4 := levelStep_fast (nl := 153) (nx := s29_x_7) (decHints s29_P 856 [6927433432410682080,13898665556181448863,3459028400686017289,12730277735440347171,1090771283161890826,5404593335345090448,18428747253085412523,6012397251882385432,11307319525029065266,771017048504114395,2176240450991962800,4122116694614356838,12915677063225273118,13766588365518618302,1131213481631030844,16365529849810510843,13839508649540176561,1289624887674945487,6158924957566965358,10397414069767759221,231739710874821808,13417071220377232183,11913687520505606334,2989613421476363,12716766426296471561,6773997671767539715,13095235558109001394,3318223129927158460,4487349146935746763,13849255097336218088,13475262797342367490,5414648993062846976,2083965241241655442,14678613184673946843,13510379006145049025,3474378090170817536,3122517308650889697,3958707464516078347,3472416922332889569,5842599568059639936,2306037279263577426,2506801377513177118,12860916807336198290,144728724808860195,144150381071564832,12322411676474085279,12331455903208180400,2462383549382246299,2450006721832035522,16536679144399704549,10649656561455420792,18203744008003990707,801136427148181756,3736649304616729651,3707434445476977627,1747341748843815098,5406859523876327534,16980825706555049136,1663269425271003915,11592047797458572567,795909944324962851,5350273521950218,3098591935631179809,288304520208517899,844565813115228080,16156157021035356188,6775442675634023994,2209942751224763107,4446155840757314528,2163195906277422043,148900455701485570,18098559978435297202,12876559552896622347,148531905850720015,1935875083599923]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8_5 : List (List Nat) := [[w2,w0,w6,w30,w1,w3,w5],[w237,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w23,w1,w3,w5],[w460,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w1,w10,w3,w5],[w57,w2,w0,w6,w1,w3,w5],[w2,w0,w6,w1,w8,w5],[w2,w0,w4,w1,w139,w3,w5],[w2,w234,w0,w4,w1,w3,w5],[w2,w0,w461,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8_5 : LevelN true s29_T 8 s29_d_8_5 := levelStep_fast (nl := 153) (nx := s29_x_7) (decHints s29_P 800 [16789957132404920064,13851963523840028418,5734753610412478211,652788780816253686,5693127718141377520,7276102900305116163,4392627370347061026,8877993114954578978,537704087174462268,2544292673008657655,17295406824633139772,2543574283009124,12716766426296352770,5425430659130739459,16150718163864622048,10018795710908568569,16815887623012424475,16095003090017382401,12703816029668576561,10384897765417611274,12324857917773115438,5661193467716466416,3400744716496977741,3012781671705671375,4299665841966627755,15759419831704926063,18066030478006858964,16815889841605605901,4251961044613728513,8102058208857360304,691792933193385136,6583078523768801689,17496750763210367179,2764966371449235810,15189792509729568432,16800663190406057005,15920733923043142433,14974447803375482544,10984035979208023508,16792513271623684670,9723918266213703123,15959467606948639266,13197557607591267451,14442800575054922934,2461145866081017892,2860484106576106128,10512047111768683067,2459369063854236190,10563634801571240748,2305259297972019854,10591708983165814002,11071522314421517599,18131309531464570559,10425720017237474075,8871575725883145113,7233940470459415310,15284650070214206532,126222352981427684,1004840360910766267,13495929772788861354,18170899683104988188,13387994326810253432,15844822313371553470,18118105532788882395,1437462144177146803,5775273114628763460,2644336807610544674,16986280870889689675,8396094797392960284,136509801637119092,13964450662907097116,52739458742758321,2314888004757544988,12696546613168972592,770303561865165583,658847481385320450,15793476191268583221,12840651110650228402,2531621134214153418,8592229155]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
def s29_d_8 : List (List Nat) := ((s29_d_8_0 ++ (s29_d_8_1 ++ s29_d_8_2)) ++ (s29_d_8_3 ++ (s29_d_8_4 ++ s29_d_8_5)))
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := (LevelN_append (LevelN_append s29_l_8_0 (LevelN_append s29_l_8_1 s29_l_8_2)) (LevelN_append s29_l_8_3 (LevelN_append s29_l_8_4 s29_l_8_5)))
def s29_x_8 := toC16 s29_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_8 : 69 = s29_d_8.length := by decide +kernel
def s29_d_9_0 : List (List Nat) := [[w79,w2,w0,w4,w1,w3,w5],[w2,w0,w42,w4,w1,w3,w5],[w56,w2,w0,w4,w1,w3,w5],[w31,w2,w0,w4,w1,w3,w5],[w40,w2,w0,w4,w1,w3,w5],[w2,w0,w4,w1,w9,w3,w5],[w16,w2,w0,w4,w1,w3,w5],[w21,w2,w0,w4,w1,w3,w5],[w462,w2,w0,w4,w1,w3,w5],[w14,w2,w0,w4,w1,w3,w5],[w2,w105,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_9_0 : LevelN true s29_T 9 s29_d_9_0 := levelStep_fast (nl := 69) (nx := s29_x_8) (decHints s29_P 895 [7392178734304219878,7905747464450631238,16597570946063558379,5252679191508739658,8141277633736391198,11581673070651214592,1591483906595841547,5860984210115139094,1806314335250764113,9300475393252569419,8147551713660444337,13422291876663325041,17694361739959705776,839938099302675544,7257070752643309754,15809582375557686889,7450764398914549467,1519364975727546215,16435065595450446869,941193008522136481,13405991117859453104,6103867699864409424,8212347292674235993,8454922663173512885,7018128111311058293,1252389245441937761,15712492528719830806,585426230145911716,4632586312200617136,7377246249768689727,13152315643058153061,8536123305071401838,1866324119774466550,13411303944060241950,10016270547683352752,1588540015888998623,5057127214534247958,5222189269682374214,12762097731163672961,5424946685240349211,8717756949610149012,5216971084262418975,5599341367806937160,2070322071400105195,13143287558947871931,15809582358381087588,7450764398914549467,9358865304616513383,795914771435192593,1006748048480144890,837874350304020730,2199814568791082120,7392741821732381429,9840005488966167430,7070394216900167559,5063812374117901412,13915701395766559046,14677767832924699409,13988812709277970881,14677736642719714802,13143287558989838193,3136306643064998756,7488127025767197675,7198755700990881383,16335088142860334561,5693984684802522737,2254905942440283915,4913188801440449712,12879647037166891704,17740225806387803774,7430424016030135809,1386844935853904615,4620413890699846324,12891489023540272683,1433663198956777954,5428161248595404830,13104170576683488661,6358612354918733150,1949489139068037278,11954834957742900511,47627]) s29_cfg s29_l_8 s29_n_8 rfl (by decide +kernel)
def s29_d_9_1 : List (List Nat) := [[w2,w0,w4,w1,w13,w3,w5],[w122,w2,w0,w4,w1,w3,w5],[w52,w2,w0,w4,w1,w3,w5],[w2,w463,w0,w4,w1,w3,w5],[w55,w2,w0,w4,w1,w3,w5],[w2,w0,w6,w1,w3,w5],[w2,w0,w4,w464,w1,w3,w5],[w183,w2,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_9_1 : LevelN true s29_T 9 s29_d_9_1 := levelStep_fast (nl := 69) (nx := s29_x_8) (decHints s29_P 616 [1447974435525235013,17734845363087434113,1233739248494522242,4419110078460466255,4968897508618360917,12939923870243053509,4397187671537211700,9444602649556374814,15798274211879121795,8358315715310711071,17604502719979532895,7301765894688231185,13059688594146636773,8463765544090590046,9302218106177140213,13439647690866447841,14627892743165157552,838658556491378911,9500491334835142842,10284063592067648392,17904192848074225883,1734422698480702904,4255326793672954900,5934536067336472661,16121510200826825839,9489329795525702576,14677736638428941816,16336210881208735313,6166918091945365105,15792975090457855477,3125031226560994091,1007880187889837854,8206319276247468891,8602192980632166750,17943667060870046199,13262009456917416166,9129567970017853106,17393448638844310901,2256839005047091506,16338055982398971734,8206317072946197873,17586399271351888702,17364140694399623120,13238247207825701407,18005947867596795507,13237132017280245585,4284605167591912375,12746509330316992379,4748829402781431731,8206319281785825374,7714088655126585118,8206319281521424472,12819579393319405598,3160167852576502242,4499626780607065051,7224604577598021240,12867719553299444307,12879928485381032756,9292184416732164797,9531981811214975988,9455340845158309419,8206324002384715307,7591474113342]) s29_cfg s29_l_8 s29_n_8 rfl (by decide +kernel)
def s29_d_9 : List (List Nat) := (s29_d_9_0 ++ s29_d_9_1)
theorem s29_l_9 : LevelN true s29_T 9 s29_d_9 := (LevelN_append s29_l_9_0 s29_l_9_1)
def s29_x_9 := toC16 s29_d_9
theorem s29_n_9 : 19 = s29_d_9.length := rfl
def s29_d_10 : List (List Nat) := [[w2,w0,w4,w1,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_10 : LevelN true s29_T 10 s29_d_10 := levelStep_fast (nl := 19) (nx := s29_x_9) (decHints s29_P 49 [1089391643044417453,15842515122075418866,11597302028060921835,13672293716014987039,285667105837625854,8727953932387294795,241806053470455]) s29_cfg s29_l_9 s29_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 11 := lowSearch s29_B s29_l_10 (by decide +kernel)

def T_raw : Nat := 2463520898557476676
def wit : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s29_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 11) (p3 := 27) (by decide +kernel) (by decide +kernel) s29_B (by change LowN true s29_R s29_T 11; exact s29_L) h hlt

end PEqualNP.Outside.V_meta_128106__k13

theorem PEqualNP.Outside.V_meta_128106__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463520898557476676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2463520898557476676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128106__k13.upper, PEqualNP.Outside.V_meta_128106__k13.lower⟩
