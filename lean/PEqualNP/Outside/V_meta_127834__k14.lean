import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127834__k14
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 14468034567615334600
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18422818335611355050
def w6 : Nat := 18014673391583296000
def w7 : Nat := 1080880403494997760
def w8 : Nat := 70369817935872250
def w9 : Nat := 9857404096456984780
def w10 : Nat := 14754017507706719424
def w11 : Nat := 18085043209519168250
def w12 : Nat := 18445336677350834170
def w13 : Nat := 360293467831665920
def w14 : Nat := 6124988953138320640
def w15 : Nat := 1083695196212432650
def w16 : Nat := 17721934948970067440
def w17 : Nat := 6147507294877799760
def w18 : Nat := 18442521884633399280
def w19 : Nat := 12658122850304700330
def w20 : Nat := 14699973487531969536
def w21 : Nat := 57421771435671756
def w22 : Nat := 12153149036796881064
def w23 : Nat := 17940362863843014904
def w24 : Nat := 18229723555195321596
def w25 : Nat := 70932776479359228
def w26 : Nat := 18158790778715962368
def w27 : Nat := 1084258154755919628
def w28 : Nat := 9847833801217706154
def w29 : Nat := 17577817561837401072
def w30 : Nat := 12295014589755599520
def w31 : Nat := 12249977906276641280
def w32 : Nat := 47851476196393130
def w33 : Nat := 868082074056920076
def w34 : Nat := 18432388630850633676
def w35 : Nat := 3674993371882992384
def w36 : Nat := 768438411859724970
def w37 : Nat := 67555025218437360
def w38 : Nat := 17294086455919964160
def w39 : Nat := 2459565876494606882
def w40 : Nat := 9838263505978427528
def w41 : Nat := 11574427654092267680
def w42 : Nat := 13889313184910721216
def w43 : Nat := 9259542123273814144
def w44 : Nat := 8102099357864587376
def w45 : Nat := 5497853135693827148
def w46 : Nat := 3038287259199220266
def w47 : Nat := 66688592875678956
def w48 : Nat := 18446462603027742720
def w49 : Nat := 17072280789786094828
def w50 : Nat := 17940090184959262968
def w51 : Nat := 47473235606415528
def w52 : Nat := 18432332555757604044
def w53 : Nat := 576451956344616960
def w54 : Nat := 192153581282568874
def w55 : Nat := 18216159773593488588
def w56 : Nat := 504683533848084224
def w57 : Nat := 12297826453305337856
def w58 : Nat := 17870556004450629632
def w59 : Nat := 18374686483949813760
def w60 : Nat := 48038393173158570
def w61 : Nat := 70079538276137208
def w62 : Nat := 18444493343342199032
def w63 : Nat := 69806859392385272
def w64 : Nat := 18229670572478745804
def w65 : Nat := 574489328088579840
def w66 : Nat := 17940089119807373312
def w67 : Nat := 273744035641592
def w68 : Nat := 17892889628236599376
def w69 : Nat := 264582440900361300
def w70 : Nat := 6288226040028611652
def w71 : Nat := 280375465148160
def w72 : Nat := 18422159719556229288
def w73 : Nat := 17870283325566877696
def w74 : Nat := 18446735281911494656
def w75 : Nat := 576179277460865024
def w76 : Nat := 272678883751936
def w77 : Nat := 47475443219606186
def w78 : Nat := 18376656808787247104
def w79 : Nat := 18444772653655457536
def w80 : Nat := 12297265702375041536
def w81 : Nat := 17870557069602519288
def w82 : Nat := 69805794240495616
def w83 : Nat := 71776119077928960
def w84 : Nat := 48036194149902506
def w85 : Nat := 18374694180531209984
def w86 : Nat := 18374960227985455352
def w87 : Nat := 14767002937602273006
def w88 : Nat := 12153148315242375168
def w89 : Nat := 17940361798691125248
def w90 : Nat := 18229670778637176060
def w91 : Nat := 8594069049779176516
def w92 : Nat := 8606502516247523440
def w93 : Nat := 14973568041131756748
def w94 : Nat := 17072020291429597184
def w95 : Nat := 17005852695266913516
def w96 : Nat := 12105953960452488444
def w97 : Nat := 18182157599834898432
def w98 : Nat := 47565955360423164
def w99 : Nat := 18229445395933298688
def w100 : Nat := 18398611856975790080
def w101 : Nat := 278159262022908
def w102 : Nat := 264305003192844288
def w103 : Nat := 216453157629263616
def w104 : Nat := 18182435037542415444
def w105 : Nat := 18446740040735259732
def w106 : Nat := 277437707517012
def w107 : Nat := 12105863448311671466
def w108 : Nat := 48128913903910142
def w109 : Nat := 12297641735351828480
def w110 : Nat := 18182250319588906068
def w111 : Nat := 12152963597288865792
def w112 : Nat := 6076759957906455804
def w113 : Nat := 18375530908880142336
def w114 : Nat := 18229538115687306324
def w115 : Nat := 18158793707883658922
def w116 : Nat := 187647121205930
def w117 : Nat := 6340786801837277184
def w118 : Nat := 18399174806929342464
def w119 : Nat := 47288517652906152
def w120 : Nat := 185439508015272
def w121 : Nat := 71157076851477756
def w122 : Nat := 57646071807790284
def w123 : Nat := 18374871923457829032
def w124 : Nat := 12105956176655613696
def w125 : Nat := 144865785184168618
def w126 : Nat := 12297643942965019138
def w127 : Nat := 18254496668866379776
def w128 : Nat := 18446739679958006784
def w129 : Nat := 191968863329059498
def w130 : Nat := 18230566897793891328
def w131 : Nat := 3732583368597753036
def w132 : Nat := 17348077699536568512
def w133 : Nat := 1084254856221035532
def w134 : Nat := 3513019641033179328
def w135 : Nat := 219563727564573708
def w136 : Nat := 9268584644341702816
def w137 : Nat := 9847871184613059242
def w138 : Nat := 17940928021409757946
def w139 : Nat := 579286540271356426
def w140 : Nat := 8093056836796698704
def w141 : Nat := 9847306027046316200
def w142 : Nat := 1148682818829742320
def w143 : Nat := 14754004313567183040
def w144 : Nat := 918946255063793856
def w145 : Nat := 13838449003903847436
def w146 : Nat := 12297828652328593920
def w147 : Nat := 18446742978492890880
def w148 : Nat := 18419899089289257120
def w149 : Nat := 11577242446809702570
def w150 : Nat := 11574438692158220970
def w151 : Nat := 1085086035472220160
def w152 : Nat := 18442505391958978800
def w153 : Nat := 1080863910820577280
def w154 : Nat := 12295003594639319200
def w155 : Nat := 10342666664361363592
def w156 : Nat := 11577253441925982890
def w157 : Nat := 18230849472282295552
def w158 : Nat := 18301784464964780032
def w159 : Nat := 18375251641516556802
def w160 : Nat := 18302062641406672128
def w161 : Nat := 144958522118045442
def w162 : Nat := 215893514800529922
def w163 : Nat := 4967170146162372334
def w164 : Nat := 17005851681654631424
def w165 : Nat := 17072279776173812736
def w166 : Nat := 12297642465496268970
def w167 : Nat := 17072021305041879276
def w168 : Nat := 17005592196910415872
def w169 : Nat := 18446722087771958272
def w170 : Nat := 1440870406117326848
def w171 : Nat := 18380034508508561408
def w172 : Nat := 66429108131463404
def w173 : Nat := 66428094519181312
def w174 : Nat := 1369374662504546048
def w175 : Nat := 18374707374670746368
def w176 : Nat := 260498356497644
def w177 : Nat := 17361657973812822000
def w178 : Nat := 9838301035402668714
def w179 : Nat := 3689292520605548544
def w180 : Nat := 12249978636421081770
def w181 : Nat := 6866947422733225036
def w182 : Nat := 12288221703838402696
def w183 : Nat := 12943521941131665568
def w184 : Nat := 18037004816346009680
def w185 : Nat := 723401728380766730
def w186 : Nat := 47888859591746218
def w187 : Nat := 18374910784321932288
def w188 : Nat := 17364467268972116730
def w189 : Nat := 3674937296789962752
def w190 : Nat := 17207390840222969548
def w191 : Nat := 18082228416801733360
def w192 : Nat := 6196858530704632320
def w193 : Nat := 18082217421685453040
def w194 : Nat := 1012197262166330380
def w195 : Nat := 12249790989299875840
def w196 : Nat := 6124047754004856060
def w197 : Nat := 6196671613727866880
def w198 : Nat := 12105860519143974912
def w199 : Nat := 6123863036051346684
def w200 : Nat := 18445898553562562304
def w201 : Nat := 18437117630362799308
def w202 : Nat := 18446177812336213244
def w203 : Nat := 1084536331197811724
def w204 : Nat := 3688782553368571952
def w205 : Nat := 18398836449405684804
def w206 : Nat := 18230009076031291562
def w207 : Nat := 264305733337284778
def w208 : Nat := 6173027346311479210
def w209 : Nat := 17149931685391944704
def w210 : Nat := 18085032171453214960
def w211 : Nat := 6173026616167038720
def w212 : Nat := 18182435759096921340
def w213 : Nat := 12176608577669824764
def w214 : Nat := 6125175870115086080
def w215 : Nat := 191965934161362944
def w216 : Nat := 18350756712877325312
def w217 : Nat := 71209853409623292
def w218 : Nat := 18445896337359437052
def w219 : Nat := 18158791861047721212
def w220 : Nat := 3688501078391795760
def w221 : Nat := 18374779942438196480
def w222 : Nat := 71117494432868604
def w223 : Nat := 1084255955732663564
def w224 : Nat := 18158606060762452992
def w225 : Nat := 70932054924853332
def w226 : Nat := 3675143635608845226
def w227 : Nat := 216361528796949418
def w228 : Nat := 17577814263302516976
def w229 : Nat := 6196859260849072810
def w230 : Nat := 18158513701785698304
def w231 : Nat := 287948901242044416
def w232 : Nat := 18374689782484697856
def w233 : Nat := 18229722472863562752
def w234 : Nat := 12152964318843371688
def w235 : Nat := 18229446478265057532
def w236 : Nat := 12105861240698480808
def w237 : Nat := 18374742559042843392
def w238 : Nat := 225176545447116
def w239 : Nat := 70931694147600384
def w240 : Nat := 18421974280048214016
def w241 : Nat := 281097019654056
def w242 : Nat := 12177451920268394496
def w243 : Nat := 6269291058224496384
def w244 : Nat := 18374871201903323136
def w245 : Nat := 18374782141461452544
def w246 : Nat := 6293499005738876928
def w247 : Nat := 6076574518398440532
def w248 : Nat := 18158566478343843840
def w249 : Nat := 14699974363705298124
def w250 : Nat := 12250540864820128258
def w251 : Nat := 12153527277386858666
def w252 : Nat := 18230664754328786176
def w253 : Nat := 18229725771398446848
def w254 : Nat := 18230288712762064638
def w255 : Nat := 12297264224906291368
def w256 : Nat := 191968141774553602
def w257 : Nat := 624499145610799786
def w258 : Nat := 17564250481700683968
def w259 : Nat := 1152640029898506240
def w260 : Nat := 18226345803934399728
def w261 : Nat := 17361376567555522560
def w262 : Nat := 18226068727004135664
def w263 : Nat := 18230514121235745792
def w264 : Nat := 18226291996584102912
def w265 : Nat := 18230553703654354944
def w266 : Nat := 18158778615368577264
def w267 : Nat := 3675217672255110912
def w268 : Nat := 18216198479838769152
def w269 : Nat := 18216214972513189632
def w270 : Nat := 18226348071677132544
def w271 : Nat := 18215935473221370060
def w272 : Nat := 18158738878331145420
def w273 : Nat := 18158738002157816832
def w274 : Nat := 71156870693047500
def w275 : Nat := 6172933887823096490
def w276 : Nat := 9857478863247690956
def w277 : Nat := 868647231623663118
def w278 : Nat := 3472893453794423346
def w279 : Nat := 14699749187159851008
def w280 : Nat := 67818908009165040
def w281 : Nat := 11574992811659010722
def w282 : Nat := 17365032426538859772
def w283 : Nat := 768614333720210090
def w284 : Nat := 14770959040569474300
def w285 : Nat := 11718542842201677984
def w286 : Nat := 17293822573129236480
def w287 : Nat := 9838828663545170570
def w288 : Nat := 9982378694087837832
def w289 : Nat := 8574853692509913088
def w290 : Nat := 9871608910517829632
def w291 : Nat := 9800113166905048832
def w292 : Nat := 8606510212828919664
def w293 : Nat := 18442240478376099840
def w294 : Nat := 10342674360942759816
def w295 : Nat := 17365598692207165440
def w296 : Nat := 8608472841084956784
def w297 : Nat := 12297818344407081120
def w298 : Nat := 18374950366740541440
def w299 : Nat := 10344636989198796936
def w300 : Nat := 17294102948594384640
def w301 : Nat := 18413117198488340616
def w302 : Nat := 8608480056630015744
def w303 : Nat := 9838394347862163336
def w304 : Nat := 9871759028214794376
def w305 : Nat := 17149707385019826176
def w306 : Nat := 1296755218007916544
def w307 : Nat := 17149969068787297792
def w308 : Nat := 1225259474395135744
def w309 : Nat := 17216698429492559872
def w310 : Nat := 67253750442421998
def w311 : Nat := 17216960113260031488
def w312 : Nat := 17216961135462248174
def w313 : Nat := 17216699451694776558
def w314 : Nat := 17149970090989514478
def w315 : Nat := 144680345676153346
def w316 : Nat := 15996504405167767552
def w317 : Nat := 15925008661554986752
def w318 : Nat := 9607678634631714
def w319 : Nat := 13474770088229863424
def w320 : Nat := 4971692514797879296
def w321 : Nat := 13474975696904305408
def w322 : Nat := 4900196771185098496
def w323 : Nat := 13527405908887011328
def w324 : Nat := 18393901841219077188
def w325 : Nat := 4919131752989213764
def w326 : Nat := 13527611517561453312
def w327 : Nat := 3689348595698578176
def w328 : Nat := 4919337361663655748
def w329 : Nat := 4971767573646361668
def w330 : Nat := 6845471435196989440
def w331 : Nat := 11600991167830753280
def w332 : Nat := 11529495424217972480
def w333 : Nat := 6866968313454157644
def w334 : Nat := 12288259087233755784
def w335 : Nat := 18432107379212156928
def w336 : Nat := 12943542831852598176
def w337 : Nat := 14771525306237779968
def w338 : Nat := 6872295447291972684
def w339 : Nat := 12297791853048793224
def w340 : Nat := 1085099281151364108
def w341 : Nat := 12948869965690413216
def w342 : Nat := 14700029562624999168
def w343 : Nat := 6872316011595390720
def w344 : Nat := 11574532107696930720
def w345 : Nat := 11601167776886005920
def w346 : Nat := 18014398513676288000
def w347 : Nat := 432064089351454720
def w348 : Nat := 360568345738673920
def w349 : Nat := 18084767257870336000
def w350 : Nat := 70644695842880250
def w351 : Nat := 18085042135777344000
def w352 : Nat := 18084768331612160250
def w353 : Nat := 18014674465325120250
def w354 : Nat := 17725886662480691200
def w355 : Nat := 17654390918867910400
def w356 : Nat := 2825787833715210
def w357 : Nat := 12610078959573401600
def w358 : Nat := 5836383643454341120
def w359 : Nat := 12610271374108307200
def w360 : Nat := 5764887899841560320
def w361 : Nat := 12659337080509235200
def w362 : Nat := 18397292786619535440
def w363 : Nat := 12659529495044140800
def w364 : Nat := 1085102528146640640
def w365 : Nat := 5787213827046133840
def w366 : Nat := 5787406241581039440
def w367 : Nat := 5836471947981967440
def w368 : Nat := 186916976765440
def w369 : Nat := 17207128280282169344
def w370 : Nat := 18081952508102574080
def w371 : Nat := 17207353456827616460
def w372 : Nat := 18446649520004508160
def w373 : Nat := 14757432642362994380
def w374 : Nat := 17361652476254681840
def w375 : Nat := 18446687779573189836
def w376 : Nat := 217017207094444032
def w377 : Nat := 12249940522881288192
def w378 : Nat := 6196747256691901644
def w379 : Nat := 13489312229022214656
def w380 : Nat := 9800019708416666112
def w381 : Nat := 17578658688232845552
def w382 : Nat := 12249966911160360960
def w383 : Nat := 6196760605450260720
def w384 : Nat := 3689345503322124336
def w385 : Nat := 12614488001201809920
def w386 : Nat := 11529401965729589760
def w387 : Nat := 14974412466062085324
def w388 : Nat := 14757451334060670924
def w389 : Nat := 14766740231632584704
def w390 : Nat := 17364191317323284480
def w391 : Nat := 18443912766842859760
def w392 : Nat := 3727573847591551146
def w393 : Nat := 18398876083363901520
def w394 : Nat := 1130122761900851370
def w395 : Nat := 12321567108377804800
def w396 : Nat := 17216923606038006988
def w397 : Nat := 47850746051952640
def w398 : Nat := 18014662396467015680
def w399 : Nat := 18422817605466914560
def w400 : Nat := 14766965408178031820
def w401 : Nat := 17364456230906163440
def w402 : Nat := 216176080698999552
def w403 : Nat := 12288071586141437952
def w404 : Nat := 6144317044709195724
def w405 : Nat := 13522676909374845696
def w406 : Nat := 9847683537491853312
def w407 : Nat := 12294826985584066560
def w408 : Nat := 6147694899049332720
def w409 : Nat := 3688504376926679856
def w410 : Nat := 12657946198299774720
def w411 : Nat := 11577065794804776960
def w412 : Nat := 14973571339666640844
def w413 : Nat := 18422724877122972330
def w414 : Nat := 12297922110816976640
def w415 : Nat := 14771750482783227084
def w416 : Nat := 17365863605790044400
def w417 : Nat := 14700010870927322624
def w418 : Nat := 17294097451036244480
def w419 : Nat := 18432351247455280588
def w420 : Nat := 18442510889517118960
def w421 : Nat := 18432201129758315844
def w422 : Nat := 18442334280461866320
def w423 : Nat := 1081057055499923370
def w424 : Nat := 18374874131071019690
def w425 : Nat := 12250071364765024000
def w426 : Nat := 6148820867675914240
def w427 : Nat := 4539628425446424576
def w428 : Nat := 13906834177581318144
def w429 : Nat := 13835338433968537344
def w430 : Nat := 18428941610357145792
def w431 : Nat := 4557430618215890688
def w432 : Nat := 13889382454143287232
def w433 : Nat := 13907046108447621312
def w434 : Nat := 6269106340270987008
def w435 : Nat := 18422255377067868072
def w436 : Nat := 18446648042535757992
def w437 : Nat := 3529750067663352060
def w438 : Nat := 18229498378649874480
def w439 : Nat := 12153711995340368042
def w440 : Nat := 18230289820863627264
def w441 : Nat := 12153151244410071722
def w442 : Nat := 18158794077250846464
def w443 : Nat := 17509995355293351936
def w444 : Nat := 936467247734390784
def w445 : Nat := 864971504121609984
def w446 : Nat := 4543075445939912460
def w447 : Nat := 18378077429350272012
def w448 : Nat := 17578660955975578368
def w449 : Nat := 868349255382531852
def w450 : Nat := 936480493413534732
def w451 : Nat := 14915921969323966464
def w452 : Nat := 3530540633703776256
def w453 : Nat := 3459044890090995456
def w454 : Nat := 18388250265551646768
def w455 : Nat := 14974414888423640832
def w456 : Nat := 3472555895134682928
def w457 : Nat := 3472328296227680304
def w458 : Nat := 3530593616420352048
def w459 : Nat := 18226067696211984384
def w460 : Nat := 3746713415867891712
def w461 : Nat := 18216212550151634124
def w462 : Nat := 3746767223218188528
def w463 : Nat := 14700027294882266352
def w464 : Nat := 14757448241684217084
def w465 : Nat := 14920368394347727872
def w466 : Nat := 6158391016886304768
def w467 : Nat := 11574990612635754658
def w468 : Nat := 17362220992485851136
def w469 : Nat := 1084522862180368332
def w470 : Nat := 18432372086636605632
def w471 : Nat := 18432123923426184972
def w472 : Nat := 264913582878960
def w473 : Nat := 17348147020308742092
def w474 : Nat := 9757796331596458
def w475 : Nat := 18445883091680293104
def w476 : Nat := 13775712468136176
def w477 : Nat := 17364754267276836864
def w478 : Nat := 17364755143450165452
def w479 : Nat := 18389305796714557488
def w480 : Nat := 57685860384829692
def w481 : Nat := 1139130107186577612
def w482 : Nat := 8598779065535889408
def w483 : Nat := 11718545041224934048
def w484 : Nat := 17577549349719638016
def w485 : Nat := 2450145844981181098
def w486 : Nat := 18230554734446506224
def w487 : Nat := 3459029428208726256
def w488 : Nat := 17577605424812667648
def w489 : Nat := 14771737443262513392
def w490 : Nat := 3675205508907725808
def w491 : Nat := 4543906625191097088
def w492 : Nat := 18229710309516177648
def w493 : Nat := 18158777584576425984
def w494 : Nat := 14757170082422194176
def w495 : Nat := 3688729501932519408
def w496 : Nat := 14770681912099602672
def w497 : Nat := 14770906264011328764
def w498 : Nat := 14973359357260730112
def w499 : Nat := 1081144286285725440
def w500 : Nat := 6125026336533673728
def w501 : Nat := 1152654100211371212
def w502 : Nat := 18442465603381939392
def w503 : Nat := 18379132960513182732
def w504 : Nat := 17365810674613076172
def w505 : Nat := 11574429861705458338
def w506 : Nat := 17294089754454848256
def w507 : Nat := 18442518586098515184
def w508 : Nat := 67607801776582896
def w509 : Nat := 17361654726817545468
def w510 : Nat := 17294099650059500544
def w511 : Nat := 17294100526232829132
def w512 : Nat := 18442296759627559728
def w513 : Nat := 67779377130163452
def w514 : Nat := 1081092385900908492
def w515 : Nat := 8574947150998295808
def w516 : Nat := 11719105792155230368
def w517 : Nat := 17510259238084079616
def w518 : Nat := 2497809674056368298
def w519 : Nat := 18226349102469283824
def w520 : Nat := 3526319539844284656
def w521 : Nat := 17524614461899665408
def w522 : Nat := 14754073788958179312
def w523 : Nat := 3743336746938728688
def w524 : Nat := 4554000141936430848
def w525 : Nat := 18215934597048041472
def w526 : Nat := 6151635617443676160
def w527 : Nat := 9838826464521914506
def w528 : Nat := 14758014507352522752
def w529 : Nat := 3002396888967850
def w530 : Nat := 18445843354642861260
def w531 : Nat := 3602876266761420
def w532 : Nat := 14770680881307451392
def w533 : Nat := 225382703877372
def w534 : Nat := 6869396808222965760
def w535 : Nat := 9982380893111093896
def w536 : Nat := 14973342864586309632
def w537 : Nat := 720763587668257450
def w538 : Nat := 18230514997409074380
def w539 : Nat := 864916305201908940
def w540 : Nat := 70932570320928972
def w541 : Nat := 868294004923223244
def w542 : Nat := 6124999948254600960
def w543 : Nat := 9838265713591618186
def w544 : Nat := 14699976786066853632
def w545 : Nat := 47862471312673450
def w546 : Nat := 18432385332315749580
def w547 : Nat := 57434965575208140
def w548 : Nat := 14700026264090115072
def w549 : Nat := 6845564893685372160
def w550 : Nat := 9982941644041390216
def w551 : Nat := 14916146269696084992
def w552 : Nat := 768427416743444650
def w553 : Nat := 18216215848686518220
def w554 : Nat := 922112900092133580
def w555 : Nat := 6124895494649937920
def w556 : Nat := 15982374357897628876
def w557 : Nat := 18226332609794863344
def w558 : Nat := 13522808481403021994
def w559 : Nat := 18062436906849446570
def w560 : Nat := 922337200464252108
def w561 : Nat := 9838263652007315626
def w562 : Nat := 11574427697041940650
def w563 : Nat := 9838300889373780616
def w564 : Nat := 11574438649208548000
def w565 : Nat := 9847833655188818056
def w566 : Nat := 11577242403860029600
def w567 : Nat := 8574984534393648896
def w568 : Nat := 8608349214746279936
def w569 : Nat := 18446727516610621680
def w570 : Nat := 2449995581255328256
def w571 : Nat := 2459528347070365696
def w572 : Nat := 6845575888801652480
def w573 : Nat := 6872211557990727680
def w574 : Nat := 720586935663331840
def w575 : Nat := 723390690314813440
def w576 : Nat := 18422537230001766400
def w577 : Nat := 281105609588650
def w578 : Nat := 14766965554206919918
def w579 : Nat := 17364456273855836410
def w580 : Nat := 18374873400926579200
def w581 : Nat := 14757432788391882478
def w582 : Nat := 17361652519204354810
def w583 : Nat := 4539697694678990592
def w584 : Nat := 4557361348983324672
def w585 : Nat := 17510262536618963712
def w586 : Nat := 17578393774649966592
def w587 : Nat := 14916149568230969088
def w588 : Nat := 14974187289516638208
def w589 : Nat := 17365019232399323388
def w590 : Nat := 18389041707765399552
def w591 : Nat := 13902824189954408688
def w592 : Nat := 18446518678120772352
def w593 : Nat := 13889366167627297008
def w594 : Nat := 18389322083230547712
def w595 : Nat := 14703351238792891404
def w596 : Nat := 18378908608601456640
def w597 : Nat := 13892690936171643084
def w598 : Nat := 18446479095702163200
def w599 : Nat := 18374702976624234240
def w600 : Nat := 13889326430589865164
def w601 : Nat := 18379188984066604800
def w602 : Nat := 18446650250148948650
def w603 : Nat := 18446744069414584320

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 570277004552308714
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (17476,3,[2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (3084,3,[0,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(13107,3,[0,3,2],false),(17476,3,[2,3],false),(3084,3,[0,3],false)]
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
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64,128,256,512,1024]
def s2_QM : List Nat := [1,4,16,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,8,3,6,7,4,5,11,19,10,9,12,13,14],[15,16,17,18,20]]
def s2_d_3 : List (List Nat) := [[w3,w2,w4,w5],[w1,w2,w6,w5],[w7,w0,w3,w4],[w8,w7,w0,w1],[w9,w2,w4,w5],[w7,w0,w10,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 6 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w1,w2,w11,w4,w5],[w0,w3,w2,w11,w4],[w0,w3,w2,w4],[w7,w0,w1,w11,w4],[w0,w1,w2,w6,w4],[w0,w1,w2,w4,w12],[w8,w0,w1,w2,w4],[w13,w0,w1,w2,w4],[w14,w1,w2,w4,w5],[w15,w0,w1,w2,w4],[w14,w9,w0,w2,w4],[w9,w0,w2,w4],[w0,w1,w2,w16,w4],[w17,w0,w1,w2,w4],[w0,w10,w2,w4,w18],[w0,w10,w2,w4],[w7,w0,w1,w4,w18],[w0,w19,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 6) (nx := s2_x_3) (decHints s2_P 32 [8167286792811307380,3544339916766859266,49]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 18 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w0,w1,w2,w11,w4],[w0,w1,w2,w4,w5],[w14,w0,w1,w2,w4],[w0,w20,w1,w2,w4],[w21,w0,w1,w2,w4],[w0,w1,w2,w4,w18],[w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 18) (nx := s2_x_4) (decHints s2_P 95 [5622869342747165153,656966993875514961,12961518068809408009,16181679823514585859,1018059867172179493,1634859449381159649,13380213878888172411,1270544307394306304]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 7 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 7) (nx := s2_x_5) (decHints s2_P 19 [7012634036544750304,1774353]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 552825289704212396
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (255,3,[0,1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (8738,3,[2,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (2570,3,[1,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,3,[3,2,0],true),(255,3,[0,1,2],false),(8738,3,[2,3],false),(2570,3,[1,3],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,256,512,1024]
def s4_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,2,3,0,5,4,6,7,8,9,10,11,12,13]]
def s4_d_3 : List (List Nat) := [[w22,w23,w24,w4],[w25,w22,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w22,w1,w2,w4],[w25,w0,w1,w2,w4],[w22,w2,w24,w4],[w0,w2,w26,w24,w4],[w25,w0,w2,w24,w4],[w27,w0,w1,w2,w4],[w28,w1,w2,w4],[w0,w1,w2,w29,w4],[w30,w1,w2,w4,w18],[w30,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 26 [4765336515238695168,32994795593794]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 10 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w31,w0,w1,w2,w4],[w32,w0,w1,w2,w4],[w0,w1,w2,w24,w4],[w0,w2,w24,w4],[w33,w0,w2,w4],[w0,w1,w2,w4,w34],[w35,w0,w1,w2,w4],[w0,w1,w2,w4,w18],[w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 10) (nx := s4_x_4) (decHints s4_P 121 [3459063594805636627,1360139924487020051,2381847717427179009,1720485971497259297,16185391969600696800,1811010971323489809,2441234719517053518,1504249670740812305,1306393540444422674,220675]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 9 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 9) (nx := s4_x_5) (decHints s4_P 22 [583040247149756897,115975692689]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (170,3,[1,2],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(170,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 783638292533873376
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (34952,3,[2,3],false) := mkSlice (w := 3) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(13107,4,[0,2,3],false),(34952,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,128,512,2048]
def s6_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,4,2,3,5]]
def s6_d_3 : List (List Nat) := [[w36,w1,w2,w4],[w30,w1,w2,w4],[w37,w7,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 3 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w1,w38,w2,w4],[w0,w1,w2,w4,w18],[w37,w0,w1,w2,w4],[w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 14 [9290877566718000]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 4 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 14 [2607886413011279889,5]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 11074520467475831216
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3840,3,[0,1],true) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(13107,3,[2,3,0],false),(43690,3,[1,2,3],false),(3840,3,[0,1],true)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,128,256,2048,4096,32768]
def s7_QM : List Nat := [1,2,4,8,64,512,1024,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,3,2]]
def s7_d_4 : List (List Nat) := [[w39,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 1 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 1) (nx := s7_x_4) (decHints s7_P 6 [1340281360]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12145267617188063372
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,7,11,13,15],[0,1,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,32,64,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9849522676848167088
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,128,2048,32768]
def s9_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,0,1,3]]
def s9_d_3 : List (List Nat) := [[w40,w1,w2,w4],[w37,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [12816]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 642335698118641898
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,2048]
def s10_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 7523377975159973992
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (170,3,[1,2],false) := mkSlice (w := 1) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (204,3,[0,2],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (240,3,[0,1],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(170,3,[1,2],false),(204,3,[0,2],false),(240,3,[0,1],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64]
def s11_QM : List Nat := [1,2,4,16,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,1,0,3,5,4,6,8,7,9]]
def s11_d_2 : List (List Nat) := [[w40,w41,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 3 [290]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 1 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w43,w0,w1,w2],[w44,w0,w1,w2],[w40,w41,w1,w2],[w40,w0,w42,w2],[w45,w0,w1,w2],[w41,w0,w42,w1],[w46,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 12 [52846085157153]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 7 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w40,w0,w1,w2],[w41,w0,w1,w2],[w0,w42,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 7) (nx := s11_x_3) (decHints s11_P 43 [1586395035998552081,2810842119969772322,81875194147637507]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 12 [19945862005011]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 553076356312525828
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (4278255360,7,[1,0,2,4],false) := mkSlice (w := 8) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3435973836,6,[4,3,2,0],true) := mkSlice (w := 2) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (65535,5,[3,1,0,2],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (16711935,5,[4,0,1,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (1431655765,5,[1,3,4,2],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (572662306,6,[2,3,4],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (168430090,6,[1,3,4],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (1426085120,3,[1,4,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (3435921408,3,[3,2,0],true) := mkSlice (w := 18) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (13369548,3,[2,0,4],true) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SliceProp true s12_R s12_T (168427520,3,[1,3],false) := mkSlice (w := 17) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SliceProp true s12_R s12_T (2155905152,3,[3,4],false) := mkSlice (w := 7) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SliceProp true s12_R s12_T (570434048,3,[2,4],false) := mkSlice (w := 9) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_16 : SliceProp true s12_R s12_T (538976288,3,[3,4],false) := mkSlice (w := 5) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_17 : SliceProp true s12_R s12_T (167774720,3,[1,4],false) := mkSlice (w := 9) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_18 : SliceProp true s12_R s12_T (572653568,3,[2,3],false) := mkSlice (w := 17) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_19 : SliceProp true s12_R s12_T (134744072,3,[3,4],false) := mkSlice (w := 3) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(4278255360,7,[1,0,2,4],false),(4294901760,7,[0,1,2,3],false),(4042322160,6,[0,1,3,4],false),(3435973836,6,[4,3,2,0],true),(65535,5,[3,1,0,2],false),(16711935,5,[4,0,1,2],false),(1431655765,5,[1,3,4,2],false),(572662306,6,[2,3,4],false),(168430090,6,[1,3,4],false),(16711680,3,[0,1,2],false),(1426085120,3,[1,4,2],false),(3435921408,3,[3,2,0],true),(13369548,3,[2,0,4],true),(168427520,3,[1,3],false),(2155905152,3,[3,4],false),(570434048,3,[2,4],false),(538976288,3,[3,4],false),(167774720,3,[1,4],false),(572653568,3,[2,3],false),(134744072,3,[3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_19
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,3)]),(1,[(3,1,3)]),(0,[]),(1,[]),(2,[]),(8,[]),(3,[]),(0,[(1,2,3)]),(8,[(0,0,1)]),(8,[(0,0,2)]),(7,[]),(0,[(1,0,3),(3,2,4)]),(0,[(3,0,3),(1,2,4)]),(0,[(1,0,2)]),(1,[(2,0,3)]),(1,[(1,1,2)]),(0,[(1,0,2),(2,3,4)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(3,0,3),(2,1,4)]),(19,[]),(0,[(3,2,3)]),(0,[(0,1,3)]),(1,[(1,1,3),(3,2,4)]),(1,[(3,1,3),(1,2,4)]),(0,[(2,1,3)]),(1,[(1,2,3)]),(1,[(1,1,3)]),(1,[(3,1,3),(2,0,4)]),(1,[(3,2,3)]),(8,[(0,0,1),(0,0,2)]),(7,[(0,0,1),(0,0,2)]),(5,[(2,2,3)]),(1,[(2,1,2)]),(0,[(1,2,3),(0,1,4)]),(1,[(1,2,3),(0,0,4)]),(1,[(1,1,2),(0,0,4)]),(2,[(1,2,3)]),(7,[(0,1,2)]),(8,[(0,1,2),(2,0,3)]),(2,[(0,2,3)]),(2,[(1,2,3),(0,0,4)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(7,[(0,0,1),(0,2,3)]),(7,[(0,0,1),(0,1,2)]),(7,[(0,0,2),(2,1,3)]),(7,[(0,0,2),(0,1,2)]),(7,[(0,1,2),(2,0,3)]),(15,[]),(3,[(2,0,1)]),(8,[(0,0,1),(0,1,2)]),(11,[]),(8,[(0,0,2),(2,1,3)]),(7,[(0,0,1),(2,2,3)]),(9,[]),(7,[(0,0,1)]),(0,[(1,0,2),(0,3,4)]),(18,[]),(0,[(1,0,2),(1,3,4)]),(5,[(0,0,1)]),(0,[(1,0,2),(1,0,3)]),(0,[(1,0,2),(3,3,4)]),(0,[(1,2,3),(3,0,4)]),(7,[(0,0,2)]),(8,[(0,0,1),(0,2,3)]),(8,[(0,0,1),(2,2,3)]),(8,[(0,0,2),(0,1,2)]),(1,[(1,1,2),(0,0,4),(3,3,4)]),(16,[]),(1,[(1,1,2),(3,3,4)]),(1,[(1,1,2),(0,3,4)]),(8,[(0,0,1),(0,0,2),(0,1,2)]),(7,[(0,0,1),(0,0,2),(0,1,2)]),(5,[]),(4,[]),(14,[]),(6,[]),(1,[(1,1,2),(0,0,4),(1,2,5)]),(2,[(2,2,3),(3,2,3)]),(10,[]),(17,[]),(8,[(0,1,2)]),(2,[(0,2,3),(2,0,4)]),(13,[]),(0,[(1,0,3),(1,0,2),(0,1,5)]),(12,[]),(0,[(1,0,2),(0,1,4)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,10,11,13,14,15,18,19,21,23,24,25,26],[0,1,3,4,5,6,7,8,9,12,16,17,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,1024,2048,8192,16384,32768,262144,524288,2097152,8388608,16777216,33554432,67108864]
def s12_QM : List Nat := [1,2,8,16,32,64,128,256,512,4096,65536,131072,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 88 88 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[76,84,49,75,86,38,81,58,74,5,6,82,10,77,4,69],[20,2,3,52,40,80,15,55,13,87,50,36,8,22,64,0],[14,39,9,25,43,21,42,56,18,1,29,57,44,17,26,48],[7,27,60,71,70,315,33,83,37,88,62,66,47,54,53,65],[101,45,102,46,90,93,104,106,108,174,92,96,98,159,160,313],[103,105,143,158,220,308,312,484,89,91,94,95,100,107,109,111],[112,113,130,145,161,16,175,176,180,192,215,219,97,114,116,121],[123,124,142,144,148,172,173,32,195,201,202,203,214,218,228,299],[300,341,99,110,117,122,127,129,140,146,149,157,166,167,169,184],[186,187,193,194,199,211,213,216,217,227,230,264,276,283,285,286],[292,305,307,311,314,316,326,348,366,382,118,119,120,125,126,128],[131,132,133,134,135,136,141,147,150,151,153,156,165,171,177,178],[179,181,182,183,11,189,190,196,200,205,206,208,209,212,222,223],[229,231,12,239,240,259,261,262,263,274,275,284,287,293,294,23],[24,319,327,328,329,335,336,337,339,350,352,355,359,360,363,377],[378,381,407,415,416,483,115,137,138,154,155,51,162,163,164,168],[170,185,188,191,197,198,204,221,224,226,232]]
def s12_d_4 : List (List Nat) := [[w47,w22,w23,w4,w48],[w22,w49,w50,w4,w48],[w51,w23,w4,w52,w48],[w53,w0,w1,w23,w4],[w54,w23,w55,w4,w48],[w54,w56,w1,w23,w48],[w57,w1,w58,w23,w59],[w60,w58,w23,w52,w48],[w61,w0,w58,w52,w48],[w60,w1,w23,w62,w48],[w60,w63,w23,w52,w48],[w54,w23,w64,w4,w48],[w65,w0,w1,w23,w48],[w60,w56,w1,w23,w48],[w60,w66,w23,w4,w52],[w61,w0,w66,w4,w52],[w67,w60,w23,w4,w52],[w68,w23,w4,w52,w48],[w61,w1,w68,w4,w48],[w54,w23,w4,w52,w48],[w69,w0,w1,w2,w4],[w51,w70,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 22 = s12_d_4.length := rfl
def s12_d_5_0 : List (List Nat) := [[w60,w2,w23,w4,w52,w48],[w22,w49,w23,w59,w4,w48],[w71,w22,w49,w23,w4,w48],[w1,w23,w59,w4,w72,w48],[w51,w1,w23,w59,w4,w48],[w22,w23,w59,w4,w52,w48],[w22,w1,w50,w4,w48],[w54,w1,w58,w23,w4,w48],[w61,w0,w1,w58,w4,w48],[w0,w1,w73,w23,w4,w74],[w75,w0,w1,w73,w23,w4],[w54,w1,w73,w23,w4,w48],[w0,w73,w23,w55,w4,w48],[w61,w0,w1,w73,w4,w48],[w56,w0,w1,w73,w23,w48],[w57,w1,w58,w23,w4,w48],[w0,w1,w58,w23,w59,w74],[w0,w1,w58,w50,w4,w48],[w76,w75,w0,w1,w23,w4],[w75,w0,w1,w58,w23,w59],[w75,w0,w1,w23,w59,w4],[w71,w75,w0,w1,w23,w4],[w60,w1,w58,w23,w4,w48],[w60,w1,w58,w23,w59,w48],[w0,w58,w23,w59,w52,w48],[w61,w0,w1,w58,w59,w48],[w77,w1,w23,w4,w78,w48],[w0,w1,w23,w59,w62,w48],[w60,w63,w1,w23,w59,w48],[w63,w0,w23,w59,w52,w48],[w0,w73,w23,w64,w4,w48],[w56,w0,w23,w64,w4,w48],[w0,w66,w23,w64,w59,w4],[w71,w0,w66,w23,w64,w4],[w54,w1,w66,w23,w4,w48],[w61,w0,w1,w66,w4,w48],[w0,w1,w73,w23,w79,w48],[w80,w1,w66,w23,w4,w48],[w0,w1,w66,w23,w59,w79],[w0,w1,w81,w66,w4,w48],[w82,w56,w0,w1,w23,w48],[w56,w0,w1,w66,w23,w59],[w56,w0,w1,w23,w59,w48],[w83,w56,w0,w1,w23,w48],[w60,w1,w66,w23,w4,w48],[w60,w1,w66,w23,w59,w4],[w0,w66,w23,w59,w4,w52],[w61,w0,w1,w66,w59,w4],[w84,w1,w23,w85,w4,w48],[w0,w1,w23,w59,w86,w4],[w67,w60,w1,w23,w59,w4],[w67,w0,w23,w59,w4,w52],[w60,w87,w23,w59,w4,w48],[w1,w68,w23,w59,w4,w48],[w60,w23,w59,w4,w52,w48],[w60,w23,w4,w52,w48],[w60,w1,w73,w23,w4,w48],[w60,w61,w1,w23,w4,w48],[w1,w68,w23,w4,w48],[w0,w73,w23,w4,w52,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 22) (nx := s12_x_4) (decHints s12_P 128 [193915414314497115,5589231206300040479,16433055493795582192,1089295025724060135,17357399694877192671,1008559965784301472,17325400491747581940,4548986368373682178,17294514093498175985,1367610745149922676,17447144033019170342,17662836748635803472,2258409044568928337,10444102351933546966,1112654223456433695,17641959902010869627,82613430332352]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w61,w0,w23,w4,w52,w48],[w54,w1,w23,w59,w4,w48],[w51,w61,w1,w23,w4,w48],[w88,w1,w89,w23,w4,w48],[w0,w50,w23,w90,w4,w48],[w60,w91,w2,w4,w52,w48],[w60,w92,w1,w2,w4,w48],[w60,w40,w93,w2,w4,w48],[w47,w22,w2,w4,w48],[w47,w0,w94,w2,w4,w48],[w0,w95,w94,w2,w4,w48],[w96,w22,w1,w2,w4,w48],[w22,w1,w2,w97,w4,w48],[w98,w22,w1,w2,w4,w48],[w22,w1,w2,w99,w4,w100],[w101,w22,w1,w2,w4,w100],[w102,w22,w1,w2,w4,w48],[w101,w102,w0,w1,w2,w4],[w103,w0,w1,w2,w104,w48],[w0,w1,w2,w97,w4,w105],[w57,w1,w2,w104,w4,w48],[w106,w102,w0,w1,w2,w4],[w107,w1,w2,w104,w4,w48],[w32,w103,w22,w1,w2,w48],[w108,w22,w1,w2,w4,w48],[w109,w1,w2,w110,w4,w48],[w111,w0,w1,w2,w26,w59],[w112,w22,w1,w2,w59,w4],[w112,w0,w1,w2,w26,w59],[w112,w0,w1,w2,w4,w113],[w25,w112,w0,w1,w2,w59],[w60,w112,w1,w2,w59,w4],[w22,w109,w1,w2,w26,w59],[w109,w1,w2,w59,w4,w72],[w22,w109,w2,w59,w4,w52],[w109,w1,w2,w110,w59,w4],[w22,w1,w2,w114,w59,w4],[w0,w1,w2,w26,w114,w59],[w0,w1,w2,w114,w4,w113],[w25,w0,w1,w2,w114,w59],[w111,w1,w2,w114,w59,w4],[w35,w0,w2,w114,w59,w4],[w0,w2,w114,w59,w4,w52],[w22,w1,w2,w115,w4,w48],[w116,w22,w1,w2,w26,w59],[w116,w22,w2,w59,w4,w52],[w22,w1,w2,w110,w4,w48],[w60,w22,w2,w4,w52,w48],[w117,w22,w1,w2,w99,w4],[w101,w117,w22,w1,w2,w4],[w22,w1,w2,w99,w4,w118],[w101,w22,w1,w2,w4,w118],[w119,w103,w22,w1,w2,w48],[w111,w22,w1,w2,w26,w59],[w120,w22,w1,w2,w26,w59],[w121,w22,w2,w4,w48],[w111,w1,w2,w59,w4,w72],[w111,w22,w2,w59,w4,w52],[w122,w111,w22,w2,w59,w4],[w22,w1,w2,w59,w123,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 22) (nx := s12_x_4) (decHints s12_P 53 [3395804210792368399,16433055725438226898,16577307045379493121,1504994966801422194,16526803386907299312,6128818680821115712,290]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := [[w120,w22,w2,w59,w4,w52],[w120,w122,w22,w2,w59,w4],[w83,w124,w22,w1,w2,w48],[w51,w22,w2,w4,w52,w48],[w51,w122,w22,w2,w4,w48],[w70,w22,w2,w59,w4,w48],[w125,w0,w1,w2,w26,w59],[w126,w0,w1,w2,w26,w59],[w0,w1,w2,w127,w4,w128],[w129,w0,w1,w2,w130,w48],[w0,w2,w110,w4,w52,w48],[w131,w0,w132,w2,w4,w48],[w133,w131,w0,w2,w4,w48],[w134,w131,w0,w2,w4,w48],[w135,w131,w0,w2,w4,w48],[w122,w136,w137,w2,w4,w48],[w122,w137,w2,w138,w4,w48],[w122,w139,w137,w2,w4,w48],[w122,w140,w137,w2,w4,w48],[w122,w141,w2,w4,w48],[w142,w0,w143,w1,w4,w48],[w144,w142,w0,w1,w4,w48],[w142,w0,w145,w1,w4,w48],[w141,w1,w23,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 22) (nx := s12_x_4) (decHints s12_P 30 [14322343539630257584,2464295903229144102,5549191670068687360]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := ((s12_d_5_0 ++ s12_d_5_1) ++ s12_d_5_2)
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append (LevelN_append s12_l_5_0 s12_l_5_1) s12_l_5_2)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 144 = s12_d_5.length := rfl
def s12_d_6_0 : List (List Nat) := [[w22,w1,w2,w59,w4,w48],[w83,w0,w1,w2,w58,w48],[w71,w0,w1,w2,w66,w4],[w60,w1,w2,w23,w59,w4,w48],[w60,w1,w2,w23,w4,w48],[w0,w2,w23,w59,w4,w52,w48],[w61,w0,w1,w2,w59,w4,w48],[w61,w0,w1,w2,w4,w48],[w146,w1,w2,w23,w4,w48],[w0,w1,w2,w89,w4,w48],[w0,w1,w2,w50,w4,w48],[w0,w1,w2,w81,w4,w48],[w22,w49,w23,w4,w48],[w22,w1,w23,w59,w4,w48],[w22,w1,w23,w4,w48,w147],[w71,w22,w1,w23,w4,w48],[w83,w22,w1,w23,w4,w48],[w0,w1,w73,w58,w23,w4,w48],[w0,w1,w73,w23,w4,w48],[w0,w1,w58,w23,w4,w48,w74],[w76,w0,w1,w58,w23,w4,w48],[w75,w0,w1,w58,w23,w4,w48],[w75,w0,w1,w23,w4,w48],[w0,w1,w58,w23,w59,w4,w48],[w0,w1,w58,w23,w59,w48],[w71,w0,w1,w58,w23,w4,w48],[w83,w0,w1,w58,w23,w48],[w0,w1,w23,w4,w78,w48],[w63,w0,w1,w23,w59,w48],[w0,w66,w23,w64,w4,w48],[w0,w1,w73,w66,w23,w4,w48],[w0,w1,w66,w23,w4,w79,w48],[w82,w0,w1,w66,w23,w4,w48],[w56,w0,w1,w66,w23,w4,w48],[w56,w0,w1,w23,w4,w48],[w0,w1,w66,w23,w59,w4,w48],[w0,w1,w66,w23,w59,w4],[w71,w0,w1,w66,w23,w4],[w83,w0,w1,w66,w23,w4,w48],[w0,w1,w23,w85,w4,w48],[w67,w0,w1,w23,w59,w4],[w60,w1,w23,w59,w4,w48],[w60,w1,w23,w4,w48],[w0,w23,w59,w4,w52,w48],[w0,w23,w4,w52,w48],[w0,w1,w73,w23,w59,w4,w48],[w61,w0,w1,w23,w59,w4,w48],[w61,w0,w1,w23,w4,w48],[w146,w1,w23,w4,w48],[w0,w1,w89,w23,w4,w48],[w0,w1,w50,w23,w4,w48],[w0,w1,w81,w23,w4,w48],[w40,w1,w2,w59,w4,w148,w48],[w40,w41,w2,w59,w4,w52,w48],[w40,w149,w1,w2,w59,w4,w48],[w71,w40,w149,w1,w2,w4,w48],[w60,w7,w40,w1,w2,w4,w48],[w40,w150,w1,w2,w59,w4,w48],[w60,w151,w40,w1,w2,w4,w48],[w60,w40,w87,w2,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 813 [1029840730606276180,2441163084023930448,2175553101496378894,819321639549481185,11046814424983473101,13605973389856280107,6623955382338115440,13916703537563436464,1219286681243670966,6780651691453845148,2383004406005162674,10237277965122603006,12807318229710934503,14649692706475028713,2234909137042923678,3102519583908625085,13452300400819495408,8601482892828276058,3146796858089107682,1040928398918033067,8133569589331158818,12747316662798065596,2516024722048404154,11245113683478315038,139928260421149198,13208862118862995388,2169891896881289986,2373713372810687759,14632085312237532447,126366439232354761,14258976013140562418,1081138449693680361,598700779367426496,2314583093448128946,17730561349629906702,1108149747352735554,3391686539509084710,13556413888881867186,2535273385237912334,3011151310210653454,12844035419027939602,13774742018655473186,16299638226520252715,6774014077118223600,80502390527554273,8030099487440600846,17802557776426115551,13562585615168593959,9161000845240398012,5185630542405529636,13190795627979668559,13599798795238971833,6338587488210188303,2317587678906509296,12817542569244165935,17370128639547472313,11202441225632775952,11212772241525637646,13190723550147361151,16288979166227603065,6337170075861248432,16657592308469570321,2867657835233405362,9286279217995690471,1107128018349553419,2266419904387594239,3444553312479682135,8134195663618388980,16527695944907665959,14806945519278130425,8212101982564853621,5715895395277075173,8134114984962525177,17446384717970530343,134121867421097460,211938629873891119,1102700177930416673,3110817434213480885,11272769118866992717,11169483126886285838,16647553999154296127,15986984978994912802,13582418944108428258,8109027960642326303,14276260248956083038,9091019165972462539,2494067247758970523,8594164698226889904,14775824856119255072,17711828513520230627,21972]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w60,w40,w2,w59,w4,w52,w48],[w60,w40,w2,w4,w52,w48],[w60,w40,w1,w2,w4,w152,w48],[w60,w153,w40,w1,w2,w4,w48],[w91,w0,w2,w59,w4,w52,w48],[w92,w0,w1,w2,w59,w4,w48],[w40,w154,w1,w2,w59,w4,w48],[w155,w0,w1,w2,w59,w4,w48],[w40,w156,w1,w2,w59,w4,w48],[w40,w0,w93,w2,w59,w4,w48],[w83,w0,w1,w2,w157,w48],[w71,w0,w1,w2,w158,w4],[w0,w1,w2,w4,w159,w48],[w0,w1,w2,w160,w4,w48],[w161,w0,w1,w2,w4,w48],[w162,w0,w1,w2,w4,w48],[w60,w163,w1,w2,w4,w48],[w83,w0,w1,w164,w2,w48],[w71,w0,w1,w94,w2,w4],[w47,w0,w1,w2,w4,w48],[w0,w1,w165,w2,w4,w48],[w166,w1,w49,w2,w4,w48],[w0,w1,w167,w2,w4,w48],[w0,w1,w95,w2,w4,w48],[w22,w49,w2,w59,w4,w48],[w22,w49,w2,w4,w48,w147],[w71,w22,w49,w2,w4,w48],[w83,w22,w49,w2,w4,w48],[w0,w168,w49,w2,w4,w48],[w0,w164,w49,w2,w4,w48,w169],[w170,w0,w164,w49,w2,w4,w48],[w170,w0,w49,w2,w4,w48],[w0,w164,w49,w2,w59,w48],[w83,w0,w164,w49,w2,w48],[w0,w49,w2,w4,w171,w48],[w172,w0,w49,w2,w59,w48],[w0,w168,w94,w49,w2,w4,w48],[w173,w0,w94,w49,w2,w4,w48],[w174,w0,w49,w2,w4,w48],[w0,w94,w49,w2,w59,w4,w48],[w0,w94,w49,w2,w59,w4],[w71,w0,w94,w49,w2,w4],[w83,w0,w94,w49,w2,w4,w48],[w0,w49,w2,w175,w4,w48],[w176,w0,w49,w2,w59,w4],[w47,w0,w49,w2,w4,w48],[w0,w165,w49,w2,w4,w48],[w166,w49,w2,w4,w48],[w0,w167,w49,w2,w4,w48],[w0,w49,w177,w4,w48],[w0,w95,w49,w2,w4,w48],[w28,w41,w1,w2,w59,w4,w48],[w71,w28,w41,w1,w2,w4,w48],[w35,w41,w166,w1,w2,w4,w48],[w178,w41,w1,w2,w59,w4,w48],[w179,w41,w180,w1,w2,w4,w48],[w181,w0,w1,w2,w59,w4,w48],[w41,w182,w1,w2,w59,w4,w48],[w133,w41,w0,w1,w59,w4,w48],[w0,w183,w1,w2,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 604 [6580005584367992660,17672377215571125595,13775615023671358967,17662621665461330974,13020165939307537911,2454825740823888901,11190040054010764032,17055384874648334404,5557067136379199090,287702614399687534,16007166564556153313,6067267938205974219,3668012633994723554,5579515881879449825,15284738989197812782,1157396646389957844,1459569190654566974,16473623059447800958,17058762642835123728,314441999971995168,645211076748292139,16578143914731549668,6980911895451790000,280396540770524694,12794991390757556494,8047935741129280186,1040260847662863438,64208306224120049,100292727558693904,68099016634601030,17298321749447872542,16437589923017259776,4630932919023845649,12974414129017520158,5036788438425022399,16437685921329571406,2254254746936225377,16441282422284127048,2175505701234020354,1179695211459686628,1229747746151049998,7965460839600754272,1018342673222615264,6779123269650809856,1459466326031340772,7801393904222331934,645259672775943198,12817596792382057540,16231274477341534392,17154743152839615153,16221479741648933556,7052944871159565889,2373313758148426526,1031429997970595598,5769126799860850756,4805411493575139854,82463658223024]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_2 : List (List Nat) := [[w137,w41,w1,w2,w59,w4,w48],[w60,w1,w2,w184,w59,w4,w48],[w60,w1,w2,w184,w4,w48],[w60,w185,w35,w1,w2,w4,w48],[w186,w185,w1,w2,w187,w4,w48],[w60,w185,w179,w1,w2,w4,w48],[w60,w185,w1,w188,w59,w4,w48],[w60,w185,w1,w2,w4,w52,w48],[w60,w185,w189,w1,w2,w4,w48],[w185,w137,w1,w2,w59,w4,w48],[w166,w1,w190,w2,w4,w48],[w60,w1,w2,w191,w4,w48],[w60,w151,w31,w1,w2,w4,w48],[w192,w0,w1,w2,w4],[w60,w1,w2,w193,w4,w48],[w194,w195,w0,w1,w2,w4,w48],[w196,w0,w1,w2,w4,w48],[w96,w0,w1,w2,w24,w4,w48],[w96,w0,w1,w2,w4,w48],[w197,w22,w1,w2,w24,w4,w48],[w197,w22,w1,w2,w4,w48],[w117,w0,w1,w2,w24,w4,w48],[w198,w0,w1,w2,w99,w4,w48],[w199,w22,w1,w2,w4,w48],[w199,w0,w1,w2,w99,w4,w48],[w101,w199,w0,w1,w2,w4,w48],[w22,w31,w1,w2,w99,w4,w48],[w101,w22,w31,w1,w2,w4,w48],[w31,w0,w2,w24,w187,w48],[w31,w0,w1,w2,w99,w200,w48],[w103,w31,w0,w1,w2,w99,w48],[w150,w31,w1,w2,w59,w4,w48],[w22,w1,w2,w24,w4,w100,w48],[w22,w1,w2,w4,w100,w48],[w0,w2,w24,w4,w100,w201,w48],[w0,w1,w2,w97,w24,w4,w48],[w0,w1,w2,w4,w100,w202,w48],[w98,w0,w1,w2,w24,w4,w48],[w98,w0,w1,w2,w4,w100,w48],[w98,w0,w1,w2,w4,w48],[w0,w1,w2,w99,w24,w4,w100],[w101,w0,w1,w2,w24,w4,w100],[w203,w0,w1,w2,w4,w100,w48],[w204,w0,w1,w2,w4,w100,w48],[w22,w1,w2,w104,w4,w48],[w102,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w104,w99,w4,w48],[w101,w0,w1,w2,w104,w4,w48],[w198,w1,w2,w104,w4,w48],[w0,w1,w2,w97,w104,w4,w48],[w0,w1,w2,w104,w4,w48,w105],[w106,w0,w1,w2,w104,w4,w48],[w102,w0,w1,w2,w104,w4,w48],[w32,w22,w1,w2,w99,w4,w48],[w101,w32,w22,w1,w2,w4,w48],[w0,w2,w24,w4,w205,w48],[w32,w0,w2,w24,w187,w48],[w32,w103,w0,w1,w2,w24,w48],[w0,w1,w2,w206,w4,w48],[w32,w103,w0,w1,w2,w99,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_2 : LevelN true s12_T 6 s12_d_6_2 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 434 [12745800816589292868,1235784213758629344,2651794633382130148,1041740074312811185,16227382335036790758,4747551501610525488,1306293773992346148,16429169806219756976,5782283196299152992,7125304840026189826,3107486083176082270,7363703235523850255,4904822844463926084,16433951840890913762,6561264449976800290,4715273355074102308,306772669475696864,16361054298286994206,17634177815953059856,4470700417909706524,1099145624116477675,3468316869292779204,18235512827865909551,1080020650060546078,6557560044692239104,4746869041585590619,16154073277125406283,155217042059899380,33522954200665888,17280698786252918285,17447472920683024688,1379774251202252608,3603744326091416783,6858998818827099921,12907188486816195763,12833639780690828536,12746312919133786340,16550733324467700709,17478212802972753428,2176611711989018240,12530]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_3 : List (List Nat) := [[w32,w103,w0,w1,w2,w48],[w108,w0,w1,w2,w24,w4,w48],[w207,w0,w1,w2,w4,w48],[w60,w208,w1,w2,w4,w48],[w186,w109,w1,w209,w2,w4,w48],[w60,w1,w2,w210,w4,w48],[w60,w109,w1,w2,w24,w4,w48],[w60,w35,w109,w1,w2,w4,w48],[w60,w7,w109,w1,w2,w4,w48],[w211,w0,w1,w2,w48],[w196,w109,w0,w1,w2,w4,w48],[w180,w109,w1,w2,w24,w4,w48],[w109,w0,w1,w2,w212,w4,w48],[w213,w0,w1,w2,w4,w48],[w214,w22,w1,w2,w4,w48],[w111,w0,w1,w2,w26,w4,w48],[w111,w0,w1,w2,w24,w59,w4],[w71,w111,w0,w1,w2,w24,w4],[w71,w111,w0,w1,w2,w4],[w112,w22,w1,w2,w4,w48],[w112,w0,w1,w2,w26,w4,w48],[w25,w112,w0,w1,w2,w4,w48],[w112,w0,w1,w2,w24,w59,w4],[w112,w0,w1,w2,w59,w4],[w22,w109,w1,w2,w26,w4,w48],[w22,w109,w1,w2,w99,w4,w48],[w22,w109,w1,w2,w24,w59,w4],[w71,w22,w109,w1,w2,w24,w4],[w22,w109,w1,w2,w59,w4,w48],[w22,w109,w1,w2,w59,w4],[w71,w22,w109,w1,w2,w4],[w35,w109,w0,w2,w24,w59,w4],[w71,w35,w109,w0,w2,w24,w4],[w215,w0,w1,w2,w24,w4,w48],[w109,w0,w1,w2,w26,w24,w59],[w0,w1,w2,w26,w216,w4,w48],[w215,w0,w1,w2,w26,w4,w48],[w109,w0,w1,w2,w26,w59,w48],[w109,w0,w1,w2,w26,w59],[w83,w109,w0,w1,w2,w26,w48],[w109,w0,w1,w2,w24,w4,w113],[w25,w109,w0,w1,w2,w24,w59],[w217,w109,w0,w1,w2,w4,w48],[w60,w109,w1,w2,w24,w59,w4],[w109,w0,w2,w24,w59,w4,w52],[w109,w0,w1,w2,w59,w4,w218],[w217,w109,w0,w1,w2,w59,w4],[w109,w0,w1,w2,w219,w4,w48],[w149,w109,w1,w2,w59,w4,w48],[w149,w109,w1,w2,w59,w4],[w71,w149,w109,w1,w2,w4],[w60,w109,w1,w87,w2,w59,w4],[w60,w109,w1,w2,w188,w59,w4],[w133,w109,w0,w1,w2,w59,w4],[w220,w109,w0,w1,w2,w59,w4],[w22,w1,w2,w221,w4,w48],[w222,w0,w1,w2,w4,w48],[w223,w0,w1,w2,w221,w4,w48],[w22,w1,w2,w114,w4,w48],[w0,w1,w2,w26,w114,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_3 : LevelN true s12_T 6 s12_d_6_3 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 421 [3526265792392914973,16874880069919578687,4661422311181902896,4747108970374517284,2370924318997286420,18307668145275670039,1397852014068630030,4820855245962412868,6133360513708465684,1099461204861940449,12802573691685380638,7947464997001376026,3315069356939809767,17592223720325189639,17312439014888980930,16233502136106685256,1553493459421302257,2102920103593043121,16936683235459495742,1926045380585897263,17792234969832230411,16999714939659529064,14892047239103215857,68312658011948258,15214865789966344433,15064132838147325207,3076021162116807959,12826289857810315218,13246651845880492578,65257732341362746,12326951528591732959,16221626316194042385,16586215256940013520,383099912970233809,9091627513965558159,15485281937859326692,17447195776570508004,1009062175881301699,16194949416640809867,13309367452294070275,30667724863373540]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_4 : List (List Nat) := [[w25,w0,w1,w2,w114,w4,w48],[w0,w1,w2,w114,w24,w59,w4],[w111,w1,w2,w114,w4,w48],[w35,w0,w2,w114,w4,w48],[w0,w1,w2,w224,w114,w4,w48],[w225,w0,w1,w2,w114,w4,w48],[w0,w1,w2,w114,w59,w4],[w116,w22,w1,w2,w26,w4,w48],[w116,w22,w1,w2,w24,w59,w4],[w116,w22,w1,w2,w59,w4],[w226,w0,w2,w24,w4,w48],[w116,w35,w0,w2,w24,w59,w4],[w0,w1,w2,w115,w24,w4,w48],[w116,w0,w1,w2,w26,w24,w59],[w0,w1,w2,w115,w4,w48],[w116,w0,w1,w2,w26,w59],[w116,w0,w1,w2,w24,w4,w113],[w116,w25,w0,w1,w2,w24,w59],[w227,w0,w1,w2,w4,w48],[w116,w0,w2,w24,w59,w4,w52],[w116,w0,w1,w2,w59,w4,w218],[w116,w217,w0,w1,w2,w59,w4],[w116,w28,w1,w2,w59,w4],[w116,w133,w0,w1,w2,w59,w4],[w116,w137,w1,w2,w59,w4],[w116,w0,w1,w2,w228,w59,w4],[w116,w154,w1,w2,w59,w4,w152],[w116,w154,w1,w2,w59,w4],[w116,w220,w0,w1,w2,w59,w4],[w116,w0,w1,w93,w2,w59,w4],[w60,w229,w1,w2,w4,w48],[w129,w22,w1,w2,w26,w4,w48],[w22,w0,w1,w2,w230,w4,w48],[w231,w22,w0,w1,w2,w4,w48],[w22,w0,w1,w2,w26,w59,w48],[w83,w22,w0,w1,w2,w26,w48],[w22,w0,w1,w2,w4,w113,w48],[w25,w22,w0,w1,w2,w59,w48],[w111,w22,w1,w2,w99,w4,w48],[w103,w22,w0,w1,w2,w4,w48],[w22,w0,w1,w2,w99,w59,w4],[w71,w22,w0,w1,w2,w99,w4],[w22,w0,w1,w2,w232,w4,w48],[w101,w22,w0,w1,w2,w59,w4],[w51,w0,w1,w2,w24,w4,w48],[w60,w22,w1,w2,w24,w4,w48],[w217,w22,w0,w1,w2,w4,w48],[w88,w0,w1,w2,w24,w4,w48],[w22,w146,w1,w2,w24,w4,w48],[w22,w0,w1,w2,w233,w4,w48],[w234,w0,w1,w2,w24,w4,w48],[w22,w166,w1,w2,w24,w4,w48],[w22,w0,w1,w2,w235,w4,w48],[w236,w0,w1,w2,w24,w4,w48],[w22,w180,w1,w2,w24,w4,w48],[w22,w0,w1,w2,w219,w4,w48],[w0,w1,w2,w59,w4,w72,w48],[w51,w0,w1,w2,w59,w4,w48],[w60,w22,w1,w2,w59,w4,w48],[w22,w0,w2,w59,w4,w52,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_4 : LevelN true s12_T 6 s12_d_6_4 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 463 [6864089872354680176,10044705913124636150,14929022904596067265,17357487088617121975,6192527615423974312,1220774003288804130,1288778196674739087,5671185108467508401,9127638595685498415,16297987697848004834,1913763922492411904,2371374043729202417,16289280226896564171,11442377330511446261,13598161313652367275,10348932667196760106,2387218629806224891,12819231129611791025,16581879041595493925,12746645318298112000,1017044127359860912,193727153438682220,11311682168794645024,1081034618592882703,18243907225431899326,3099642173635813602,3078966994060880691,48320403594739748,18296002538527489,17874559256976179499,4801640094299264,773124964314464479,5123612823125913902,16911270772720337584,15474898078209672976,6845519332421059260,4773818577372057176,3107780753108681883,16288974506010153698,1217957697654825491,16650089484050633399,3106959165313742610,2751178616173896678,2501343934419763890,13381684005001953809,16381232251189665968,6295883799313994832]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_5 : List (List Nat) := [[w117,w22,w1,w2,w24,w4,w48],[w198,w22,w1,w2,w99,w4,w48],[w101,w198,w22,w1,w2,w4,w48],[w22,w1,w2,w24,w4,w118,w48],[w119,w22,w1,w2,w99,w4,w48],[w101,w119,w22,w1,w2,w4,w48],[w112,w111,w22,w1,w2,w4,w48],[w111,w22,w1,w2,w26,w4,w48],[w111,w22,w1,w2,w24,w59,w4],[w71,w111,w22,w1,w2,w24,w4],[w120,w22,w1,w2,w26,w4,w48],[w120,w22,w1,w2,w24,w59,w4],[w22,w2,w24,w237,w4,w48],[w238,w25,w22,w2,w4,w48],[w22,w1,w2,w230,w4,w48],[w22,w1,w2,w26,w4,w48,w128],[w231,w22,w1,w2,w26,w4,w48],[w231,w22,w1,w2,w4,w48],[w22,w1,w2,w26,w59,w48],[w83,w22,w1,w2,w26,w48],[w22,w1,w2,w4,w113,w48],[w25,w22,w1,w2,w59,w48],[w22,w1,w2,w230,w99,w4,w48],[w239,w22,w1,w2,w99,w4,w48],[w103,w22,w1,w2,w4,w48],[w22,w1,w2,w99,w59,w4,w48],[w22,w1,w2,w99,w59,w4],[w71,w22,w1,w2,w99,w4],[w83,w22,w1,w2,w99,w4,w48],[w22,w1,w2,w232,w4,w48],[w101,w22,w1,w2,w59,w4],[w51,w22,w1,w2,w24,w4,w48],[w217,w22,w1,w2,w4,w48],[w88,w22,w1,w2,w24,w4,w48],[w22,w1,w2,w233,w4,w48],[w234,w22,w1,w2,w24,w4,w48],[w22,w1,w2,w235,w4,w48],[w236,w22,w1,w2,w24,w4,w48],[w22,w1,w2,w219,w4,w48],[w117,w22,w1,w2,w4,w48],[w22,w1,w2,w4,w240,w48],[w22,w1,w2,w4,w240],[w241,w22,w1,w2,w4],[w22,w1,w2,w4,w118,w48],[w22,w242,w1,w2,w4,w48],[w243,w22,w1,w2,w4,w48],[w111,w22,w1,w2,w59,w4,w48],[w111,w22,w1,w2,w59,w4],[w71,w111,w22,w1,w2,w4],[w22,w1,w2,w244,w4,w48],[w22,w1,w2,w245,w4,w48],[w120,w22,w1,w2,w59,w4],[w124,w22,w1,w2,w4,w48],[w246,w22,w1,w2,w59,w4,w48],[w83,w246,w22,w1,w2,w4,w48],[w22,w1,w2,w59,w4,w72,w48],[w51,w22,w1,w2,w59,w4,w48],[w22,w2,w59,w4,w52,w48],[w122,w22,w2,w59,w4,w48],[w247,w1,w2,w230,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_5 : LevelN true s12_T 6 s12_d_6_5 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 747 [14972480908977766992,10027467655105694473,8575999515925613711,3407872470033223441,6578434184336700601,17756232677607389362,10804442751405586136,5425430687492017680,3450871030166238299,12687110620769676043,4561782397927273652,17631112793106236927,12835345945958016004,12988626670512390884,1100075536648893412,6070920753841297844,5743303045963225873,13452254347428634292,18090469466617028618,932495872199606287,2184034592515035035,16952693650279216192,16329049169043436512,13452299383835345168,4511274278465121866,12682870354727956203,19155626685123258,4949711900507418658,16432522336848781924,3526855829654945794,327371124193628092,16087395190577564747,16429320191860126528,10035197114084245696,4908513608001782500,5404933680213490625,11174709612450680571,13900839934346047559,11174628105136027360,10759350199580364295,1026823699184404575,4679154131185376837,16072865182083823300,12795304820627276864,3353807474299952408,2200927682957098717,1012320086309238613,8592318463180063207,14338086984351265252,16843726153646533417,152607012646085651,4479689931518640672,18304861705529647172,71507971023981326,1157460459913261024,16442267310326410928,1157050171545268225,145370094493821617,12745403208531903723,13744617634818601706,17941935932974101482,12586169028565470732,5179900299487526624,17576058273673777198,1232280540341337101,5323302112688716512,12344002554026447071,12682895969818968752,14935310688444276514,13066257445437065995,6893685839082793728,17584972167316974074,6117114266781650869,4995697844739723487,11527232294268650832,17449040771162065729,1084875932698963520,2]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_6 : List (List Nat) := [[w247,w1,w2,w26,w4,w48,w128],[w231,w247,w1,w2,w26,w4,w48],[w231,w247,w1,w2,w4,w48],[w247,w1,w2,w26,w59,w48],[w83,w247,w1,w2,w26,w48],[w247,w1,w2,w4,w113,w48],[w25,w247,w1,w2,w59,w48],[w247,w1,w2,w230,w99,w4,w48],[w239,w247,w1,w2,w99,w4,w48],[w103,w247,w1,w2,w4,w48],[w247,w1,w2,w99,w59,w4,w48],[w247,w1,w2,w99,w59,w4],[w71,w247,w1,w2,w99,w4],[w83,w247,w1,w2,w99,w4,w48],[w247,w1,w2,w232,w4,w48],[w101,w247,w1,w2,w59,w4],[w217,w247,w1,w2,w4,w48],[w247,w1,w2,w233,w4,w48],[w247,w1,w2,w235,w4,w48],[w247,w1,w2,w219,w4,w48],[w231,w0,w20,w2,w24,w4,w48],[w217,w0,w20,w2,w4,w48],[w0,w20,w2,w235,w4,w48],[w60,w35,w0,w2,w24,w4,w48],[w217,w35,w0,w2,w4,w48],[w35,w166,w0,w2,w24,w4,w48],[w35,w0,w2,w235,w4,w48],[w186,w0,w2,w24,w187,w4,w48],[w0,w2,w248,w24,w4,w48],[w121,w0,w2,w24,w4,w48],[w0,w2,w26,w24,w237,w48],[w25,w0,w2,w24,w237,w48],[w0,w1,w2,w24,w127,w4,w48],[w129,w0,w1,w2,w99,w4,w48],[w101,w129,w0,w1,w2,w4,w48],[w54,w0,w1,w2,w24,w4,w48],[w217,w0,w1,w2,w4,w48],[w0,w1,w2,w26,w99,w4,w128],[w231,w0,w1,w2,w26,w99,w4],[w107,w0,w1,w2,w24,w4,w48],[w231,w0,w249,w2,w24,w4,w48],[w101,w231,w0,w1,w2,w4],[w125,w0,w1,w2,w26,w4,w48],[w0,w1,w2,w26,w99,w59,w48],[w0,w1,w2,w26,w99,w59],[w83,w0,w1,w2,w26,w99,w48],[w126,w0,w1,w2,w26,w4,w48],[w101,w0,w1,w2,w26,w59],[w0,w1,w2,w26,w127,w4,w48],[w129,w0,w1,w2,w4,w48,w128],[w129,w231,w0,w1,w2,w4,w48],[w83,w129,w0,w1,w2,w26,w48],[w57,w0,w1,w2,w26,w4,w48],[w0,w1,w2,w26,w130,w48],[w250,w0,w1,w2,w99,w4,w48],[w101,w250,w0,w1,w2,w4,w48],[w77,w0,w1,w2,w24,w4,w48],[w101,w0,w1,w2,w4,w113],[w25,w103,w0,w1,w2,w48],[w25,w0,w1,w2,w99,w59,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_6 : LevelN true s12_T 6 s12_d_6_6 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 449 [16438158727381402127,17502132943758172400,1217149043692809824,1014515740678431809,136882746160998626,18114681728994583623,1027361420956601995,1256531457916071953,4696748695908561444,3335113723549443076,16446605478770643943,16684465615396648705,16488488844055072279,16303282241926803015,16222494852332486250,2657438527717785615,1018064282546357454,16433196202499052516,2167433058366523248,4980438991489614055,2171548925585292875,13391966009975394123,5408300764476875748,7786192970579913502,1283955128823319916,2107952971381482086,4749559161120693547,2483486983734969118,4675580903288795648,4706052844802924606,1006625844313188560,1004672019553378196,4612218788874608532,4904027760628108171,17509065319510786272,11188072064076427211,14263247873863902254,12955467457646756115,9019321584310418620,1036132396101064184,7048136378068247108,2193504785731887794,16221405006746881348,643137]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_7 : List (List Nat) := [[w25,w0,w1,w2,w99,w59],[w25,w0,w1,w2,w232,w48],[w101,w25,w0,w1,w2,w59],[w125,w0,w1,w2,w24,w59,w4],[w217,w0,w1,w2,w99,w4,w48],[w0,w1,w2,w219,w99,w4,w48],[w251,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w99,w252,w4,w48],[w125,w0,w1,w2,w59,w4],[w71,w125,w0,w1,w2,w4],[w103,w0,w2,w64,w4,w48],[w80,w0,w1,w2,w99,w4,w48],[w251,w0,w1,w2,w99,w4,w48],[w0,w1,w2,w99,w253,w4],[w126,w0,w1,w2,w24,w59,w4],[w84,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w110,w59,w4,w48],[w60,w0,w2,w24,w4,w52,w48],[w60,w0,w1,w2,w4,w218,w48],[w60,w217,w0,w1,w2,w4,w48],[w60,w0,w87,w2,w24,w4,w48],[w60,w0,w1,w188,w24,w4,w48],[w60,w0,w1,w2,w254,w4,w48],[w60,w0,w1,w2,w110,w4,w48],[w0,w1,w2,w110,w24,w4,w48],[w0,w1,w2,w110,w4,w48],[w255,w0,w1,w2,w59,w4,w48],[w255,w1,w2,w59,w4,w48],[w51,w217,w0,w1,w2,w4,w48],[w88,w0,w1,w2,w233,w4,w48],[w234,w0,w1,w2,w235,w4,w48],[w256,w0,w1,w2,w24,w4,w48],[w256,w0,w1,w2,w219,w4,w48],[w257,w1,w2,w4,w48],[w0,w2,w258,w59,w4,w52,w48],[w259,w0,w1,w260,w4,w48],[w0,w1,w261,w260,w59,w4,w48],[w0,w1,w2,w262,w4,w48],[w0,w1,w2,w263,w4,w48],[w0,w1,w2,w264,w59,w4,w48],[w0,w1,w2,w265,w4,w48],[w0,w1,w2,w266,w4,w48],[w267,w0,w2,w64,w4,w48],[w0,w1,w2,w268,w59,w4,w48],[w0,w1,w2,w269,w4,w48],[w0,w1,w2,w270,w4,w48],[w0,w1,w2,w271,w4,w48],[w0,w1,w2,w272,w4,w48],[w231,w0,w2,w273,w64,w4,w48],[w274,w0,w2,w64,w4,w48],[w0,w2,w272,w64,w4,w48],[w275,w1,w2,w4,w48],[w133,w195,w0,w1,w2,w4,w48],[w60,w0,w87,w2,w4,w52,w48],[w60,w182,w1,w2,w59,w4,w48],[w60,w0,w1,w188,w4,w152,w48],[w60,w154,w1,w2,w59,w4,w48],[w60,w275,w1,w2,w4,w48],[w60,w276,w2,w4,w48],[w60,w182,w1,w2,w4,w52,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_7 : LevelN true s12_T 6 s12_d_6_7 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 468 [4944190131615085284,16289110070491984960,22042669453732305,12914829834583718833,18099559227205108457,1099159857640934158,4087212513491481272,1094000042557252126,1027681911336486371,10020791771881161267,3353828192316035467,13776259132981919975,1348566198516785674,77073369849721921,4563654011709141041,7812719832520165469,5566456590159129360,5959025025094544539,12732435571067237045,4679537160986210992,3098777611583560989,2169965641225670173,15289229205474852676,12686265682506232033,16477451689697127170,10055319344201656754,16289879146695545860,16289874889421824528,3544304030546272948,163427680828842558,8362974453643152967,4505823588471672142,16717922718876726705,5640163764042702371,3703720511230722275,10237776922100514017,3733027029481558244,4487246334325044710,16419670367534498275,16725818290987742817,2458462785410244145,16190976308063591169,2164857395777548978,3694089736795599336,11408149051273687525,93518649585163]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_8 : List (List Nat) := [[w60,w133,w0,w1,w2,w4,w48],[w60,w0,w1,w2,w228,w4,w48],[w60,w154,w1,w2,w4,w152,w48],[w60,w220,w0,w1,w2,w4,w48],[w60,w0,w1,w93,w2,w4,w48],[w60,w277,w0,w1,w2,w4,w48],[w60,w278,w0,w1,w2,w4,w48],[w131,w0,w2,w4,w52,w48],[w131,w0,w2,w4,w48],[w0,w279,w132,w2,w4,w52,w48],[w133,w0,w279,w2,w4,w52,w48],[w280,w133,w0,w1,w59,w4,w48],[w281,w0,w1,w2,w59,w4,w48],[w280,w0,w1,w282,w4,w48],[w122,w137,w2,w4,w48],[w122,w283,w1,w2,w4,w48],[w122,w0,w2,w55,w4,w48],[w122,w0,w284,w2,w4,w48],[w136,w137,w1,w2,w59,w4,w48],[w137,w1,w2,w138,w59,w4,w48],[w139,w137,w1,w2,w59,w4,w48],[w140,w137,w1,w2,w59,w4,w48],[w285,w0,w1,w2,w59,w4,w48],[w0,w143,w1,w286,w4,w152,w48],[w142,w0,w1,w4,w152,w48],[w142,w0,w1,w4,w48],[w287,w0,w1,w2,w59,w4,w48],[w141,w1,w2,w59,w4,w48],[w288,w0,w1,w2,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_8 : LevelN true s12_T 6 s12_d_6_8 := levelStep_fast (nl := 144) (nx := s12_x_5) (decHints s12_P 278 [13092787469323076117,12682454390818349061,13816779794193328917,13892986216248561938,2179748072367259878,2182309871422137651,3333683301425500643,17356976532334989795,5413922758569549827,17627051929192655918,2175776199364632540,2192202016080409064,7796650277362086372,230860183498384478,8134879664888747072,332985082221699598,3838286540234879019,135353191462099797,1234649367013708885,2164880250952960768,801131557860098895,16361160688183648030,77165801014681777,4663089333971649200,6864612714152133296,16578143914731549774,45089312]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := ((((((((s12_d_6_0 ++ s12_d_6_1) ++ s12_d_6_2) ++ s12_d_6_3) ++ s12_d_6_4) ++ s12_d_6_5) ++ s12_d_6_6) ++ s12_d_6_7) ++ s12_d_6_8)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_6_0 s12_l_6_1) s12_l_6_2) s12_l_6_3) s12_l_6_4) s12_l_6_5) s12_l_6_6) s12_l_6_7) s12_l_6_8)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 509 = s12_d_6.length := rfl
def s12_d_7_0 : List (List Nat) := [[w22,w1,w2,w4,w48],[w0,w1,w2,w58,w4,w48],[w0,w1,w2,w66,w4,w48],[w0,w1,w2,w23,w59,w4,w48],[w0,w1,w2,w23,w4,w48,w147],[w71,w0,w1,w2,w23,w4,w48],[w83,w0,w1,w2,w23,w4,w48],[w22,w1,w23,w4,w48],[w0,w1,w58,w23,w4,w48],[w63,w0,w1,w23,w4,w48],[w0,w1,w66,w23,w4,w48],[w67,w0,w1,w23,w4,w48],[w0,w1,w23,w59,w4,w48],[w0,w1,w23,w4,w48,w147],[w71,w0,w1,w23,w4,w48],[w83,w0,w1,w23,w4,w48],[w44,w0,w1,w59,w4,w48],[w44,w0,w1,w4,w48,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelN true s12_T 7 s12_d_7_0 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 504 [12694242937693071659,14904075134521322242,9647205387896533184,16731127774995954478,287733469885026802,17646089478049341052,13384374515444790160,11599836613464510041,1011918600661581392,11202435359026420635,11169770534954808219,1385336732747204638,7953656980050522523,135391610776837410,2310696430673596386,15942198693719040286,1363407505778938382,1233911612373590417,2458375013501730325,1805692504801141180,16327346255332250190,7281800870380104129,8601892755567551070,2526856815697894556,3115957760365277454,6781064253016834736,12751132489977650747,16288674105194696396,1113004563723390464,16407209633446571901,2467733104751493875,1018345345029908910,16298029308427832871,4331938645669032095,4366608854745496526,575352405674623742,8711010953869793266,4031424767204867840,5696615985066282983,16406701296842407547,3338266045091683954,3451291117442454799,13904722830001395696,3430506618184244123,17672014110241018612,3323911179112782691,3062392938793148647,16702710717102302542,13853045026732843522,5906443799277564139,2879977342601564135,17442049939225388775,16334825101363165197,11274541704165978239,1017221003539608546,16266476355788346082,1117731]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := [[w71,w44,w0,w1,w4,w48],[w83,w44,w0,w1,w4,w48],[w289,w0,w1,w2,w4,w48],[w290,w0,w1,w2,w4,w48],[w291,w0,w1,w2,w4,w48],[w40,w41,w1,w2,w59,w4,w48],[w40,w41,w1,w2,w4,w48,w147],[w71,w40,w41,w1,w2,w4,w48],[w83,w40,w41,w1,w2,w4,w48],[w292,w0,w1,w2,w4,w48],[w40,w30,w1,w2,w4,w48],[w40,w0,w1,w2,w4,w293,w48],[w294,w0,w1,w2,w4,w48],[w40,w149,w1,w2,w4,w48],[w40,w0,w1,w2,w295,w4,w48],[w7,w40,w0,w1,w2,w59,w4,w48],[w71,w7,w40,w0,w1,w2,w4,w48],[w296,w0,w1,w2,w4,w48],[w40,w297,w1,w2,w4,w48],[w40,w0,w1,w2,w298,w4,w48],[w299,w0,w1,w2,w4,w48],[w40,w150,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelN true s12_T 7 s12_d_7_1 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 415 [16649805714875752417,17286600851881779498,9080802807191272992,16307025245010534632,8062127263083269645,6561181844147166768,817375975597664046,801166709760068589,17677157062497276645,1216553670076682423,1288607917660639777,3342200896192844514,3320691142918545633,13911185049514803943,155218393411169904,7085259655892849184,2296859870875542251,16285053637009858640,2314815736559567135,16408832372911046686,16144877862193770496,10253290067596411424,1009772121682740706,10235008534535273985,11520241016853375803,4268090844272292849,1239587271521207270,2469703640196071392,144794346530998079,2306131495189775344,7402905626670817888,18334162294471139296,268211185280506643,16408837823220606814,16144965822055493632,359731510056585072,2306094475404772327,13406658508867293153,1872936568159743972,179378223]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_2 : List (List Nat) := [[w40,w0,w1,w300,w2,w4,w48],[w151,w40,w0,w1,w2,w59,w4,w48],[w83,w151,w40,w0,w1,w2,w4,w48],[w0,w1,w2,w59,w4,w301,w48],[w0,w1,w2,w4,w301,w48],[w60,w40,w1,w2,w59,w4,w48],[w60,w40,w1,w2,w4,w48],[w40,w0,w2,w59,w4,w52,w48],[w40,w0,w2,w4,w52,w48],[w40,w0,w1,w2,w59,w4,w152,w48],[w153,w40,w0,w1,w2,w59,w4,w48],[w302,w0,w1,w2,w4,w48],[w40,w146,w1,w2,w4,w48],[w303,w0,w1,w2,w4,w48],[w304,w0,w1,w2,w4,w48],[w0,w1,w305,w2,w4,w48],[w306,w0,w1,w2,w4,w48],[w0,w1,w307,w2,w59,w48],[w83,w0,w1,w307,w2,w48],[w308,w0,w1,w2,w4,w48],[w0,w1,w309,w2,w59,w4],[w71,w0,w1,w309,w2,w4],[w310,w0,w1,w2,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_2 : LevelN true s12_T 7 s12_d_7_2 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 433 [4264346879386476107,1143982545508032827,1306187868419546640,508430671240338190,2463786785103155457,6557520681729371051,5918547513655231920,18303440386728077173,280673935755896105,3317761340924572976,2199416627280158290,17343896480296949043,2483469282306886615,16335370772318653995,6282504926933166994,4549211348225906798,17358323726075523256,10439152519725023136,6867870632503669592,2514985171909760014,5971887403028346638,8597758579813048350,11178016751585271298,5405141976788991899,6847989474076659723,17295142261049659680,16287828806347305191,9091182314566975091,2174023083653328927,575900972814991330,1296486829729571447,16144973526850208231,9646905495975240047,2724235644153095726,2164838332417576702,2198004345518065637,18331126441122618891,16213519902950679048,10368902697849396868,801131532251389489,1512775434263062366,16509656239343742482,4746990705139064353,34677262]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_3 : List (List Nat) := [[w310,w0,w1,w2,w4,w48],[w0,w1,w311,w2,w4,w48],[w166,w1,w312,w2,w4,w48],[w0,w1,w313,w2,w4,w48],[w0,w1,w314,w2,w4,w48],[w0,w1,w2,w157,w4,w48],[w0,w1,w2,w158,w4,w48],[w315,w0,w1,w2,w59,w4,w48],[w315,w0,w1,w2,w4,w48,w147],[w71,w315,w0,w1,w2,w4,w48],[w83,w315,w0,w1,w2,w4,w48],[w0,w1,w316,w2,w4,w48],[w0,w1,w317,w2,w4,w48],[w39,w0,w1,w2,w4,w293,w48],[w39,w0,w1,w2,w295,w4,w48],[w39,w0,w1,w2,w298,w4,w48],[w39,w0,w1,w300,w2,w4,w48],[w151,w39,w0,w1,w2,w59,w4,w48],[w83,w151,w39,w0,w1,w2,w4,w48],[w318,w0,w1,w2,w59,w4,w48],[w39,w0,w2,w59,w4,w52,w48],[w39,w0,w1,w2,w59,w4,w152,w48],[w39,w166,w1,w2,w4,w48],[w0,w319,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_3 : LevelN true s12_T 7 s12_d_7_3 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 471 [2171268412748119525,7929535274670919653,6785483584061825553,1650320846547791329,6777970108879738942,16578029643620228645,14762344249137966629,3524085301032723198,13707588366164423400,4837416732729745635,3599570837802052875,9531506546803228740,16502489014785178436,1056957375514271921,12961645500534231531,3342201294718958266,1244151232400072929,4687764599737935616,13308384556375490753,12330329272073527800,16604244069840499407,13453626553458731859,2515064829436985850,16323435530154941950,12745219924161617456,2801377995919356645,16289010641113505822,6784924286969585664,1226076471393827296,8709994952010104395,16649316233560252430,1030020310643900479,1648332937919074528,1307242515809230891,8070749670012383246,12746405333495386119,12703780498320071097,64270047234891333,16520362665860547301,12693239291019898945,2193609582457275140,16653796262669934197,1023976684134732127,16510810336428847077,775348408]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_4 : List (List Nat) := [[w320,w0,w1,w2,w4,w48],[w0,w321,w1,w2,w48,w147],[w71,w0,w321,w1,w2,w48],[w322,w0,w1,w2,w4,w48],[w0,w323,w1,w2,w59,w4],[w71,w0,w323,w1,w2,w4],[w0,w1,w2,w59,w4,w324,w48],[w0,w1,w2,w4,w324,w48],[w60,w325,w1,w2,w59,w4,w48],[w60,w325,w1,w2,w4,w48],[w0,w326,w1,w2,w4,w48],[w325,w146,w1,w2,w4,w48],[w327,w325,w0,w2,w4,w48],[w328,w0,w1,w2,w4,w48],[w329,w0,w1,w2,w4,w48],[w0,w1,w164,w2,w4,w48],[w0,w1,w94,w2,w4,w48],[w0,w1,w49,w2,w59,w4,w48],[w0,w1,w49,w2,w4,w48,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_4 : LevelN true s12_T 7 s12_d_7_4 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 374 [18311886073038250211,7197049064678483470,18310764541234702174,5626657335278364676,71596765790237160,7720545619246207203,1179916155943277027,2168174399006520078,2467433700714200587,801116151216214357,2166284063070293502,4495124738818055701,12912072050929086693,1216553670076682416,5842260209174377761,12911354411377119781,1144496419640333280,1021444782504926817,16334010902597499366,1728841168407363631,16271071219113924071,2154411662879317630,1722167401998864910,4475520714151150306,9299514203761852906,16699786323277497102,16370158439745437903,2177463760443204384,4966697091736088927,16430290670606212619,4901116254331605329,4930049920628703839,1027067779942007859,18333794203770949922,13106040218729047810,72587058468418536,73585791718]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_5 : List (List Nat) := [[w71,w0,w1,w49,w2,w4,w48],[w83,w0,w1,w49,w2,w4,w48],[w22,w49,w2,w4,w48],[w0,w164,w49,w2,w4,w48],[w172,w0,w49,w2,w4,w48],[w0,w94,w49,w2,w4,w48],[w176,w0,w49,w2,w4,w48],[w0,w49,w2,w59,w4,w48],[w0,w49,w2,w4,w48,w147],[w71,w0,w49,w2,w4,w48],[w83,w0,w49,w2,w4,w48],[w45,w0,w2,w59,w4,w48],[w45,w0,w2,w4,w48,w147],[w71,w45,w0,w2,w4,w48],[w83,w45,w0,w2,w4,w48],[w330,w0,w1,w2,w4,w48],[w331,w0,w1,w2,w4,w48],[w332,w0,w1,w2,w4,w48],[w333,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_5 : LevelN true s12_T 7 s12_d_7_5 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 438 [1153450601377431777,6698011599906624798,1247058273816862788,1361316418317848772,2517430716477608287,7102171264855433810,3307590441334875470,3324095434986814225,16794753043242561811,11736427919473050288,3450033565318113630,14044121516252520907,1446657972797047777,16889037630100534415,7390235933645726147,16890626219408517758,7534397261393296994,3322503974458653726,7851616669806837372,8935172354877028534,13329123352430141310,16252630006191204321,11664655775399227041,13420457638570724890,5142899995434872800,14944619807550287680,6981087445196665159,1224534067259695406,1157396529305481953,2107453836851471934,1859755871321329678,18311089756738492718,16579700876047934470,17729456131843092408,13326686110749812402,16190950718296226577,7066114890441821725,5625066196192977342,17158968751632154229,18303049315416954854,16595255896043481096,16604208944447360517,1301787193268117053,18307664691806201982,17557069860757506,136970564201218150]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_6 : List (List Nat) := [[w41,w334,w1,w2,w4,w48],[w27,w41,w0,w1,w4,w48],[w41,w0,w1,w2,w4,w335,w48],[w0,w336,w1,w2,w4,w48],[w28,w41,w1,w2,w4,w48],[w41,w0,w1,w337,w2,w4,w48],[w35,w41,w0,w1,w2,w59,w4,w48],[w71,w35,w41,w0,w1,w2,w4,w48],[w338,w0,w1,w2,w4,w48],[w41,w339,w1,w2,w4,w48],[w340,w41,w0,w1,w4,w48],[w41,w0,w1,w2,w187,w4,w48],[w0,w341,w1,w2,w4,w48],[w178,w41,w1,w2,w4,w48],[w41,w0,w342,w1,w2,w4,w48],[w179,w41,w0,w1,w2,w59,w4,w48],[w83,w179,w41,w0,w1,w2,w4,w48],[w0,w1,w2,w59,w4,w148,w48],[w0,w1,w2,w4,w148,w48],[w41,w0,w1,w2,w59,w4,w52,w48],[w189,w41,w0,w1,w2,w59,w4,w48],[w343,w0,w1,w2,w4,w48],[w344,w0,w1,w2,w4,w48],[w41,w166,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_6 : LevelN true s12_T 7 s12_d_7_6 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 416 [11520294021572370918,3451090913354317409,6801250238358498816,459374175137456352,16552154688676825086,13712227217826856488,16553557665583596258,10315880896520728073,16551256663171194925,207732922394041888,2483547822001234210,6918670664845362212,15632297936633783286,1225258398455571489,787592156312232192,1274489776004536926,18328293715605065726,16149366088799740166,16213257730274627088,13047207413106277889,16671763351191161061,16162903494725602818,16158453303350652991,2468790263854720432,17371634313260473968,5764890460298565107,8165031557824843344,13641253718308073747,16191606281419930336,819960870039072277,12817541455719301646,6558459317375951120,386904638366893072,1512098928438251372,5766208709432117745,1728825771929149408,16216900296347880673,6867452551732527295,1288791324155302899,3907543905010686]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_7 : List (List Nat) := [[w41,w0,w1,w177,w4,w48],[w345,w0,w1,w2,w4,w48],[w41,w180,w1,w2,w4,w48],[w0,w1,w2,w346,w4,w48],[w347,w0,w1,w2,w4,w48],[w0,w1,w2,w6,w59,w48],[w83,w0,w1,w2,w6,w48],[w348,w0,w1,w2,w4,w48],[w0,w1,w2,w349,w59,w4],[w71,w0,w1,w2,w349,w4],[w60,w1,w2,w11,w59,w4,w48],[w60,w1,w2,w11,w4,w48],[w350,w0,w1,w2,w59,w4,w48],[w350,w0,w1,w2,w4,w48],[w146,w1,w2,w11,w4,w48],[w0,w1,w2,w351,w4,w48],[w0,w1,w2,w352,w4,w48],[w0,w1,w2,w353,w4,w48],[w0,w1,w2,w354,w4,w48],[w0,w1,w2,w355,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_7 : LevelN true s12_T 7 s12_d_7_7 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 272 [3315178594729133025,575899868631793889,7736728205558421478,2341843417223426022,6118384575771070225,16311530876121581310,17174448656068497005,16717922615091417320,18313164818902814228,9574936475113743886,3467742842592421662,5634038183731651854,1145980154590163170,5917256703989145105,1033721134913031022,1031923621017244979,2688948812711415307,5993825521170251346,5900082797566103854,16289834362962305566,16509657338989584656,6996026121710280225,16213801297292429566,1323513413281840672,2172386556649083646,18333558190645456871,16583944326671635718,16241719891997380147,16719330028111855871,36369]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_8 : List (List Nat) := [[w185,w0,w1,w2,w4,w335,w48],[w185,w0,w1,w337,w2,w4,w48],[w185,w35,w0,w1,w2,w59,w4,w48],[w71,w185,w35,w0,w1,w2,w4,w48],[w185,w0,w1,w2,w187,w4,w48],[w185,w0,w342,w1,w2,w4,w48],[w185,w179,w0,w1,w2,w59,w4,w48],[w83,w185,w179,w0,w1,w2,w4,w48],[w356,w0,w1,w2,w59,w4,w48],[w60,w185,w1,w2,w59,w4,w48],[w60,w185,w1,w2,w4,w48],[w185,w0,w1,w2,w59,w4,w52,w48],[w185,w189,w0,w1,w2,w59,w4,w48],[w185,w146,w1,w2,w4,w48],[w0,w357,w1,w2,w4,w48],[w358,w0,w1,w2,w4,w48],[w0,w359,w1,w2,w48,w147],[w71,w0,w359,w1,w2,w48],[w360,w0,w1,w2,w4,w48],[w0,w361,w1,w2,w59,w4],[w71,w0,w361,w1,w2,w4],[w0,w1,w2,w59,w4,w362,w48],[w0,w1,w2,w4,w362,w48],[w0,w363,w1,w2,w4,w48],[w364,w365,w0,w1,w4,w48],[w366,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_8 : LevelN true s12_T 7 s12_d_7_8 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 436 [3521830717843465952,6800558469620491790,8576509615169452000,4765971701441887835,2352551235826303076,1307275482639631968,1218239096151736865,2296883269295210510,16649245859000630800,8385275759798002181,13110232649917535303,7454389830630314064,1218701179856992118,337852839343047198,2164930771088907787,2184446128145363124,17506955494395949867,12758950705533535733,3102445654776000746,805629224494949774,12805406190778869038,5310876132392900064,11174602415698801940,6846163945359694660,16266552028063208716,17286273777015857295,16192944395182792880,16289016062968749622,4472320592598425839,18310764537357147618,2199129972579035140,6787100447800885223,16193788803070185013,1008264467232194167,16541170637509586546,1301915372845654197,5755801418948863265,16236005534615723600,6784920241603601697,18302804695858445798,1019468418198528515,678897379153]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_9 : List (List Nat) := [[w365,w166,w1,w2,w4,w48],[w367,w0,w1,w2,w4,w48],[w365,w180,w1,w2,w4,w48],[w195,w0,w1,w190,w2,w4,w48],[w368,w0,w1,w190,w2,w4,w48],[w31,w0,w1,w369,w2,w4,w48],[w0,w1,w369,w2,w4,w48],[w0,w1,w190,w2,w59,w4,w48],[w71,w0,w1,w190,w2,w4,w48],[w28,w31,w1,w2,w4,w48],[w195,w0,w1,w2,w191,w4,w48],[w368,w0,w1,w2,w191,w4,w48],[w31,w0,w1,w2,w370,w4,w48],[w0,w1,w2,w370,w4,w48],[w0,w1,w2,w191,w59,w4,w48],[w71,w0,w1,w2,w191,w4,w48],[w149,w31,w1,w2,w4,w48],[w60,w31,w1,w2,w4,w48],[w31,w0,w1,w371,w2,w4,w48],[w31,w0,w1,w2,w193,w4,w48],[w214,w31,w0,w1,w2,w48],[w195,w0,w1,w2,w4,w372],[w197,w195,w0,w1,w2,w4],[w151,w195,w31,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_9 : LevelN true s12_T 7 s12_d_7_9 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 424 [11393517185922921185,16275551793425816039,5757315450501211424,3134063210784088624,7557618800883065870,6137969027730970014,2443095487588221414,8134156125339837774,10368761890694131426,16606810691665399345,5973565474865303093,1027636627265283886,16655709386091413730,10241436371839626789,18313573097459841510,6948458875425253383,16221510531191811712,16288976767373721122,6804061688966557200,16300182357808128481,828100350239891984,3666493192676770558,10242561114768280382,1360290388101301240,9287001333391297342,9273495346159608334,16806980678996255246,7055080551803518562,3120586135009624686,9241254867139487918,16592426659414811566,5900312321485225137,8598462672417398277,7341480923894778338,16230422399301459462,16573499920274034997,16279997016318484101,16342703292094263423,16613263358681239983,1194000543771672767,782]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_10 : List (List Nat) := [[w60,w195,w1,w2,w4,w48],[w60,w0,w1,w2,w4,w48],[w195,w0,w1,w371,w2,w4,w48],[w195,w0,w1,w2,w193,w4,w48],[w214,w195,w0,w1,w2,w48],[w214,w0,w1,w2,w4,w48],[w197,w0,w1,w2,w4,w48],[w195,w0,w1,w2,w24,w4,w48],[w195,w0,w1,w2,w4,w48],[w31,w166,w1,w2,w4,w48],[w31,w0,w1,w373,w2,w4,w48],[w31,w0,w1,w2,w374,w4,w48],[w31,w0,w1,w2,w221,w48],[w368,w197,w0,w1,w2,w4],[w197,w109,w0,w1,w2,w4],[w116,w197,w0,w1,w2,w4],[w197,w0,w1,w2,w24,w4,w48],[w197,w0,w1,w2,w59,w4],[w71,w197,w0,w1,w2,w4],[w31,w109,w0,w1,w2,w59,w4,w48],[w31,w109,w0,w1,w2,w59,w4],[w71,w31,w109,w0,w1,w2,w4],[w116,w31,w0,w1,w2,w59,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_10 : LevelN true s12_T 7 s12_d_7_10 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 438 [4177234902286802515,2198287881003677160,16536809217296586979,837197727549153981,18544698846286190,3694451724206007387,4175596493329440577,3127255246394032171,3596180576228492350,16685320952724424750,16218023498320056751,6994057634953428523,16160057099744007294,4901112956164563120,5959403947537878479,16361913776776406110,16514175265019752016,5701143594956533871,9935702622531051138,3342206584351809838,137392805959061068,16298045359026922030,1288142047892475408,7416886390119587870,5525401477216777696,3353460655524079646,12883938778240040421,12727139927125273058,3234343354539847394,16285120041026855678,3325114678461206001,16289852350887427679,10367942759207342387,5659022171056520832,1517171226055925730,2454037023226412577,12339324083893309099,4515736452827832846,16704452318407680290,16577375905154993682,12889898804318376485,3342763142467690986,8072085163]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_11 : List (List Nat) := [[w198,w0,w1,w2,w24,w4,w48],[w198,w0,w1,w2,w4,w48],[w199,w0,w1,w2,w24,w4,w48],[w199,w0,w1,w2,w4,w48],[w22,w31,w1,w2,w24,w4,w48],[w22,w31,w1,w2,w4,w48],[w35,w31,w0,w2,w24,w4,w48],[w31,w0,w2,w24,w4,w48,w375],[w31,w0,w1,w2,w99,w24,w4,w48],[w31,w0,w1,w2,w99,w4,w48],[w101,w31,w0,w1,w2,w24,w4,w48],[w376,w31,w0,w1,w2,w4,w48],[w377,w0,w1,w2,w4,w48],[w378,w0,w1,w2,w4,w48],[w31,w339,w1,w2,w4,w48],[w340,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w187,w48],[w0,w379,w1,w2,w4,w48],[w380,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w381,w4,w48],[w382,w0,w1,w2,w4,w48],[w383,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_11 : LevelN true s12_T 7 s12_d_7_11 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 545 [1228994387842383364,16160109653617673631,13039593158681038402,16325210128960596748,16337337351141408384,12889898639560469699,3325983220551758820,4477106250233955345,711814000120046564,2525993680161101282,3314900212063277822,4677373364219559938,10020023870804591284,4675212382527446923,12991724799718907678,16334804350954873314,1021048906304512439,6816727671243680524,2172670633758827556,2604257224829427780,306846070588170254,4891019450916952894,7349890066101967646,13019925509940572388,18432952856182146484,15052192144846269965,12840679426209595600,14056068702290883624,13911634723307836387,1021719939971006691,13912782731035467999,16113331841434453763,9808279387270683616,13971342533087863008,12758205176306262083,14042520510176056290,2730520476454376932,648064131234398718,16334802268679620066,1216691165723368979,16167443284343266126,16222539689861582353,16230416591308691698,5645404986488690933,16288976591689356008,6692594505010933330,16578311142032664718,12745396376217714301,9936979457271034597,641120417544005406,497500389490187070,16335372931650031216,16484274551723068931,8206717423013454002,16573807520992070430,1660335541118157]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_12 : List (List Nat) := [[w384,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w298,w48],[w0,w385,w1,w2,w4,w48],[w386,w0,w1,w2,w4,w48],[w151,w150,w31,w1,w2,w4,w48],[w150,w31,w1,w2,w4,w48],[w31,w0,w1,w387,w2,w4,w48],[w151,w31,w0,w1,w2,w59,w4,w48],[w31,w0,w1,w2,w4,w52,w48],[w31,w0,w1,w2,w4,w152,w48],[w31,w0,w1,w388,w2,w4,w48],[w31,w0,w1,w2,w177,w4,w48],[w0,w1,w389,w2,w4,w48],[w0,w1,w2,w390,w4,w48],[w60,w0,w1,w2,w4,w100,w48],[w109,w0,w1,w2,w4,w100],[w116,w0,w1,w2,w4,w100],[w0,w1,w2,w24,w4,w100,w48],[w0,w1,w2,w4,w100,w201,w48],[w0,w1,w2,w4,w100,w391,w48],[w32,w214,w0,w1,w2,w48],[w32,w0,w1,w2,w221,w48],[w0,w1,w2,w104,w24,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_12 : LevelN true s12_T 7 s12_d_7_12 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 489 [3335448447368983008,1040582470889652455,1434552661141097352,16455602245545801230,6782579259208310385,1216180917774458342,1289164181138341394,5620773883184546046,1504314486125879654,3102536914288377934,12817300488809171854,1774240751065695844,16244003635730887777,3319731579972038215,7367346821791093284,4492305809507682591,64473200988738535,7053215857397072398,16578088745829105158,1014409453587811846,63663926168920550,6782667403752367934,16149488113374322790,5648337148574101010,16287235144580988898,16583943639477149233,3703698529397919283,16523181366437786085,16514191733388653235,16342404935176151219,1022352184058850866,16329536707158391269,16190598874881122992,5904464963747261976,211914742331138494,17432785311240360421,1004389638186680077,17523645848052883295,3873552036745416461,3739446802641149659,1004671113177182286,7929482364999052719,17356632105863367427,3667740293562818747,12799196941612306718,16190669243897617122,17356659676898397800,12817383401226771980,16077295288276749757,16077529470817342448,68465659632]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_13 : List (List Nat) := [[w0,w1,w2,w104,w4,w48],[w32,w22,w1,w2,w24,w4,w48],[w32,w22,w1,w2,w4,w48],[w32,w0,w2,w24,w4,w48,w375],[w32,w0,w1,w2,w99,w24,w4,w48],[w32,w0,w1,w2,w99,w4,w48],[w101,w32,w0,w1,w2,w24,w4,w48],[w32,w376,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w205,w48],[w32,w340,w0,w1,w2,w4,w48],[w32,w0,w1,w2,w187,w48],[w392,w0,w1,w2,w4,w48],[w32,w179,w178,w1,w2,w4,w48],[w32,w178,w1,w2,w4,w48],[w32,w0,w1,w2,w381,w4,w48],[w0,w1,w2,w4,w393,w48],[w32,w297,w1,w2,w4,w48],[w32,w384,w0,w1,w2,w4,w48],[w32,w0,w1,w2,w298,w48],[w394,w0,w1,w2,w4,w48],[w32,w0,w1,w387,w2,w4,w48],[w0,w395,w1,w2,w59,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_13 : LevelN true s12_T 7 s12_d_7_13 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 573 [7934216772130031072,71525477634551515,11462226059722874624,4818885528105639706,139243154850917892,10082153080091110190,13742417888080928651,11460428631915764494,10728056872275684108,868679532053277454,9232347015011044907,4750934671907036715,15208082964779576836,3969100642572784,135397099495616614,4543561071236696907,10308168621089554445,10384722466718600095,16411374384704130304,2165402921812561168,16200347126381797259,15047058257498663857,13899165149695305664,16072696287830528487,2436480318808525825,17356592575811697666,2161976078735826719,8623461138106927,1239305416869077060,9377303849429241347,5972572335182463936,2174495363017056190,9092062156334104593,16183950106860454626,17982677676948762135,15268626058884276376,17307303949004313314,17182892566368544006,14981082169875308033,280086153375378880,16150443854881752126,11593030090526454308,2187392807010520619,16131361207200460331,16361822669369369360,2196055556427381233,8788668425840210656,3348977968791685095,536462514026755559,5646649764338468720,7968924014634368605,2368715939407150684,3324234824782082530,16479480569399600896,4468747798004661878,1009897818822610561,8105319037508009564,2162411814242688624,16226096233799403745,16162938871834864325,9575020064773891251,16717641453012123723,16514280795321179700,36489]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_14 : List (List Nat) := [[w71,w0,w395,w1,w2,w4],[w60,w14,w1,w2,w4,w48],[w14,w166,w1,w2,w4,w48],[w195,w0,w1,w396,w2,w4,w48],[w397,w0,w1,w396,w2,w4,w48],[w109,w0,w1,w209,w2,w4,w48],[w109,w0,w1,w396,w2,w59,w4],[w0,w1,w209,w2,w4,w48],[w0,w1,w396,w2,w59,w4,w48],[w83,w0,w1,w396,w2,w4,w48],[w178,w109,w1,w2,w4,w48],[w195,w0,w1,w2,w210,w4,w48],[w397,w0,w1,w2,w210,w4,w48],[w109,w0,w1,w2,w398,w4,w48],[w109,w0,w1,w2,w210,w59,w4],[w0,w1,w2,w398,w4,w48],[w0,w1,w2,w210,w59,w4,w48],[w83,w0,w1,w2,w210,w4,w48],[w150,w109,w1,w2,w4,w48],[w60,w109,w1,w2,w4,w48],[w109,w0,w1,w371,w2,w4,w48],[w109,w0,w1,w2,w193,w4,w48],[w195,w0,w1,w2,w399,w48],[w195,w109,w0,w1,w2,w24,w4,w48],[w35,w195,w109,w0,w1,w2,w4,w48],[w7,w195,w109,w0,w1,w2,w4,w48],[w71,w195,w109,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_14 : LevelN true s12_T 7 s12_d_7_14 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 536 [9802645416721703304,12818809152582092263,9502797408501662176,11417443564676600638,12570358883816472801,2467429635712006625,6044444441704273383,8638570483416251925,2369264906825557326,78504215413913569,1382905130381573648,16654964408410301278,16144993333663301204,9358795044949405200,3337978069575788318,3522446113727464418,4917391285840044574,7933986265272030695,16658308039915372519,16080994686137798681,1229027367556657425,16586214423985252198,14875642504440843888,4496809816240316897,1718081347256716820,16659762883094176654,8061642237794795059,16407149173233684096,4098590698433982527,16192940462144819679,1237939102635277922,7125079872944091366,1794154602448183473,9084291529670060334,1025379285484835299,3699676230976429073,6818201726285320671,13452566820542982993,6133469234814195450,8225013296491549152,6189949211888378046,4470717636440621335,16213343534334751718,2400732999943131447,3532245559365591358,1460141619735027456,1125655889666583310,2499886007199428834,2176613069967720815,8280634141892264242,17]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_15 : List (List Nat) := [[w109,w0,w1,w2,w59,w399],[w180,w109,w1,w2,w4,w48],[w109,w0,w1,w400,w2,w4,w48],[w109,w0,w1,w2,w401,w4,w48],[w397,w214,w0,w1,w2,w48],[w397,w109,w0,w1,w2,w24,w4,w48],[w214,w109,w0,w1,w2,w59,w4],[w214,w109,w0,w1,w2,w59],[w214,w0,w1,w2,w24,w4,w48],[w214,w0,w1,w2,w59,w48],[w83,w214,w0,w1,w2,w48],[w111,w109,w0,w1,w2,w24,w4,w48],[w111,w0,w1,w2,w24,w4,w48],[w111,w0,w1,w2,w4,w48],[w112,w0,w1,w2,w24,w4,w48],[w112,w0,w1,w2,w4,w48],[w22,w109,w1,w2,w24,w4,w48],[w22,w109,w1,w2,w4,w48],[w35,w109,w0,w2,w24,w4,w48],[w109,w0,w1,w2,w26,w24,w4,w48],[w109,w0,w1,w2,w26,w4,w48],[w25,w109,w0,w1,w2,w24,w4,w48],[w402,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w99,w24,w4,w48],[w109,w0,w1,w2,w24,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_15 : LevelN true s12_T 7 s12_d_7_15 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 610 [4242793501653103073,18314800669252509299,16078382069581603585,16370128224386098961,2175766532141007556,136161466453467872,77165818189768462,16586196552624760350,16073877897465430302,16091783550569485585,6346098541588711185,8206168810472044305,3179032348582142318,7741144494382977326,3719431485862591457,351637016536815079,6778168751116525072,16662832530908585460,647978830801215040,1505203358929941475,1778937731719633150,3317104196629565041,3124939736656338507,16478676207161523772,788993260449900272,1042833757167629167,3883168170284097763,3778271829258003395,80508327463006945,16653750325307777555,152542827396926979,2440702597278064459,9286745557839474194,2167113089203392487,5421772101262512864,17299417068993571166,12682618000650449946,1165008072122757348,3144324766033197808,10728053573584750334,1021168186618189582,6817009143597634015,2440688842323796447,10024574881448856250,6774577418778894475,13019999931004608651,10961933862782388,9022714135192031,16267543693123002847,3593645943619160113,14750944387023143216,17857635845341824748,4688940968801591142,48237914289671708,5989207925052219871,76807703816638944,10055184538296779440,15551082474344957408,17920121997858664727,6130599171423723818,13540618840615883042,14298654153189298512,196284722]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_16 : List (List Nat) := [[w109,w0,w1,w2,w24,w59,w4],[w71,w109,w0,w1,w2,w24,w4],[w83,w109,w0,w1,w2,w24,w4,w48],[w403,w0,w1,w2,w4,w48],[w404,w0,w1,w2,w4,w48],[w334,w109,w1,w2,w4,w48],[w27,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w4,w335],[w0,w405,w1,w2,w4,w48],[w406,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w29,w4,w48],[w35,w109,w0,w1,w2,w59,w4,w48],[w35,w109,w0,w1,w2,w59,w4],[w71,w35,w109,w0,w1,w2,w4],[w407,w0,w1,w2,w4,w48],[w408,w0,w1,w2,w4,w48],[w409,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w4,w293],[w0,w410,w1,w2,w4,w48],[w411,w0,w1,w2,w4,w48],[w7,w149,w109,w1,w2,w4,w48],[w149,w109,w1,w2,w4,w48],[w109,w0,w1,w412,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_16 : LevelN true s12_T 7 s12_d_7_16 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 517 [1374454352069114811,1307540542513619423,2158261122461929179,2237745742359094674,4138599095940216155,2157825783083442655,8020371961300566611,2157478270501734131,5724322922280116082,2157757655679489909,1402608890683740273,6044589873831808531,16167408529139884846,2298892115310214744,11389937602555305488,1018067511530958380,14851532556559626720,1036355946903204582,12637399752190046432,12645652419986541300,3811509172867304964,5828504534705686062,6778269176851261086,2297449448624494050,3882786808883449344,13091782637853597219,6555519283902679269,5828239560329275104,17830843913689576209,1648898977886686201,8566633514999289810,8224109284841023447,9016609016466275758,12889958481346326754,16145895094125200354,1023128683897282744,14258680087558974987,16293471364197544674,12831038886185209344,16293470079152949432,16340432403890746160,3324184351517696185,7342849803906232547,6980582713981921246,7053725974818520674,94019241003319774,16586195649742005777,12745470611598020616,5622794898040468706,12030778170441492043,13310075466478858719,13395480226730140856,1036126995297480200]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_17 : List (List Nat) := [[w7,w109,w0,w1,w2,w59,w4,w48],[w7,w109,w0,w1,w2,w59,w4],[w71,w7,w109,w0,w1,w2,w4],[w109,w0,w1,w2,w4,w52,w48],[w109,w0,w1,w2,w4,w152,w48],[w109,w1,w2,w59,w4,w413],[w60,w109,w0,w1,w2,w59,w4],[w60,w109,w1,w2,w59,w4],[w109,w0,w1,w2,w59,w4,w52],[w109,w0,w1,w2,w59,w4,w152],[w109,w0,w414,w1,w2,w4],[w109,w0,w1,w2,w59,w4],[w109,w0,w1,w415,w2,w4,w48],[w109,w0,w1,w2,w416,w4,w48],[w0,w417,w1,w2,w4,w48],[w0,w1,w418,w2,w4,w48],[w60,w0,w1,w2,w221,w4,w48],[w0,w1,w2,w24,w221,w4,w48],[w0,w1,w2,w221,w4,w419,w48],[w0,w1,w2,w221,w4,w420,w48],[w0,w1,w2,w114,w24,w4,w48],[w0,w1,w2,w114,w4,w48],[w116,w22,w1,w2,w24,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_17 : LevelN true s12_T 7 s12_d_7_17 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 579 [16578086548565745940,1217714697446813971,9035015928099984358,1256060903810912482,1013564843428826749,9035033520285750246,16164859929238049510,569527381857346133,8439310157891100752,16190746751676920805,16221404273733361250,13755407226223243572,16505168052158863840,6147038893089641265,3594068100030972131,7707134717789385701,2165012080052843947,817525722290794155,12746169349093151203,3842516301991557808,2185058419253063694,3668131205979694387,5901707955526562139,3523451957367486325,2244115455953219630,16226044028863504164,5994853929128603825,3327085012217881390,6776754503303451367,2440966540985513959,16653749464435123102,16586196553698447909,1296603935557943580,9937098562886545632,4468151415408682782,4901040172381901284,16523245367137972709,16527186253465248432,2158401067879096497,4630233878884598836,4630971735321142542,13899379761530281460,409913933145488200,12330382870892639297,2326962969913486654,801145122411557924,16767710851854412606,1047997438032293376,8352963468099350091,12649339162104833118,16104375887821203640,18366738023055608385,9114299088525636637,12885957361374347743,138413403695659912,868796587632003886,16972860800042721310,1972023276177589483,16769914876361329408,9157362]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_18 : List (List Nat) := [[w116,w22,w1,w2,w4,w48],[w116,w35,w0,w2,w24,w4,w48],[w116,w0,w1,w2,w26,w24,w4,w48],[w116,w0,w1,w2,w26,w4,w48],[w116,w25,w0,w1,w2,w24,w4,w48],[w116,w402,w0,w1,w2,w4,w48],[w116,w0,w1,w2,w24,w59,w4],[w0,w1,w2,w4,w421,w48],[w116,w27,w0,w1,w2,w4,w48],[w116,w0,w1,w2,w4,w335],[w226,w0,w1,w2,w4,w48],[w116,w35,w28,w1,w2,w4,w48],[w116,w28,w1,w2,w4,w48],[w116,w0,w1,w2,w29,w4,w48],[w116,w35,w0,w1,w2,w59,w4],[w0,w1,w2,w4,w422,w48],[w116,w30,w1,w2,w4,w48],[w116,w409,w0,w1,w2,w4,w48],[w116,w0,w1,w2,w4,w293],[w423,w0,w1,w2,w4,w48],[w116,w0,w1,w412,w2,w4,w48],[w116,w7,w0,w1,w2,w59,w4],[w0,w1,w2,w59,w424,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_18 : LevelN true s12_T 7 s12_d_7_18 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 589 [10728056872274635659,16937522796352776974,16334802977701170700,14623405597242634335,16767554381117333004,17922274715290864384,7927427932892148765,13668183939096460913,4703198308314336008,16270009352158380235,14685337658892222976,2021619027426459882,13598146146519125262,15842480189239708444,17063220568973167563,14660657104049791431,12610267385981845963,3078300363810522152,17922269195741819104,16180041486057579805,1014977535554217139,13596372689691355904,16437568747112979388,16558323709259212475,6186526810711199255,18209829268104398579,8987147002126169373,16540716833764730174,10123648860854173289,16161995058682585214,136426365084806759,7350690558424074992,281692879414251747,10102524141422765454,5687076705607279150,17207376925319761890,10033461332258270754,14649648004219404302,16337386176592011342,9431300349579420084,2475746259925907680,13911054852374466032,16550533240679935774,12635684254816873985,2514608773220433413,6830602416243666098,12811369998839849189,8224114647476872172,9570416044531895,11424750494607482429,14116855063085892064,16293464411023999976,16288961200533340434,11395484418371685891,1018623024964707040,4507045544641941731,207867119379818720,2162412133471357698,3385772768418078694,6794678112621676006,16180179667408696288,14631738960799567459,16595425344789538318,14627760631536465440,8912167845774845470,142]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_19 : List (List Nat) := [[w116,w195,w0,w1,w2,w59,w4],[w116,w60,w0,w1,w2,w59,w4],[w116,w0,w1,w2,w59,w4,w52],[w116,w189,w0,w1,w2,w59,w4],[w116,w0,w1,w2,w59,w4,w152],[w116,w153,w0,w1,w2,w59,w4],[w425,w0,w1,w2,w59,w48],[w83,w425,w0,w1,w2,w48],[w60,w426,w1,w2,w4,w48],[w426,w180,w1,w2,w4,w48],[w427,w0,w1,w2,w4,w48],[w0,w428,w1,w2,w4,w48],[w0,w429,w1,w2,w4,w48],[w0,w1,w2,w59,w4,w430,w48],[w0,w1,w2,w4,w430,w48],[w431,w0,w1,w2,w4,w48],[w364,w0,w42,w1,w4,w48],[w0,w432,w1,w2,w4,w48],[w0,w433,w1,w2,w4,w48],[w22,w0,w1,w2,w26,w4,w48],[w25,w22,w0,w1,w2,w4,w48],[w22,w0,w1,w2,w99,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_19 : LevelN true s12_T 7 s12_d_7_19 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 448 [12746610448718311650,16374748693780108512,16912389555342224931,15217963224644891986,16552168956009259238,16076846908839226545,12912069133828259665,16083831666468869100,8600526545577128289,2158034230432382259,8008724717738442534,1363659266331893548,801186849682767134,1216168863740064542,14765085235883586350,6116924389921292516,5493934354218224606,17501835867427889694,6634116759195706909,11407868024564606302,16006639692697267723,1044940531613688371,1080341518243201762,2298945128027262182,16193785299370266129,1536328774227549785,3025859169565675809,18303725240814801125,14852273488249741835,1019468443968151520,1728830168996147424,16869956919048935394,1009384677870202052,12948378639368127087,3106342313102798019,769840035849584864,7052520596828241902,17201501173364964346,2730503949959441921,1012151368802230033,12334837000984768683,7881826435414764208,941075567521023210,12948385245015629872,13308664852750918595,12613350050452409858,17718480352690866946,512829881447293483,94687]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_20 : List (List Nat) := [[w101,w22,w0,w1,w2,w4,w48],[w22,w0,w1,w2,w24,w59,w4,w48],[w22,w0,w1,w2,w24,w4,w48,w147],[w71,w22,w0,w1,w2,w24,w4,w48],[w83,w22,w0,w1,w2,w24,w4,w48],[w434,w0,w1,w2,w4,w48],[w246,w0,w1,w2,w4,w48],[w22,w0,w1,w2,w59,w4,w48],[w22,w0,w1,w2,w4,w48,w147],[w71,w22,w0,w1,w2,w4,w48],[w83,w22,w0,w1,w2,w4,w48],[w198,w22,w1,w2,w24,w4,w48],[w119,w22,w1,w2,w24,w4,w48],[w111,w22,w1,w2,w24,w4,w48],[w120,w22,w1,w2,w24,w4,w48],[w22,w20,w2,w24,w4,w48],[w238,w22,w2,w24,w4,w48],[w22,w1,w2,w26,w4,w48],[w25,w22,w1,w2,w4,w48],[w22,w1,w2,w99,w4,w48],[w101,w22,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_20 : LevelN true s12_T 7 s12_d_7_20 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 750 [3315177928864432609,11705382244001524497,16153867592450631534,16702153088730353174,16070002716817088277,4676156207808840817,841956459269713989,16090067472068296523,2157349427694402145,1162622624294113591,6390756433914957345,6078716009169338117,2157225939593272821,1040638513636643271,871197972889722644,2670193678817685506,16313742258437480192,1144098886466349744,16179390581657640576,2314815745115979887,16155257379244703968,12962870504936321071,9358245831878050610,12768737669033755313,12994378110044699418,6056869475496435282,6166023791381009899,16502176254634274572,3362800299144241329,1349596311506002913,16225947057291006014,16577228308554363571,3106938401780272658,8264419828091980843,16232117998973935678,16665279786052238965,2440685048044146200,2306373051631799834,2227874573459335966,16581879254857163442,16307081123892264483,5421775476264479410,10020023870801468254,16429162493336739723,16077359070723714560,12889317829523752321,932490377056073188,2585198256232906416,17199498425451376132,13308304153236741617,9358214336285978120,14258483001227408826,1029917263216029699,868472394924917215,4470030995668082160,13506167236864990795,16180179012332469944,5469654667907564725,16481133400878386091,12686610123141218575,215693306170191534,18323754922261123551,12024827285431508748,195005114096557102,16069101856765165232,431958598443010945,10511165263930719803,6421557551049752771,16968436074045578740,4278057812912824334,10511136457988434830,211302075448307368,17575929675577471147,11033254727880677661,13971212537629908715,16068856716139943667,12685917807701853569,6560775578422218248,2962799634312739614,2159685734139685771,16797860988115258313,16144855578202541068,1012287625335320768,11592478341827792107,17323128913881927982,13252455443386636317,8457624331798499]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_21 : List (List Nat) := [[w22,w1,w2,w24,w59,w4,w48],[w22,w1,w2,w24,w4,w48,w147],[w71,w22,w1,w2,w24,w4,w48],[w83,w22,w1,w2,w24,w4,w48],[w198,w22,w1,w2,w4,w48],[w22,w1,w2,w4,w435,w48],[w119,w22,w1,w2,w4,w48],[w434,w22,w1,w2,w4,w48],[w111,w22,w1,w2,w4,w48],[w22,w1,w2,w4,w48,w436],[w120,w22,w1,w2,w4,w48],[w246,w22,w1,w2,w4,w48],[w22,w1,w2,w59,w4,w48],[w22,w1,w2,w4,w48,w147],[w71,w22,w1,w2,w4,w48],[w83,w22,w1,w2,w4,w48],[w247,w1,w2,w26,w4,w48],[w25,w247,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_21 : LevelN true s12_T 7 s12_d_7_21 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 721 [261735462146257076,4677469765260575199,5664134280439414830,5340693289989905908,2157475361635713092,4965533039063942297,10082410705998438156,6493612194412409995,13744617799048890544,16951229047737790952,13310589505044908830,16999697209692639726,16436806556297724132,13970387681830560768,13308388180738982635,10055368216158911512,17348679914653748924,2157240407972252811,12819990801365793690,12258234955283280366,16844274717835923179,13813139019573147232,12736401569166883838,16337252824745307839,10512159850214660945,16072831450909183497,279980666251295649,409902655082718238,16189221622849581147,16095560615137111738,16072255168504003745,16337250625608662689,10512159850214660945,18022826140225498809,2440984172009946667,355415347750248494,16072784948526514430,4643177040780853425,16337251725267874987,10512159850214660945,1953982670001201849,63276768296971051,6558560793605983038,17488004043582932400,771437007725148957,16195313559533256958,9091618855785799154,1946085766876507033,1012442462345043499,13857543827755545055,13839582445621943808,2296921625471087328,12875800894696722096,2157276860831235586,11814167442497473691,12994463071936241844,300557129603554802,4259827668331970228,5015635559685491724,16092959822951240773,10684021687235755697,5674170509991582619,3380811392575343627,10066663039449107980,3362819881241006305,15986952045935140364,3341722511735205409,16199094573608964577,3102430399805058739,12690594341484236300,16199114436132331715,14204278518415684720,5412747055731525499,16938573859467107852,67185446335071467,5912939402277621483,17090856665640341227,12752435918174093234,12816976310981829276,18089847195596266538,13890208157310960358,18424753080469958636,13969915484053769245,2648643402182287170,17357463290734832302,13969953157067987997,7782]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_22 : List (List Nat) := [[w247,w1,w2,w99,w4,w48],[w101,w247,w1,w2,w4,w48],[w247,w1,w2,w24,w59,w4,w48],[w247,w1,w2,w24,w4,w48,w147],[w71,w247,w1,w2,w24,w4,w48],[w83,w247,w1,w2,w24,w4,w48],[w247,w1,w2,w59,w4,w48],[w247,w1,w2,w4,w48,w147],[w71,w247,w1,w2,w4,w48],[w83,w247,w1,w2,w4,w48],[w437,w0,w2,w24,w4,w48],[w0,w20,w2,w26,w24,w4,w48],[w0,w20,w2,w99,w24,w4,w48],[w101,w0,w20,w2,w24,w4,w48],[w0,w20,w2,w24,w59,w4,w48],[w71,w0,w20,w2,w24,w4,w48],[w35,w0,w2,w24,w59,w4,w48],[w71,w35,w0,w2,w24,w4,w48],[w0,w2,w24,w187,w4,w48],[w0,w2,w438,w24,w4,w48],[w0,w2,w24,w237,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_22 : LevelN true s12_T 7 s12_d_7_22 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 602 [16412500769939586684,13813067256294007732,13385225356299067176,17833060315913121800,16213519949587532829,1233959824223430437,17095916240481935246,1032523765954928212,17600143189093920411,16446052874137636125,2160252135947378160,1306577138399397052,16658365196496748065,16767431647300805201,17136726046572092915,16429382602049249568,4913071080963378688,16648756556367843807,14708177139021594180,16596362777863464161,1018888700637147061,1238033475310399013,2158035988011744034,9215840867048952284,16288977664354410673,4472091913262092703,2298899460207309026,2701718743646645777,1506135539506876158,7055502758226737126,10199824136684849982,15122936976835239499,5421274702022389316,16984393945045515022,982035554645763248,16479083758395213738,8577356938719939186,16520516765428370193,16546475781449387585,12990074634730452034,12890530416675130957,4696815586466541126,16437122752547012622,3346425680441395872,16649263444115121988,12988634359276195392,1061475398545247808,4968170906511622370,16087985849253375407,64329724385446097,318016006129979620,2158420493992682510,1459419313480983725,5754208620729209060,360529705683790005,4615012998883568208,16214925894736470239,76583463340281426,18323914034950087137,13510418333997063965,4603154434712542014,17590519331959218448,2158435685206641949,143758189620315373]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_23 : List (List Nat) := [[w238,w0,w2,w26,w24,w4,w48],[w238,w25,w0,w2,w24,w4,w48],[w129,w0,w1,w2,w26,w24,w4,w48],[w129,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w230,w24,w4,w48],[w0,w1,w2,w26,w24,w4,w48,w128],[w231,w0,w1,w2,w26,w24,w4,w48],[w231,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w26,w99,w4,w48],[w101,w0,w1,w2,w26,w4,w48],[w0,w1,w2,w26,w24,w59,w48],[w83,w0,w1,w2,w26,w24,w48],[w129,w0,w1,w2,w26,w4,w48],[w129,w0,w1,w2,w4,w48],[w0,w1,w2,w230,w4,w48],[w0,w1,w2,w26,w4,w48,w128],[w231,w0,w1,w2,w26,w4,w48],[w231,w0,w1,w2,w4,w48],[w0,w1,w2,w26,w59,w48],[w83,w0,w1,w2,w26,w48],[w250,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w26,w4,w48],[w0,w1,w2,w24,w4,w113,w48],[w25,w0,w1,w2,w99,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_23 : LevelN true s12_T 7 s12_d_7_23 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 919 [17595084138526047819,10160159097488731421,2157825554783463966,4971162499883410141,2182872104295358027,16850959230804529631,2014320352223480833,16479480569166564892,17428998848946169269,3115928962297090589,14699831913468772832,3323076112211255838,17342218955604102976,2158382300002120747,16452845768654042363,12746526100220917971,16084920481349836367,18105769045540303041,4759667870565108619,18148099266428271374,15122836988716244987,16139769961823322036,2157836794967406305,14266152503890391678,15837821762581754345,1081127858023309531,6421569815376240882,18098873986502884347,13813896716987600540,13304471331287976159,4872364818247430975,1215955466812710820,16077320701096228351,12546464584852504336,15198115330098401503,15833457492330691336,13106001787891011816,17129639315687469291,2160568794387876016,16275765837340472526,13668962332211997230,15842480187188046045,8278143316705987531,14684882195214716583,14699219205119140319,7052462151416214731,2158456723689561930,4677468033854332732,7729336513909899326,12746314924415664196,13383820543721863609,15793837216974634169,5601831353592810240,18157242660836811366,15784726347107925938,16108686671567442150,13973759590506487265,18211624721422648545,14703832640015306525,17879041966207802446,17059890746262826781,1020942846641168837,71719692505506481,16433386675874844188,2098171548651228721,3812337298401675700,16361159508313059406,12704405995281838466,1661863588215068428,14645284797174648541,13596903900243198734,2306629160079848525,13599940585026531330,17442211687490854541,1124915773908712224,12891570198632655296,12746078859306143292,16362437934583001327,1089344387517686512,1089370432503513568,4081099294532815296,17547681705763207198,17757515767660617312,6987143368527258397,17431367096706221583,14920003552801502304,10182227671295769776,13988444002973771790,15842360696406651369,17455703608109964840,1070565651697676918,14655292475402079014,12996991556033739,4963597943427980875,16302546737837629969,14330593780857511412,1048510295115403244,14275832640697460792,5026544134832856564,2905349121282874866,13390403750521474715,5485175343150941161,16473918920789799940,15126033079685549349,989590280881453936,12912962228403909406,940418694371257098,10028968118569259754,16122638111475703284,871665]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_24 : List (List Nat) := [[w101,w25,w0,w1,w2,w4,w48],[w25,w0,w1,w2,w24,w59,w48],[w439,w0,w1,w2,w4,w48],[w439,w1,w2,w4,w48],[w0,w1,w2,w440,w4,w48],[w111,w0,w1,w2,w99,w24,w4,w48],[w125,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w230,w99,w24,w4,w48],[w239,w0,w1,w2,w99,w24,w4,w48],[w103,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w99,w24,w59,w4,w48],[w0,w1,w2,w99,w24,w59,w4],[w71,w0,w1,w2,w99,w24,w4],[w83,w0,w1,w2,w99,w24,w4,w48],[w125,w0,w1,w2,w99,w4,w48],[w125,w0,w1,w2,w4,w48],[w0,w2,w99,w64,w4,w48],[w0,w1,w2,w99,w4,w200,w48],[w103,w0,w1,w2,w99,w4,w48],[w103,w0,w1,w2,w4,w48],[w0,w1,w2,w99,w59,w4],[w71,w0,w1,w2,w99,w4],[w126,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w99,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_24 : LevelN true s12_T 7 s12_d_7_24 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 799 [12331452392606539421,15199598043271441152,2159335096164933449,16849061010288322431,2211232069221064002,5321529565135061472,15428754145094289438,17780738279547149812,16433242829530026781,4615699140201997313,14924361756432898830,17272517271618427803,1216025638526840321,12682895973379219424,2883427473988518578,193702074528423976,1060856672529279534,58687544237286238,16357353376049963491,8075015924886855888,1159615114224795662,1217579268148595456,3129443473191484478,21161204692271584,16769914877213871691,2160199360590061042,12932768565267324,16088177577319713787,2777628036502077698,17295225526813588987,16144912144138510381,5455059728491387200,17874647227475856142,4832156555773539869,1061803884542542303,16072863838680691428,2161043784220756721,1079527916778296492,16275727590671747979,17621331124288429563,2157416708809110541,17604168381482786815,13493041446061470736,12748478787472327140,4615697304353259753,16487429681294745076,16437782666756930564,10022512449735849745,14180742260906834111,280400153660666091,4684551754385128267,17920419659461294527,3353831504849264157,3675745493042544188,5659753896065514574,10029772258847964796,16335134379199970859,16411647826607595648,3310449203661367242,6981439317019706192,16383709392852087011,15988024043047205812,6983024792344473072,3525703886166199947,3683534713299831614,9236303499153345419,4891769069520414897,18365924715126799281,10043077715310129181,10020000010188927822,1022590347956773771,13550911327593988792,16721637714774464526,4089301386471026929,10029036726207613835,1045085302025218078,2175769962757361907,1099107918805205727,16437639669362236225,3765238897671421489,16983605319283128846,16072989792092994308,17518459285355084034,1211821587363836230,13487789315050747713,10024464406501200654,16154445355074904078,9111539051640655379,12749160515637375200,16700165043394832138,16415122967696228559,52841765269463248]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_25 : List (List Nat) := [[w0,w1,w2,w24,w232,w4,w48],[w101,w0,w1,w2,w24,w59,w4],[w441,w0,w1,w2,w4,w48],[w441,w1,w2,w4,w48],[w0,w1,w2,w442,w4,w48],[w60,w0,w1,w2,w24,w59,w4,w48],[w60,w0,w1,w2,w24,w4,w48],[w0,w2,w24,w59,w4,w52,w48],[w122,w0,w2,w24,w59,w4,w48],[w0,w1,w2,w59,w4,w218,w48],[w217,w0,w1,w2,w24,w4,w48],[w217,w0,w1,w2,w59,w4,w48],[w217,w0,w1,w2,w4,w48],[w146,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w233,w24,w4,w48],[w0,w1,w2,w233,w4,w48],[w166,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w235,w24,w4,w48],[w0,w1,w2,w235,w4,w48],[w0,w1,w2,w24,w59,w4,w48],[w180,w0,w1,w2,w24,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_25 : LevelN true s12_T 7 s12_d_7_25 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 890 [4729306560187037457,8863892709889143828,1289248027965450679,4954509477379853979,16984445414409536576,16481824499174485498,2158410723262284816,1052522632014021674,4615699140069032420,2157476001585840142,148064646694233327,194411384880894734,194412210854998704,3099239468084954110,3883147321122402352,9419279618655063052,16410530239207899966,1045366240162250815,16088010285746074947,4983265925979581442,16153840516811687668,17673352236661408479,1237910516371095853,3118494195164164320,3543752376143975135,2473902610670949087,8205292487856665573,16221506945971802805,4044938493977288528,15789044390488789777,18095197620440879332,3667073979687220509,3678951742948770276,4939194309924901860,16087391193312150241,16459613497405099697,16443502368004367408,16072787277004632610,2257451608711317010,2242303236040345332,13309380576592329548,5124518561452340296,4749522998939149346,15336661364235166772,7801441947027447284,11326061485375692276,5319877257163217819,1028317349029183967,1459769115255510080,10877564203435902075,16459701429877952991,13263909360840466385,2595203838663321282,2232963066891037804,2183458700448890244,15434362932126031468,15122881507431467481,4944183663947353669,11333794282516839933,17469044534738333,2306372060988699106,8205292516800849742,2442972320900195000,2842298177479106846,13310003730226868363,12749084378397641496,16298170654449865453,16767444236046036404,1300997275871251265,2501944286976859937,1435998666754352958,1014125902209691169,16671969421702160091,3124356740955377664,8601330914293711329,4819181141744906721,2196017050921545332,17313908410808369704,16087214703942879005,12962572192792199889,2180279545362281451,13408024360877768331,4891205050139623698,5103105323421119559,943356700316000014,13511957824076125197,4488370587852531134,12912640027594600016,17129515967951356393,4476878068752528194,2501396779157939712,17448323805568172062,7053324339892071398,1797775396311342]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_26 : List (List Nat) := [[w0,w1,w2,w219,w24,w4,w48],[w0,w1,w2,w219,w4,w48],[w0,w1,w2,w443,w4,w48],[w444,w0,w1,w2,w4,w48],[w445,w0,w1,w2,w4,w48],[w35,w446,w0,w2,w4,w48],[w33,w35,w0,w2,w59,w4,w48],[w71,w33,w35,w0,w2,w4,w48],[w33,w0,w2,w187,w4,w48],[w0,w1,w2,w59,w4,w447,w48],[w0,w1,w2,w4,w447,w48],[w33,w0,w2,w59,w4,w52,w48],[w33,w0,w2,w4,w52,w48],[w0,w1,w2,w448,w4,w48],[w33,w327,w0,w2,w4,w48],[w449,w0,w1,w2,w4,w48],[w450,w0,w1,w2,w4,w48],[w33,w0,w415,w2,w4,w48],[w0,w1,w451,w2,w4,w48],[w452,w0,w1,w2,w4,w48],[w453,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_26 : LevelN true s12_T 7 s12_d_7_26 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 414 [16080967644093555302,12897178665971859313,3376308413037092351,12964113836121371366,206918038040364269,12818966530662120625,15267813795438928572,7200612162985970474,2467651520347975206,4374663995319956198,6619820782669995661,6597298945670320863,16847370675238207742,3490257199844696352,16550987840988062302,3233723560142110322,6612394915438519982,4543607450370119138,16293675963306090732,1040580065208746992,12817823724258485986,16318562506536521965,1157707752540540580,4597700367622345249,12773505260880338524,16512292415632191097,5823125391046684192,16510827707803756302,3882434884572276032,2463030361278756325,3340331752255615509,8434684997828719072,6592914832442451239,16658352148697047726,15917794762592587277,1034436102106493931,8495397976212058087,6561313519805815582,6579199291341018366,2172670222947977470,7485895591552548427,16478688517704055646,16215458666149830246,2179918008875999520,4065]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_27 : List (List Nat) := [[w0,w1,w2,w59,w4,w454,w48],[w0,w1,w2,w4,w454,w48],[w0,w1,w455,w2,w4,w48],[w456,w0,w1,w2,w4,w48],[w457,w0,w1,w177,w4,w48],[w458,w0,w1,w2,w4,w48],[w0,w1,w38,w260,w4,w48],[w0,w1,w261,w260,w4,w48],[w0,w1,w2,w459,w4,w48],[w0,w1,w2,w260,w59,w4,w48],[w71,w0,w1,w2,w260,w4,w48],[w0,w1,w337,w2,w4,w48],[w0,w342,w1,w2,w4,w48],[w460,w0,w1,w38,w2,w4,w48],[w7,w460,w0,w1,w2,w4,w48],[w460,w0,w1,w2,w59,w4],[w71,w460,w0,w1,w2,w4],[w0,w20,w2,w461,w4,w48],[w259,w0,w20,w1,w2,w4,w48],[w0,w20,w412,w2,w4,w48],[w0,w20,w1,w2,w295,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_27 : LevelN true s12_T 7 s12_d_7_27 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 358 [7362845396171005451,3458284169312932580,12961559912808254987,16478899602869903332,12736145722732077339,18303443309690756580,16248530608013304088,1656986143774729392,4269006808013504738,9071305867374225438,3310173092443986958,16413704123805234946,16393962517794907070,11173012745257942612,4159549394671033150,1373276066613946803,16171995835064707121,18142521009384834672,16750933129915011629,1009298769670454897,8225229944411120146,359851351076770302,8678691975798354408,2804833169965118339,16750943654679669938,9936263407670178609,14259379731142953790,3676624302853992685,143678952134575333,647986451154200456,9935437674576773350,1735260311008700974,17647388246769988483,12817753694432677408,9288024328841053164,1728928055696444222,2512951190881362872,16479775729661033650,61386133124]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_28 : List (List Nat) := [[w0,w1,w2,w264,w4,w48],[w0,w20,w2,w64,w4,w48],[w0,w20,w1,w261,w2,w59,w4,w48],[w462,w0,w1,w2,w4,w48],[w0,w20,w1,w2,w298,w48],[w0,w463,w1,w2,w4,w48],[w0,w20,w464,w2,w4,w48],[w0,w1,w465,w2,w4,w48],[w151,w0,w20,w1,w2,w59,w4,w48],[w0,w20,w2,w4,w52,w48],[w0,w20,w388,w2,w4,w48],[w466,w0,w1,w2,w4,w48],[w467,w0,w1,w2,w4,w48],[w0,w1,w2,w468,w4,w48],[w27,w0,w1,w261,w4,w48],[w469,w0,w1,w2,w4,w48],[w0,w1,w261,w2,w4,w335],[w0,w1,w2,w4,w470,w48],[w0,w1,w2,w4,w471,w48],[w472,w0,w1,w2,w4,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_28 : LevelN true s12_T 7 s12_d_7_28 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 284 [16411370265827802652,12962421536636002758,17285315060069954740,1025713385513160288,7383443687397450179,17019386863152210655,5422873555839894302,18334841140487801702,9575973527009250058,8783341884095045242,13848541398822557182,14260400121584711393,6806594639057806049,215628386706652747,17019555175689634578,35999621776343838,15191178323396126734,3018203911342993058,8837160943302469438,16167484954063792158,641223078190129311,9214476987819517246,16133500450825698913,16551014496678923872,6935090314481147999,1589214207639508414,6560335537997131750,496396972625102334,6910349618801617662,7876343740824020401,18328364071547460510,124428]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_29 : List (List Nat) := [[w0,w1,w473,w2,w4,w48],[w474,w0,w1,w2,w4,w335,w48],[w474,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w335,w475,w48],[w476,w0,w1,w2,w4,w335,w48],[w0,w1,w2,w477,w4,w48],[w0,w1,w2,w478,w4,w48],[w21,w0,w2,w64,w4,w48],[w0,w1,w2,w4,w479,w48],[w21,w0,w1,w2,w298,w48],[w480,w0,w1,w2,w4,w48],[w481,w0,w1,w2,w4,w48],[w482,w0,w1,w2,w4,w48],[w28,w0,w1,w2,w59,w4,w48],[w71,w28,w0,w1,w2,w4,w48],[w483,w0,w1,w2,w4,w48],[w0,w1,w38,w29,w4,w48],[w0,w1,w2,w484,w4,w48],[w0,w1,w2,w29,w59,w4,w48],[w71,w0,w1,w2,w29,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_29 : LevelN true s12_T 7 s12_d_7_29 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 345 [3676342561632567264,16523146182134882789,3702070928779137844,16169662449941080262,2173835636067845729,16155387351234669285,9105434241965174831,4468106079294599910,7148952301878849766,503962132927223038,7486048420042269411,16574388404438326844,16587010387860168783,5411917667384598799,16646400147685531118,9071945089842196783,11521538144725241086,16275528588178549440,2842019863055728129,2441798712964145230,1020035896979462990,3135602197734428193,7197324100555813858,2193257313733830752,2371250784544286754,15633374529269316702,13100445663846411815,1800878060690352357,13394424930308825058,3522395443685298149,11177407059574541879,1239864360581654590,16988952246268071554,16289103903992192641,15547340119692]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_30 : List (List Nat) := [[w137,w0,w1,w2,w4,w48],[w137,w1,w2,w4,w48],[w485,w0,w1,w2,w4,w48],[w0,w1,w337,w2,w486,w4,w48],[w487,w0,w1,w337,w2,w4,w48],[w0,w1,w337,w38,w2,w4,w48],[w7,w0,w1,w337,w2,w4,w48],[w0,w1,w337,w2,w59,w4],[w71,w0,w1,w337,w2,w4],[w259,w35,w0,w1,w2,w4,w48],[w35,w0,w1,w2,w295,w4,w48],[w0,w1,w2,w488,w4,w48],[w35,w0,w1,w261,w2,w59,w4,w48],[w0,w1,w489,w2,w4,w48],[w490,w0,w1,w2,w4,w48],[w491,w0,w1,w2,w4,w48],[w151,w35,w0,w1,w2,w59,w4,w48],[w60,w35,w0,w1,w2,w4,w48],[w35,w166,w0,w1,w2,w4,w48],[w0,w1,w261,w492,w4,w48],[w0,w1,w2,w493,w4,w48],[w0,w1,w2,w492,w59,w4,w48],[w83,w0,w1,w2,w492,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_30 : LevelN true s12_T 7 s12_d_7_30 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 435 [16509670551660277728,216220246032801290,177698945578511118,16874427809549453406,1215746890399068293,2162130387948604924,2441721628834269410,2187355230158943214,1010181319359869666,2176894526980764642,14684903775252029410,16302691060503436066,12817840479779430016,16722989280128795628,2895303187066347062,2531604529606960360,3371927676641928626,174197888503918171,16473721998326588958,1145527161425225136,2386380999234895392,12412976259639874356,17041095972637508638,16320582172344180782,287703915799310019,16275446927481251808,3525971217750434369,4892385245471748145,12836764042186333732,17429512546972470882,4478779110950118053,1036645413575095016,17861944653112205954,1019917782926615267,16389693875121946236,4260122450709570484,16509777873671874798,12819974502822719535,4675693119777157355,2175487310355641378,13970762650798261218,2670112460787950313,320933346927518]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_31 : List (List Nat) := [[w267,w0,w1,w261,w2,w4,w48],[w151,w267,w0,w1,w2,w4,w48],[w267,w0,w1,w2,w59,w48],[w83,w267,w0,w1,w2,w48],[w0,w1,w2,w268,w4,w48],[w0,w494,w1,w38,w2,w59,w4,w48],[w495,w0,w1,w2,w4,w48],[w0,w494,w1,w2,w4,w293],[w0,w1,w496,w2,w4,w48],[w0,w494,w497,w2,w4,w48],[w0,w1,w498,w2,w4,w48],[w7,w0,w494,w1,w2,w59,w4,w48],[w0,w494,w2,w64,w4,w48],[w499,w0,w494,w1,w2,w4,w48],[w0,w494,w387,w2,w4,w48],[w0,w494,w1,w300,w2,w4,w48],[w0,w494,w2,w4,w52,w48],[w0,w494,w415,w2,w4,w48],[w500,w0,w1,w2,w4,w48],[w501,w0,w1,w2,w4,w48],[w340,w0,w1,w38,w4,w48],[w0,w1,w38,w2,w187,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_31 : LevelN true s12_T 7 s12_d_7_31 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 354 [3528627633525055036,14277219186970518350,3525970186958500835,4767311686675931726,1024257417954609971,18325959622595104232,9232346998972429065,14708246552694222376,14548811443347724542,17705255318095967212,4910932260415435309,5418375439543705308,1300983810711505681,2586386561634729547,16311557562344579918,16699877443508539647,2659306197733183010,16334177488403697918,4495190445233675795,8301368445520318051,2864324830541526807,1024021568370441852,3885091884212036319,9293235432578355006,8961742089196829774,4481381671861904398,10367741865280798283,7223230521188151601,16370040263458623046,9504017983675383314,15123982560397486677,1008876559348880102,10367389919146321634,6558364831884713600,16022414384664994014,76532279470473185,12545516251888291809,6165224]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_32 : List (List Nat) := [[w0,w1,w2,w4,w502,w48],[w0,w1,w2,w4,w503,w48],[w37,w0,w1,w2,w187,w48],[w0,w1,w2,w504,w4,w48],[w505,w0,w1,w2,w4,w48],[w0,w1,w506,w2,w4,w48],[w186,w0,w1,w2,w187,w4,w48],[w186,w0,w1,w2,w4,w48],[w0,w1,w2,w187,w4,w507,w48],[w508,w0,w1,w2,w187,w4,w48],[w37,w0,w1,w509,w4,w48],[w0,w1,w510,w2,w4,w48],[w0,w1,w511,w2,w4,w48],[w238,w0,w2,w461,w4,w48],[w0,w1,w2,w4,w512,w48],[w238,w0,w1,w2,w4,w293],[w513,w0,w1,w2,w4,w48],[w238,w0,w497,w2,w4,w48],[w514,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_32 : LevelN true s12_T 7 s12_d_7_32 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 273 [14856722077478686688,16551540967814313442,12546152091655962129,1145515949676749226,7997406001967930896,6777918607572687584,720113106081112032,5037154858045928,9823088621167953377,13627318277261263589,12962979177338770661,6646769754104026082,5973397449148458398,9250358855517479326,1013841881689763336,16878948123624435261,16231220713462256912,5791595315891594681,2009176072035380757,2198566992566030846,6912112008211891681,1216673456811290128,16865978509331924478,16418402603723615762,17286142343986668729,16239458956222262816,16221438504011178143,13466165446141103653,18323826354172239844,517648]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_33 : List (List Nat) := [[w515,w0,w1,w2,w4,w48],[w178,w0,w1,w2,w59,w4,w48],[w83,w178,w0,w1,w2,w4,w48],[w516,w0,w1,w2,w4,w48],[w0,w1,w261,w381,w4,w48],[w0,w1,w2,w517,w4,w48],[w0,w1,w2,w381,w59,w4,w48],[w83,w0,w1,w2,w381,w4,w48],[w518,w0,w1,w2,w4,w48],[w0,w342,w1,w2,w519,w4,w48],[w520,w0,w342,w1,w2,w4,w48],[w0,w342,w1,w261,w2,w4,w48],[w151,w0,w342,w1,w2,w4,w48],[w0,w342,w1,w2,w59,w48],[w83,w0,w342,w1,w2,w48],[w0,w1,w2,w521,w4,w48],[w0,w522,w1,w2,w4,w48],[w523,w0,w1,w2,w4,w48],[w524,w0,w1,w2,w4,w48],[w499,w179,w0,w1,w2,w4,w48],[w179,w0,w1,w300,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_33 : LevelN true s12_T 7 s12_d_7_33 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 357 [2370334314251462624,8207818009017311294,2469069075743742798,16092816345379633125,89597217820521232,5900278797636342577,2175486010520440373,1020830447275983591,16654321204706832867,8804713086213554223,16550763709167501822,16653891962207634159,8278529376525496335,8301514147454215710,11245049427802927886,3679822920796988190,16662810542194178535,143677736625496092,648078690116640299,1011030897155587675,929745395656560219,17510556587078349800,11762968906131018285,5621586409226913767,16155328995099009047,16669250479806496379,16667317437837750303,16649253050319746175,22490849048658399,10294259371102693214,16574370835971764199,4774957146755432061,2181965100975283060,2408863825883620787,1432212932363424224,504554302]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_34 : List (List Nat) := [[w60,w179,w0,w1,w2,w4,w48],[w179,w180,w0,w1,w2,w4,w48],[w0,w1,w2,w525,w4,w48],[w0,w1,w2,w461,w59,w4,w48],[w71,w0,w1,w2,w461,w4,w48],[w0,w1,w2,w295,w4,w48],[w0,w1,w300,w2,w4,w48],[w259,w0,w1,w2,w59,w4],[w71,w259,w0,w1,w2,w4],[w0,w1,w38,w4,w152,w48],[w0,w1,w38,w177,w4,w48],[w526,w0,w1,w2,w4,w48],[w527,w0,w1,w2,w4,w48],[w0,w1,w528,w2,w4,w48],[w529,w0,w1,w2,w4,w293,w48],[w529,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w293,w530,w48],[w531,w0,w1,w2,w4,w293,w48],[w0,w1,w532,w2,w4,w48],[w0,w532,w497,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_34 : LevelN true s12_T 7 s12_d_7_34 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 410 [16212978334923903970,1400867060914155120,16379156761862369829,116567160849378848,4499789840818581024,16388215181584268322,16393962517794842563,4489178707978477748,9746920170358442769,4688847425470784590,1228920727586225684,5342077582055579161,16221476442209968398,18176073310805057827,11520601670355510910,2201100363004649728,16918303112084606945,12574102801739165232,143573336341958155,503852401368621448,13295153939853738468,503864852395273859,4472329989423123984,143559624935477736,215613337120027874,2450114487894679522,16311557518342062048,16191003764488817412,807039384317716673,802540142958687022,12835505495624027230,16334590898491409888,1648511051452571825,3810060896204218401,5412819750506831363,10253342724900119246,18312450493134025698,2515196498847787539,3349573105623744638,279819201901668322]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_35 : List (List Nat) := [[w533,w0,w497,w2,w4,w48],[w534,w0,w1,w2,w4,w48],[w149,w0,w1,w2,w59,w4,w48],[w71,w149,w0,w1,w2,w4,w48],[w535,w0,w1,w2,w4,w48],[w0,w1,w536,w2,w4,w48],[w0,w1,w412,w2,w59,w4,w48],[w71,w0,w1,w412,w2,w4,w48],[w156,w0,w1,w2,w4,w48],[w537,w0,w1,w2,w4,w48],[w0,w1,w2,w295,w538,w4,w48],[w539,w0,w1,w2,w295,w4,w48],[w0,w1,w2,w295,w59,w4],[w71,w0,w1,w2,w295,w4],[w60,w7,w0,w1,w2,w4,w48],[w7,w166,w0,w1,w2,w4,w48],[w0,w1,w2,w273,w4,w48],[w0,w1,w2,w64,w59,w4,w48],[w83,w0,w1,w2,w64,w4,w48],[w0,w2,w273,w64,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_35 : LevelN true s12_T 7 s12_d_7_35 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 456 [16286702993105886178,1217671735825038871,4676458460213153377,1217799335250388308,16611560260094701798,9808882238842971893,16213027381870232294,63367059149508193,16606817048217521760,16073600018277150231,7955026017332895281,16479205506540441091,3595199501826941599,3667687417148073502,4820559370049232483,9817355594540049934,4676440674566161126,7199207302573254158,16581703033053765646,3098509716314316977,16150724175202344990,143658963228032609,720118617477619243,17206882597182682336,16613298945922041574,16433070317437849137,11424196649890106981,4472549308195308262,832011581331357195,7511829438488142382,16586215266340400942,4472890843714707731,6994906363443679234,16730488774772792334,9288907228563906208,306494376652775043,823801589186903108,16433127358032044846,16581744643209367090,3385403327538982836,1145674514788384694,16267357972053945264,17431414633327911375,7233975784663401005]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_36 : List (List Nat) := [[w540,w0,w2,w64,w4,w48],[w0,w2,w64,w59,w4,w48],[w83,w0,w2,w64,w4,w48],[w541,w0,w2,w59,w4,w48],[w83,w541,w0,w2,w4,w48],[w499,w0,w1,w2,w59,w48],[w83,w499,w0,w1,w2,w48],[w0,w1,w261,w4,w152,w48],[w0,w1,w261,w416,w4,w48],[w542,w0,w1,w2,w4,w48],[w543,w0,w1,w2,w4,w48],[w0,w544,w1,w2,w4,w48],[w545,w0,w1,w2,w298,w4,w48],[w545,w0,w1,w2,w4,w48],[w0,w1,w2,w298,w4,w546,w48],[w547,w0,w1,w2,w298,w4,w48],[w0,w548,w1,w2,w4,w48],[w549,w0,w1,w2,w4,w48],[w150,w0,w1,w2,w59,w4,w48],[w83,w150,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_36 : LevelN true s12_T 7 s12_d_7_36 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 348 [4677499374775832550,18305828893599202915,16443717759252095768,16599760141498916401,7146770754739171261,800794459337068286,3450371654576824798,16724088693331426912,8061640021800710093,7530141611906018864,18305838290515145710,12914193096277117704,16590752021640787427,18304801384218158006,8061592875132119040,8070704879674457712,1584828363170541575,359807820526800459,6637748263980135400,8120193000403953758,16336215852807850096,16555760399714553347,2193365679291949753,9430687763282357771,7867356332782247432,14876531359963040542,13943117294815036136,8494281615453618913,459614683113971774,16236958858774844670,3413177808583701028,1015736736211394744,16361125414677000467,27785092107493380,10259815401473003111,73521096363]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_37 : List (List Nat) := [[w550,w0,w1,w2,w4,w48],[w0,w1,w551,w2,w4,w48],[w0,w1,w387,w2,w59,w4,w48],[w83,w0,w1,w387,w2,w4,w48],[w552,w0,w1,w2,w4,w48],[w0,w1,w300,w2,w553,w4,w48],[w554,w0,w1,w300,w2,w4,w48],[w0,w1,w300,w2,w59,w48],[w83,w0,w1,w300,w2,w48],[w60,w151,w0,w1,w2,w4,w48],[w151,w180,w0,w1,w2,w4,w48],[w60,w0,w1,w2,w59,w4,w48],[w0,w1,w371,w2,w59,w4,w48],[w0,w1,w2,w193,w59,w4,w48],[w195,w1,w2,w4,w413,w48],[w195,w0,w1,w2,w4,w52,w48],[w195,w0,w1,w2,w4,w152,w48],[w60,w0,w1,w87,w2,w59,w4,w48],[w0,w1,w87,w2,w59,w4,w48],[w318,w60,w0,w1,w2,w59,w4,w48],[w60,w0,w1,w2,w188,w59,w4,w48],[w0,w1,w2,w188,w59,w4,w48],[w356,w60,w0,w1,w2,w59,w4,w48],[w60,w555,w1,w2,w4,w48],[w60,w0,w1,w2,w59,w4,w52,w48],[w60,w0,w1,w2,w4,w52,w48],[w60,w189,w0,w1,w2,w4,w48],[w60,w0,w1,w2,w59,w4,w152,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_37 : LevelN true s12_T 7 s12_d_7_37 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 646 [16221966831503409633,9416996798491459083,16221552324219298078,2167133987175206471,1014215781103231266,3666244771479871795,1290775941475079345,16151281773589964862,5632804762280824337,18307245223339502353,1289353172523147273,16437594246859580542,1460539631583137297,16415081187529397246,4495032100484681807,809488429316521483,5696510520439542318,3341920916796804638,6980914922470384609,7197144598896969566,16523298349690803270,5828577239782961333,16510730325607713598,5310890965648430154,2442176965899904270,807052476452376114,16840053342985142852,9812835192949060674,16092179771720852326,5638190885416873762,8480282775074526293,1382856140465185326,3509679728694058820,16192238229268417280,6044708673704698913,17775501380882337316,5999891077591798573,11187256279400006798,5900311798933770468,17449040771160933406,13453675590871819053,3116685895186409904,3317801822885895947,12980536008064939601,2169856188105116420,1036129046026919435,795900613813560849,17677523495519194795,16365660897968255533,1045926607919963992,2586544906542227027,8134435730408903669,12746594669087904839,17430376133713833989,8299559364796147188,16741516085591991595,6355387344163377968,12818726810571578997,5984813189756727301,2371166726662607659,16193169524856844517,1216908901789928291,1]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_38 : List (List Nat) := [[w60,w0,w1,w2,w4,w152,w48],[w60,w153,w0,w1,w2,w4,w48],[w60,w0,w1,w87,w2,w4,w48],[w60,w0,w1,w2,w188,w4,w48],[w0,w556,w2,w59,w4,w48],[w276,w0,w2,w59,w4,w48],[w0,w1,w2,w557,w59,w4,w48],[w0,w279,w2,w4,w52,w48],[w280,w0,w279,w1,w2,w4,w48],[w182,w0,w1,w2,w59,w4,w52,w48],[w182,w0,w1,w2,w59,w4,w48],[w0,w1,w2,w59,w4,w52,w152,w48],[w280,w0,w1,w2,w59,w4,w52,w48],[w0,w1,w132,w2,w59,w4,w52,w48],[w133,w0,w1,w2,w59,w4,w52,w48],[w133,w0,w1,w2,w59,w4,w48],[w182,w0,w1,w2,w4,w48],[w0,w1,w2,w59,w4,w52,w48],[w0,w1,w2,w282,w59,w4,w48],[w122,w189,w0,w2,w4,w48],[w122,w0,w1,w286,w2,w4,w48],[w122,w0,w1,w2,w59,w4,w152,w48],[w122,w280,w0,w1,w2,w59,w4,w48],[w122,w280,w0,w1,w2,w4,w48],[w558,w1,w2,w59,w4,w48],[w137,w0,w1,w2,w59,w4,w48],[w137,w1,w2,w59,w4,w48],[w0,w1,w2,w228,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_38 : LevelN true s12_T 7 s12_d_7_38 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 765 [16155306802676779827,12733483609224175792,3665696485054076912,3315457617968542394,12817570214494024415,813744480935895264,3311040777138858014,857924796186567619,3106962448509518862,12876324745254492928,13054575285383640402,1359828707299210578,13065546526457277938,12699609863646347490,1020960366031210080,16071987021952519691,3665686086151090450,17285015928195691198,16361052879836667472,12963720576472645202,16514190631615090656,4821579366126333999,3329541184759213620,6809445927953310344,2198750594619880159,9359364230396068575,2183404891537531742,9287565091802067944,17672658494395007758,12762731036547576621,10328197488848476601,6579287030946020958,4986372578218542512,6071491506061642510,7796907368502346768,698151675947250772,16087215572188415067,17449676917579973186,11192921284679975981,13803358117450278942,2157368454833974777,17314938364827393812,6571928277567160259,17631327116281727728,1009621067499147082,5324705518319436517,4904520053577122789,6909997604429555611,1361305543721786176,16434831604237737627,2442212224952190640,5757012294065473394,2731515858096354608,13854446662453201381,16088232060449079782,4910128945789028162,4847118310308060445,7812635131071578372,5556936930499814436,15269104775335996446,6998149979784528356,4818655056811333142,14012708494273275097,2089198761077670374,2185621369036267019,5900312039411792305,2185148919352172382,3745573573143462579,3612423853719834672,12983308465900635406,3112521516957057759,3766492803188536296,3740349639133864707,3524135101079957582,223405250113102723,4702908228768969439,11186436469097169730,5656822302380344366,61072769763]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_39 : List (List Nat) := [[w1,w2,w559,w59,w4,w48],[w283,w1,w2,w59,w4,w48],[w0,w1,w2,w55,w59,w4,w48],[w0,w2,w55,w59,w4,w48],[w560,w0,w2,w59,w4,w48],[w0,w1,w286,w4,w152,w48],[w154,w0,w1,w2,w59,w4,w152,w48],[w154,w0,w1,w2,w59,w4,w48],[w0,w143,w1,w2,w59,w4,w152,w48],[w220,w0,w1,w2,w59,w4,w152,w48],[w220,w0,w1,w2,w59,w4,w48],[w154,w0,w1,w2,w4,w48],[w0,w1,w2,w59,w4,w152,w48],[w0,w1,w284,w2,w59,w4,w48],[w280,w153,w0,w1,w4,w48],[w156,w0,w1,w2,w59,w4,w48],[w0,w1,w93,w2,w59,w4,w48],[w561,w0,w1,w2,w4,w48],[w562,w0,w1,w2,w4,w48],[w563,w0,w1,w2,w4,w48],[w564,w0,w1,w2,w4,w48],[w565,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_39 : LevelN true s12_T 7 s12_d_7_39 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 526 [16298106006694572005,9633449247886749232,10007197260116869855,16357916120536114734,3351883474721309760,2612162611699036643,16190690688766981352,4505924954877735375,14980430523070841827,805635131347689649,5311138338745617150,1526140087468721123,3310955734994158472,12754390278146296739,12754473469341870521,4840795520114827488,16191039753071489067,12703252331097099760,4616249064938344928,5592331840611005616,12991112834379198640,4698114514298540357,2182139431015367684,2602500812050547217,5423460833118413279,1008578576398004292,3317748840509705203,2173832336106369248,6994283940977257216,16191606281419849227,16383634878134173314,16191640583515713811,1289318318427082314,5485177656239342929,4909561770379002884,1253705218079868849,215622017753484084,4791321911542638312,16190975154260587860,4912876557683067121,16191343016662839523,3311278158189563520,16082568871411795013,16725877412407227745,4901116023131083568,3761038243372682882,16326358144488434190,11952586538122002040,16158382090046100192,18303158704324820587,7929685616246290178,3449790782022635051,6908625254957867280,65159396327431697,16285858490066854606,1]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_40 : List (List Nat) := [[w566,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7_40 : LevelN true s12_T 7 s12_d_7_40 := levelStep_fast (nl := 509) (nx := s12_x_6) (decHints s12_P 10 [1800877869482651616,486]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((((s12_d_7_0 ++ s12_d_7_1) ++ s12_d_7_2) ++ s12_d_7_3) ++ s12_d_7_4) ++ s12_d_7_5) ++ s12_d_7_6) ++ s12_d_7_7) ++ s12_d_7_8) ++ s12_d_7_9) ++ s12_d_7_10) ++ s12_d_7_11) ++ s12_d_7_12) ++ s12_d_7_13) ++ s12_d_7_14) ++ s12_d_7_15) ++ s12_d_7_16) ++ s12_d_7_17) ++ s12_d_7_18) ++ s12_d_7_19) ++ s12_d_7_20) ++ s12_d_7_21) ++ s12_d_7_22) ++ s12_d_7_23) ++ s12_d_7_24) ++ s12_d_7_25) ++ s12_d_7_26) ++ s12_d_7_27) ++ s12_d_7_28) ++ s12_d_7_29) ++ s12_d_7_30) ++ s12_d_7_31) ++ s12_d_7_32) ++ s12_d_7_33) ++ s12_d_7_34) ++ s12_d_7_35) ++ s12_d_7_36) ++ s12_d_7_37) ++ s12_d_7_38) ++ s12_d_7_39) ++ s12_d_7_40)
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_7_0 s12_l_7_1) s12_l_7_2) s12_l_7_3) s12_l_7_4) s12_l_7_5) s12_l_7_6) s12_l_7_7) s12_l_7_8) s12_l_7_9) s12_l_7_10) s12_l_7_11) s12_l_7_12) s12_l_7_13) s12_l_7_14) s12_l_7_15) s12_l_7_16) s12_l_7_17) s12_l_7_18) s12_l_7_19) s12_l_7_20) s12_l_7_21) s12_l_7_22) s12_l_7_23) s12_l_7_24) s12_l_7_25) s12_l_7_26) s12_l_7_27) s12_l_7_28) s12_l_7_29) s12_l_7_30) s12_l_7_31) s12_l_7_32) s12_l_7_33) s12_l_7_34) s12_l_7_35) s12_l_7_36) s12_l_7_37) s12_l_7_38) s12_l_7_39) s12_l_7_40)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 887 = s12_d_7.length := rfl
def s12_d_8_0 : List (List Nat) := [[w0,w1,w2,w23,w4,w48],[w0,w1,w23,w4,w48],[w44,w0,w1,w4,w48],[w567,w0,w1,w2,w4,w48],[w568,w0,w1,w2,w4,w48],[w40,w41,w1,w2,w4,w48],[w40,w0,w1,w2,w4,w18,w48],[w7,w40,w0,w1,w2,w4,w48],[w40,w0,w1,w2,w4,w48,w569],[w151,w40,w0,w1,w2,w4,w48],[w40,w0,w1,w2,w59,w4,w48],[w40,w0,w1,w2,w4,w48,w147],[w71,w40,w0,w1,w2,w4,w48],[w83,w40,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_0 : LevelN true s12_T 8 s12_d_8_0 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 556 [12890356374879452649,4294528844507987937,2250457968111491387,4292195305697371069,11601008628260174606,503869907824394015,17559850760692543519,5906206276637899636,17735088427708231657,12698753529527021504,8865251001952524547,2486180378195407602,1000276865821902256,7745363465538124553,6562024051014858416,1945616007015105968,10944225283744374489,3413330364312673819,4286873945362092788,5827775625784337385,18303227023763173602,71502243190488835,8134227656474231778,265959729222669024,697495537757099278,16806182571540875022,339090348320023731,4896232029865424048,1041432380847596786,554189422308914944,4541596572735898894,281198990750993926,8569793116319344,5827722849191661061,17356921207994189545,5421933419357077575,16149366205781311502,7950950074413969855,16550993277429677599,16560003278906021875,3523357585024374448,6376947512556844517,12735024880928359166,2355624431917779952,16289093582987150322,2172159922935041650,8867065804024340977,17717926254044401890,8062099616159294034,16302593183666744848,8867160501972708976,8615640074881028327,1085903457590685301,7133111925649116796,8245662448054472679,2787977156932817447,3326205330424997134,3414258834324028965,2591225860207644194,521897691641327586]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_1 : List (List Nat) := [[w0,w1,w307,w2,w4,w48],[w0,w1,w309,w2,w4,w48],[w0,w1,w312,w2,w59,w4,w48],[w0,w1,w312,w2,w4,w48,w147],[w71,w0,w1,w312,w2,w4,w48],[w83,w0,w1,w312,w2,w4,w48],[w315,w0,w1,w2,w4,w48],[w570,w0,w1,w2,w4,w48],[w571,w0,w1,w2,w4,w48],[w39,w0,w1,w2,w4,w18,w48],[w7,w39,w0,w1,w2,w4,w48],[w39,w0,w1,w2,w4,w48,w569],[w151,w39,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_1 : LevelN true s12_T 8 s12_d_8_1 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 434 [10274929229104872987,7387018824235774456,16266525938000299497,7725557313773146607,5697497678147078129,859714604362622271,6809398604133954414,2186135544310986814,1144116304943617011,7007568095286005264,9087954693926478430,16247595564262789343,5625244690771076688,5828075244748746357,16670040949210042593,1015665168431845615,14850534979824443755,1019236449995710994,720054421555187301,12891242736764462566,12258207176964902438,17359805559957528281,3359789838565960200,17446806374633307675,4264523681879371569,17359823016412156138,12691847917899737628,11651298918121102085,1055725684165065518,6558842770507342543,11953378059646891824,2368982329698832608,16315981700297269250,5827837002667670772,16181503695146471648,5408382111288713328,1512728989478354958,16645436086885171945,16163666044195496105,16651482271227736639,1010229127761946914,6849414303742299653,5404402342064394242,14947904442788282443,3536756]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_2 : List (List Nat) := [[w39,w0,w1,w2,w59,w4,w48],[w39,w0,w1,w2,w4,w48,w147],[w71,w39,w0,w1,w2,w4,w48],[w83,w39,w0,w1,w2,w4,w48],[w0,w321,w1,w2,w4,w48],[w0,w323,w1,w2,w4,w48],[w325,w0,w1,w2,w59,w4,w48],[w325,w0,w1,w2,w4,w48,w147],[w71,w325,w0,w1,w2,w4,w48],[w83,w325,w0,w1,w2,w4,w48],[w0,w1,w49,w2,w4,w48],[w0,w49,w2,w4,w48],[w45,w0,w2,w4,w48],[w572,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_2 : LevelN true s12_T 8 s12_d_8_2 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 505 [3595422749160062551,12746738243183001178,17392872602612207190,795741027355744808,1041685524026369028,2445703185571934946,3030400342039623906,207890028448064782,5829807355912775458,17503049631589159143,9112320885289183155,7714235215188528753,16317225844983570407,16330301085867631264,7269463881576218655,2860034497327591650,1978173382758634494,13293269369370513662,9122007728794578727,1224445988237487912,10310625669558515177,17371948607961176852,8716311969062081490,1033207665896144395,6165201276582436440,18305802044242266974,1360665558906692864,14047539139032179214,5828074693212377314,1540193783158468834,7346745746353186126,5972070128143983074,8434705200576262369,7741153290848633342,16679976306443673963,1578234584240739058,16332568903490278062,6333752116998186672,7341484091866244834,10944223725920323070,16262674078294268430,13448225377439824544,12748205080425701809,16837405459769921190,10348497363380724469,6893550507873599132,18392670048531353513,16790261754295471876,10421325199811012853,11459665784345743454,18343953890169355105,9793364019913320452,1670]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_3 : List (List Nat) := [[w573,w0,w1,w2,w4,w48],[w41,w0,w1,w2,w4,w34,w48],[w35,w41,w0,w1,w2,w4,w48],[w41,w0,w1,w2,w4,w48,w375],[w179,w41,w0,w1,w2,w4,w48],[w41,w0,w1,w2,w59,w4,w48],[w41,w0,w1,w2,w4,w48,w147],[w71,w41,w0,w1,w2,w4,w48],[w83,w41,w0,w1,w2,w4,w48],[w0,w1,w2,w6,w4,w48],[w0,w1,w2,w349,w4,w48],[w0,w1,w2,w11,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_3 : LevelN true s12_T 8 s12_d_8_3 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 534 [17320445087263819241,18343625213558042905,4028752522854288134,688600912714662673,1036565748489521678,13033617365078664704,11412490128934702305,6849422176467971887,17295759603883707916,2661873742864113877,63629130588726752,1144014751758244622,2963122536365351345,76562161880245728,1011355027669351952,1967514068759481551,17645555102919417870,135498186011894089,16186183480457093264,485842092030827408,7934117551377637134,2194097835828317787,17371315384142086112,16194451554057630041,18401494819665776465,7714115417815255913,3522016878916013579,18227564126768738059,5782452943002137936,16577217930254831377,2193041319438716434,16255146431690766578,7701400615788615600,207538184458757423,1814406280946651110,10439760711749000974,63558429064663777,10583984750788169953,2166318857573174033,16243091946816146935,7381540395264958848,17358727157486852383,3344220032516681229,7281863262505741929,2192074152899644334,3523639609904990706,1557982827912766454,9241361279709027046,9363228986995059103,16263607520606744799,3941100417898680815,17356650112244117867,17316306153529798933,18328490193434148621,17574622389889534731,1006623077026471693,1005180499614885167,16288980368733889887,6688274]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_4 : List (List Nat) := [[w0,w1,w2,w11,w4,w48,w147],[w71,w0,w1,w2,w11,w4,w48],[w83,w0,w1,w2,w11,w4,w48],[w574,w0,w1,w2,w4,w48],[w575,w0,w1,w2,w4,w48],[w185,w0,w1,w2,w4,w34,w48],[w185,w35,w0,w1,w2,w4,w48],[w185,w0,w1,w2,w4,w48,w375],[w185,w179,w0,w1,w2,w4,w48],[w185,w0,w1,w2,w59,w4,w48],[w185,w0,w1,w2,w4,w48,w147],[w71,w185,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_4 : LevelN true s12_T 8 s12_d_8_4 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 480 [16308913858862415846,1648945620195348703,8867047866698358654,4604664691273388257,16235724394167229968,16648679813952769520,17501387335224135743,16290168665844838157,5828309801165021215,8063223317480206562,16590994923508203040,1576958120180983474,4274166434616808368,1004553094989855022,5405639407035214335,1025575726032117392,1025531255184221114,5405443888103031263,221017131579540656,724526545849673454,12754165559123118350,18007145366445490913,10439523019484696605,12746011618069164256,5757201237232582885,16149941184139157584,16080840645603864799,4295888691557049345,6908681122832486624,3320196227066248721,1011800169490815903,13096151679281860105,18328258982809284613,16153936928562873862,500213603660533951,16192726605390471345,12950384261810830132,12902262536888091360,11537641977536819424,13843490613157888479,6530050481985549648,16577217930255507217,16582800174190300690,1707112271143730715,5628938641632794894,1145606321993768553,10439760849003757072,1013466131381457121,16216074205819252245,12745613423663964532,16231006001171660310,366]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_5 : List (List Nat) := [[w83,w185,w0,w1,w2,w4,w48],[w0,w359,w1,w2,w4,w48],[w0,w361,w1,w2,w4,w48],[w365,w0,w1,w2,w59,w4,w48],[w365,w0,w1,w2,w4,w48,w147],[w71,w365,w0,w1,w2,w4,w48],[w83,w365,w0,w1,w2,w4,w48],[w31,w0,w1,w190,w2,w4,w48],[w0,w1,w190,w2,w4,w48],[w570,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w191,w4,w48],[w0,w1,w2,w191,w4,w48],[w574,w31,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_5 : LevelN true s12_T 8 s12_d_8_5 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 472 [1038377033461575910,6970136608440378939,1036881698195661342,16577872347705370235,134977048438250266,1954581888420576047,16859244025382169006,17302252930913526194,11376569820769892017,16516126858213258110,13191570391752302778,16531322658409624544,1653698850267981184,793476104993159653,16631266625439457758,16216935668850239155,16072824862589116757,503875529613387793,16241828664007103713,11609700264979795491,3347632565985456353,3323066451816772207,8876065586021493611,16694309349998064359,788378777159904793,3325114636569063650,11415185072682050415,7918047680288318075,4492941078072009086,17286533841666111974,2161136482119982624,792101089011885570,4255524784431018730,1054161032209084650,2459492088432470651,2697390254400414175,2371235237198989342,65331942252226690,1368575876257800718,16806138647444325894,2665607264213315366,2648369958696796134,4274075353966700926,16793424932237093422,13268131423024571313,16098435585664332003,12992650916239665697,7353966211396690146,10643384767330051720,147209662727514190,9331778]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_6 : List (List Nat) := [[w195,w31,w0,w1,w2,w4,w48],[w195,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w4,w48,w372],[w368,w31,w0,w1,w2,w4,w48],[w197,w31,w0,w1,w2,w4,w48],[w197,w0,w1,w2,w4,w48],[w31,w109,w0,w1,w2,w4,w48],[w116,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w24,w4,w48],[w35,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w4,w48,w375],[w179,w31,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_6 : LevelN true s12_T 8 s12_d_8_6 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 668 [1021003134102122728,2157479449451110879,9867982654050199778,16740129079523420962,17636696339660679920,3127454319889875741,2514174219935475838,2530456453020795940,17666392047384993483,7142138591621829405,12824122537448551227,6349524749527246579,5815720474217624875,3183063400365698092,11395035372339350584,2471996821744175590,16334731659267941407,16072832116137835218,16365501500709059889,3108196685728735464,4247150020147654446,2158563762957586664,16439315198554024708,143597201109950066,16313994561903037670,10259551666090931393,3038281746745545323,8873544148972169509,16581737978502129586,2468499588844216117,3802378262973521394,13998346472173912806,16337600270312938996,10800112267419764656,16082885022895188878,3125096689524977985,13772534884423086622,1021078164102617825,17372547287949614619,3116012015234368138,16336219607591168941,12817925103340448545,14010219666029523682,16264436400993345012,17127722412747284122,148218435458196816,4746692980897999163,14131717470780301867,5454588073418244575,2160013829413401275,16617750305116434404,13596115605969363377,2159478093719180257,4955175509509910309,2328327686495290959,3326051435302508274,9345781383140221576,16323334817957601294,441931711697842255,1576735832897872390,16090383885768138241,13209584700217411153,5899517717036325345,12545844331488142536,7124978427510869068,5513220447168048716,16315217787830817247,2318036452094148608,343618144418367354,2883999547973033734,5035514549795718174,3611450682356392027,12847728422534553115,11105099479786049]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_7 : List (List Nat) := [[w7,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w4,w48,w569],[w151,w31,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w59,w4,w48],[w71,w31,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w576,w48],[w0,w1,w2,w4,w576],[w577,w0,w1,w2,w4],[w31,w0,w1,w2,w4,w48],[w0,w1,w578,w2,w4,w48],[w0,w1,w2,w579,w4,w48],[w0,w1,w2,w4,w100,w48],[w32,w109,w0,w1,w2,w4,w48],[w116,w32,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_7 : LevelN true s12_T 8 s12_d_8_7 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 614 [9685138629409669097,613305972785962600,9682994760468719118,4908965791485394536,8583306121288649702,16487308029065480425,16815770990781877286,17502327556578635791,14429054457981954554,7400753591777369588,7089192896493518862,2159169308986522400,7358301387867683142,1289859142183314672,7052719804853788264,3899575368897063243,1490803951092287977,1232853340367677697,5829947229622247084,1045029626480292072,16739413282310383789,16304189481014507441,5729344639495315041,6318469966386105989,3168427757967880139,16107198989276014632,14179138585177262433,14116619253701155828,10513844112087159012,7052371529218858633,9659803107361689226,16731468486158478126,2166487203749881968,1288684931018550860,4692272021462247486,3344800649239531074,16799268953760654536,10425799808951693359,215640474522643294,5525222853741071979,7740384365225570846,12673606430849887771,3322282595531304608,11880971812039731626,2192033089149755871,12731650988453507163,12819138097083093219,12948668470374976260,12746239598443318931,12817440137112402695,6170491619094901222,6126898759486283251,16092802288578556383,7725298188463481457,3508501693012611870,16342972280173085499,4479864655588391699,3133117631228882459,3322317508649546526,13002418979650848233,16335375182929500129,4493534888495538608,7719422377913360171,13180001914791345707,12890060669170088130,16094786921314554593,16337253924243353713,68772603552178]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_8 : List (List Nat) := [[w32,w0,w1,w2,w24,w4,w48],[w32,w0,w1,w2,w4,w48,w375],[w32,w179,w0,w1,w2,w4,w48],[w32,w0,w1,w2,w4,w48,w569],[w32,w151,w0,w1,w2,w4,w48],[w0,w395,w1,w2,w4,w48],[w14,w0,w1,w2,w59,w4,w48],[w71,w14,w0,w1,w2,w4,w48],[w109,w0,w1,w396,w2,w4,w48],[w0,w1,w396,w2,w4,w48],[w571,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w210,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_8 : LevelN true s12_T 8 s12_d_8_8 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 545 [10656003448511774130,12267483496816106254,15814141560844402395,13731881941670279998,12821104827311878623,13770630242393549281,8205381342369931701,17319836970205519355,78498201671228390,16556044592772997406,16345217774575272660,6655385781877465522,3340653742615518235,2158845807447540191,17132504482986220568,14027075513747627889,17132785599342830013,13900095113735638528,2157703066867866429,6349495346319334216,15897173828902643440,17132170567259921182,8617028890072151473,3340947842387112416,7968699387005980252,6663108590119231069,16555846246889482542,6671455885426433522,15196774077266943294,12114103686736535781,1057390188709472961,10642195098100871392,425936239847189614,16555811050264583938,14405078609865075392,10792248587087819242,15230770487210666697,16842929459711566538,3231365654040928053,9504138416451282206,2158102008533674157,9605771743680390600,4497739839754506213,1707112413140177896,9187870105439966478,9575090915504349582,13699248437081911598,12805113811870744184,1193981040103106417,1290019601179074318,1014033254654207774,12817588815218598188,12225740385848176609,12748082088170371854,17429213138017521318,16653843656575375645,3995598262305782768,1043250120804743027,3995591063338279707,14877046537540730483,9880318408588857577,18334488203985023201,8268857032320934147,130922176398]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_9 : List (List Nat) := [[w0,w1,w2,w210,w4,w48],[w575,w109,w0,w1,w2,w4,w48],[w195,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w4,w399,w48],[w397,w109,w0,w1,w2,w4,w48],[w214,w109,w0,w1,w2,w4,w48],[w214,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w24,w4,w48],[w109,w0,w1,w2,w4,w34,w48],[w35,w109,w0,w1,w2,w4,w48],[w179,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w4,w18,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_9 : LevelN true s12_T 8 s12_d_8_9 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 671 [13044973442338558439,10800671937178084067,12746238705090116382,17374203325747094454,10084319025705380125,3536226075221757483,5625242423490321939,11520545470136052027,1022617160453746800,2157473508912671595,3648442425259469594,12912174032919585038,1023740068295995874,16081247108614099423,5645384733065135009,5860486995656277547,13452566777630272427,8320996203439988218,5632941134235230622,1026505305501671287,12889748404428468524,13376217744910659127,1023740070997127394,16072838962808070623,3105546342776389473,14271407567858971150,16595250750652421346,3666513774647586359,2298874494807369230,16679976312914529808,2158000345840119323,2207290956216002506,12777083207591895519,12770828748372735255,12788839252929513747,2243319838327863575,8120517062460301100,9422305707021839473,2157999453206708705,4475357646140914475,3725003826670891241,3506634342903624159,16103497837976687018,15842007614672532641,17920350539293072881,2167886992110099229,1013786806541299227,14636131105399280103,16941961448683074240,873121092179309023,13969933076343669215,7052749570835311987,16340398512270664390,17496169773138914326,1976321690131262493,3342206575106075806,3172634737956283073,8868362716966679438,548346201907593264,3201526811157799585,16941962063984463916,1075289517394552080,16094582901757926939,13844031961861096865,3188016007980638654,537529392146815788,13970016356406182367,2195433861322513198,16659790509500495667,1040577865490556841,3463287148326909747,2453966428511987486,17492946514481390048,945178409408723997,3193863841738956777,3188143989481135918,2158172190822025516,53305153741101]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_10 : List (List Nat) := [[w7,w109,w0,w1,w2,w4,w48],[w151,w109,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w59,w4,w48],[w109,w0,w1,w2,w59,w4],[w71,w109,w0,w1,w2,w4],[w83,w109,w0,w1,w2,w4,w48],[w0,w1,w2,w580,w4,w48],[w109,w0,w1,w2,w4,w48],[w0,w1,w581,w2,w4,w48],[w0,w1,w2,w582,w4,w48],[w0,w1,w2,w221,w4,w48],[w116,w0,w1,w2,w24,w4,w48],[w116,w0,w1,w2,w4,w34,w48],[w116,w35,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_10 : LevelN true s12_T 8 s12_d_8_10 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 730 [1158500285247894272,2159169588794975803,9015626257284331869,63347453258833392,16162094215482187283,2191117895628049169,7371053452490697089,4508880310749959344,15122825440243798495,1383040428059650410,3882440502736196401,1216885128435928579,1288881645171905329,10511135667104310206,1026136677312433717,7714165945011331851,16105403792951751141,4121090741416907185,16513604098081944363,16362998143930066864,17492760726899334640,16077342590934174749,15122854641545592017,12818107532081565240,5996857308577740007,7740442221949296115,12882724713984775859,16571590758337833782,2161114153344950449,5964308475815256045,5828184930523028981,16275795481222458451,13389728547959681201,16696386962530890471,16077307403837352954,12618543989523224481,3202466987040517144,15122854641739620140,16405826066718122698,1025028370076678545,3882629605882739743,4013616285168558350,16072839156758339342,16081253532674440849,2157837989085848241,6787740537058366012,12700125802119527291,16342106601062252263,13238243212060729105,12819420195904723681,12892202761954832353,2157481760880394673,6579225855374977646,16406806859358078384,12703252371614683280,16085618917924312295,16695094192453695457,2158731480657501784,16108345279053963150,13086930505800832369,10113542537728619856,4304911251276281996,16697250153609300747,1993611523053523007,16984175059552758078,16275954206381947555,11393527527607692221,16275989390888079035,12817629485045886623,8133812205039514337,212195982202759454,13038447624954437516,13175033024999192299,7885394367790606049,13182563378512432174,14468343432102309857,3354076602047185336,17787222647799017951,2157856356381331229,2169587656972747423,12745203353275575020,16264973315791046069,13960017410509446649,17428663315915147464,17054598933399884036,14114757260032744222,3381079781203359944,8301441503]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_11 : List (List Nat) := [[w116,w0,w1,w2,w4,w18,w48],[w116,w7,w0,w1,w2,w4,w48],[w116,w0,w1,w2,w59,w4],[w425,w0,w1,w2,w4,w48],[w426,w0,w1,w2,w59,w4,w48],[w83,w426,w0,w1,w2,w4,w48],[w583,w0,w1,w2,w4,w48],[w584,w0,w1,w2,w4,w48],[w0,w42,w1,w2,w59,w4,w48],[w0,w42,w1,w2,w4,w48,w147],[w71,w0,w42,w1,w2,w4,w48],[w83,w0,w42,w1,w2,w4,w48],[w22,w0,w1,w2,w24,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_11 : LevelN true s12_T 8 s12_d_8_11 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 523 [10114682487312651217,16108317374766005614,16775893079422836465,14208333358542167698,14116847754314380008,17570205453551179976,3311903829611319341,18203480678051333664,12753084276655841294,16829020409717079699,356311049565046024,14621322101895784645,10515835200514986479,4624633609281375246,17863451778561548028,16535826453350797357,16071952202917339313,6164314750054348546,17690189866791727583,855435408581169197,10091353101412467423,11376568642918604684,2171895150732302478,3171342862445772315,4098481154372591400,6248377124444693867,16549586116675500062,18326130204688441149,3349321466643352322,2787976942184452578,3387515259021305102,7745744828745901710,71533276513039074,642288629823495715,1359849251422606047,9122007716559658529,1359812114501019688,1950642337972513552,1584795452298563326,810979929920327179,1033207662141895486,3317839218985340504,1014121416370470373,12745562847948398562,7072079539079548439,1359891826678293102,1014908678580344422,16668070139531825887,1635335602817027608,3089854666855315470,1020086064823766561,18313182448710640235,7953958435592726027,143582606250632674,16072799173466136048,16798044945256416433,2169343755422917557,1983587081296691679,17158135007608430350,18150829075202792987,16481506535542591789,13552139481203682800,3314107128287720628,2285553]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_12 : List (List Nat) := [[w22,w0,w1,w2,w4,w48],[w22,w1,w2,w24,w4,w48],[w22,w1,w2,w4,w48],[w247,w1,w2,w24,w4,w48],[w247,w1,w2,w4,w48],[w0,w20,w2,w24,w4,w48],[w35,w0,w2,w24,w4,w48],[w0,w2,w24,w4,w48,w375],[w238,w0,w2,w24,w4,w48],[w0,w1,w2,w26,w24,w4,w48],[w0,w1,w2,w26,w4,w48],[w25,w0,w1,w2,w24,w4,w48],[w402,w0,w1,w2,w4,w48],[w0,w1,w2,w99,w24,w4,w48],[w0,w1,w2,w99,w4,w48],[w101,w0,w1,w2,w24,w4,w48],[w376,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_12 : LevelN true s12_T 8 s12_d_8_12 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 867 [2157987152588810827,12764009513782522036,16071010297302425074,17415904546732573218,2157472387926203306,11232469922469518235,2512799882216136542,12818293005075230197,17330464826806104801,16409428888833266221,2512831206213488291,1025644435047955116,4319565505238016735,1382028613753429774,12984686086569734879,4252228939351363489,16096760024296004379,3312734936467633970,13410526917681143715,13376176996107295633,18244890487405755283,16790595884837495597,11664801231147888043,12773017157708421934,4818585773482569955,16085515658098434995,3312189578180162882,10677460672825924484,13565650992551838431,12806528818125601505,13482468981941218801,5412284259838475803,11596123344807611164,5971667908717134559,1016407082123787697,13522651250606904810,12627708182508077290,2157710969602300683,12707757028557069071,12921635672337672709,1945584729516748285,1055215997726421994,13396681536649109019,13065751204361577707,5971698045281220331,1949701800654465974,12775336523816165198,12201060254537948692,13899147358679760571,16115337350602678092,2512913015612771154,15781761181915295405,13402746704507903472,18008236726832243427,16409574624773989421,14208280740406079567,18325955829246546655,7124464459089376557,7124495192532389536,13973758573253709234,3310640279821713889,15842398783446114118,2030874881325915932,12311675531025431068,13369723486309563048,15797285562726855603,16105404095085527992,3312318891357501026,10212583817238208390,15784554765031235547,13104118813777748703,1057610200333607857,12565851165226110683,11614214033224295982,2607014787193908730,16302782104999948770,17647969608183047088,16879169994803025197,12251811824042126833,11033434179360710619,3360656049709117930,12083408202782150203,12718693244883623694,3316041165978066701,3363547749699270122,17686444135667142268,464679500676614941,3363945790712241934,16069496439506336316,13402865390579551089,3311248243070771939,3450797339750951668,13570154330185591728,8277488415112297912,16072960466641397945,12046550568753082210,16124907537097781983,12817017935979859314,14948256297197487045,3732483394795926467,18060905908464237499,4369558855977863213,4268167430464580154,12915052951345806267,16097604440776487859,3310852572158800258,18139290398348077624,16121494688220010541,13505797541457540738,1061682993497124346,12745519689119597279,229114863672783075,8381725865435337450,3310403279121184447,3313210824697833989,12746225377803647766,16985751367032153067,16116181783591591585,17359805491239103362,16149529494337275949,3317939274567935217,4304231086181561834]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_13 : List (List Nat) := [[w0,w1,w2,w24,w59,w4,w48],[w0,w1,w2,w24,w4,w48,w147],[w71,w0,w1,w2,w24,w4,w48],[w83,w0,w1,w2,w24,w4,w48],[w0,w1,w2,w24,w4,w48],[w0,w1,w2,w585,w4,w48],[w0,w1,w2,w586,w4,w48],[w33,w35,w0,w2,w4,w48],[w33,w0,w2,w4,w48,w375],[w33,w0,w1,w2,w59,w4,w48],[w33,w0,w1,w2,w4,w48,w147],[w71,w33,w0,w1,w2,w4,w48],[w83,w33,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_13 : LevelN true s12_T 8 s12_d_8_13 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 783 [5814346190859602773,17380199318589084383,4818664142948127533,9430350251573915125,2158872751659036157,6192976958234681100,16115099022885456654,4630176036772228994,13498223626129855199,795900851667227678,11221768553747035140,16115117714187824628,17551336065773904274,17881029899251370285,13668832646398715437,16085576798991939654,8915887210392958082,15784759553898232628,16078151996332384987,3310764610540142098,7218692006116795107,10583229030543803103,15793580876748745653,211020185905052478,17129755724198324955,13155823128185592578,15829502254915333627,12695290072086264795,16983125577809391851,13371727925626190674,16111959667549840363,1061645744323934866,1359929956323783031,17522929124989087231,3312189576787915895,12759473858115474612,5971565167049669563,1041435098569707074,4750655775038094769,13079262265430899640,1070450357487647467,5903579891193647839,4529378839743093531,16802364592041679786,16582924717218803419,17735983482992223776,10592380700229321517,17429709209594945314,3342275715766828061,16577239719607418587,15795863310815706034,12958876987060609759,12387638128700010987,2169378974154812141,15433262955887702762,16895304514828701243,15833455318965856176,9982549299006733851,16408218410379912114,16080023833768288129,13533615817262006434,4285510266497260257,4283832933583397783,7725564491646319415,12804709236522757623,13164631106989469169,13627908248073472737,409865342980664272,164994854733869147,13626693718833343022,13660228014196194843,16117913488283852654,8803964025969728402,16531322660842320869,1224507755710178688,6458970600172021003,815410834017804174,836432627549051659,3323911179902622498,15374859093635113191,1220443244583855851,3144321016584369634,2572121509326938398,11736228809633054322,16670328373217398396,8615683763264543698,8650982436399472245,4500401007090536702,16308140573095346721,2670114170239331824,11244966199871856558,10245050208553701902,15411986908467826365,521900543479521515]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_14 : List (List Nat) := [[w0,w1,w587,w2,w4,w48],[w0,w1,w588,w2,w4,w48],[w457,w0,w1,w2,w59,w4,w48],[w457,w0,w1,w2,w4,w48,w147],[w71,w457,w0,w1,w2,w4,w48],[w83,w457,w0,w1,w2,w4,w48],[w0,w1,w2,w260,w4,w48],[w35,w0,w1,w2,w4,w48],[w460,w0,w1,w2,w4,w48],[w0,w20,w1,w38,w2,w4,w48],[w7,w0,w20,w1,w2,w4,w48],[w0,w20,w1,w261,w2,w4,w48],[w0,w20,w1,w2,w4,w48,w569]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_14 : LevelN true s12_T 8 s12_d_8_14 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 538 [4511099854226755561,9865597578772114088,12889134700600206047,5983312027417241952,4200632161489539498,12824613412178403754,1413726878961855286,17789424767602658097,16083445756674911021,828909406692360098,5836630701734853390,1248029279015687435,6980911891041094468,8867052608324819870,16132258000904753377,18329701151900100128,17357315934169325824,10239230722718128941,3321038446852902416,1635899285861085465,17154743243334621198,16607918563542851862,5912939949850519216,7474821836943964902,12759311692836266766,3311186001047699055,17502036754791545739,3310396110064571949,13487704398348827563,3361622376909561819,1075250495243741755,13451092866203594226,6565803152519373537,13228160738573092272,3312149983940524851,15923371420338468843,14041998750176698332,9331437275938944881,3322546894672847583,1434464773632553416,3312574448437948648,14116165665269008444,16072932685246481132,12891604631920805058,16762653522144060598,5973098854372756304,14041957880360873547,16760461039196169398,6794537854273109955,13972451152057643752,4331473478394937315,14533924259839745070,1025713385513530337,4331491070581007299,4484475158964083790,2021636299651431964,8618814315907049278,12747255019485521078,5452783761491299959,12963333343613443422,3349485012929901748,236743538]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_15 : List (List Nat) := [[w472,w0,w20,w1,w2,w4,w48],[w151,w0,w20,w1,w2,w4,w48],[w0,w20,w1,w2,w59,w4,w48],[w71,w0,w20,w1,w2,w4,w48],[w334,w0,w1,w2,w4,w48],[w27,w0,w1,w2,w4,w48],[w0,w1,w261,w2,w4,w34,w48],[w0,w1,w2,w4,w34,w48,w569],[w472,w0,w1,w2,w4,w34,w48],[w151,w0,w1,w2,w4,w34,w48],[w0,w1,w2,w4,w335,w48],[w0,w1,w2,w589,w4,w48],[w0,w1,w2,w4,w590,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_15 : LevelN true s12_T 8 s12_d_8_15 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 527 [16267256718192786972,14208432150321984848,16267283223827391457,16606775258681554802,6405441277350657648,12948100436654493259,14432645565928657124,10584782596747866337,16479531177047535840,9206166320099420869,1034617210678434503,5659392942457218315,17677124276276525947,16537449689153606957,9351807151915740804,3312249928833264446,6189984957665961980,5829805160597942503,12747248422875951847,16073345364582469236,3348339798704028850,9432548823906042591,12891192087160153902,16265035584664831457,554707671939150517,1996769060943221471,16264400268277017438,5828697947107241581,1054092674281180731,1025548641215867728,12947850368276288223,7490013292021096035,337852703518614454,12818288881719524971,1949596436817883622,10801494871020778726,7867208997150302438,7337172270807146598,16608481524901275350,16559964392940862225,16559982388563344899,15051185183112160988,15413015563762402278,7625402739259515110,16551826425299496454,15767910906474188911,4251466956776801766,16550741630898957996,16184494770687901190,1009754836121289652,5837192191954276353,15194957453179690603,15387706957772959228,5901609258860879350,16625783125475416741,11516512645615057201,3312070798421734323,7718041782078616493,5650660989451587099,4253562865046445883,10601028353733107307,16623691617609020343,13]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_16 : List (List Nat) := [[w21,w0,w1,w261,w2,w4,w48],[w21,w0,w1,w2,w4,w48,w569],[w472,w21,w0,w1,w2,w4,w48],[w21,w151,w0,w1,w2,w4,w48],[w35,w28,w0,w1,w2,w4,w48],[w28,w0,w1,w2,w4,w48],[w35,w0,w1,w2,w29,w4,w48],[w0,w1,w2,w29,w4,w48],[w35,w0,w591,w1,w2,w4,w48],[w189,w0,w1,w2,w4,w48],[w35,w0,w1,w2,w4,w48,w592],[w35,w0,w1,w337,w2,w4,w48],[w0,w1,w337,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_16 : LevelN true s12_T 8 s12_d_8_16 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 529 [16411370059432652348,720121903846418832,5653933140962631530,5426381147328526310,64692958290313982,1145952997331590523,5425498827121800657,6714432612216460007,16599755789213885966,16685379290875881104,9106814324779224684,5435332329262990567,13853042439218965518,13857546036132385258,5452743137112777450,16263318620332541886,928304619222900227,17789990394403480126,2163665701806714653,12698753495167836898,8866111980589660419,17501463174855985074,2158879765764643797,6558842093948509119,12385635845402406384,2306441151635382350,1945812728487217918,13093620247647599586,16081856663651725317,13555256407810620130,13045272509967965682,16085484175265800931,4292180797301177314,4253562865247772430,4295922646499844831,153124727720642026,3351153120008535584,3450507379100092130,17431913664534945280,16878152889491521069,15793555096490453648,1062903233646559722,3700554841786280494,16332905114805464300,10368090282538454691,16310682066767194784,1056015919226872322,4512855379132197410,2368894495633756130,409927682458378843,2246718226016631010,2535001031690047314,3038287787488256748,4264677920328559150,12860914019970446258,16078500678400088871,2806550931916469746,670228460]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_17 : List (List Nat) := [[w35,w0,w1,w38,w2,w4,w48],[w7,w35,w0,w1,w2,w4,w48],[w35,w0,w1,w261,w2,w4,w48],[w35,w0,w1,w2,w4,w48,w569],[w472,w35,w0,w1,w2,w4,w48],[w151,w35,w0,w1,w2,w4,w48],[w35,w0,w1,w2,w59,w4,w48],[w71,w35,w0,w1,w2,w4,w48],[w0,w1,w2,w492,w4,w48],[w267,w0,w1,w2,w4,w48],[w179,w0,w1,w2,w4,w48],[w0,w494,w1,w38,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_17 : LevelN true s12_T 8 s12_d_8_17 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 562 [9948031223724697010,3340472653183300878,6579528093280583305,13168062534183947774,10317167204560176869,1011707390404519608,3317655429424942601,3310393030846111771,18176115976838176927,16168116040464462048,16553471203940098087,10440955881958878704,6561441253529779803,6564856668524373427,1011073901018855102,7778524697765625435,11531166434461615852,1368545574030175980,17055136112811434077,17500807208951275650,12314453956477642173,9288025787407740507,6583959671846318560,1009631825984097022,16157523545488821770,16552981438649065632,67203114020830721,3314310541610778115,17874312931343920383,16009717131399171629,16724977627282059496,3596260071178560928,3071208926350865119,2158323734177906920,3310673264833060812,9530640315700141890,4793323697452787720,17500775421024175170,7714363792464727755,4534028753113966670,16721933552024873130,1044851063751871137,3312413436673189979,16784403373971179678,17500966311763961872,9377622382071455271,17207904393717574414,4920796061421663265,13181686362047803880,16262757403364274406,16081856329050940337,3310396099908580099,13492852627705052024,4263094522826973115,17446642213019263928,2486180378195450669,9728865828721409528,16265035786211558367,17131950890643304102,11578721358903959456,14726343095911914254,17061827831299577854,13262762669314140098,8939182426583515621,12840017379760818974,2385504684983717412]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_18 : List (List Nat) := [[w0,w494,w1,w2,w4,w18,w48],[w37,w0,w494,w1,w2,w4,w48],[w7,w0,w494,w1,w2,w4,w48],[w0,w494,w1,w261,w2,w4,w48],[w151,w0,w494,w1,w2,w4,w48],[w0,w494,w1,w2,w59,w4,w48],[w83,w0,w494,w1,w2,w4,w48],[w339,w0,w1,w2,w4,w48],[w0,w1,w38,w2,w4,w48,w375],[w0,w1,w2,w4,w18,w48,w375],[w37,w0,w1,w2,w4,w48,w375]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_18 : LevelN true s12_T 8 s12_d_8_18 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 474 [1019324407512911842,2504069497616392811,2643861532059771616,3243681579159931710,4463646109338154782,16081832348802409184,2818728795621437187,13250204164006224654,1318233219060867813,16072866965297947166,5427089011399503891,12919436431776775342,5426283458515259364,17430252575886605374,17516748810133573949,3668112505942800429,3895107798207553404,1431927245395713806,16366617353662643250,7940945383615708656,1024866013386865531,5422683539759238714,5854099949001946414,11033312971867861987,1024291696801399011,16527709137889623627,4490283327160185151,6248377132867540659,17536542937066633246,8949978348442050877,16361927031526776627,6476790320433719217,5828397763971117282,12745841027927896802,11520804000664129060,2788540025037405680,3330379154528132910,10402782075725689314,455390415537505200,16262921832454892395,16264840073241639419,16694861522009569205,6564856668532762037,16255990266143695294,1265861075053633952,11618711863421898285,12782026843795587809,2162822737953820182,424425656829361709,12683231461868912112,1275959169280712230,15753840904774757678,1368632291013014498,17378808301758034913,3959216060621117]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_19 : List (List Nat) := [[w7,w0,w1,w2,w4,w48,w375],[w340,w0,w1,w2,w4,w48],[w0,w1,w2,w187,w4,w48],[w0,w1,w2,w509,w4,w48],[w0,w1,w2,w237,w4,w48],[w238,w0,w1,w38,w2,w4,w48],[w238,w0,w1,w2,w4,w18,w48],[w238,w37,w0,w1,w2,w4,w48],[w238,w7,w0,w1,w2,w4,w48],[w179,w178,w0,w1,w2,w4,w48],[w178,w0,w1,w2,w4,w48],[w179,w0,w1,w2,w381,w4,w48],[w0,w1,w2,w381,w4,w48],[w179,w0,w593,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_19 : LevelN true s12_T 8 s12_d_8_19 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 512 [18175121197859094496,18163859587849977966,4273363327080849470,12948381874774355659,11593303533894384467,16072849451923492878,11470108495087644963,2157669652362407940,337853130734821640,13106523935090613883,17896072769542444007,3620315911360439581,1737812030647040085,3311646756962428853,11937453428535810650,16085523328030336954,15193759618573047075,16262568518906625522,3331364367561372191,12746232735085591419,17334321675049690038,2572285480097510701,14700873415085538185,10442933710750609902,1877154523975683609,17060164592004047839,2945651195723333143,16418121588842672318,2495625254152268544,4476881294829336288,4445683899642826315,16267632908797272414,1595364008172511568,3252688731156392238,16287828880124679470,16089988163506949655,5420927606203924003,16479199355722925310,18162733946901368879,12892150237745004107,4476113844569057,7929685558098425662,8493792189044982239,4252436607268530734,4463185388240304016,2158879806040447986,413734920089443144,17829807957755670619,10511523214640223037,10257833251486265568,13756064033232608000,2158682427923231459,11665365266016892885,16994175347294354256,16407514901087198880,1025531049024896498,17831215333858262299,11664427092164436797,136710320440768286,16676366555796211568,2]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_20 : List (List Nat) := [[w179,w0,w1,w2,w4,w594,w48],[w179,w0,w342,w1,w2,w4,w48],[w0,w342,w1,w2,w4,w48],[w179,w0,w1,w38,w2,w4,w48],[w179,w0,w1,w2,w4,w18,w48],[w37,w179,w0,w1,w2,w4,w48],[w7,w179,w0,w1,w2,w4,w48],[w179,w0,w1,w261,w2,w4,w48],[w151,w179,w0,w1,w2,w4,w48],[w179,w0,w1,w2,w59,w4,w48],[w83,w179,w0,w1,w2,w4,w48],[w0,w1,w2,w461,w4,w48],[w7,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_20 : LevelN true s12_T 8 s12_d_8_20 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 599 [8424561972908567015,3376612297063718686,6910525357196240731,1054097032135747248,6561183012378026215,17935310295580796718,17430997035233269702,11907092760744294373,4283970203493553950,13221290258908918751,16693289829293038455,16102518479250054273,4466945741681560371,16374508689643428819,15892740812924653147,1232014166203335694,220213972235722331,16202844542686260672,31204827256963151,1512654104119161823,3813920926859001917,12701240957641453792,6605344393218867429,16552732886442908462,13034031794075097904,2170104887236399077,1458586701900291804,6558364801519825120,15854075877105058016,1134994931975946254,6619443712695000126,5828679240019491262,16398421751041568347,16550978920844944224,1026228841493274847,16367275050595524187,1011355030088050096,16148551512271425029,16158408879649996227,17357906565099553722,16145700424176087869,12911877165362273846,16360185693019770423,16365617112920679328,16556144791012161201,16082369893792822516,8867085729659040835,12922413939966690683,12898840752903045937,1023979254282208053,11812310373529038459,2176720620780719674,12746032345804563370,3737759963468197317,1024062998382621489,5633215745475669446,3437063650935776671,7940389039397659387,11800239856782216827,3313187639542407006,16889692607478819542,4890869012650174384,5828706913035918776,16096128679955476027,12703280618889189699,535131068447492]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_21 : List (List Nat) := [[w259,w0,w1,w2,w4,w48],[w0,w1,w38,w2,w59,w4,w48],[w71,w0,w1,w38,w2,w4,w48],[w30,w0,w1,w2,w4,w48],[w409,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w293,w48],[w0,w1,w497,w2,w4,w48],[w0,w497,w2,w4,w48],[w0,w595,w2,w4,w48],[w0,w1,w2,w4,w596,w48],[w7,w149,w0,w1,w2,w4,w48],[w149,w0,w1,w2,w4,w48],[w7,w0,w1,w412,w2,w4,w48],[w0,w1,w412,w2,w4,w48],[w7,w0,w597,w1,w2,w4,w48],[w153,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_21 : LevelN true s12_T 8 s12_d_8_21 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 589 [12924931920476059113,5758162477377514179,4103588143205985776,16073826723233174289,13205643817929882691,16774859338161195856,16191586008955270835,8885183920711891846,796727307714816123,16226052608170933752,1014917270063146676,16259188659500147148,2180832033659295664,9529037162212657454,12767290295075463537,16226048465860242967,16038736686099916470,17328491798783450923,7750291301369705533,3324476756881172843,16884252419383267360,13042674882729819632,1530644338253407718,17446133456221110762,7723290391224647725,12707757035193756267,12889499835368272358,4463261568362033638,15122859609214410533,12948045810761978834,18033888406188503219,15266362569145013565,12950437070407613939,3509346117025312947,11954437286406286139,1057540928432964575,1055623382691132649,215770252240857723,12129284131198541419,6814139620098749929,1527255395732102763,7710442469660964122,7701206566928837102,9109621298510061574,7336890727154083328,11551798170915168414,8864440724123898016,1008945994569549750,16820133112431572457,17719699364085392565,16409118908427445565,16573358780224708100,13021567601512591503,4463888421570785284,17761385447387491013,14042129334863802413,16902267147049594533,12083416001823173200,4465008134773026410,16407141406661535477,5407132516012263011,208957814193120926,17559781997456844414,4274166434616772157,10681961844442390318,9430814709709309408,18173682217635742896,1020]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_22 : List (List Nat) := [[w7,w0,w1,w2,w4,w48,w598],[w7,w0,w1,w2,w295,w4,w48],[w0,w1,w2,w295,w4,w48],[w7,w0,w1,w2,w59,w4,w48],[w71,w7,w0,w1,w2,w4,w48],[w0,w1,w2,w64,w4,w48],[w0,w2,w64,w4,w48],[w541,w0,w2,w4,w48],[w499,w0,w1,w2,w4,w48],[w151,w0,w1,w2,w4,w48],[w0,w1,w261,w2,w59,w4,w48],[w83,w0,w1,w261,w2,w4,w48],[w297,w0,w1,w2,w4,w48],[w384,w0,w1,w2,w4,w48],[w0,w1,w2,w298,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_22 : LevelN true s12_T 8 s12_d_8_22 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 677 [4282469919094109926,13902584099084822094,4256744286867206895,7184286369919002158,4255445228986989390,5421881734262154811,17430635354459079856,6218659593843176983,8054179848955248118,16114552227563287478,3311947563139486563,7594958565153948575,7594110637474768491,7196524484187633275,16192840230236060772,10255786029996040064,10441660669634315534,8897739044855197928,16592461644066402792,16086442682523586178,4624630253629602001,4504923475949499494,4287576674305905631,14684943944876857446,1079806742599231643,9288127240258649241,16738488383214937055,9828594405175999233,6043565216524894433,3385649747518230159,4495800032632373190,18207241852916510952,3351223218080596254,11628269011035159681,1054654710409642719,14884654857584776159,16072967398911000058,13517059478319441794,7196482818189549499,13519949978547773355,13719054887303921146,15843491825128091617,7677060140621053435,4890735402756378261,14056824630317219481,8349541669573361615,1025517323259177057,17370010196097688506,337852456875697213,18305776218311171707,852937283545063187,12746099591485452469,3311950861666827317,7724764844866528191,16387309446578257419,4463924017399848833,8876138904183419703,10441098818638964270,1037711268531532006,3344255207274917481,7196587706737622627,7197735582194164334,7162455404401027902,723396200182047550,7722383696869416597,13733233789110795761,8205694290061918687,1054378556267589744,1025482224786411173,12066233080674839120,2157500155445541646,8894226294341791880,12862102943262858107,795988110806291952,17873392290357605343,8901788934818567709,8349489039429798686,13559767455054946218,10961334353738554717,4268149898346183483,274470254603]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_23 : List (List Nat) := [[w0,w1,w464,w2,w4,w48],[w0,w1,w2,w599,w4,w48],[w151,w150,w0,w1,w2,w4,w48],[w150,w0,w1,w2,w4,w48],[w151,w0,w1,w387,w2,w4,w48],[w0,w1,w387,w2,w4,w48],[w151,w0,w600,w1,w2,w4,w48],[w151,w0,w1,w2,w4,w601,w48],[w151,w0,w1,w300,w2,w4,w48],[w0,w1,w300,w2,w4,w48],[w151,w0,w1,w2,w59,w4,w48],[w83,w151,w0,w1,w2,w4,w48],[w195,w0,w1,w2,w59,w4,w48],[w0,w1,w2,w59,w4,w413,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_23 : LevelN true s12_T 8 s12_d_8_23 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 638 [8889733766963077097,7714292825405647227,16797999306293883114,13287460056223547567,12892044843882025447,9083761667643183587,16167377309056179168,1144035332703264249,5809819785759505936,16070727393450333673,7052512339189210483,337852841714462357,17374451815643353419,368737595580086077,1073176949381140798,8061807593469463422,2167690062590848672,16874455098411344351,11902631270443557812,12748028349539580686,1157454400452103846,16228789362836627230,77937446681983912,4785754468056592,1013881653998959329,16077310687967263547,16234120598291094083,12700116993988092162,4281548940713726899,1156015607161872734,16410572006572154955,17371051254356639248,9358850871371321611,4465979003622005441,12442461961912456552,13336077546921475576,12788843127179383267,9358826926883150103,16395422590632952799,16072852787518562480,4255399940740493955,2177787522869072099,16192555981214018411,1023127132538914032,1927852846947229488,16364314892959419953,12442597144801882880,10597316476836770527,4502243077968806195,16918217211207200995,12123113013689662211,3724510103490199779,17514043629258971422,2369799667612645181,9817278471429978931,3321094894674702566,12963081777173339292,9502369876063171559,1023740143369915963,17359175388718007263,12818726809810508573,8572649438200148960,4991455147971195880,5635103006115361588,16734870337068504031,17518452237702234928,15122866433138485309,5827947080971189853,3339452289958773727,16531365484048753259,53983153]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_24 : List (List Nat) := [[w60,w0,w1,w2,w59,w4,w48],[w60,w0,w1,w2,w4,w48],[w555,w0,w1,w2,w59,w4,w48],[w0,w279,w1,w2,w59,w4,w48],[w0,w1,w2,w59,w4,w52,w48],[w0,w1,w2,w4,w52,w48],[w122,w0,w1,w2,w59,w4,w48],[w189,w0,w1,w2,w59,w4,w48],[w0,w1,w286,w2,w59,w4,w48],[w0,w1,w2,w59,w4,w152,w48],[w0,w1,w2,w4,w152,w48],[w280,w0,w1,w2,w59,w4,w48],[w153,w0,w1,w2,w59,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_24 : LevelN true s12_T 8 s12_d_8_24 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 914 [17479559878261690595,4463261523599374653,134942228678434633,16773799648937894073,3709660354946590145,16071952377986775029,3653276505052592112,14233759929367156591,6904545164637714568,6738193540997898076,6168029302502675723,14250946991825174008,13588450487408046901,4074786302562631856,16556051095353515100,16092129852994063408,4463261523672542867,6655206492211985401,14468033399805124236,17358429826915430885,2157427566184172357,2158679241794456496,16153837004985936872,16108404245474586101,13885798177696403459,16094840372345043144,16540697084722805123,16508575497514008053,13847989311368388784,10655391261426316168,3354584346393910919,3043854179905712354,278957688026607845,4463980176536975496,11808302643257692986,3328408676596924036,16095811546744461301,10655329768061557761,4464524445844323832,3843205753743859546,4996746945202545119,17533719113629663967,9287698565278546493,8808466586283553566,4815144066793225712,811090895464670175,3951578519921402847,7730570472053870189,15218458149752024456,17428964275558494694,2206986184780075051,16116709639017274869,4464731947934591394,3362218987746355809,17667242805622233915,1055735866937170493,796678242017630885,1033207665035304789,17352339887453048408,2922734863656487213,4463265001941915662,12987042063062092571,8278194954144326212,3842894153786794510,4463971801828638195,5814397237394990042,3311140523186645022,14996412393401214319,16374677662880239157,3473194866602683889,352158798143522138,4049596449552238003,17357076046573079342,13453341745895676733,14645126223655288304,9274001822977310219,17359189844813931326,3509346712823535421,1036646698459182047,3666134876623205091,16120984445115208671,16072042351374154899,16112484237935771315,15263228960846166273,3511041553091014131,3797013731337297739,17993301346528091520,14114030809641589037,15798050297315409202,9643852237239421707,796641474371203886,6739739498655931678,3594949155699440926,16068945765336047107,15045714868726072259,3331344330438422019,4311138860144460986,16408780458385727326,12949489210334896018,14114155936893494230,13025499936136945845,8868493724194924675,11808210417374924299,4463827952572448244,807007692165329723,828915805042112590,16385799768566010670,16072845434534551728,16378534059616123075,4464061705670944912,9227368627207782214,12695068882936632287,16738543028991115443,14114141264482946611,3330468061875740294]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_25 : List (List Nat) := [[w146,w0,w1,w2,w4,w48],[w327,w0,w1,w2,w4,w48],[w364,w0,w1,w2,w4,w48],[w166,w0,w1,w2,w4,w48],[w0,w1,w388,w2,w4,w48],[w0,w1,w2,w177,w4,w48],[w0,w1,w2,w59,w4,w48],[w180,w0,w1,w2,w4,w48],[w0,w1,w415,w2,w4,w48],[w0,w1,w2,w416,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_8_25 : LevelN true s12_T 8 s12_d_8_25 := levelStep_fast (nl := 887) (nx := s12_x_7) (decHints s12_P 474 [12795097775269351035,17464532050451184403,7777962187090354900,4502225697639367135,16577313593693384178,17359776680652770834,16625335595675851837,16293467507747317685,12892321589779639921,13107640844904019638,16409643555061715171,425511990829398944,16221518433312717630,8871646093555871218,12079032082487995166,12478226875479593297,17831131575047233068,1016934864658888695,9358219104918614639,8176446611877507359,14033531384608271404,4463887872196754930,13881815826103986876,13108321748634975869,3310403265487243191,411208213028989675,1000044506036809819,17667124136619598768,12889053898351493179,12703252371614684086,8889608565953901799,4292180834026208123,12480003097085508366,2191939797843697493,6598581946924318587,7756137187529151755,12949190193610390302,7736756580447367344,11719019470977203006,6803692445846640210,7053272474561850667,12819133927537928351,3387515209854361074,16090319329780601567,13439831231792309571,373426875892933606,4512623056265536030,4466000088580137695,7714283191977306737,7758102277728893518,17789251973119236894,2157758935873940541,7756011875855222366,17561195965668412190,16085536716327962429,136994409607838019]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8 : List (List Nat) := (((((((((((((((((((((((((s12_d_8_0 ++ s12_d_8_1) ++ s12_d_8_2) ++ s12_d_8_3) ++ s12_d_8_4) ++ s12_d_8_5) ++ s12_d_8_6) ++ s12_d_8_7) ++ s12_d_8_8) ++ s12_d_8_9) ++ s12_d_8_10) ++ s12_d_8_11) ++ s12_d_8_12) ++ s12_d_8_13) ++ s12_d_8_14) ++ s12_d_8_15) ++ s12_d_8_16) ++ s12_d_8_17) ++ s12_d_8_18) ++ s12_d_8_19) ++ s12_d_8_20) ++ s12_d_8_21) ++ s12_d_8_22) ++ s12_d_8_23) ++ s12_d_8_24) ++ s12_d_8_25)
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s12_l_8_0 s12_l_8_1) s12_l_8_2) s12_l_8_3) s12_l_8_4) s12_l_8_5) s12_l_8_6) s12_l_8_7) s12_l_8_8) s12_l_8_9) s12_l_8_10) s12_l_8_11) s12_l_8_12) s12_l_8_13) s12_l_8_14) s12_l_8_15) s12_l_8_16) s12_l_8_17) s12_l_8_18) s12_l_8_19) s12_l_8_20) s12_l_8_21) s12_l_8_22) s12_l_8_23) s12_l_8_24) s12_l_8_25)
def s12_x_8 := toC16 s12_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_8 : 342 = s12_d_8.length := rfl
def s12_d_9_0 : List (List Nat) := [[w40,w0,w1,w2,w4,w48],[w0,w1,w312,w2,w4,w48],[w39,w0,w1,w2,w4,w48],[w325,w0,w1,w2,w4,w48],[w41,w0,w1,w2,w4,w48],[w0,w1,w2,w11,w4,w48],[w185,w0,w1,w2,w4,w48],[w365,w0,w1,w2,w4,w48],[w31,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w5,w48],[w32,w0,w1,w2,w4,w48],[w14,w0,w1,w2,w4,w48],[w109,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w48,w602],[w116,w0,w1,w2,w4,w48],[w426,w0,w1,w2,w4,w48],[w0,w42,w1,w2,w4,w48],[w0,w1,w2,w24,w4,w48],[w33,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_9_0 : LevelN true s12_T 9 s12_d_9_0 := levelStep_fast (nl := 342) (nx := s12_x_8) (decHints s12_P 698 [1121925984592690715,2009151761007305145,17717652480434338574,214468509143276448,3419623132862415353,12819786602252947697,16819553275305957089,18090817418143814128,16265117407683284833,12745665435116753136,1980191972516749750,7131822715441844222,17796342487216759801,17359524292594873065,1952293815728531719,4566251868755323230,2879182677322212596,10439831359653319551,10930492790821972750,1947242351547928334,17417248364318275375,13810281108492118391,17935871380889730716,11205201126648506843,17816160949491038990,4511778956943419761,16826276043123759167,17419447386232494000,17719963527898143687,4512465578270556119,11438877618937089563,11088354584859212558,17320572544169679758,3598852950588530561,17983350170214791471,6858586679300837164,14950602725993162225,10441230599918921973,10501848533898470393,2000426970762668827,10776995777024332687,9121679921895767343,16626983099130658411,7851940079770503413,7738856408382119531,10441234886033087246,13442979267513051934,13328043756266361313,2192005889674284281,17950903387775524635,16829418881159854547,11083093252653012468,7758846642855046078,15632471154939574623,17983350192240590399,17940537922146782980,17775883015370437215,4548236370779365145,17359422160365129626,13501540074843085733,14265700446285313969,8864194916301387705,12963536665249914747,12943114963635949537,1043509046284825319,1004557467266825679,16696727177811360542,17431496934270168304,17977123861527591347,13087208956369640421,8905480820023682993,6816446203123715870,10709447343028103531,1005966957062324478,13826538905500613550,16847418584399027856,16797192824348907440,9943632277249843634,16837018485200386463,17356643225845731761,11651293757127462387,17866025389847584015,11089544148727036384,17356621375735970075,1007147836618972072,13334625971985128367,18226313138942851987,12015305698238521101,11601799306679415007,2160214513872396155,18077938873228042048,134842024767396614,11537642672633209273,12690566376285732379,4292178642485582619,16127423198235694009,19653503876609]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_d_9_1 : List (List Nat) := [[w457,w0,w1,w2,w4,w48],[w0,w20,w1,w2,w4,w48],[w0,w1,w2,w4,w34,w48],[w21,w0,w1,w2,w4,w48],[w35,w0,w1,w2,w4,w48],[w0,w494,w1,w2,w4,w48],[w0,w1,w2,w4,w48,w375],[w238,w0,w1,w2,w4,w48],[w179,w0,w1,w2,w4,w48],[w0,w1,w38,w2,w4,w48],[w0,w1,w2,w4,w18,w48],[w37,w0,w1,w2,w4,w48],[w7,w0,w1,w2,w4,w48],[w0,w1,w261,w2,w4,w48],[w0,w1,w2,w4,w48,w569],[w472,w0,w1,w2,w4,w48],[w151,w0,w1,w2,w4,w48],[w0,w1,w2,w59,w4,w48],[w0,w1,w2,w4,w48,w147],[w71,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_9_1 : LevelN true s12_T 9 s12_d_9_1 := levelStep_fast (nl := 342) (nx := s12_x_8) (decHints s12_P 906 [16072949819584739305,16855267965993390353,13410490136124305503,5845093354634078625,8150935676246168031,1981898234925747739,12806286665116777230,1949613534473031153,12621046270418607934,12691670531769841392,13199802135955512822,12835785803441104113,12804665143630869222,2158322297305963425,13343721088301624193,12622170763590234854,13268131573832752627,2159724179815379174,16264666382800395154,1975682749010419184,2440762931334245150,1959903796425530877,1038927566408376094,18378620683102351258,3593769123015530351,1983543379966535605,13488029954565570334,12805316056863323825,13452285010999566241,1991073384567845297,12508453430851514874,17779703216294722159,12700677671057320810,16072814266744017121,9086896384177713473,2158141072928870011,13238242830012505924,11825880565011155703,3394469410511986203,4746563638548361660,1994828527804016571,1953332684095488479,14131723550739873403,16697851962720076255,14624005733309381522,12849297425619955323,12614155306039742689,13766923586943117245,16097259600607948315,9582075041523037777,8905056790557695515,18065378441219250702,13641930633069227945,5628361668505332646,17416421534208210815,11651295684796029829,16695320706524756507,2157613311103316400,16103600433673584422,10502248625975719265,2158324951075981822,16083513133648014241,10441243545604848705,16072950906220846585,12952139845407971937,10677928198819683830,10585356202234768174,7751736993458921263,4908357822865677102,10858567788666896863,13347427643597733483,8867143421147866803,8205284871370255979,7723271428759035537,3452351191091608350,18321170311492527792,7751511562478642461,17431608915399193065,2157703288368088861,16140634929925054311,13779623500378650737,18118508496260127732,10317347827867436829,4294580241163709332,13183196555439962427,16625478651392948911,17777606841693989776,18011898154003819494,4508527499197089821,13235963805912461487,12747736142869034935,4043662448087994006,8883383222703469545,16817277745364066171,2158041956775188722,3961262474408131432,8870734999760204463,13372235384189214510,9358267249642566631,11061368169463736248,9358214591125461774,4248142407169194394,13252156894945812959,13267026062530032359,16129674989367230943,12808098662893993601,13164182099041956071,1050062050515875507,10348479395835908415,17959013469459931036,3593839645993066266,4293445432244931325,10511255917599232953,12750006418958432179,18266552777390160831,10849698331438997256,10347462008124602303,8864194915613456054,18365925219069054843,10511394920359477277,2160762311300477370,2440847637799181273,13238805969627428528,2159968159067938295,5472895953795145498,13006922853616366527,3344783070654756791,4567203417607048827,431923042415781107,16696147698498870891,1656763773328334738,16081909083874729579,3344928672072512929,16623885421490119135,13232102433486989232,8870699814797308135,8897864813726785294,18162756648097718751,9875821410666233748,17850403513028900895,135048587798018961,17777591338130284031,17777603707632778090,530083380198]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_d_9_2 : List (List Nat) := [[w83,w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_9_2 : LevelN true s12_T 9 s12_d_9_2 := levelStep_fast (nl := 342) (nx := s12_x_8) (decHints s12_P 54 [7762549828226715243,16623262204654903054,17502880473412148720,7205600124747098653,2191883024884432063,17356800456109046991,7737498551728462321,7718034754905431838,5268639507489611550,8076907]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_d_9 : List (List Nat) := ((s12_d_9_0 ++ s12_d_9_1) ++ s12_d_9_2)
theorem s12_l_9 : LevelN true s12_T 9 s12_d_9 := (LevelN_append (LevelN_append s12_l_9_0 s12_l_9_1) s12_l_9_2)
def s12_x_9 := toC16 s12_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_9 : 40 = s12_d_9.length := rfl
def s12_d_10 : List (List Nat) := [[w0,w1,w2,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_10 : LevelN true s12_T 10 s12_d_10 := levelStep_fast (nl := 40) (nx := s12_x_9) (decHints s12_P 40 [1148697316509425645,1292883845589234170,17662960461392574287,3445520001853169584,2591310668928877811,17329841441781054399,9179450119210417943,189741042]) s12_cfg s12_l_9 s12_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 11 := lowSearch s12_B s12_l_10 (by decide +kernel)

def stop_T : Nat := 3691895117027225352
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,5,21),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,11,[4,3,2,0,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,11,[4,3,2,0,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,8,9,10,11,13,19,21,22,25,26,29,30,34,35,40,41,42,43,44,45,50,51,52,53,56,57,60,61],[0,1,2,4,5,6,7,12,14,15,16,17,18,20,23,24,27,28,31,32,33,36,37,38,39,46,47,48,49,54,55,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,256,512,1024,2048,8192,524288,2097152,4194304,33554432,67108864,536870912,1073741824,17179869184,34359738368,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,1125899906842624,2251799813685248,4503599627370496,9007199254740992,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,16,32,64,128,4096,16384,32768,65536,131072,262144,1048576,8388608,16777216,134217728,268435456,2147483648,4294967296,8589934592,68719476736,137438953472,274877906944,549755813888,70368744177664,140737488355328,281474976710656,562949953421312,18014398509481984,36028797018963968,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_11 : List (List Nat) := [[w0,w1,w2,w4,w48,w603]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [196576]) stop_cfg (LevelN_nil true stop_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 3691895117027225352
def wit : Circuit := ⟨[⟨.or, [0,5]⟩, ⟨.and, [1,4]⟩, ⟨.or, [7,6]⟩, ⟨.and, [1,6]⟩, ⟨.or, [9,3]⟩, ⟨.not, [8]⟩, ⟨.or, [9,11]⟩, ⟨.or, [2,3]⟩, ⟨.and, [13,4]⟩, ⟨.or, [2,14]⟩, ⟨.and, [12,15]⟩, ⟨.or, [10,14]⟩, ⟨.not, [16]⟩, ⟨.and, [18,17]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 8) (p1 := 12) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127834__k14

theorem PEqualNP.Outside.V_meta_127834__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3691895117027225352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3691895117027225352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127834__k14.upper, PEqualNP.Outside.V_meta_127834__k14.lower⟩
