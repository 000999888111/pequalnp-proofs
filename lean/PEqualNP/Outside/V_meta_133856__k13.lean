import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133856__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 18085043209519168250
def w1 : Nat := 18229723555195321596
def w2 : Nat := 723401728380766730
def w3 : Nat := 868082074056920076
def w4 : Nat := 12297829382473034410
def w5 : Nat := 17361641481138401520
def w6 : Nat := 14757395258967641292
def w7 : Nat := 17506321826814554866
def w8 : Nat := 17216961135462248174
def w9 : Nat := 57421771435671756
def w10 : Nat := 17555862178641408930
def w11 : Nat := 18228597638108347640
def w12 : Nat := 18422818335611355050
def w13 : Nat := 18389040823002136370
def w14 : Nat := 3684563667122271010
def w15 : Nat := 18374966859414961920
def w16 : Nat := 70932776479359228
def w17 : Nat := 14738254668489084040
def w18 : Nat := 47851476196393130
def w19 : Nat := 18442521884633399280
def w20 : Nat := 913681716079365294
def w21 : Nat := 12587190073825341102
def w22 : Nat := 48977393283367086
def w23 : Nat := 1012762419733073422
def w24 : Nat := 66992066674950382
def w25 : Nat := 17651002172490708212
def w26 : Nat := 18394107449893519172
def w27 : Nat := 14468034567615334600
def w28 : Nat := 3617008641903833650
def w29 : Nat := 70369817935872250
def w30 : Nat := 1083695196212432650
def w31 : Nat := 18432388630850633676
def w32 : Nat := 18445899635894321148
def w33 : Nat := 11719107999768421026
def w34 : Nat := 18378344610675883788
def w35 : Nat := 3377751260921868
def w36 : Nat := 1084258154755919628
def w37 : Nat := 17365019232399323388
def w38 : Nat := 14754017507706719424
def w39 : Nat := 3688504376926679856
def w40 : Nat := 4919131752989213764
def w41 : Nat := 9838263505978427528
def w42 : Nat := 11574427654092267680
def w43 : Nat := 2459565876494606882
def w44 : Nat := 19140590478557252
def w45 : Nat := 5787213827046133840
def w46 : Nat := 14699973487531969536
def w47 : Nat := 12316969972951591662
def w48 : Nat := 10127624197330734220
def w49 : Nat := 17339123139398922400
def w50 : Nat := 17197820544983690922
def w51 : Nat := 886096747448503372
def w52 : Nat := 13889313184910721216
def w53 : Nat := 9857404096456984780
def w54 : Nat := 6124988953138320640
def w55 : Nat := 16927600444109941482
def w56 : Nat := 17307597460963651632
def w57 : Nat := 5788339744133107796
def w58 : Nat := 4629771061636907072
def w59 : Nat := 289360691352306692
def w60 : Nat := 12731870419501494448
def w61 : Nat := 4899991162510656512
def w62 : Nat := 6147507294877799760
def w63 : Nat := 12320347724212513530
def w64 : Nat := 14703351238792891404
def w65 : Nat := 67555025218437360
def w66 : Nat := 17721934948970067440
def w67 : Nat := 11596945995831746800
def w68 : Nat := 5479838462302243852
def w69 : Nat := 18226345803934399728
def w70 : Nat := 3526372316402430192
def w71 : Nat := 6075448601311466576
def w72 : Nat := 18062524867779689130
def w73 : Nat := 922126094231669964
def w74 : Nat := 12658122850304700330
def w75 : Nat := 13892690936171643084
def w76 : Nat := 17294086455919964160
def w77 : Nat := 1080880403494997760
def w78 : Nat := 14846905667382070794
def w79 : Nat := 12150897202622933152
def w80 : Nat := 17654379923751630080
def w81 : Nat := 5497853135693827148
def w82 : Nat := 633891319966337228
def w83 : Nat := 778571665642490574
def w84 : Nat := 10091594850547567628
def w85 : Nat := 9259542123273814144
def w86 : Nat := 17940362863843014904
def w87 : Nat := 578721382704613384
def w88 : Nat := 8102099357864587376
def w89 : Nat := 12249977906276641280
def w90 : Nat := 14178673876263027908
def w91 : Nat := 18377781652132396810
def w92 : Nat := 4957412933946328268
def w93 : Nat := 18082228416801733360
def w94 : Nat := 5832250510525092080
def w95 : Nat := 3038287259199220266
def w96 : Nat := 2497847057451721386
def w97 : Nat := 768438411859724970
def w98 : Nat := 11577242446809702570
def w99 : Nat := 1152651755159227050
def w100 : Nat := 18216137491303151752
def w101 : Nat := 88304527626320
def w102 : Nat := 5764695485306654720
def w103 : Nat := 262705969688302
def w104 : Nat := 12682042725772536490
def w105 : Nat := 18216212550151634124
def w106 : Nat := 264913582878960
def w107 : Nat := 3458888003525570640
def w108 : Nat := 18446650250148948650
def w109 : Nat := 14771675569963632810
def w110 : Nat := 18230563573489203450
def w111 : Nat := 14757320200119158920
def w112 : Nat := 17294086799517347920
def w113 : Nat := 75058848482372
def w114 : Nat := 5764700175410943044
def w115 : Nat := 11529400350821886088
def w116 : Nat := 17294100526232829132
def w117 : Nat := 3458817291183992832
def w118 : Nat := 3674993371882992384
def w119 : Nat := 17524599214765761058
def w120 : Nat := 225176545447116
def w121 : Nat := 13902824189954408688
def w122 : Nat := 1152656445263515374
def w123 : Nat := 14757390568863352968
def w124 : Nat := 3689347642215838242
def w125 : Nat := 17361553176610775200
def w126 : Nat := 14757390843741259976
def w127 : Nat := 12297904441321516782
def w128 : Nat := 5832249960769278064
def w129 : Nat := 12297917687000660730
def w130 : Nat := 6917347240465881770
def w131 : Nat := 18446462603027742720
def w132 : Nat := 4611451454157171370
def w133 : Nat := 6148909172203540560
def w134 : Nat := 14987850551151004330
def w135 : Nat := 18216194957965585612
def w136 : Nat := 922196462975864012
def w137 : Nat := 11529478931543552000
def w138 : Nat := 4539697694678990592
def w139 : Nat := 6076851578148835408
def w140 : Nat := 18216207860047345800
def w141 : Nat := 17294091146024252484
def w142 : Nat := 11529390970613309440
def w143 : Nat := 18446650593746332410
def w144 : Nat := 1152740059686853370
def w145 : Nat := 18216119899117103240
def w146 : Nat := 18446738554676574970
def w147 : Nat := 17063273453090303180
def w148 : Nat := 2305562565565939952
def w149 : Nat := 16204198715729174752
def w150 : Nat := 13816949832134142634
def w151 : Nat := 17294102871284973294
def w152 : Nat := 1152640029898506240
def w153 : Nat := 1075813776603614958
def w154 : Nat := 17361377598347673840
def w155 : Nat := 1076060067208294126
def w156 : Nat := 18446726485818470400
def w157 : Nat := 3689330050029789730
def w158 : Nat := 1157442765409226768
def w159 : Nat := 3472398939849781360
def w160 : Nat := 71776849222369450
def w161 : Nat := 67642986148679920
def w162 : Nat := 12610342619025829836
def w163 : Nat := 12610271374108307200
def w164 : Nat := 5836455034400751854
def w165 : Nat := 12610342034910277444
def w166 : Nat := 14771596018579357776
def w167 : Nat := 4611422480307785808
def w168 : Nat := 6072070850050544708
def w169 : Nat := 18446550907555369040
def w170 : Nat := 14987768800743473232
def w171 : Nat := 6148908828606156800
def w172 : Nat := 5787196166140608576
def w173 : Nat := 18446687779573189836
def w174 : Nat := 1152654100211371212
def w175 : Nat := 5787143183424032784
def w176 : Nat := 11574498297714368736
def w177 : Nat := 17293875349687382016
def w178 : Nat := 71926382803781802
def w179 : Nat := 18374742559042843392
def w180 : Nat := 5787125866115891280
def w181 : Nat := 17293822573129236480
def w182 : Nat := 5787125522518507520
def w183 : Nat := 18446738211079191210
def w184 : Nat := 14757170082422194176
def w185 : Nat := 6917347584063265530
def w186 : Nat := 5764695828904038480
def w187 : Nat := 1175457438800810064
def w188 : Nat := 3746751529407685290
def w189 : Nat := 4634274729984802896
def w190 : Nat := 18446668941846625194
def w191 : Nat := 22518341739479120
def w192 : Nat := 18446743708637331370
def w193 : Nat := 17361641137541017760
def w194 : Nat := 18446725308997431022
def w195 : Nat := 17294016087175770112
def w196 : Nat := 18374892092624255744
def w197 : Nat := 17524616806951809570
def w198 : Nat := 13835269164735971328
def w199 : Nat := 17293998494989721600
def w200 : Nat := 17524528846021567010
def w201 : Nat := 18446667842334997162
def w202 : Nat := 17348042240286564480
def w203 : Nat := 18432294880304474760
def w204 : Nat := 17307509431313932320
def w205 : Nat := 16932104112457837306
def w206 : Nat := 1152643328433390336
def w207 : Nat := 18446518678120772352
def w208 : Nat := 6148820867675914240
def w209 : Nat := 18216198479838769152
def w210 : Nat := 18369895542419290794
def w211 : Nat := 18139367536439589546
def w212 : Nat := 18062436906849446570
def w213 : Nat := 18446515379585888256
def w214 : Nat := 16208702384077070576
def w215 : Nat := 17361588498421825728
def w216 : Nat := 11597029610255084796
def w217 : Nat := 18374873400926579200
def w218 : Nat := 3675068138673698560
def w219 : Nat := 6849779381885160974
def w220 : Nat := 17361623820232876256
def w221 : Nat := 18374948167717285376
def w222 : Nat := 11597020779802322164
def w223 : Nat := 13889330845816246480
def w224 : Nat := 18446727516610621680
def w225 : Nat := 11597016364575940848
def w226 : Nat := 6917352738024021930
def w227 : Nat := 13906975645214146730
def w228 : Nat := 4557407708860328490
def w229 : Nat := 13902753477612830880
def w230 : Nat := 4543896772536117770
def w231 : Nat := 1085097073538173450
def w232 : Nat := 868922092350801930
def w233 : Nat := 3675064084224570192
def w234 : Nat := 14757324615345540236
def w235 : Nat := 13902753821210214640
def w236 : Nat := 5764700982864794880
def w237 : Nat := 868152717679021132
def w238 : Nat := 18374878898484719360
def w239 : Nat := 18229630835441313960
def w240 : Nat := 12297922840961417130
def w241 : Nat := 12682047415876824814
def w242 : Nat := 5832180141780898032
def w243 : Nat := 1152915981547338490
def w244 : Nat := 12605204747216924398
def w245 : Nat := 264226388111440
def w246 : Nat := 4557430798604517162
def w247 : Nat := 13835287100519403600
def w248 : Nat := 15910334356028972236
def w249 : Nat := 10145638870722317516
def w250 : Nat := 14757412919873166556
def w251 : Nat := 6196672618750214378
def w252 : Nat := 17298590124267859984
def w253 : Nat := 6148891580017492048
def w254 : Nat := 12297900094814612218
def w255 : Nat := 67766131451019504
def w256 : Nat := 6148839559373590784
def w257 : Nat := 9847904513559283962
def w258 : Nat := 18062529557883977454
def w259 : Nat := 768443101964013294
def w260 : Nat := 768429031651148322
def w261 : Nat := 5764850293107907788
def w262 : Nat := 3612504973555937826
def w263 : Nat := 18446550563957985280
def w264 : Nat := 16909585770718358186
def w265 : Nat := 18446673709260324864
def w266 : Nat := 3074334541765819130
def w267 : Nat := 277953103592652
def w268 : Nat := 12297900026095135466
def w269 : Nat := 12297922033507565294
def w270 : Nat := 9992021900691950330
def w271 : Nat := 17908837185407744136
def w272 : Nat := 17361394228461047824
def w273 : Nat := 18446709855705096416
def w274 : Nat := 247252677353696
def w275 : Nat := 16203951463051821056
def w276 : Nat := 2242511139975921664
def w277 : Nat := 17149969068787297792
def w278 : Nat := 16141147358858633216
def w279 : Nat := 18446709924424573168
def w280 : Nat := 247321396830448
def w281 : Nat := 18446481294725419264
def w282 : Nat := 280375465148160
def w283 : Nat := 12297917343403276970
def w284 : Nat := 17216714844857569006
def w285 : Nat := 18369900232523579118
def w286 : Nat := 263882790727680
def w287 : Nat := 18446480195213791232
def w288 : Nat := 4679311413463761136
def w289 : Nat := 18446668211702184704
def w290 : Nat := 18446537661876225092
def w291 : Nat := 17601461820663854148
def w292 : Nat := 18446656117074276352
def w293 : Nat := 13763210471169638144
def w294 : Nat := 18446533246649843776
def w295 : Nat := 17222027762353630976
def w296 : Nat := 18446480263933267984
def w297 : Nat := 3472328296227680304
def w298 : Nat := 14916149568230969088
def w299 : Nat := 14974339614826793610
def w300 : Nat := 18374910784321932288
def w301 : Nat := 17361429550272098352
def w302 : Nat := 93458488382720
def w303 : Nat := 17361570837516300464
def w304 : Nat := 14699992179229646080
def w305 : Nat := 87960930242560
def w306 : Nat := 13889242541288620160
def w307 : Nat := 3472310635322155040
def w308 : Nat := 67554681621053600
def w309 : Nat := 1080968364425240320
def w310 : Nat := 17361553520208158960
def w311 : Nat := 18446686903399861248
def w312 : Nat := 13522827173100698538
def w313 : Nat := 17361429344113668096
def w314 : Nat := 6148895926524396612
def w315 : Nat := 18422743568820648874
def w316 : Nat := 307375364743889988
def w317 : Nat := 3689292520605548544
def w318 : Nat := 275608051448490
def w319 : Nat := 384213343299502080
def w320 : Nat := 18446476673340607692
def w321 : Nat := 13450768479534365354
def w322 : Nat := 12749885092893077744
def w323 : Nat := 15982393049595305420
def w324 : Nat := 1224997790627664128
def w325 : Nat := 18446639555680379120
def w326 : Nat := 13889336274654909888
def w327 : Nat := 6124914186347614464
def w328 : Nat := 14757183328101338124
def w329 : Nat := 16861734294521965056
def w330 : Nat := 18085025548613642986
def w331 : Nat := 6125139362893061580
def w332 : Nat := 18374755753182379776
def w333 : Nat := 6148838528581439504
def w334 : Nat := 18374739260507959296
def w335 : Nat := 12297904149263740586
def w336 : Nat := 18374967735588290508
def w337 : Nat := 12250052673067347456
def w338 : Nat := 67779377130163452
def w339 : Nat := 3689405108878272102
def w340 : Nat := 12250065867206883840
def w341 : Nat := 11574515615022510240
def w342 : Nat := 18374896490670767872
def w343 : Nat := 18374890993112627712
def w344 : Nat := 18374967151472738116
def w345 : Nat := 67625393962631408
def w346 : Nat := 67629809189012724
def w347 : Nat := 17510192167874769664
def w348 : Nat := 14757413950665317836
def w349 : Nat := 14757320492176935116
def w350 : Nat := 18440833009002938346
def w351 : Nat := 65866149587976426
def w352 : Nat := 1513232564892996864
def w353 : Nat := 8598835140628919040
def w354 : Nat := 17867455312940102640
def w355 : Nat := 9268620172311183600
def w356 : Nat := 8454716653984624640
def w357 : Nat := 13811061947366031274
def w358 : Nat := 18446674533894045888
def w359 : Nat := 18446720893771049706
def w360 : Nat := 12250048275020835328
def w361 : Nat := 6124918584394126592
def w362 : Nat := 16186184042337591456
def w363 : Nat := 14771525306237779968
def w364 : Nat := 18446674740052476144
def w365 : Nat := 212137024733424
def w366 : Nat := 3675205508907725808
def w367 : Nat := 11574498366433845488
def w368 : Nat := 18446730815145505776
def w369 : Nat := 17723337925807436272
def w370 : Nat := 17361588704580255984
def w371 : Nat := 12320418092956707578
def w372 : Nat := 12249828372695228928
def w373 : Nat := 12252651961505688074
def w374 : Nat := 12320422508183088894
def w375 : Nat := 12252643131052925442
def w376 : Nat := 4380943385415662796
def w377 : Nat := 18084955248588925690
def w378 : Nat := 18446517724638032418
def w379 : Nat := 211930866303168
def w380 : Nat := 52982716575792
def w381 : Nat := 14987698088401895424
def w382 : Nat := 6148838459861962752
def w383 : Nat := 14757448035525786828
def w384 : Nat := 14757184152735059148
def w385 : Nat := 12297847043378559674
def w386 : Nat := 2233819500556328704
def w387 : Nat := 261683767471616
def w388 : Nat := 18374705175647490304
def w389 : Nat := 1152939097061330944
def w390 : Nat := 17216713882784894478
def w391 : Nat := 18374702976624234240
def w392 : Nat := 13474975696904305408
def w393 : Nat := 12682330067674640384
def w394 : Nat := 242837450972380
def w395 : Nat := 8286749760128316160
def w396 : Nat := 18446655017562648320
def w397 : Nat := 18374774444880056320
def w398 : Nat := 15042252281972052160
def w399 : Nat := 243868243123660
def w400 : Nat := 18446556061516125440
def w401 : Nat := 17361464528485765120
def w402 : Nat := 15402545749803718080
def w403 : Nat := 18446515585744318512
def w404 : Nat := 224300372118528
def w405 : Nat := 14757170958595522764
def w406 : Nat := 70643622101056
def w407 : Nat := 18446667911054473914
def w408 : Nat := 14699898720741263360
def w409 : Nat := 18446725016939654826
def w410 : Nat := 74766790706176
def w411 : Nat := 57496538226377932
def w412 : Nat := 258290743306986
def w413 : Nat := 18446531872260308736
def w414 : Nat := 69269232566016
def w415 : Nat := 13455272147882261178
def w416 : Nat := 262413911912106
def w417 : Nat := 56075093029632
def w418 : Nat := 17294033679361818624
def w419 : Nat := 18446740556131335372
def w420 : Nat := 52776558145536
def w421 : Nat := 1080933180053143296
def w422 : Nat := 14757451334060670924
def w423 : Nat := 3689345297163694080
def w424 : Nat := 17216890491840147118
def w425 : Nat := 3675204478115574528
def w426 : Nat := 18422730374681112490
def w427 : Nat := 13889365961468866752
def w428 : Nat := 17216886368671541998
def w429 : Nat := 15914838024376868060
def w430 : Nat := 14757448241684217084
def w431 : Nat := 18446744069414584320

def s0_T : Nat := 434041037028460038
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w5,w1],[w2,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12306]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,3,2]]
def s1_d_1 : List (List Nat) := [[w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w6,w8,w5],[w2,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [801]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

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
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 256146137286574990
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(0,[(2,1,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(2,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7,8,9],[0,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,128,256,512]
def s4_QM : List Nat := [1,16,32,64,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1,12,11,14,15,17,19,21,7,23,24,18,6],[32,45,4,13,16,20,25,36,42,5,22,8,29,30,31,33],[34,35,10,43,44,48,9,26,27,28,37,38,39,40,41,46],[47,49,50]]
def s4_d_2 : List (List Nat) := [[w9,w5,w10],[w9,w11,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w6,w5,w13],[w9,w14,w4,w5],[w4,w6,w11,w15],[w9,w5,w1,w12],[w16,w6,w5,w12],[w6,w5,w10,w15],[w9,w3,w5,w12],[w9,w17,w5,w12],[w9,w14,w5,w12],[w6,w11,w15,w12],[w18,w6,w1,w19],[w20,w6,w5,w15],[w21,w6,w1,w15],[w9,w4,w1,w19],[w22,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [17493]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 15 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w23,w4,w6,w5,w15],[w24,w4,w6,w5,w15],[w4,w6,w5,w25,w15],[w4,w6,w5,w15,w26],[w4,w6,w0,w1,w15],[w4,w27,w6,w5,w15],[w28,w4,w6,w5,w15],[w29,w4,w6,w5,w15],[w9,w4,w6,w5,w12],[w4,w17,w6,w5,w15],[w14,w4,w6,w5,w15],[w30,w4,w6,w5,w15],[w6,w5,w1,w15,w12],[w3,w6,w5,w15,w12],[w9,w6,w5,w12],[w17,w6,w5,w15,w12],[w14,w6,w5,w15,w12],[w30,w6,w5,w15,w12],[w18,w6,w5,w1,w15],[w18,w3,w6,w5,w15],[w18,w6,w5,w19],[w3,w4,w6,w1,w15],[w4,w5,w1,w15,w31],[w9,w4,w5,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 15) (nx := s4_x_3) (decHints s4_P 68 [9030495286338050,8173666172713611796,13454850808458873266,1133476817834061844,1160540070616369932,11107]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w4,w6,w1,w15,w19],[w4,w6,w5,w15,w32],[w16,w4,w6,w5,w15],[w3,w21,w6,w5,w15],[w21,w6,w5,w15],[w3,w33,w6,w5,w15],[w4,w6,w5,w15,w34],[w35,w4,w6,w5,w15],[w3,w4,w5,w15,w31],[w9,w3,w4,w5,w15],[w9,w4,w6,w5,w31],[w36,w4,w6,w5,w15],[w4,w6,w5,w37,w15],[w9,w4,w6,w5,w19],[w4,w38,w6,w5,w15],[w39,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 15) (nx := s4_x_3) (decHints s4_P 28 [13959945955127530170,1347422947752673835,770]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 40 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := [[w4,w6,w8,w5,w15],[w40,w4,w6,w5,w15],[w4,w6,w5,w0,w15],[w4,w6,w5,w15,w12],[w6,w5,w15,w12],[w18,w6,w5,w15],[w4,w6,w5,w1,w15],[w3,w4,w6,w5,w15],[w4,w6,w5,w15,w31],[w9,w4,w6,w5,w15],[w4,w6,w5,w15,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 40) (nx := s4_x_4) (decHints s4_P 231 [3828919510486753504,2743581347498038305,220115631349957121,4260687281514573859,1225311159779983873,13019923784799496889,13991771151741006513,800199188603936285,8867046448354241564,6571627184092362619,14633158753256784099,3674986919215563260,14030902799516898139,2314869572533181234,15261345506997144652,4446692277101816596,7717416869660037483,2314916251121593361,16392499885463311212,3347216]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 11 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 11) (nx := s4_x_5) (decHints s4_P 26 [1851109202252021840,5527359727025027]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2]]
def s5_d_1 : List (List Nat) := [[w41,w42],[w2,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w41,w4,w5],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [4896]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 13744632839234567870
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,128]
def s6_QM : List Nat := [1,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_1 : List (List Nat) := [[w40,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w6,w0],[w40,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16782920098433788136
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128]
def s7_QM : List Nat := [1,2,4,16]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12459398484453797096
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,3,[0,1,2],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)]),(0,[(0,0,2)]),(1,[(1,0,2),(3,0,1)]),(0,[(2,0,2),(2,0,1)]),(1,[(3,0,1)]),(0,[(2,0,1)]),(1,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64,128,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,16,256,512,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 16 16 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,0,1,3,4,5,16,6,7,17,18,22,25,8,9,23],[24,27,10,11,19,20,21,26,28,30,31,32,33,47,12,14],[29,34,35,37,38,44,45,49,50,13,15,36,39,40,41,42],[43,46,48,51,52,53,54,55,56,57,58,59,60,61,62]]
def s8_d_3 : List (List Nat) := [[w44,w45,w6,w5],[w44,w3,w4,w5],[w4,w27,w46,w5],[w47,w6,w5,w0],[w9,w48,w4,w5],[w45,w17,w6,w5],[w45,w6,w49,w12],[w30,w45,w6,w12],[w45,w6,w50,w5],[w51,w4,w5,w15],[w4,w52,w17,w5],[w21,w6,w5,w12],[w51,w4,w5,w12],[w3,w53,w4,w5],[w54,w6,w55,w5],[w3,w4,w47,w5],[w9,w3,w4,w37],[w9,w3,w4,w56],[w57,w6,w5,w15],[w9,w57,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 8 [4268282334214372139]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 20 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w58,w4,w6,w5,w15],[w4,w6,w5,w25,w15],[w59,w4,w6,w5,w15],[w4,w60,w6,w5,w15],[w61,w40,w4,w6,w5],[w44,w40,w4,w6,w5],[w44,w4,w6,w5],[w40,w45,w6,w5,w15],[w3,w40,w4,w5,w15],[w45,w6,w5,w0,w15],[w4,w27,w6,w5,w15],[w4,w46,w6,w5,w0],[w9,w4,w6,w5,w0],[w48,w4,w6,w5,w15],[w45,w6,w5,w15,w12],[w45,w6,w5,w12],[w45,w4,w46,w6,w5],[w9,w45,w4,w6,w5],[w4,w17,w6,w5,w15],[w4,w6,w49,w5,w15],[w30,w4,w6,w5,w15],[w4,w52,w6,w5,w12],[w3,w4,w6,w5,w12],[w4,w17,w6,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 20) (nx := s8_x_3) (decHints s8_P 69 [4851369680277017346,12254729518008407141,3098495238198774194,13452926863642377003,14649137577180934439,60338539]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w4,w17,w6,w5],[w4,w6,w49,w5,w12],[w30,w4,w6,w5,w12],[w53,w4,w6,w5],[w54,w4,w52,w6,w5],[w3,w54,w4,w6,w5],[w4,w6,w55,w5,w15],[w3,w4,w52,w5,w15],[w4,w21,w6,w5,w15],[w9,w3,w4,w5,w15],[w9,w3,w4,w5],[w4,w6,w50,w5],[w4,w47,w6,w5,w15],[w4,w6,w5,w37,w15],[w4,w6,w56,w5,w15],[w9,w4,w47,w6,w5],[w4,w47,w6,w5],[w9,w4,w6,w5,w37],[w9,w4,w6,w56,w5],[w62,w4,w6,w5,w15],[w4,w38,w6,w5,w15],[w4,w63,w6,w5,w15],[w4,w64,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 20) (nx := s8_x_3) (decHints s8_P 91 [792999342078723072,8453260156850945460,16151791927786859356,4916588435890544561,159527120732010496,6051553693687684658,3684808437037927548,801]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ s8_d_4_1)
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 s8_l_4_1)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 47 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := [[w40,w4,w6,w5,w15],[w4,w6,w5,w0,w15],[w45,w4,w6,w5,w15],[w4,w6,w5,w15,w12],[w4,w6,w5,w12],[w54,w4,w6,w5],[w4,w52,w6,w5,w15],[w3,w4,w6,w5,w15],[w4,w46,w6,w5],[w9,w4,w6,w5,w15],[w9,w4,w6,w5],[w4,w6,w5,w15,w19],[w65,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 47) (nx := s8_x_4) (decHints s8_P 279 [13488292676790259218,6566552481606729907,4340362948836909346,12696493001618399947,5408879232224994833,8897725262478578097,3459046118161193996,15219844791034604547,15320200022180204048,93787505416155857,14387978340413550081,14612145340419592571,1216583373937446434,6566304335593740925,14754885485966691211,14441779437991677965,88331595057995808,14708812467410283826,4457669741834543106,5900556908080669963,1373653807327725019,16154414277433950223,13777031340814641,808452867]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 13 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 13) (nx := s8_x_5) (decHints s8_P 28 [12689659072640803105,3220551312496861371,898736]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 9404222468949967490
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,128]
def s9_QM : List Nat := [1,4,8,16,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,2,1]]
def s9_d_1 : List (List Nat) := [[w2,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w41,w4,w5],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 2 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 16766031342129178796
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[0,1,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,1,2)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(1,[(2,1,2),(2,0,2)]),(1,[(2,1,2)]),(0,[(2,0,1),(0,0,2)]),(1,[(2,0,2)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2),(1,0,2)]),(0,[(2,0,2),(0,0,1)]),(0,[(0,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7,11,13,14,15],[0,1,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,16,64,256,512,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 16 16 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,0,1,3,4,5,6,16,8,25,17,18,21,7,9,23],[24,28,10,11,19,20,22,26,27,30,31,32,33,47,12,15],[34,35,29,44,45,49,50,13,14,36,37,38,39,40,41,42],[43,46,48,51,52,53,54,55,56,57,58,59,60,61,62]]
def s10_d_3 : List (List Nat) := [[w61,w45,w6,w5],[w3,w61,w4,w5],[w9,w4,w27,w5],[w6,w50,w5,w0],[w48,w4,w46,w5],[w45,w53,w6,w5],[w45,w54,w6,w66],[w45,w54,w67,w6],[w45,w47,w6,w5],[w6,w55,w5,w12],[w3,w4,w17,w5],[w68,w4,w5,w15],[w53,w4,w52,w5],[w68,w54,w4,w5],[w54,w21,w6,w5],[w3,w4,w50,w5],[w3,w4,w46,w69],[w3,w70,w4,w46],[w71,w6,w5,w15],[w71,w46,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 8 [4268247149840186155]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 20 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w58,w4,w6,w5,w15],[w4,w6,w5,w25,w15],[w59,w4,w6,w5,w15],[w4,w60,w6,w5,w15],[w61,w40,w4,w6,w5],[w61,w4,w6,w5],[w44,w40,w4,w6,w5],[w40,w45,w6,w5,w15],[w3,w40,w4,w5,w15],[w45,w6,w5,w0,w15],[w4,w27,w6,w5,w15],[w4,w46,w6,w5,w0],[w9,w4,w6,w5,w0],[w48,w4,w6,w5,w15],[w45,w54,w6,w5,w15],[w45,w54,w6,w5],[w45,w4,w46,w6,w5],[w9,w45,w4,w6,w5],[w4,w52,w6,w5,w12],[w3,w4,w6,w5,w12],[w4,w17,w6,w5],[w53,w4,w6,w5,w15],[w4,w6,w5,w66,w15],[w67,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 20) (nx := s10_x_3) (decHints s10_P 71 [9756261571082850354,797572134698379322,8147540226236693659,8897619912303557403,3221200063859202395,214129782833]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w54,w53,w4,w6,w5],[w53,w4,w6,w5],[w54,w4,w6,w5,w66],[w54,w67,w4,w6,w5],[w54,w4,w52,w6,w5],[w3,w54,w4,w6,w5],[w4,w6,w55,w5,w15],[w3,w4,w52,w5,w15],[w4,w21,w6,w5,w15],[w3,w4,w46,w5,w15],[w3,w4,w46,w5],[w4,w6,w50,w5,w15],[w4,w6,w5,w69,w15],[w70,w4,w6,w5,w15],[w4,w46,w6,w50,w5],[w4,w6,w50,w5],[w4,w46,w6,w5,w69],[w70,w4,w46,w6,w5],[w4,w47,w6,w5],[w4,w6,w5,w72,w15],[w73,w4,w6,w5,w15],[w4,w74,w6,w5,w15],[w4,w75,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 20) (nx := s10_x_3) (decHints s10_P 88 [13490650447736942595,16955044669098562305,12835786904128031649,6634122329464716207,4613545512777490467,126947422314612475,3608282784534845520]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 47 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := [[w40,w4,w6,w5,w15],[w4,w6,w5,w0,w15],[w45,w4,w6,w5,w15],[w4,w6,w5,w12],[w54,w4,w6,w5,w15],[w54,w4,w6,w5],[w4,w52,w6,w5,w15],[w3,w4,w6,w5,w15],[w4,w46,w6,w5,w15],[w4,w46,w6,w5],[w9,w4,w6,w5],[w4,w6,w76,w5,w15],[w77,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 47) (nx := s10_x_4) (decHints s10_P 275 [122630297272913426,12831119337160114363,12953409266786374181,10592520297317010220,1491025741372727921,2021126105220197913,7930487404020631521,12745500515987366449,1369150362636779806,15225882895794156304,1644246833418694165,220151677494543559,13910349385531400752,14463509980214660642,15069814750561094086,3085983007803192088,15217666576873597966,895572141447277787,197065670169276930,5900311455782014928,3472557823272011115,1377541894738874147,13514162415153679,14692403]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 13 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 13) (nx := s10_x_5) (decHints s10_P 28 [12329079040649556257,3220119205004360475,7012571]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 7957419012188434030
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64]
def s11_QM : List Nat := [1,16,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2,3]]
def s11_d_1 : List (List Nat) := [[w33,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w42,w4,w6],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12801]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 2930762177393207468
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(0,[(2,0,2)]),(2,[(0,0,2)]),(0,[(0,1,2)]),(2,[(2,0,2)]),(2,[(2,0,1)]),(0,[(0,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,11,13],[0,1,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,128,2048,8192]
def s12_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,2,3,0,11,12,13,15,17,18,21,4,14,16,20,22],[23,10,37,5,6,19,24,9,25,29,30,31,32,8,39,40],[7,26,27,28,33,34,35,36,38,41,42,43,44,45,46,47],[48,49,50]]
def s12_d_2 : List (List Nat) := [[w3,w4,w78],[w3,w79,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w3,w41,w42,w15],[w9,w41,w42,w5],[w42,w6,w5,w80],[w81,w4,w46,w5],[w3,w42,w4,w46],[w82,w4,w6,w5],[w2,w3,w4,w46],[w4,w6,w78,w5],[w83,w4,w6,w5],[w84,w4,w5,w15],[w3,w70,w4,w15],[w3,w4,w46,w69],[w3,w70,w4,w46],[w79,w6,w5,w15],[w79,w46,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [21828]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 15 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w85,w4,w6,w5,w15],[w4,w6,w5,w86,w15],[w87,w4,w6,w5,w15],[w88,w4,w6,w5,w15],[w41,w42,w6,w5,w15],[w3,w41,w4,w5,w15],[w9,w41,w4,w5],[w2,w42,w6,w5,w15],[w81,w4,w6,w5,w15],[w42,w89,w6,w5,w15],[w42,w4,w52,w6,w15],[w3,w42,w4,w6,w15],[w42,w4,w46,w6,w5],[w9,w42,w4,w6,w5],[w4,w90,w6,w5,w15],[w2,w4,w6,w5,w91],[w2,w4,w6,w5,w80],[w4,w6,w5,w80],[w2,w4,w52,w6,w15],[w2,w3,w4,w6,w15],[w2,w4,w46,w6,w5],[w9,w2,w4,w6,w5],[w92,w4,w6,w5,w15],[w4,w6,w5,w93,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 15) (nx := s12_x_3) (decHints s12_P 54 [801838874474131984,259820877837041675,2721887356409983092,1297506745046999595]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w94,w4,w6,w5,w15],[w95,w4,w6,w5,w15],[w3,w4,w52,w5,w15],[w33,w4,w6,w5,w15],[w3,w4,w46,w5,w15],[w3,w4,w46,w5],[w96,w4,w6,w5,w15],[w4,w6,w5,w69,w15],[w70,w4,w6,w5,w15],[w96,w4,w46,w6,w5],[w4,w46,w6,w5,w69],[w70,w4,w46,w6,w5],[w97,w4,w6,w5,w15],[w73,w4,w6,w5,w15],[w98,w4,w6,w5,w15],[w4,w75,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 15) (nx := s12_x_3) (decHints s12_P 43 [9727794578628621232,11533757935169592139,6561762572037373106,131586]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 40 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := [[w41,w4,w6,w5,w15],[w42,w4,w6,w5,w15],[w2,w4,w6,w5,w15],[w89,w4,w6,w5,w15],[w4,w52,w6,w5,w15],[w3,w4,w6,w5,w15],[w4,w46,w6,w5,w15],[w4,w46,w6,w5],[w9,w4,w6,w5],[w4,w6,w76,w5,w15],[w77,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 40) (nx := s12_x_4) (decHints s12_P 233 [230265367439871536,304415946987733875,12939091808488733360,7176971697050139187,14014091631380388608,14033709912353203096,3727901606885204754,4378415904104440635,8863120428093652666,1234233120479469792,14105802331002700466,13979491080580833284,2310643493101374767,7735809779371287057,2162803337321278220,16176962915853537356,5562541512447278001,2166809841288356371,2387215459644420898,14754081]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 11 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 11) (nx := s12_x_5) (decHints s12_P 26 [12714527180591542324,45339120755578882]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 9260105081817301122
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128,32768]
def s13_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2016]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 13762647512626151166
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s14_QM : List Nat := [1,256,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 7 13 3 8 78536544841 549755813887 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2016]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12451517064844979404
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12298392341016521388
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12451583087082268888
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,7,[4,3,1,0],true) := mkSlice (w := 4) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (281470681808895,7,[1,2,0,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (6148914691236517205,7,[1,2,4,3],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (3689348814741910323,5,[2,0,3,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (264913582878960,4,[0,3,1],true) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (3472328296227680304,4,[4,0,3],true) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (5787213827046133840,4,[3,4,1],true) := mkSlice (w := 4) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (1095216660735,3,[1,2,0],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,7,[4,3,1,0],true),(18374966859414961920,7,[0,1,2,4],false),(281470681808895,7,[1,2,0,3],false),(6148914691236517205,7,[1,2,4,3],false),(3689348814741910323,5,[2,0,3,4],false),(14757395258967641292,5,[0,2,4,3],false),(280375465148160,4,[0,1,2],false),(264913582878960,4,[0,3,1],true),(56294136361779,4,[2,0,3],false),(14699973487531969536,4,[0,2,4],false),(3472328296227680304,4,[4,0,3],true),(6124988953138320640,4,[1,2,4],false),(5787213827046133840,4,[3,4,1],true),(4919131752989213764,4,[2,4,3],false),(18446462603027742720,4,[0,1,2,3],false),(71777214294589695,4,[1,2,0,4],false),(18374686483949813760,3,[0,1,2],false),(1095216660735,3,[1,2,0],false),(17361376567555522560,3,[0,1,3],false),(23925738098196565,3,[1,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(0,[(1,2,3)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(3,[(2,0,2),(3,4,3)]),(2,[(1,0,2),(0,4,1)]),(3,[(0,0,1)]),(3,[(2,1,3),(0,0,1)]),(7,[(1,0,2)]),(3,[(0,0,1),(2,1,2)]),(0,[(1,2,3),(0,4,1)]),(3,[(0,0,3)]),(0,[(2,1,2),(2,4,3)]),(2,[(0,1,3)]),(3,[(0,1,3)]),(1,[(2,2,3)]),(3,[(2,1,2)]),(3,[(0,1,3),(1,0,2)]),(2,[(2,1,2),(2,4,0)]),(3,[(2,0,2)]),(3,[(2,0,2),(0,1,3)]),(2,[(1,0,2),(0,1,3)]),(3,[(2,1,2),(0,1,3)]),(3,[(2,0,2),(0,1,3),(2,1,2)]),(2,[(1,0,2),(2,1,3)]),(3,[(2,0,2),(2,1,2)]),(3,[(0,1,3),(3,4,0)]),(0,[(1,2,3),(2,4,1)]),(0,[(3,0,1)]),(2,[(2,1,3)]),(3,[(3,2,3),(3,4,1)]),(3,[(3,2,3)]),(13,[(0,0,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(2,1,2),(1,4,2)]),(2,[(0,1,3),(1,4,0)]),(7,[(1,0,2),(1,1,2)]),(0,[(1,1,3),(1,4,2)]),(0,[(1,0,1)]),(10,[(2,0,1)]),(3,[(2,1,3)]),(1,[(3,0,1),(3,4,2)]),(8,[(2,0,2)]),(1,[(2,1,3),(2,4,0)]),(1,[(3,0,1)]),(1,[(3,0,2)]),(2,[(2,1,2),(0,1,3)]),(8,[(2,0,1),(0,0,2)]),(8,[(0,0,2)]),(1,[(3,0,1),(3,0,2)]),(2,[(2,0,2),(2,1,2)]),(3,[(0,1,2)]),(1,[(3,0,1),(1,1,2),(3,0,2)]),(1,[(3,0,1),(1,4,2)]),(1,[(3,0,2),(0,4,1)]),(0,[(2,1,3)]),(0,[(2,1,3),(1,2,3)]),(0,[(1,0,3)]),(10,[(1,0,1)]),(2,[(2,1,2)]),(1,[(3,0,2),(1,0,3)]),(2,[(2,1,2),(0,1,2)]),(0,[(1,1,3)]),(1,[(3,0,2),(1,0,2)]),(3,[(0,0,2)]),(3,[(0,0,2),(0,0,1)]),(0,[(3,0,1),(1,4,3)]),(0,[(1,0,3),(2,1,3)]),(0,[(1,1,3),(2,4,3)]),(11,[(0,0,2)]),(0,[(2,1,2)]),(0,[(2,1,2),(1,1,3)]),(11,[(2,0,1)]),(0,[(2,1,3),(1,0,3),(2,1,2)]),(3,[(0,1,3),(0,0,2)]),(1,[(1,0,3)]),(0,[(2,1,3),(2,1,2)]),(3,[(2,0,2),(0,1,2)]),(3,[(0,1,2),(3,4,1)]),(7,[(2,0,2)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,0,3),(2,1,2)]),(2,[(3,0,1),(2,1,2)]),(9,[(3,0,1),(1,0,2)]),(2,[(3,0,3),(2,1,2)]),(3,[(0,0,1),(2,4,2)]),(10,[(1,0,2)]),(0,[(1,0,3),(2,4,1)]),(1,[(1,0,3),(0,4,1)]),(2,[(3,0,3),(3,4,2)]),(2,[(3,0,3),(0,0,2),(2,1,2)]),(3,[(0,1,3),(3,4,2)]),(2,[(0,0,2),(2,1,2)]),(3,[(0,2,3)]),(13,[(0,1,2)]),(2,[(0,2,3)]),(1,[(3,1,2),(3,0,2)]),(3,[(0,0,3),(3,4,1)]),(0,[(2,1,2),(1,4,3)]),(0,[(2,1,2),(1,4,0)]),(0,[(1,0,2),(2,4,3)]),(0,[(1,0,2)]),(3,[(2,0,2),(3,4,1)]),(1,[(2,1,3),(3,0,2)]),(1,[(2,1,3),(1,4,2)]),(1,[(2,1,3),(1,1,2),(3,0,2)]),(0,[(2,0,3)]),(1,[(1,1,2),(3,0,2)]),(2,[(0,1,3),(2,4,0)]),(1,[(1,2,3)]),(2,[(3,2,3)]),(0,[(2,1,3),(1,4,2)]),(2,[(3,2,3),(1,4,0)]),(11,[(0,0,1)]),(9,[(1,0,2)]),(11,[(2,0,2)]),(3,[(0,0,2),(0,0,3)]),(1,[(1,0,2)]),(2,[(3,2,3),(3,4,1)]),(13,[(2,0,2)]),(11,[(0,0,1),(0,0,2)]),(1,[(0,1,2),(1,0,3)]),(2,[(3,0,3),(3,4,1)]),(7,[(2,1,2)]),(3,[(2,1,3),(0,0,2)]),(1,[(0,1,2)]),(2,[(3,0,3)]),(1,[(2,1,3)]),(2,[(0,1,3),(3,4,2)]),(1,[(1,0,3),(2,4,2)]),(3,[(0,0,2),(0,1,2)]),(2,[(0,1,2)]),(1,[(0,1,2),(1,4,0)]),(1,[(2,1,3),(1,4,0)]),(3,[(0,0,1),(3,4,2)]),(0,[(1,0,3),(2,4,2)]),(1,[(3,0,3)]),(2,[(3,0,1),(3,4,2)]),(2,[(3,0,1)]),(3,[(0,0,2),(2,0,2)]),(3,[(2,1,3),(2,0,2)]),(2,[(0,0,2),(0,1,2)]),(2,[(3,0,2),(3,4,1)]),(2,[(3,0,2),(0,1,3)]),(2,[(2,1,3),(3,0,2)]),(3,[(0,1,3),(1,4,2)]),(1,[(1,0,3),(0,4,2)]),(2,[(0,1,3),(1,4,2)]),(0,[(1,0,3),(0,4,1)]),(1,[(2,2,3),(1,4,0)]),(0,[(1,1,2),(2,4,3)]),(3,[(2,1,2),(3,4,0)]),(3,[(3,2,3),(3,4,0)]),(3,[(0,2,3),(3,4,1)]),(3,[(0,0,1),(0,4,2)]),(3,[(0,0,3),(3,4,2)]),(3,[(0,0,2),(3,4,1)]),(3,[(2,1,2),(0,0,2),(0,1,3)]),(3,[(2,1,2),(0,0,2)]),(1,[(2,1,2),(1,0,3)]),(0,[(2,1,3),(1,1,2),(1,0,3)]),(3,[(0,1,2),(3,4,0)]),(2,[(3,0,1),(0,4,2)]),(0,[(2,0,3),(1,2,3)]),(0,[(2,1,2),(2,0,3)]),(1,[(3,0,3),(3,4,1)]),(1,[(3,0,3),(1,1,2)]),(1,[(2,1,2),(3,0,3)]),(0,[(2,0,3),(1,1,2)]),(3,[(0,0,1),(1,4,2)]),(2,[(3,0,1),(1,4,2)]),(9,[(3,0,2)]),(3,[(0,0,3),(1,4,2)]),(2,[(3,0,3),(1,4,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,2),(0,4,1)]),(1,[(2,1,3),(3,4,2)]),(7,[(1,1,2)]),(0,[(1,1,3),(1,1,2)]),(2,[(2,1,3),(1,4,0)]),(1,[(1,0,2),(1,1,2)]),(1,[(2,1,2),(1,4,0)]),(1,[(2,1,2)]),(0,[(1,0,1),(2,4,3)]),(0,[(3,0,1),(1,4,2)]),(1,[(2,1,2),(2,4,0)]),(0,[(1,1,3),(2,4,2)]),(0,[(2,1,3),(1,1,2)]),(1,[(2,2,3),(3,4,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,6,7,11,13,14,15,18,19,22,23,26,27,29,31],[0,1,2,5,8,9,10,12,16,17,20,21,24,25,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,64,128,2048,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912,2147483648]
def s17_QM : List Nat := [1,2,4,32,256,512,1024,4096,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 210 210 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[10,8,9,13,7,6,16,18,11,12,4,17,5,19,14,0],[15,1,2,3,51,78,33,77,32,55,95,134,45,89,41,68],[87,80,59,107,66,20,155,146,90,108,27,25,35,50,38,147],[111,139,23,75,47,36,165,119,21,67,65,71,30,103,168,142],[34,133,153,121,62,79,39,135,101,82,48,130,60,126,106,52],[58,166,84,63,128,145,113,210,237,254,114,24,212,235,266,275],[93,31,217,236,268,198,42,64,167,211,218,226,227,253,263,267],[26,81,339,158,213,215,216,221,222,224,252,255,260,83,331,387],[156,137,214,223,225,228,229,240,241,247,249,257,264,265,272,273],[277,302,305,335,340,341,359,360,554,40,96,22,151,230,231,234],[244,256,259,269,271,278,290,292,294,301,307,336,337,355,362,383],[395,399,404,149,141,148,512,44,219,143,238,245,246,251,258,262],[270,274,276,288,291,293,308,309,338,344,347,351,354,363,365,366],[367,369,370,374,386,389,391,397,406,467,472,594,635,666,115,118],[122,129,220,232,233,243,248,99,261,92,105,279,280,287,300,306],[310,319,320,323,326,330,333,334,342,345,349,357,361,364,373,378],[379,385,388,392,401,405,407,408,410,412,418]]
def s17_d_2 : List (List Nat) := [[w99,w45,w100],[w101,w102,w100]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [60909]) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3_0 : List (List Nat) := [[w103,w104,w5,w105],[w106,w104,w8,w105],[w107,w102,w6,w108],[w102,w6,w109,w110],[w107,w102,w6,w109],[w102,w111,w6,w112],[w113,w102,w6,w112],[w101,w114,w6,w76],[w101,w115,w6,w116],[w101,w114,w6,w116],[w101,w104,w6,w105],[w101,w117,w104,w6],[w118,w45,w111,w112],[w45,w76,w100,w108],[w99,w117,w45,w111],[w45,w76,w119,w108],[w113,w99,w45,w105],[w120,w45,w104,w105],[w67,w121,w111,w108],[w122,w67,w6,w108],[w67,w123,w76,w108],[w124,w67,w76,w108],[w106,w99,w67,w6],[w54,w52,w111,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_0 : LevelN true s17_T 3 s17_d_3_0 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 6 [1008485395534371871,200]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_1 : List (List Nat) := [[w54,w121,w111,w125],[w54,w126,w109,w5],[w101,w99,w67,w6],[w99,w127,w5,w105],[w128,w6,w116,w108],[w99,w54,w129,w6],[w130,w6,w112,w131],[w132,w129,w6,w76],[w133,w6,w134,w76],[w133,w76,w135,w108],[w129,w76,w135,w108],[w136,w129,w76,w108],[w101,w99,w137,w6],[w99,w102,w129,w6],[w138,w4,w111,w112],[w99,w4,w121,w111],[w4,w121,w111,w112],[w139,w6,w109,w76],[w101,w102,w6,w140],[w102,w5,w100,w108],[w101,w117,w102,w111],[w99,w4,w5,w100],[w101,w4,w76,w100],[w94,w6,w141,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_1 : LevelN true s17_T 3 s17_d_3_1 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 10 [14857355254743990495,15595240288452]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_2 : List (List Nat) := [[w101,w142,w6,w141],[w101,w114,w6,w141],[w113,w101,w102,w105],[w99,w102,w6,w143],[w94,w123,w76,w108],[w144,w104,w6,w15],[w101,w102,w123,w76],[w101,w102,w6,w145],[w102,w6,w134,w146],[w107,w102,w6,w134],[w102,w135,w108,w146],[w101,w102,w135,w108],[w144,w102,w6,w108],[w101,w130,w6,w76],[w130,w6,w112,w108],[w101,w142,w123,w76],[w144,w104,w6,w76],[w106,w127,w72,w105],[w127,w104,w5,w105],[w127,w129,w76,w105],[w106,w4,w147,w116]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_2 : LevelN true s17_T 3 s17_d_3_2 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [590217305154051631]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3 : List (List Nat) := (s17_d_3_0 ++ (s17_d_3_1 ++ s17_d_3_2))
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := (LevelN_append s17_l_3_0 (LevelN_append s17_l_3_1 s17_l_3_2))
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 69 = s17_d_3.length := by decide +kernel
def s17_d_4_0 : List (List Nat) := [[w148,w4,w6,w149,w131],[w65,w150,w6,w149,w131],[w4,w76,w5,w119,w131],[w103,w129,w6,w8,w76],[w106,w4,w6,w76,w151],[w103,w152,w4,w5,w105],[w103,w106,w4,w76,w105],[w103,w106,w73,w4,w76],[w153,w4,w6,w154,w131],[w155,w4,w5,w105,w131],[w104,w8,w5,w105,w131],[w106,w152,w4,w8,w105],[w129,w8,w76,w105,w131],[w73,w129,w8,w76,w131],[w106,w153,w4,w6,w156],[w129,w6,w8,w76,w156],[w157,w58,w45,w76,w108],[w58,w45,w76,w105,w108],[w58,w45,w72,w105,w131],[w158,w45,w111,w76,w108],[w158,w45,w111,w125,w15],[w73,w158,w45,w76,w108],[w102,w45,w6,w109,w5],[w102,w123,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 9 [9443483474736589855,191177293359]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w124,w102,w5,w15,w108],[w102,w6,w109,w5,w108],[w102,w6,w109,w5],[w118,w102,w111,w5,w108],[w159,w102,w6,w15,w108],[w160,w102,w111,w6,w5],[w114,w6,w5,w15,w108],[w113,w160,w102,w6,w5],[w161,w102,w6,w5,w108],[w162,w6,w5,w15,w108],[w159,w163,w6,w15,w108],[w164,w6,w5,w15,w108],[w165,w6,w5,w15,w108],[w4,w6,w166,w76,w131],[w167,w4,w6,w76,w131],[w168,w6,w76,w131,w169],[w4,w6,w170,w76,w131],[w101,w45,w4,w6,w116],[w101,w4,w6,w76,w116],[w101,w4,w6,w116],[w101,w120,w4,w76,w105],[w101,w4,w76,w135,w131],[w101,w136,w4,w76,w131],[w101,w168,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 18 [12760755566029091119,17854084181349344240,36536306]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w101,w152,w4,w6,w105],[w107,w4,w6,w76,w131],[w101,w152,w117,w4,w6],[w101,w171,w4,w6,w76],[w45,w6,w109,w76,w131],[w172,w45,w6,w76,w108],[w73,w45,w76,w108,w173],[w174,w45,w6,w76,w108],[w175,w45,w6,w76,w108],[w175,w176,w6,w15,w108],[w45,w6,w177,w108],[w178,w45,w6,w5,w179],[w45,w6,w116,w15,w108],[w45,w6,w76,w116,w108],[w45,w6,w116,w108],[w120,w45,w76,w105,w108],[w120,w99,w45,w6,w76],[w180,w45,w6,w76,w108],[w132,w45,w6,w76,w131],[w45,w6,w181,w105,w108],[w152,w45,w6,w105,w108],[w45,w6,w76,w145,w131],[w45,w6,w134,w76,w131],[w152,w117,w45,w6,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 20 [12747204736332031919,17910489304744340290,60704]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w45,w76,w135,w131,w108],[w136,w45,w76,w131,w108],[w182,w45,w6,w76,w183],[w45,w184,w6,w76,w183],[w99,w185,w6,w76,w131],[w99,w186,w6,w76,w131],[w99,w182,w45,w6,w76],[w99,w45,w184,w6,w76],[w187,w45,w6,w76,w108],[w188,w45,w6,w76,w108],[w157,w45,w46,w76,w108],[w189,w45,w6,w76,w108],[w45,w6,w76,w190],[w107,w45,w6,w15,w108],[w45,w6,w109,w76,w108],[w45,w6,w109,w125,w15],[w191,w45,w6,w109,w5],[w45,w6,w109,w110,w15],[w107,w45,w6,w109,w15],[w45,w6,w109,w76,w5],[w45,w6,w109,w76],[w65,w45,w6,w109,w5],[w118,w45,w111,w76,w108],[w118,w45,w111,w125,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 20 [4697006406559631740,12733733518475995915,29360]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w160,w118,w45,w111,w5],[w99,w118,w45,w6,w108],[w45,w6,w140,w15,w108],[w45,w111,w6,w76,w192],[w160,w45,w111,w6,w76],[w45,w6,w76,w140,w108],[w117,w45,w111,w76,w108],[w45,w111,w6,w76,w183],[w99,w45,w111,w6,w76],[w45,w111,w6,w193,w15],[w45,w111,w6,w112,w15],[w122,w45,w6,w15,w108],[w73,w45,w76,w108,w194],[w122,w45,w6,w76,w108],[w45,w6,w195,w108],[w160,w45,w6,w5,w196],[w45,w6,w141,w15,w108],[w113,w160,w45,w6,w76],[w45,w6,w76,w141,w108],[w45,w6,w141,w108],[w113,w45,w76,w105,w108],[w113,w99,w45,w6,w76],[w113,w45,w6,w112,w15],[w45,w6,w76,w197,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 38 [17121351044127678687,15690047937766887211,5714293475607048894,2377570934689280697,17311816261641457451,29619]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w157,w45,w198,w76,w108],[w191,w45,w6,w199,w108],[w45,w6,w199,w31,w108],[w45,w123,w76,w15,w108],[w124,w45,w76,w15,w108],[w99,w185,w6,w15,w108],[w99,w186,w6,w15,w108],[w191,w99,w45,w6,w108],[w99,w45,w6,w31,w108],[w132,w45,w6,w76,w108],[w45,w6,w199,w105,w108],[w99,w45,w6,w105,w108],[w45,w6,w76,w145,w108],[w45,w6,w76,w200,w108],[w45,w6,w76,w201],[w45,w6,w134,w76,w108],[w45,w6,w134,w76],[w99,w117,w45,w6,w108],[w45,w76,w135,w108],[w136,w45,w76,w108],[w45,w6,w199,w183],[w45,w123,w76,w108],[w124,w45,w76,w108],[w99,w185,w6,w76,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 33 [8218976360905898319,4571733195168591935,3132022830949003966,306984744903]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w99,w186,w6,w76,w108],[w45,w6,w202,w15,w108],[w45,w6,w125,w15,w203],[w45,w6,w204,w15,w108],[w45,w125,w135,w15,w108],[w136,w45,w125,w15,w108],[w189,w6,w205,w76,w131],[w206,w45,w4,w6,w207],[w45,w6,w116,w72,w131],[w114,w45,w6,w76,w131],[w182,w45,w4,w6,w116],[w45,w115,w6,w116,w131],[w114,w45,w6,w116,w131],[w45,w4,w6,w116,w108],[w45,w208,w4,w6,w116],[w120,w45,w72,w105,w131],[w120,w152,w45,w4,w105],[w45,w6,w72,w209,w131],[w45,w6,w76,w210,w131],[w45,w6,w76,w211,w131],[w45,w123,w76,w72,w131],[w124,w45,w76,w72,w131],[w45,w6,w212,w105,w131],[w45,w104,w6,w105,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 20 [15561923733927161913,17294174236964738918,81786]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_7 : List (List Nat) := [[w152,w45,w4,w6,w213],[w117,w45,w104,w6,w131],[w54,w111,w214,w15,w108],[w67,w121,w6,w131,w108],[w67,w6,w109,w5,w131],[w67,w6,w76,w108,w173],[w67,w6,w215,w15,w108],[w216,w6,w5,w15,w108],[w67,w6,w5,w179,w108],[w120,w67,w6,w76,w108],[w138,w67,w52,w6,w108],[w67,w52,w111,w15,w108],[w157,w67,w52,w15,w108],[w67,w52,w6,w217,w108],[w67,w121,w6,w108],[w67,w6,w109,w5,w108],[w67,w6,w109,w5],[w118,w67,w111,w5,w108],[w218,w67,w6,w5,w108],[w67,w111,w6,w76,w108],[w219,w6,w5,w15,w108],[w67,w6,w76,w108,w194],[w67,w6,w220,w15,w108],[w67,w6,w5,w221,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_7 : LevelN true s17_T 4 s17_d_4_7 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 20 [6988602417240345663,7884970666307681919,795928705045285455]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_8 : List (List Nat) := [[w222,w6,w5,w15,w108],[w67,w6,w5,w196,w108],[w113,w67,w6,w76,w108],[w67,w223,w6,w15,w108],[w157,w67,w6,w76,w108],[w67,w6,w76,w105,w108],[w73,w67,w6,w76,w108],[w67,w6,w76,w108,w183],[w99,w67,w6,w76,w108],[w3,w67,w6,w217,w108],[w67,w6,w199,w5,w108],[w161,w67,w6,w5,w108],[w54,w6,w109,w5,w224],[w106,w54,w6,w109,w5],[w225,w6,w5,w15,w108],[w54,w6,w116,w5,w108],[w120,w99,w54,w6,w5],[w99,w226,w6,w5,w131],[w99,w67,w6,w5,w131],[w106,w99,w54,w6,w5],[w54,w227,w6,w5,w108],[w138,w54,w111,w5,w108],[w157,w138,w54,w5,w108],[w228,w54,w6,w5,w217]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_8 : LevelN true s17_T 4 s17_d_4_8 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 16 [15039859687197965327,12649187145127343830,24]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_9 : List (List Nat) := [[w160,w54,w52,w111,w5],[w54,w229,w6,w5,w108],[w230,w54,w6,w5,w108],[w54,w121,w111,w5,w108],[w54,w121,w6,w125,w108],[w107,w54,w6,w5,w108],[w54,w6,w109,w125,w5],[w54,w6,w109,w5,w146],[w101,w54,w6,w109,w5],[w231,w54,w6,w109,w5],[w54,w229,w6,w109,w5],[w54,w6,w109,w5,w110],[w232,w54,w6,w109,w5],[w107,w54,w6,w109,w5],[w118,w54,w111,w125,w5],[w101,w118,w54,w111,w5],[w233,w54,w6,w5,w108],[w118,w54,w234,w5,w108],[w159,w54,w6,w76,w108],[w54,w235,w6,w5,w108],[w54,w6,w5,w140,w108],[w99,w54,w111,w6,w5],[w101,w54,w111,w6,w76],[w122,w54,w6,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_9 : LevelN true s17_T 4 s17_d_4_9 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 32 [8039200555422054831,17492175769008300276,17492184633758106402,14034464886838444834,777166963506]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_10 : List (List Nat) := [[w54,w6,w141,w5,w108],[w113,w99,w54,w6,w5],[w54,w223,w6,w76,w108],[w54,w123,w76,w5,w108],[w124,w54,w76,w5,w108],[w101,w99,w54,w6,w76],[w99,w226,w6,w5,w108],[w99,w236,w6,w5,w108],[w99,w67,w6,w5,w108],[w99,w54,w6,w125,w5],[w101,w99,w54,w6,w5],[w237,w54,w5,w31,w108],[w54,w125,w5,w135,w108],[w67,w6,w5,w238,w108],[w54,w6,w5,w239,w217],[w106,w54,w4,w6,w116],[w228,w240,w6,w5,w15],[w129,w46,w6,w76,w108],[w99,w4,w121,w6,w131],[w106,w4,w6,w109,w76],[w133,w6,w109,w5,w15],[w106,w99,w118,w4,w6],[w118,w129,w6,w76,w108],[w241,w6,w76,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_10 : LevelN true s17_T 4 s17_d_4_10 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 15 [3424287606101202443,25960874744]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_11 : List (List Nat) := [[w242,w6,w5,w15,w108],[w99,w127,w6,w5,w15],[w127,w76,w5,w105,w108],[w99,w127,w6,w76,w5],[w225,w6,w5,w179,w108],[w102,w6,w116,w5,w108],[w114,w6,w76,w5,w108],[w115,w6,w116,w5,w108],[w114,w6,w116,w5,w108],[w120,w102,w5,w105,w108],[w120,w99,w102,w6,w5],[w120,w99,w4,w5,w105],[w129,w111,w6,w76,w108],[w208,w223,w6,w76,w108],[w157,w129,w6,w76,w108],[w99,w243,w4,w6,w15],[w99,w4,w129,w6,w15],[w106,w99,w54,w4,w6],[w106,w102,w6,w105,w108],[w99,w102,w6,w108,w224],[w106,w99,w102,w6,w108],[w99,w102,w6,w131,w146],[w99,w130,w6,w5,w131],[w99,w102,w6,w112,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_11 : LevelN true s17_T 4 s17_d_4_11 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 24 [3390033976421715467,858793176271419383,18306569401613073695,154271127763179]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_12 : List (List Nat) := [[w106,w99,w102,w6,w5],[w106,w132,w4,w6,w76],[w129,w198,w6,w76,w108],[w99,w168,w6,w5,w131],[w168,w6,w76,w108,w224],[w106,w168,w6,w76,w108],[w106,w99,w4,w6,w105],[w129,w6,w76,w105,w108],[w106,w4,w6,w76,w145],[w106,w244,w6,w76,w108],[w73,w129,w6,w76,w108],[w4,w6,w134,w76,w224],[w106,w4,w6,w134,w76],[w106,w99,w117,w4,w6],[w117,w129,w6,w76,w108],[w4,w76,w135,w108,w224],[w106,w4,w76,w135,w108],[w4,w76,w135,w131,w146],[w106,w136,w4,w76,w108],[w129,w6,w199,w76,w108],[w4,w129,w6,w76,w183],[w99,w129,w6,w76,w108],[w101,w99,w208,w6,w76],[w245,w99,w4,w6,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_12 : LevelN true s17_T 4 s17_d_4_12 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 27 [13046561798282868911,8046508326012259824,5171831072304459957,85522789]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_13 : List (List Nat) := [[w99,w243,w4,w6,w76],[w99,w4,w129,w6,w76],[w106,w99,w4,w6,w72],[w106,w99,w102,w4,w6],[w4,w5,w119,w15,w108],[w160,w138,w4,w111,w5],[w246,w4,w111,w5,w15],[w4,w52,w111,w112,w15],[w42,w247,w6,w15,w108],[w4,w247,w6,w76,w108],[w4,w121,w111,w76,w108],[w4,w121,w111,w125,w15],[w160,w4,w121,w111,w5],[w99,w4,w121,w6,w108],[w107,w4,w6,w76,w108],[w101,w4,w6,w109,w76],[w4,w126,w109,w5,w15],[w139,w6,w109,w5,w15],[w4,w6,w109,w76,w110],[w107,w4,w6,w109,w76],[w99,w118,w4,w111,w5],[w101,w118,w4,w111,w76],[w101,w99,w118,w4,w6],[w159,w89,w6,w76,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_13 : LevelN true s17_T 4 s17_d_4_13 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 29 [17991804584460177220,17356750868433925818,2517846395835649530,13940033445094919947,1657206002]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_14 : List (List Nat) := [[w99,w159,w4,w6,w15],[w159,w142,w6,w76,w108],[w159,w102,w6,w76,w108],[w159,w4,w6,w76,w183],[w99,w159,w4,w6,w76],[w102,w6,w5,w140,w108],[w117,w102,w111,w5,w108],[w99,w102,w111,w6,w5],[w101,w102,w111,w6,w76],[w101,w4,w6,w76,w140],[w4,w76,w5,w100,w108],[w99,w117,w4,w111,w5],[w101,w117,w4,w111,w76],[w101,w129,w111,w6,w76],[w122,w102,w6,w5,w108],[w4,w76,w5,w119,w108],[w225,w6,w5,w196,w108],[w89,w6,w141,w5,w108],[w142,w6,w141,w5,w108],[w102,w6,w141,w5,w108],[w101,w4,w6,w76,w141],[w114,w6,w141,w5,w108],[w45,w4,w6,w141,w108],[w101,w4,w6,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_14 : LevelN true s17_T 4 s17_d_4_14 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 44 [16281852132782818497,16284804751182937867,7417516018697727807,895723697129589836,13353090417552389743,3402737314084292080,33481844844820215]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_15 : List (List Nat) := [[w113,w102,w5,w105,w108],[w113,w99,w102,w6,w5],[w113,w101,w102,w6,w76],[w113,w99,w4,w5,w105],[w113,w101,w4,w76,w105],[w102,w223,w6,w76,w108],[w65,w99,w102,w6,w108],[w65,w244,w6,w76,w108],[w142,w123,w5,w15,w108],[w89,w123,w76,w5,w108],[w101,w99,w142,w6,w15],[w101,w99,w89,w6,w76],[w101,w99,w104,w6,w15],[w99,w144,w4,w6,w15],[w101,w99,w54,w4,w6],[w67,w6,w248,w76,w108],[w249,w67,w6,w76,w108],[w67,w104,w6,w76,w108],[w102,w67,w6,w105,w108],[w99,w102,w67,w6,w108],[w102,w123,w76,w5,w108],[w124,w102,w76,w5,w108],[w101,w102,w6,w76,w183],[w101,w102,w104,w6,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_15 : LevelN true s17_T 4 s17_d_4_15 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 41 [18104201211686305547,359477720234585458,9317679790309706828,3743674315003910905,17345872304298397174,98871861214080986]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_16 : List (List Nat) := [[w101,w102,w6,w105,w108],[w102,w6,w5,w145,w108],[w102,w6,w134,w5,w108],[w102,w6,w134,w5],[w101,w117,w102,w6,w108],[w102,w5,w135,w108],[w102,w6,w199,w108,w146],[w101,w102,w6,w199,w108],[w101,w99,w102,w6,w76],[w99,w130,w6,w5,w108],[w99,w102,w6,w108,w146],[w99,w102,w6,w112,w108],[w99,w102,w6,w125,w5],[w101,w99,w102,w6,w5],[w101,w99,w102,w6,w108],[w101,w102,w6,w112,w108],[w101,w132,w4,w6,w76],[w168,w6,w199,w5,w108],[w99,w168,w6,w5,w108],[w168,w6,w76,w108,w146],[w101,w168,w6,w76,w108],[w101,w99,w4,w6,w105],[w101,w4,w6,w76,w145],[w101,w244,w6,w76,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_16 : LevelN true s17_T 4 s17_d_4_16 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 38 [6848609376697774607,4553973549444829938,15041494731904193268,8035986971508577014,9435990650641159928,6874655822494102927,66]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_17 : List (List Nat) := [[w4,w6,w134,w76,w146],[w101,w4,w6,w134,w76],[w45,w6,w134,w76,w5],[w107,w4,w6,w134,w76],[w101,w99,w117,w4,w6],[w45,w76,w5,w135,w108],[w4,w76,w135,w108,w146],[w101,w4,w76,w135,w108],[w101,w136,w4,w76,w108],[w142,w123,w76,w5,w108],[w45,w4,w123,w76,w108],[w101,w4,w123,w76],[w101,w142,w6,w76,w183],[w104,w6,w76,w112,w108],[w101,w99,w104,w6,w76],[w99,w144,w4,w6,w76],[w101,w99,w129,w6,w76],[w101,w99,w142,w6,w76],[w101,w99,w4,w6,w72],[w101,w99,w102,w4,w6],[w129,w6,w250,w76,w108],[w129,w234,w6,w76,w108],[w129,w6,w76,w112,w108],[w251,w6,w55,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_17 : LevelN true s17_T 4 s17_d_4_17 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 37 [4567845239327159087,17685542248921493692,14302416877030248326,4937176193404192247,16497838772934211215,1364]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_18 : List (List Nat) := [[w208,w6,w55,w252,w15],[w129,w6,w50,w76,w131],[w253,w4,w6,w76,w131],[w4,w254,w6,w76,w131],[w4,w129,w6,w76,w207],[w255,w256,w4,w6,w5],[w4,w254,w6,w76,w207],[w257,w4,w6,w76,w131],[w241,w6,w76,w0,w131],[w127,w129,w6,w76,w15],[w127,w5,w72,w105,w131],[w106,w127,w6,w76,w72],[w106,w4,w6,w76,w258],[w106,w259,w4,w6,w76],[w152,w4,w127,w5,w105],[w106,w4,w127,w76,w105],[w127,w129,w6,w76],[w94,w4,w6,w116,w131],[w106,w89,w4,w6,w116],[w4,w129,w6,w116,w15],[w4,w147,w116,w5,w131],[w106,w142,w4,w6,w116],[w106,w4,w6,w116,w72],[w106,w97,w4,w6,w116]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_18 : LevelN true s17_T 4 s17_d_4_18 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 26 [16102888954596094182,18090385068786581424,3415915857434362927,7651345765641121642,0]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_19 : List (List Nat) := [[w106,w102,w4,w6,w116],[w106,w114,w4,w6,w76],[w4,w129,w6,w76,w116],[w128,w4,w6,w116,w131],[w106,w115,w4,w6,w116],[w106,w4,w6,w116,w258],[w106,w260,w4,w6,w116],[w106,w114,w4,w6,w116],[w4,w129,w6,w116],[w120,w106,w4,w72,w105],[w106,w261,w4,w6,w76],[w120,w106,w4,w248,w76],[w120,w106,w102,w4,w105],[w120,w4,w129,w76,w105],[w106,w262,w4,w184,w76],[w106,w4,w123,w76,w72],[w4,w129,w6,w76,w263],[w129,w6,w264,w76,w131],[w4,w129,w6,w76,w265],[w266,w4,w6,w76,w131],[w267,w4,w129,w6,w76],[w106,w268,w76,w105,w131],[w106,w4,w269,w6,w76],[w129,w244,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_19 : LevelN true s17_T 4 s17_d_4_19 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 27 [8066780693012023087,17854457421325020938,7395743330409787202,144096021766012]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_20 : List (List Nat) := [[w4,w129,w6,w76,w213],[w4,w254,w6,w76,w213],[w270,w4,w6,w76,w131],[w171,w4,w129,w6,w76],[w43,w129,w6,w76,w156],[w106,w4,w6,w271,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_20 : LevelN true s17_T 4 s17_d_4_20 := levelStep_fast (nl := 69) (nx := s17_x_3) (decHints s17_P 4 [8185846]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := ((((s17_d_4_0 ++ s17_d_4_1) ++ (s17_d_4_2 ++ (s17_d_4_3 ++ s17_d_4_4))) ++ ((s17_d_4_5 ++ s17_d_4_6) ++ (s17_d_4_7 ++ (s17_d_4_8 ++ s17_d_4_9)))) ++ (((s17_d_4_10 ++ s17_d_4_11) ++ (s17_d_4_12 ++ (s17_d_4_13 ++ s17_d_4_14))) ++ ((s17_d_4_15 ++ (s17_d_4_16 ++ s17_d_4_17)) ++ (s17_d_4_18 ++ (s17_d_4_19 ++ s17_d_4_20)))))
set_option maxRecDepth 16384 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_4_0 s17_l_4_1) (LevelN_append s17_l_4_2 (LevelN_append s17_l_4_3 s17_l_4_4))) (LevelN_append (LevelN_append s17_l_4_5 s17_l_4_6) (LevelN_append s17_l_4_7 (LevelN_append s17_l_4_8 s17_l_4_9)))) (LevelN_append (LevelN_append (LevelN_append s17_l_4_10 s17_l_4_11) (LevelN_append s17_l_4_12 (LevelN_append s17_l_4_13 s17_l_4_14))) (LevelN_append (LevelN_append s17_l_4_15 (LevelN_append s17_l_4_16 s17_l_4_17)) (LevelN_append s17_l_4_18 (LevelN_append s17_l_4_19 s17_l_4_20)))))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 486 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w4,w6,w149,w272,w15,w131],[w103,w106,w4,w6,w149,w15],[w129,w6,w149,w8,w15,w131],[w65,w4,w6,w149,w131,w273],[w106,w4,w6,w149,w15,w273],[w274,w65,w4,w6,w149,w131],[w65,w4,w6,w275,w149,w131],[w65,w276,w4,w6,w149,w131],[w4,w6,w149,w154,w15,w131],[w4,w6,w277,w154,w5,w131],[w4,w6,w278,w214,w5,w131],[w4,w6,w214,w76,w131],[w106,w4,w6,w214,w15,w131],[w4,w6,w278,w214,w131],[w4,w6,w214,w15,w131,w279],[w280,w4,w6,w214,w15,w131],[w4,w6,w76,w5,w281],[w73,w4,w76,w5,w131,w194],[w122,w4,w6,w76,w5,w131],[w103,w106,w4,w6,w8,w76],[w103,w129,w6,w8,w5,w15],[w4,w6,w151,w5,w15,w131],[w4,w6,w76,w151,w5,w131],[w103,w4,w76,w5,w105,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 62 [1022084154509695819,12745945932136340251,3133210438690560800,2715917631045634830,17753794127674390283,17675357038017729042,772997602164]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w103,w73,w4,w76,w5,w131],[w103,w106,w4,w6,w76],[w106,w153,w4,w6,w15,w131],[w282,w153,w4,w6,w5,w131],[w283,w6,w8,w5,w15,w131],[w4,w6,w284,w5,w15,w131],[w129,w6,w8,w76,w15,w131],[w4,w6,w8,w76,w154,w131],[w4,w8,w181,w5,w105,w131],[w152,w4,w8,w5,w105,w131],[w106,w4,w8,w76,w105,w131],[w106,w73,w4,w8,w76,w131],[w106,w4,w6,w76,w285,w131],[w153,w4,w6,w5,w131,w156],[w286,w153,w4,w6,w5,w131],[w106,w153,w4,w6,w76,w131],[w4,w6,w76,w5,w287],[w106,w4,w6,w8,w76,w156],[w283,w6,w8,w76,w5,w131],[w4,w6,w284,w76,w5,w131],[w129,w6,w8,w76,w131],[w288,w4,w6,w76,w131],[w4,w6,w76,w5,w289],[w4,w6,w5,w196,w289]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 107 [7382795344472749871,5415349526844566319,12670876655491460911,12968446353884200743,3332477181736844351,2357400751181213487,856793032822235739,4582971817252903686,17767816519195854077,3127269777474321556,6982181098062109451,78350147324873563]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w45,w6,w76,w15,w131,w290],[w45,w6,w76,w131,w290],[w101,w40,w45,w6,w76,w131],[w45,w6,w76,w291,w15,w131],[w40,w45,w76,w105,w15,w131],[w282,w40,w45,w6,w76,w131],[w45,w6,w76,w291,w131],[w40,w45,w76,w105,w131],[w40,w45,w6,w76,w131,w156],[w286,w40,w45,w6,w76,w131],[w40,w4,w6,w76,w154,w131],[w106,w4,w6,w76,w291,w131],[w4,w6,w76,w5,w292],[w106,w40,w4,w76,w105,w131],[w106,w40,w4,w6,w76,w156],[w45,w293,w6,w5,w15,w108],[w45,w4,w6,w76,w131,w294],[w58,w102,w6,w5,w15,w108],[w101,w58,w4,w6,w76,w131],[w58,w45,w6,w76,w131,w108],[w157,w58,w45,w5,w15,w108],[w58,w45,w6,w76,w15,w108],[w58,w45,w6,w76,w108],[w58,w45,w6,w125,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 118 [12988397642689655875,3102425387575637001,17077818579438121115,6108218766736259053,818354296926448502,7112363278361952870,8594633075961907060,3136804660047971444,8593633813694683571,4587948747687434652,46007284528]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w58,w45,w6,w76,w72,w131],[w58,w45,w4,w76,w105,w131],[w45,w6,w295,w5,w15,w108],[w45,w4,w6,w76,w131,w296],[w158,w102,w6,w5,w15,w108],[w101,w158,w4,w6,w76,w131],[w158,w45,w6,w76,w131,w108],[w158,w45,w111,w5,w15,w108],[w158,w45,w6,w76,w15,w108],[w158,w45,w6,w76,w108],[w158,w45,w6,w125,w15,w108],[w158,w45,w6,w76,w72,w131],[w73,w158,w45,w4,w76,w131],[w297,w102,w45,w6,w15,w108],[w118,w102,w45,w6,w5,w108],[w102,w45,w6,w125,w15,w108],[w102,w45,w6,w5,w217,w108],[w102,w6,w248,w5,w15,w108],[w102,w249,w6,w5,w15,w108],[w102,w6,w5,w15,w108,w173],[w120,w102,w6,w5,w15,w108],[w102,w6,w5,w15,w108,w183],[w102,w104,w6,w5,w15,w108],[w118,w102,w6,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 133 [18036682943236321871,4805543198347711245,4931375670732736043,8049328161705690231,1052068987517217666,16833220068261784619,8520662865403115952,698060907097814591,17490180722182226799,5200397801764727690,1205151260119608215,13001781037971322891,13297318497164441744,829491565302600432,10707874973707]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w102,w111,w6,w5,w15,w108],[w102,w6,w5,w15,w108,w194],[w113,w102,w6,w5,w15,w108],[w157,w102,w6,w5,w15,w108],[w102,w6,w5,w217,w108],[w261,w4,w6,w5,w15,w131],[w163,w6,w5,w15,w108,w173],[w120,w163,w6,w5,w15,w108],[w163,w111,w6,w5,w15,w108],[w163,w6,w5,w15,w108,w194],[w113,w163,w6,w5,w15,w108],[w157,w163,w6,w5,w15,w108],[w4,w162,w6,w5,w15,w131],[w4,w46,w6,w76,w131,w169],[w4,w6,w166,w5,w15,w131],[w118,w4,w6,w76,w131,w169],[w4,w198,w6,w76,w131,w169],[w4,w6,w76,w105,w131,w169],[w73,w4,w6,w76,w131,w169],[w117,w4,w6,w76,w131,w169],[w101,w120,w45,w4,w6,w76],[w101,w45,w6,w76,w72,w131],[w101,w45,w4,w6,w76,w156],[w101,w4,w6,w250,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 83 [18306566370110701457,5697255889312418577,11172036054672441533,12616474278651431691,9878910282115289274,16498851935394248715,5064004184445674742,17478322386711285241,12644281140319103780,37996]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w101,w4,w234,w6,w76,w131],[w101,w4,w46,w6,w76,w131],[w233,w4,w6,w5,w15,w131],[w101,w118,w4,w6,w76,w131],[w101,w120,w4,w6,w76],[w101,w4,w6,w76,w112,w131],[w101,w4,w6,w199,w76,w131],[w101,w4,w198,w6,w76,w131],[w101,w4,w6,w76,w105,w131],[w101,w73,w4,w6,w76,w131],[w101,w117,w4,w6,w76,w131],[w101,w4,w6,w76,w156],[w45,w6,w298,w15,w131,w108],[w45,w6,w299,w15,w131,w108],[w297,w45,w111,w15,w131,w108],[w282,w297,w45,w6,w15,w108],[w70,w45,w6,w15,w131,w108],[w45,w46,w6,w76,w131,w108],[w45,w6,w109,w5,w15,w131],[w118,w45,w6,w76,w131,w108],[w172,w45,w6,w5,w15,w108],[w45,w6,w76,w15,w108,w173],[w45,w6,w76,w108,w173],[w45,w6,w5,w300,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 123 [7226470245961770644,2593861610304107814,17776999017234702182,6886643893733322500,8573365253550629360,12639799186528618022,793890568270015165,328609353421523787,8733588567205557235,8587032364219496889,757595841270367]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w175,w45,w6,w5,w15,w108],[w175,w6,w5,w15,w108],[w45,w6,w301,w15,w108],[w45,w6,w5,w179,w15,w108],[w45,w6,w5,w179,w108],[w120,w45,w6,w76,w15,w108],[w120,w45,w6,w76,w108],[w159,w45,w6,w15,w131,w108],[w45,w111,w6,w76,w131,w108],[w45,w111,w6,w125,w15,w131],[w157,w45,w6,w76,w131,w108],[w45,w6,w76,w15,w108,w156],[w45,w6,w199,w15,w131,w108],[w45,w6,w76,w15,w131,w183],[w99,w45,w6,w76,w15,w131],[w99,w45,w6,w15,w131,w108],[w282,w45,w6,w76,w108],[w45,w6,w76,w217,w131,w108],[w45,w198,w6,w76,w131,w108],[w45,w6,w76,w105,w131,w108],[w73,w45,w6,w76,w131,w108],[w117,w45,w6,w76,w131,w108],[w45,w6,w76,w108,w156],[w286,w45,w6,w76,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 211 [8866192885313372079,3102550546548123515,3117248371326679343,16693561035154991927,13082823820359955120,8377592067947989106,8688273500879689463,4690093354303905687,326871034052375689,3136522976485476727,13210235668783854635,3132138677381606265,11171055131095763271,13783113445020730463,8361690679751439472,7823066955893176135,5150349386562271625,13210235664419227540,3132140422005304185,7]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w45,w6,w199,w76,w131,w108],[w45,w6,w76,w131,w183],[w99,w45,w6,w76,w131,w108],[w99,w45,w6,w76,w131],[w180,w45,w6,w5,w15,w108],[w45,w6,w298,w15,w108],[w45,w6,w299,w15,w108],[w297,w45,w111,w15,w108],[w297,w45,w6,w217,w15,w108],[w302,w297,w45,w6,w15,w108],[w187,w45,w6,w5,w15,w108],[w70,w45,w6,w15,w108],[w188,w45,w6,w5,w15,w108],[w157,w45,w46,w5,w15,w108],[w45,w46,w6,w76,w108],[w45,w46,w6,w125,w15,w108],[w189,w45,w6,w5,w15,w108],[w45,w6,w5,w15,w190],[w45,w6,w109,w5,w15,w108],[w45,w6,w109,w5,w15],[w118,w45,w111,w5,w15,w108],[w118,w45,w6,w76,w108],[w118,w45,w6,w125,w15,w108],[w118,w45,w6,w5,w217,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 223 [10108492852066128351,2158548822729289959,1042802303113299921,11088176678072521801,10316490648079827647,3130765416576448712,16405262458538881719,3110636321511633584,4231072009120084195,3723116981475287283,4231493283147099051,1056950682292122539,14335537713478955535,3790116329574824235,12910460283007740715,4219648185954977530,15488643516194676915,2440754601513907175,10012409214221295095,16083211485185584907,16097539342829615905,17307860935849983777,3136942930325192565,2157989305359674185,11169804429026549634,8500863015233482539,11634420523]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w159,w45,w6,w15,w108],[w218,w45,w6,w5,w15,w108],[w45,w111,w6,w76,w15,w108],[w45,w111,w6,w76,w108],[w45,w111,w6,w125,w15,w108],[w45,w111,w6,w125,w15],[w45,w111,w6,w5,w15,w192],[w160,w45,w111,w6,w5,w15],[w45,w6,w76,w15,w108,w194],[w45,w6,w76,w108,w194],[w45,w6,w220,w15,w108],[w45,w6,w5,w221,w15,w108],[w45,w6,w303,w15,w108],[w45,w6,w5,w196,w15,w108],[w45,w6,w5,w196,w108],[w113,w45,w6,w76,w15,w108],[w113,w45,w6,w76,w108],[w113,w45,w6,w125,w15],[w113,w160,w45,w6,w5,w15],[w45,w304,w6,w5,w15,w108],[w157,w45,w6,w76,w15,w108],[w157,w45,w6,w76,w108],[w157,w45,w6,w125,w15,w108],[w45,w6,w76,w105,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 256 [18410490062221642635,13515068333882020182,17307860769344881330,14650116789854650312,3146735337111780023,13220800705468275611,8589378453320703481,8301428476572838809,16125405788714806071,16123764020549122865,17488422884746526688,13363363136576148253,3132729524612177401,3967170687763136375,12876964563241235123,10914402413603014840,17542281595523403956,12353673604027323421,1449581731114037479,13795417948605792735,4746644110527383928,14373166929182727668,2159328375292411767,4746568738272659828,13822946118111333873,13295386080268206264,3132144248040484658,286745703562691039,12986018997655486363,1276063551531834]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w73,w45,w6,w76,w15,w108],[w45,w6,w199,w15,w108],[w45,w6,w76,w15,w108,w183],[w99,w45,w6,w76,w15,w108],[w99,w45,w6,w15,w108],[w45,w6,w76,w217,w108],[w302,w45,w6,w76,w108],[w45,w198,w6,w76,w108],[w45,w6,w76,w105,w108],[w73,w45,w6,w76,w108],[w117,w45,w6,w76,w108],[w45,w6,w199,w76,w108],[w45,w6,w76,w108,w183],[w305,w45,w6,w76,w108],[w99,w45,w6,w76,w108],[w191,w45,w6,w125,w15,w108],[w45,w306,w6,w125,w15,w108],[w307,w45,w6,w125,w15,w108],[w45,w6,w125,w15,w31,w108],[w9,w45,w6,w125,w15,w108],[w45,w6,w199,w125,w15,w108],[w308,w45,w6,w125,w15,w108],[w309,w45,w6,w15,w108],[w45,w6,w125,w217,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 316 [17489932230535514179,3153678569305191220,3155892763666164599,13369015312739412876,14358373361581945058,18270848557834746264,17436139593735285750,13004472865571679019,13210235647349523122,8613182067137031033,3106405720851134251,18064187392654276366,9902325937615224747,11239208832904378809,13221934800603945756,12365647811590265225,11181090950322708343,17911583994049145755,13252113612490353576,3107750624937110514,17490213152207117099,11181088716961387768,3169393646622596907,16101134764243859807,9542138126691696209,13218240255747104249,9102302005570953081,12356108624863328455,10475899704999572151,13382933074824765198,14451796073824565114,4746691881508775416,5720687717745652407,2881250288510680115,7052409209102933495,1093077257671194102,8370915810666034307]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w160,w45,w6,w125,w15,w108],[w45,w6,w310,w15,w108],[w187,w45,w4,w6,w76,w131],[w45,w4,w6,w76,w131,w311],[w189,w45,w4,w6,w76,w131],[w189,w6,w205,w5,w15,w131],[w189,w4,w6,w76,w131],[w45,w312,w6,w76,w131],[w45,w4,w6,w76,w131,w207],[w45,w4,w6,w313,w15,w131],[w45,w4,w6,w76,w207],[w45,w4,w6,w313,w15,w207],[w45,w4,w6,w5,w179,w207],[w172,w45,w4,w6,w76,w131],[w45,w314,w6,w76,w15,w131],[w45,w314,w6,w76,w131],[w45,w6,w76,w72,w131,w173],[w73,w45,w4,w76,w131,w173],[w174,w45,w4,w6,w76,w131],[w175,w45,w4,w6,w76,w131],[w175,w176,w4,w6,w15,w131],[w45,w4,w6,w177,w131],[w45,w6,w5,w15,w315,w131],[w45,w6,w5,w179,w315,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 131 [795883190202491897,3129728463384262451,13573785456810615543,339091459240539826,16577235096138070416,7373086414239960688,16336762529892768555,3692796350500642033,12731092971628677963,6912228344829156105,5418657194670132945,1020909802314794047,5416470267431457527,120259371]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w45,w4,w6,w116,w15,w131],[w45,w4,w6,w76,w116,w131],[w45,w4,w6,w116,w131],[w120,w45,w6,w76,w72,w131],[w120,w45,w4,w76,w105,w131],[w120,w45,w4,w6,w76,w156],[w45,w6,w72,w105,w15,w131],[w45,w168,w6,w76,w15,w131],[w180,w45,w4,w6,w76,w131],[w182,w45,w6,w76,w72,w131],[w45,w6,w76,w72,w105,w131],[w45,w6,w72,w105,w131],[w73,w45,w6,w76,w72,w131],[w117,w45,w6,w72,w131],[w45,w6,w76,w72,w285,w131],[w316,w45,w6,w76,w72,w131],[w45,w184,w6,w76,w72,w131],[w317,w45,w6,w76,w72,w131],[w45,w6,w76,w72,w131,w156],[w152,w45,w6,w76,w72,w131],[w45,w6,w76,w72,w131,w183],[w318,w45,w6,w76,w131],[w319,w45,w6,w76,w72,w131],[w45,w6,w264,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 137 [17581051149691713718,7119910184211678079,17626871169544053391,12934064480114308953,7637576287735377922,12877852587025101919,13198683764126001410,11885245892653030898,11500801651312204187,12878202428814000278,2157394653329089209,1287750992479071031,10891104158986484989,5128295366876765995,13629292335651655684,8613415947241567415]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w45,w4,w6,w76,w131,w265],[w45,w168,w6,w76,w131],[w45,w4,w6,w181,w105,w131],[w152,w45,w4,w6,w105,w131],[w267,w45,w4,w6,w76,w131],[w45,w4,w6,w76,w131,w320],[w45,w321,w6,w76,w131],[w45,w4,w6,w76,w131,w213],[w45,w4,w6,w76,w213],[w152,w117,w45,w4,w6,w131],[w45,w283,w6,w76,w131],[w54,w322,w6,w5,w15,w108],[w61,w54,w111,w5,w15,w108],[w157,w61,w54,w5,w15,w108],[w106,w4,w6,w323,w76,w131],[w54,w6,w214,w5,w15,w108],[w54,w6,w214,w15,w108],[w324,w54,w111,w5,w15,w108],[w54,w249,w6,w5,w15,w108],[w4,w6,w76,w131,w325],[w67,w52,w6,w15,w131,w108],[w118,w67,w6,w5,w131,w108],[w67,w6,w5,w15,w108,w173],[w120,w67,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 159 [18396960709616824982,6883503535832555525,4102945415629954821,9756873188280266733,16786934003462261741,5546198843598627511,8134268054199740272,5120017521791696527,5445166346722407887,1021040769395353163,9679128485619380408,12913525522804641547,2158128084680925424,2158929612916175815,16931612843319549895,5407522113823706005,1578263168791054411,11094737498866054271,1103]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w67,w6,w76,w131,w108],[w67,w6,w5,w217,w131,w108],[w67,w52,w6,w15,w108],[w118,w67,w6,w5,w108],[w67,w111,w6,w5,w15,w108],[w67,w6,w5,w15,w108,w194],[w113,w67,w6,w5,w15,w108],[w157,w67,w6,w5,w15,w108],[w67,w6,w76,w108],[w67,w6,w5,w217,w108],[w67,w52,w6,w55,w15,w131],[w138,w67,w4,w52,w6,w131],[w67,w4,w121,w6,w131],[w67,w4,w6,w76,w131,w173],[w67,w4,w6,w215,w15,w131],[w216,w4,w6,w5,w15,w131],[w67,w4,w6,w5,w179,w131],[w120,w67,w4,w6,w76,w131],[w67,w6,w76,w72,w131],[w67,w4,w6,w76,w105,w131],[w73,w67,w4,w6,w76,w131],[w4,w52,w6,w310,w15,w131],[w4,w6,w76,w310,w131],[w4,w326,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 138 [9574851060392047080,6050974184279597304,15424559880099269529,9660144194125015542,10157076681193762590,13305918056529071725,14327497783854923648,14552678138980196226,2159053706282728492,16107169275992406281,12464205612957365137,15705976603794929773,14551337996448217576,11033239359342507647,2160495852912496395,9860945839343365561,1120549072829216719,12718692130935431414,4969328496748901556,4259223254491401096,614096711936161621]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w228,w54,w6,w5,w15,w131],[w54,w121,w6,w5,w131,w108],[w54,w6,w109,w5,w131,w108],[w54,w6,w109,w5,w131],[w118,w54,w111,w5,w131,w108],[w106,w118,w54,w6,w5,w108],[w54,w6,w76,w5,w108,w173],[w54,w6,w215,w5,w15,w108],[w327,w6,w5,w15,w108],[w54,w6,w301,w5,w15,w108],[w54,w6,w5,w179,w108],[w120,w54,w6,w76,w5,w108],[w99,w54,w6,w5,w131,w108],[w99,w54,w6,w5,w131],[w106,w54,w6,w76,w108],[w54,w328,w6,w5,w15,w108],[w138,w54,w52,w6,w5,w108],[w138,w54,w6,w5,w108],[w54,w306,w6,w5,w15,w108],[w228,w54,w6,w5,w15,w108],[w54,w52,w111,w5,w15,w108],[w157,w54,w52,w5,w15,w108],[w54,w52,w6,w5,w217,w108],[w54,w6,w299,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 150 [12836148510946357643,17345019258075553264,17343662054952659229,584888718117042461,12733500651647131403,5814341621015513959,1235488830122467083,2157426971985536645,1037513410932050714,13103363169223680479,13821281223074246832,7590896905410961248,14938639390969452811,7646532394880121015,16103216338896358923,17987903668167071905,16116727165908652457,17729382691035281025,827671222813]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w297,w54,w111,w5,w15,w108],[w297,w54,w6,w5,w217,w108],[w54,w121,w6,w5,w108],[w54,w6,w109,w5,w108],[w54,w6,w109,w5],[w118,w54,w111,w5,w108],[w118,w54,w6,w125,w5,w108],[w101,w118,w54,w6,w5,w108],[w159,w54,w6,w5,w15,w108],[w218,w54,w111,w6,w5,w108],[w218,w54,w6,w5,w108],[w54,w111,w6,w76,w5,w108],[w54,w111,w6,w125,w5,w15],[w101,w54,w111,w6,w5,w15],[w54,w111,w6,w5,w217,w108],[w54,w6,w76,w5,w108,w194],[w54,w6,w220,w5,w15,w108],[w54,w6,w5,w221,w108],[w54,w6,w303,w5,w15,w108],[w54,w6,w5,w196,w108],[w113,w54,w6,w76,w5,w108],[w113,w54,w6,w125,w5,w15],[w54,w223,w6,w5,w15,w108],[w157,w54,w6,w76,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 214 [1104214443156507667,3857754816445895414,2158135312381517299,2519910432351581146,3855856104952660447,16083473700952858398,2157982743254659249,17344136988926796603,6789882183731063938,17776234786645651935,9814427835142732573,17523808252752035103,18132019013660674845,10024441371061905949,18136522574739976671,18410522560197241629,830223135758732061,16071995817727996383,16090457605797518465,12817029799177404081,14461585727425355263,3711179259077587170,2026040061135847212,11308739122003304321,9274466390351514507,7545981532090971403,7387604773694933857,2267545587951799173,6543567596946579256,17636623439097880331,985]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w157,w54,w6,w5,w217,w108],[w54,w6,w76,w5,w105,w108],[w73,w54,w6,w76,w5,w108],[w54,w6,w199,w5,w108],[w54,w6,w76,w5,w108,w183],[w99,w54,w6,w76,w5,w108],[w99,w54,w6,w5,w108],[w101,w54,w6,w76,w108],[w237,w54,w6,w5,w15,w108],[w54,w6,w199,w125,w5,w108],[w54,w6,w125,w5,w217,w108],[w54,w234,w6,w5,w15,w108],[w54,w6,w5,w238,w108],[w54,w6,w5,w1,w217,w108],[w3,w54,w6,w5,w217,w108],[w161,w54,w6,w5,w108],[w231,w54,w6,w5,w217,w108],[w138,w54,w6,w55,w5,w131],[w54,w6,w329,w55,w5,w131],[w54,w268,w6,w5,w15,w131],[w54,w6,w5,w330,w15,w131],[w331,w4,w6,w5,w179,w131],[w225,w4,w6,w5,w15,w131],[w255,w54,w4,w6,w5,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 157 [4144168768319894355,3509409053287169231,11033245579281326859,6704571346204090185,795972707620062614,13970034704506143199,6704465151295640377,16139526609206690271,7407328432672863169,17746782436161250392,830487649333939229,17752839948355891381,12816975529868966941,807142191575986363,6976602904195020166,3699772591583223992,7895337014948024502,7281876027015957382,6621508001611]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w54,w4,w6,w116,w5,w131],[w120,w106,w54,w4,w6,w76],[w54,w6,w5,w72,w105,w131],[w4,w227,w6,w5,w15,w131],[w268,w6,w5,w15,w108],[w4,w6,w5,w332,w108],[w282,w228,w4,w6,w5,w15],[w240,w52,w6,w5,w15,w108],[w333,w6,w5,w15,w108],[w4,w6,w5,w334,w108],[w297,w240,w6,w5,w15,w108],[w70,w4,w6,w76,w131,w108],[w335,w6,w5,w15,w108],[w106,w4,w46,w6,w76,w108],[w129,w46,w6,w5,w15,w108],[w4,w229,w6,w5,w15,w131],[w230,w4,w6,w5,w15,w131],[w4,w121,w6,w76,w131,w108],[w4,w121,w6,w125,w15,w131],[w4,w121,w6,w5,w217,w131],[w256,w6,w5,w15,w108],[w4,w111,w5,w15,w207],[w4,w6,w5,w217,w207],[w107,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 124 [2098098885118008816,8868004821291715462,7438554698920391601,7383419720763101663,12733478754873736059,2308974480132042979,16858789461226120823,6969519128920918790,410307854555881502,3726644268537154395,8534623896655345163,6573890253549670715,7796658]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w4,w6,w109,w76,w5,w131],[w4,w6,w109,w5,w15,w224],[w106,w4,w6,w109,w5,w15],[w118,w4,w111,w5,w217,w131],[w99,w118,w4,w6,w5,w131],[w106,w118,w4,w6,w76,w108],[w118,w129,w6,w5,w15,w108],[w161,w118,w4,w6,w5,w131],[w314,w6,w76,w5,w15,w108],[w314,w6,w76,w5,w108],[w65,w314,w6,w5,w108],[w102,w6,w76,w5,w108,w173],[w73,w4,w76,w5,w108,w173],[w174,w4,w6,w76,w5,w108],[w127,w6,w5,w336,w108],[w127,w6,w5,w179,w108],[w176,w127,w6,w5,w15,w108],[w176,w6,w5,w15,w108],[w175,w127,w6,w5,w15,w108],[w337,w127,w6,w5,w15,w108],[w337,w6,w5,w15,w108],[w327,w127,w6,w5,w15,w108],[w127,w111,w5,w15,w108],[w157,w127,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 140 [15122952819691523851,14029677239602847221,1421551015811997506,17761385453407041205,13245613195162247673,13119842282161371632,5649612667222454448,6889112458697724135,7383411863815320769,4257333656373408085,825354192789322599,12988133354322234123,7545981336924582064,7435837121238360246,4280502632417833911,7]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w127,w6,w76,w5,w15,w108],[w127,w6,w76,w5,w108],[w65,w127,w6,w5,w108],[w4,w6,w177,w5,w108],[w4,w127,w6,w5,w336,w108],[w327,w6,w5,w179,w108],[w4,w111,w5,w179,w108],[w157,w4,w5,w179,w108],[w255,w4,w6,w5,w108],[w4,w6,w5,w179,w190],[w178,w4,w6,w5,w179],[w4,w6,w116,w5,w15,w108],[w120,w99,w4,w6,w5,w15],[w4,w6,w76,w116,w5,w108],[w4,w6,w116,w5,w108],[w120,w102,w6,w76,w5,w108],[w120,w4,w76,w5,w105,w108],[w120,w99,w4,w6,w76,w5],[w338,w4,w6,w5,w108],[w159,w4,w6,w76,w131,w108],[w159,w4,w6,w125,w15,w131],[w339,w4,w5,w15,w131],[w106,w4,w111,w6,w76,w108],[w101,w4,w111,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 212 [822982113624268299,7456479742646318859,7300589182564556662,12734261591117181110,13071182756031148720,6994290701989912048,1015112509202064907,7383389234011793211,7476229430482528017,13143489684261205806,8010561487039172963,16093890686979585640,6319319737224741281,8002366543119646671,8587834464155988985,7451021409706276255,4922166099496186431,13605901475865944543,2260276998393699826,17645630161462042110,6302338040088092520,5425787214958568037,13865098116901857043,107564763]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w129,w111,w6,w5,w15,w108],[w106,w4,w111,w6,w125,w15],[w240,w111,w6,w5,w15,w108],[w157,w4,w5,w196,w131],[w4,w223,w6,w76,w131,w108],[w4,w223,w6,w125,w15,w131],[w106,w157,w4,w6,w76,w108],[w101,w157,w4,w6,w76,w131],[w157,w129,w6,w5,w15,w108],[w157,w240,w6,w5,w15,w108],[w4,w223,w6,w76,w131],[w4,w6,w76,w5,w197,w131],[w157,w4,w198,w76,w5,w131],[w171,w6,w5,w15,w108],[w4,w6,w5,w217,w156],[w283,w6,w5,w15,w108],[w106,w99,w4,w6,w76,w15],[w106,w99,w4,w6,w15],[w129,w6,w76,w15,w108],[w240,w6,w76,w5,w108],[w4,w6,w76,w154,w108],[w161,w4,w6,w76,w131],[w102,w6,w5,w105,w131,w108],[w99,w102,w6,w5,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 140 [4280411622763586015,17961679450651106801,10240610081498500637,12745918582057835332,13238253694347310772,12948893855764069216,12949669409437602741,16088720570313476947,7389387442719976161,17430194025472451039,6292723179896923881,8433847261893383198,5425505321574810341,17996030848665695897,7840236938075258397,1144441994127204831]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w99,w102,w6,w5,w131],[w106,w102,w6,w76,w108],[w101,w102,w6,w76,w131,w108],[w132,w4,w6,w76,w5,w131],[w106,w4,w198,w6,w76,w108],[w168,w6,w76,w5,w131,w108],[w4,w6,w199,w5,w105,w131],[w99,w4,w6,w5,w105,w131],[w106,w4,w6,w76,w105,w108],[w4,w6,w76,w5,w145,w131],[w244,w6,w76,w5,w131,w108],[w4,w6,w76,w5,w200,w131],[w106,w73,w4,w6,w76,w108],[w4,w6,w134,w76,w5,w131],[w99,w117,w4,w6,w5,w131],[w106,w117,w4,w6,w76,w108],[w171,w6,w76,w5,w108],[w4,w6,w199,w5,w156],[w283,w6,w76,w5,w108],[w4,w76,w5,w135,w131,w108],[w136,w4,w76,w5,w131,w108],[w106,w4,w6,w199,w76,w108],[w4,w76,w5,w135,w131],[w124,w4,w76,w5,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 198 [17428928487492743647,1011984033727428049,805895777916608991,817847301001543860,2157752798335157259,13226933890395325678,16097629723705679344,8006826131717424113,2157275555059724767,17428806441789153119,17329602849887092409,5413537218144735005,13771438892352740854,2160867863638199040,8571671424875235775,17441296894015954821,18122314472444349725,18383113188043257489,7425140859471793033,818354296926448502,8603656862916105318,1165852560513239910,2157311289858327263,17757416266134129585,17438745946972508205,12745949674583375917,11203186888086172192,26146]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_22 : List (List Nat) := [[w106,w4,w6,w76,w183],[w106,w99,w4,w6,w76,w108],[w101,w99,w4,w6,w76,w131],[w99,w4,w6,w76,w112,w131],[w106,w99,w4,w6,w76],[w129,w6,w76,w108],[w340,w6,w5,w15,w108],[w129,w6,w125,w15,w108],[w4,w125,w5,w135,w15,w131],[w136,w4,w125,w5,w15,w131],[w341,w6,w5,w15,w108],[w240,w6,w5,w217,w108],[w132,w4,w6,w5,w15,w108],[w157,w4,w198,w5,w15,w108],[w4,w227,w6,w5,w15,w108],[w138,w4,w111,w5,w15,w108],[w157,w138,w4,w5,w15,w108],[w4,w6,w5,w342,w108],[w228,w4,w6,w5,w217,w15],[w302,w228,w4,w6,w5,w15],[w4,w52,w111,w5,w15,w192],[w160,w4,w52,w111,w5,w15],[w4,w326,w6,w5,w15,w108],[w4,w52,w6,w310,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_22 : LevelN true s17_T 5 s17_d_5_22 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 132 [436298631916946143,10119638911355215878,17961535048840765332,2242221192207826989,16113929995145835199,12102976269740624130,13847989095319516484,17428806441702851295,16113630929622113871,2159026191677783281,6156471226895359886,4908470895884602180,6293595261119648435,6242516712448677223,11664305640131649339,16074867948305934200,16073367819829246369,4269134131425571090]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_23 : List (List Nat) := [[w4,w6,w5,w343,w108],[w70,w4,w6,w76,w108],[w4,w247,w6,w5,w15,w108],[w188,w4,w6,w76,w5,w108],[w157,w4,w46,w76,w5,w108],[w101,w4,w46,w6,w76,w108],[w4,w229,w6,w5,w15,w108],[w230,w4,w6,w5,w15,w108],[w4,w121,w111,w5,w15,w108],[w4,w121,w6,w76,w108],[w4,w121,w6,w125,w15,w108],[w4,w121,w6,w5,w217,w108],[w4,w111,w5,w15,w190],[w4,w6,w5,w217,w190],[w256,w6,w5,w15,w190],[w4,w6,w76,w5,w190],[w4,w6,w5,w196,w190],[w107,w4,w6,w5,w15,w108],[w4,w6,w109,w76,w5,w108],[w4,w6,w109,w125,w5,w15],[w4,w6,w109,w5,w15,w146],[w101,w4,w6,w109,w5,w15],[w231,w4,w6,w109,w5,w15],[w4,w229,w6,w109,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_23 : LevelN true s17_T 5 s17_d_5_23 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 159 [13131202449346618999,12876549863296549554,16087723043441209546,13180330545312756498,2158290876466077178,16091693469883382746,13142983520877196818,1359853558302634674,12877219459573604151,3691603930262180082,16406813997902575463,3725381132963505776,8266199545293288971,8531914130870812015,7381650137374226023,3314545831832318779,9308364844530020225,801070232616112863,11614210395310071284,17947652841303884467,17560061798612456973,19229]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_24 : List (List Nat) := [[w4,w6,w109,w5,w110,w15],[w232,w4,w6,w109,w5,w15],[w107,w4,w6,w109,w5,w15],[w4,w6,w109,w76,w5],[w118,w4,w111,w76,w5,w108],[w118,w4,w111,w125,w5,w15],[w101,w118,w4,w111,w5,w15],[w118,w4,w111,w5,w217,w108],[w99,w118,w4,w6,w5,w108],[w101,w118,w4,w6,w76,w108],[w233,w4,w6,w5,w15,w108],[w118,w4,w234,w5,w15,w108],[w161,w118,w4,w6,w5,w108],[w4,w111,w5,w196,w108],[w159,w4,w6,w76,w15,w108],[w159,w4,w6,w76,w108],[w159,w4,w6,w125,w15,w108],[w4,w235,w6,w5,w15,w108],[w339,w4,w111,w5,w15,w108],[w339,w4,w5,w15,w108],[w4,w6,w5,w140,w15,w108],[w4,w111,w6,w5,w15,w183],[w99,w4,w111,w6,w5,w15],[w101,w4,w111,w6,w76,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_24 : LevelN true s17_T 5 s17_d_5_24 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 135 [6565679890249228767,17492750691900986079,13793151211970745869,12733168264914083315,18333888188091773618,3182867557100216165,16069720868379693791,6868321449643212306,12817011697181728247,16105202205554978297,2512974704771299090,1359965239085342560,16085638639203266047,12745581083576200113,16138637540415207027,11259600362960449826,8953769531451348056,17400609534801796940,17757999232028367645,3545492555947543480,1359843193447898924,12736706528471597774,15805946]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_25 : List (List Nat) := [[w102,w111,w6,w76,w5,w108],[w4,w6,w76,w5,w140,w108],[w117,w4,w111,w76,w5,w108],[w4,w111,w6,w76,w5,w183],[w99,w4,w111,w6,w76,w5],[w101,w4,w111,w6,w76,w108],[w101,w4,w111,w6,w76],[w101,w4,w111,w6,w125,w15],[w101,w129,w111,w6,w5,w15],[w73,w4,w5,w15,w108,w194],[w122,w4,w6,w5,w15,w108],[w102,w6,w76,w5,w108,w194],[w73,w4,w76,w5,w108,w194],[w122,w4,w6,w76,w5,w108],[w65,w4,w6,w220,w108],[w127,w6,w5,w344,w108],[w127,w6,w5,w196,w108],[w4,w6,w195,w5,w108],[w4,w127,w6,w5,w344,w108],[w327,w6,w5,w196,w108],[w157,w4,w5,w196,w108],[w345,w4,w6,w5,w108],[w4,w6,w141,w5,w15,w108],[w113,w99,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_25 : LevelN true s17_T 5 s17_d_5_25 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 182 [3312691585932905631,18257472140517498690,17674107937924018733,17816572161794486829,16128003759579038253,14534561716049411618,3593751753910301890,7934776444715150842,13531011354141846972,12803979248508257898,12839189062310628858,16125978278520400811,2158503030309125922,2157424879727665107,1382024761953721245,3312570277917766111,7689453772965592835,7455273438637618958,8120190494400253462,8264862539221791415,2534946827173328487,821356493561796107,8337976101161734886,14193290928651661542,4810371287915577823,4331888976921223013]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_26 : List (List Nat) := [[w4,w6,w76,w141,w5,w108],[w4,w6,w141,w5,w108],[w113,w102,w6,w76,w5,w108],[w113,w4,w76,w5,w105,w108],[w113,w99,w4,w6,w76,w5],[w113,w101,w4,w6,w76],[w346,w4,w6,w5,w108],[w4,w223,w6,w76,w15,w108],[w4,w223,w6,w76,w108],[w4,w223,w6,w125,w15,w108],[w4,w6,w5,w197,w15,w108],[w4,w6,w76,w5,w197,w108],[w157,w102,w6,w76,w5,w108],[w157,w4,w198,w76,w5,w108],[w101,w157,w4,w6,w76,w108],[w102,w6,w5,w105,w15,w108],[w73,w102,w6,w5,w15,w108],[w99,w102,w6,w5,w15,w108],[w101,w102,w6,w76,w15,w108],[w168,w6,w76,w5,w15,w108],[w244,w6,w76,w5,w15,w108],[w244,w6,w5,w15,w108],[w4,w6,w5,w200,w15,w108],[w136,w4,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_26 : LevelN true s17_T 5 s17_d_5_26 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 175 [1017242126992552671,17596372311155687903,4746644692164637485,17956660299488065477,8642606915019017757,3665845631755411276,3313561767745756668,18316948732571664291,12911248520046697757,12895575754380100063,16614673985738599094,3313294075111060208,8531803870697021379,16112531975151970247,13777320069497705665,12942109015621377529,10672961244395255991,17522936169473798328,12739204585067494815,1083972353077943802,16111781455462938770,10054788707207131202,9805512838721768601,8902397225468656537,12876091160861520609,10]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_27 : List (List Nat) := [[w4,w123,w76,w5,w15,w108],[w124,w4,w76,w5,w15,w108],[w4,w123,w5,w15,w108],[w4,w6,w5,w217,w183],[w101,w99,w4,w6,w76,w15],[w99,w104,w6,w5,w15,w108],[w101,w99,w4,w6,w15],[w161,w4,w6,w76,w108],[w4,w6,w76,w310,w108],[w102,w6,w248,w76,w5,w108],[w102,w249,w6,w76,w5,w108],[w102,w67,w6,w76,w108],[w102,w6,w76,w5,w108,w183],[w102,w104,w6,w76,w5,w108],[w102,w6,w76,w5,w105,w108],[w102,w6,w5,w105,w108],[w73,w102,w6,w76,w5,w108],[w117,w102,w6,w5,w108],[w102,w6,w199,w5,w108],[w99,w102,w6,w76,w5,w108],[w99,w102,w6,w5,w108],[w101,w102,w6,w76,w108],[w132,w4,w6,w76,w5,w108],[w101,w4,w198,w6,w76,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_27 : LevelN true s17_T 5 s17_d_5_27 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 265 [3759938064281125599,11226335254642278879,13215550763329569247,4280232619086866291,13969977125474852764,17996910811145328823,12546455115771831341,7549796789529010022,4926976335236312566,804849168925611110,3131480243608844043,4818721518425136984,13349477486116444602,13371714009269808624,3312516859864296944,11033253125779295172,17712867628393180660,15567636879712519469,2070795266915265685,14136219447078095627,13020152727091223661,17900862036748841145,1052493409348963085,815979162831985871,1011996197135769358,17994170654780339503,859326304507584338,17357074530443172619,3312488645223198477,12700960039264435605,13536504225494593712,7842224887880976825,12402347412499925868,16119278039344286475,3314458971807284818,13934945699992738822,3311305269893367494,16071932865152212741,10749525181037147730,4639516466678354655,17465767545179149023,2751125852772060957,171]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_28 : List (List Nat) := [[w168,w6,w76,w5,w108],[w4,w6,w199,w5,w105,w108],[w99,w4,w6,w5,w105,w108],[w101,w4,w6,w76,w105,w108],[w4,w6,w76,w5,w145,w108],[w244,w6,w76,w5,w108],[w4,w6,w76,w5,w200,w108],[w101,w73,w4,w6,w76,w108],[w4,w6,w76,w5,w201],[w4,w6,w134,w76,w5,w108],[w4,w6,w134,w76,w5],[w99,w117,w4,w6,w5,w108],[w101,w117,w4,w6,w76,w108],[w4,w76,w5,w135,w108],[w136,w4,w76,w5,w108],[w4,w6,w199,w5,w183],[w101,w4,w6,w199,w76,w108],[w4,w123,w76,w5,w108],[w124,w4,w76,w5,w108],[w101,w4,w6,w76,w183],[w99,w104,w6,w76,w5,w108],[w99,w4,w6,w76,w112,w108],[w101,w99,w4,w6,w76,w108],[w101,w99,w4,w6,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_28 : LevelN true s17_T 5 s17_d_5_28 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 280 [3904041162718604425,13142312223851700959,8128639657071056382,3313860835351067231,3312691030204211062,7124543075433766758,7217960529494728552,11212648792992539359,16111115271861781215,14924360400885876561,8120195421874774751,8264862539336086199,5674330119219934823,5432150005391037151,3122452428464763061,7124594683730386702,17350433176557071866,3313843246164570413,16096088816289505254,3314124718661827426,13209865896092961766,12879259056722538722,16070864307376664761,12731872661508632946,12333964150584291554,8120186334597557035,12875985666116121271,9584468588102051698,8277360126354186057,8639080508831000770,7689746557951046367,11203187133121984118,7052489370506551195,6930460274229410224,12611536868033401958,9695236622441163629,3310602423067160052,18253897733699198855,17986374354464640025,16082625195925243437,17756289115444083058,12370010439405045549,18262905485503082342,64789785182446893]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_29 : List (List Nat) := [[w101,w129,w6,w76,w108],[w101,w4,w6,w250,w76,w108],[w101,w4,w234,w6,w76,w108],[w101,w4,w6,w76,w112,w108],[w4,w6,w5,w347,w108],[w237,w4,w5,w15,w31,w108],[w4,w125,w5,w135,w15,w108],[w136,w4,w125,w5,w15,w108],[w129,w6,w250,w5,w15,w108],[w129,w234,w6,w5,w15,w108],[w240,w6,w348,w5,w15,w108],[w240,w349,w6,w5,w15,w108],[w208,w6,w329,w55,w5,w15],[w208,w6,w55,w5,w15,w350],[w351,w208,w6,w55,w5,w15],[w352,w208,w6,w55,w5,w15],[w70,w208,w4,w6,w76],[w353,w4,w6,w5,w354,w15],[w353,w355,w4,w6,w5,w15],[w353,w4,w6,w76,w5],[w208,w4,w121,w6,w76],[w208,w6,w264,w76,w5],[w356,w4,w6,w76,w5],[w357,w6,w55,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_29 : LevelN true s17_T 5 s17_d_5_29 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 129 [17795742991041558089,10708509125139367981,18046732290069754084,5386149984057354029,11281907252900408822,1237101261778029638,810016672242693751,13110308283367186911,1742329499710074356,12875985619955933073,12778138074990294354,12766344895680875376,3101585047876340496,3102429955230487851,12732435774750591787,13173223221638509234,4]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_30 : List (List Nat) := [[w240,w6,w55,w5,w15,w131],[w4,w240,w6,w5,w15,w358],[w4,w268,w6,w5,w15,w359],[w360,w268,w6,w5,w15,w131],[w361,w268,w6,w5,w15,w131],[w268,w6,w5,w15,w359],[w4,w6,w5,w334,w213],[w106,w4,w6,w362,w15,w131],[w106,w4,w6,w50,w76,w131],[w129,w6,w50,w5,w15,w131],[w4,w129,w46,w6,w76,w131],[w106,w4,w312,w6,w76,w131],[w4,w121,w6,w76,w207],[w4,w121,w6,w5,w179,w207],[w4,w121,w6,w363,w76,w5],[w4,w121,w6,w363,w76],[w4,w121,w6,w329,w5,w131],[w4,w121,w6,w205,w76,w131],[w4,w6,w329,w205,w5,w131],[w4,w6,w205,w76,w131],[w189,w4,w121,w6,w76,w131],[w4,w121,w6,w76,w131,w364],[w253,w4,w6,w5,w15,w131],[w4,w6,w76,w131,w364]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_30 : LevelN true s17_T 5 s17_d_5_30 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 92 [8530164569039649562,6560402596753708647,9430434506910183974,3122792148676128243,6968675776251169550,6567744557560280411,3124138367680639563,7371094018234694751,820924927375535199,7371067725927951862]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_31 : List (List Nat) := [[w365,w4,w121,w6,w76,w131],[w4,w254,w6,w5,w15,w131],[w365,w4,w6,w76,w131],[w4,w121,w76,w105,w131],[w73,w4,w121,w76,w131],[w366,w4,w6,w5,w15,w207],[w255,w118,w4,w6,w5,w207],[w367,w4,w6,w5,w15,w131],[w256,w4,w6,w5,w15,w224],[w106,w256,w4,w6,w5,w15],[w106,w4,w6,w76,w207],[w4,w129,w6,w5,w15,w207],[w4,w6,w5,w196,w207],[w367,w4,w6,w5,w15,w207],[w256,w4,w6,w5,w15,w368],[w365,w256,w4,w6,w5,w15],[w256,w4,w6,w5,w179],[w256,w4,w6,w5,w369,w15],[w256,w367,w4,w6,w5,w15],[w256,w4,w6,w76,w5],[w4,w76,w5,w105,w207],[w73,w4,w76,w5,w207],[w4,w6,w177,w5,w207],[w206,w4,w6,w5,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_31 : LevelN true s17_T 5 s17_d_5_31 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 156 [9430353099189630466,7358331066370143845,2309795939726797579,3110680208594832219,13221320494624869899,9430268566034910000,820981575743250790,4280721973493253390,17357074402383387403,821433296877194176,12733858611402867423,1084816840277756784,2716269469347721916,801125454131891035,1034433126736792354,1204238670272443830,29098239407273393]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_32 : List (List Nat) := [[w365,w4,w6,w76,w207],[w4,w254,w6,w5,w15,w207],[w4,w6,w5,w332,w207],[w255,w4,w6,w5,w207],[w4,w6,w76,w370,w131],[w118,w4,w129,w6,w76,w131],[w257,w4,w6,w5,w15,w131],[w4,w241,w6,w76,w5,w131],[w4,w127,w6,w5,w179,w207],[w4,w127,w6,w5,w15,w273],[w176,w4,w6,w5,w15,w273],[w242,w4,w6,w5,w15,w131],[w127,w6,w5,w72,w15,w131],[w4,w6,w5,w258,w15,w131],[w259,w4,w6,w5,w15,w131],[w4,w127,w6,w5,w15,w156],[w106,w4,w127,w6,w76,w15],[w127,w6,w76,w5,w72,w131],[w4,w6,w76,w5,w258,w131],[w259,w4,w6,w76,w5,w131],[w4,w127,w76,w5,w105,w131],[w4,w127,w6,w76,w5,w156],[w106,w4,w127,w6,w76],[w127,w129,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_32 : LevelN true s17_T 5 s17_d_5_32 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 113 [16190975371584766687,13295434463141629537,17732179555606966451,13092539654050576429,5080869174326486196,3312822897271422879,4286037834475888552,12950764477547329403,1088607630097102004,16104171737045982988,17350168139880423042,1814370738503404829,10583374461053897591,16195223945157063410,16730297894025309681,3314579065146409695,17384997052344]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_33 : List (List Nat) := [[w4,w177,w5,w105,w131],[w255,w4,w6,w177,w131],[w4,w6,w177,w5,w213],[w120,w256,w4,w6,w5,w179],[w4,w371,w6,w5,w15,w131],[w255,w89,w4,w6,w5,w131],[w255,w4,w6,w76,w131],[w4,w5,w105,w179,w131],[w4,w6,w5,w179,w156],[w225,w4,w6,w5,w179,w131],[w4,w6,w5,w179,w281],[w255,w327,w4,w6,w5,w131],[w4,w6,w5,w179,w213],[w4,w371,w6,w5,w179,w131],[w255,w372,w4,w6,w5,w131],[w255,w4,w371,w6,w5,w131],[w255,w373,w4,w6,w5,w131],[w106,w4,w6,w76,w116,w15],[w114,w4,w6,w5,w15,w131],[w89,w4,w6,w116,w5,w131],[w106,w4,w6,w116,w15],[w120,w4,w5,w105,w15,w156],[w120,w106,w4,w76,w105,w15],[w120,w171,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_33 : LevelN true s17_T 5 s17_d_5_33 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 131 [1010407972963113771,12746876219189910363,6560463414032532912,13021807537005377038,339089809975866882,12875891781147865318,809273680842634674,13750016344287589979,809353057827599285,7570378008336344667,55440332972582443,3311433116449739487,17754477117986588249,12902287046787210525,0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_34 : List (List Nat) := [[w120,w4,w129,w6,w76,w15],[w142,w4,w6,w116,w5,w131],[w4,w6,w116,w5,w72,w131],[w97,w4,w6,w116,w5,w131],[w102,w4,w6,w116,w5,w131],[w114,w4,w6,w76,w5,w131],[w106,w4,w6,w76,w116],[w115,w4,w6,w116,w5,w131],[w4,w6,w116,w5,w258,w131],[w260,w4,w6,w116,w5,w131],[w114,w4,w6,w116,w5,w131],[w106,w4,w6,w116],[w4,w6,w177,w5,w156],[w120,w4,w5,w72,w105,w131],[w120,w106,w4,w6,w76,w72],[w261,w4,w6,w76,w5,w131],[w120,w4,w248,w76,w5,w131],[w120,w102,w4,w5,w105,w131],[w120,w106,w102,w4,w6,w76],[w120,w4,w76,w5,w105,w156],[w120,w106,w4,w76,w105],[w120,w171,w4,w6,w76,w5],[w120,w4,w129,w6,w76],[w338,w4,w374,w6,w5,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_34 : LevelN true s17_T 5 s17_d_5_34 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 168 [7578983511306765023,9185423487017758192,8966912051489140739,193651614183251947,3313403437573337759,3311358173565108169,17487364300825878393,23676933101316141,18354377597695464159,10583434032884866873,17339667717827911439,11742601863065886537,7052816177791410911,16134477656904985135,2162188374946742162,6968676171198984887,4192277991646572022,9430406975356854251,13016211079764595726,17573573422919331317,17744937916240456237,3364852383194569261,17844069912436380383,4192275446964087777,8989449497889645279,16479510166474980143,14394246441066166209,11736311311157937255,2451399]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_35 : List (List Nat) := [[w338,w375,w4,w6,w5,w131],[w168,w6,w5,w72,w15,w131],[w244,w6,w5,w72,w15,w131],[w4,w123,w5,w72,w15,w131],[w124,w4,w5,w72,w15,w131],[w376,w4,w5,w15,w131],[w4,w6,w76,w154,w105,w131],[w73,w4,w5,w15,w213],[w73,w4,w6,w76,w154,w131],[w4,w129,w6,w76,w15,w156],[w4,w6,w76,w154,w156],[w4,w6,w76,w377,w131],[w102,w6,w5,w72,w105,w131],[w168,w6,w76,w5,w72,w131],[w106,w4,w6,w72,w105,w131],[w244,w6,w76,w5,w72,w131],[w106,w117,w4,w6,w72,w131],[w4,w6,w76,w5,w378],[w262,w4,w184,w76,w5,w131],[w106,w262,w4,w6,w76,w131],[w106,w4,w6,w76,w72,w156],[w106,w4,w6,w76,w72,w183],[w4,w123,w76,w5,w72,w131],[w124,w4,w76,w5,w72,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_35 : LevelN true s17_T 5 s17_d_5_35 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 79 [2450154696417261138,13211069472757144411,2021649263634095696,13740546432243528267,3107685140088651524,7244653491178114599,17343561592022949718,17728595150677973549,2712034843181]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_36 : List (List Nat) := [[w67,w4,w6,w248,w76,w131],[w106,w4,w6,w248,w76,w131],[w249,w67,w4,w6,w76,w131],[w102,w67,w4,w6,w105,w131],[w106,w4,w6,w76,w263],[w106,w102,w4,w6,w105,w131],[w106,w4,w6,w264,w76,w131],[w106,w4,w6,w76,w265],[w376,w4,w76,w5,w105,w131],[w376,w4,w76,w5,w131],[w4,w129,w198,w6,w76,w131],[w106,w168,w4,w6,w76,w131],[w4,w76,w5,w105,w213],[w106,w4,w6,w76,w105,w156],[w4,w129,w6,w76,w105,w131],[w379,w106,w4,w76,w105,w131],[w380,w106,w4,w76,w105,w131],[w106,w267,w4,w6,w76,w105],[w106,w267,w4,w6,w76],[w4,w269,w6,w76,w5,w131],[w106,w4,w244,w6,w76,w131],[w73,w4,w76,w5,w213],[w106,w73,w4,w6,w76,w156],[w73,w4,w129,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_36 : LevelN true s17_T 5 s17_d_5_36 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 139 [3312508963923772127,7683949947925737380,18356308417703201611,2646478268351368733,13135675668117280267,2356142025462382768,4967997723511819010,6867042612121805535,1021009982903940688,16933781669899084299,3313012836333862660,18027344858918301562,3395807323095097099,7415790265445974058,6980690773933946402,17428678967072841559,12835454525274990171,17853555020235034800,137348707901316]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_37 : List (List Nat) := [[w380,w106,w73,w4,w76,w131],[w106,w4,w321,w6,w76,w131],[w4,w121,w6,w76,w213],[w4,w121,w6,w381,w76],[w106,w4,w6,w76,w213],[w382,w4,w6,w76,w5],[w365,w4,w6,w76,w213],[w4,w121,w6,w381,w76,w5],[w117,w4,w129,w6,w76,w131],[w106,w171,w4,w6,w76],[w4,w129,w6,w76,w156],[w106,w41,w4,w6,w76,w156],[w106,w43,w4,w6,w76,w156],[w106,w97,w4,w6,w76,w156],[w4,w6,w383,w76,w154,w131],[w4,w384,w6,w76,w154,w131],[w106,w4,w6,w250,w76,w131],[w106,w4,w268,w6,w76,w131],[w106,w268,w6,w76,w131],[w106,w4,w385,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_37 : LevelN true s17_T 5 s17_d_5_37 := levelStep_fast (nl := 486) (nx := s17_x_4) (decHints s17_P 146 [2765809065248777792,6128848298377435995,5431590079047792050,13138236311476783974,7858230679842982768,16190975083821642463,16090004621150064225,17676206221809369778,12733153917814135597,6930466649708754016,17730187706321187551,12889130612774632237,7623169976878238566,31460806273465493,1013207524077209340,1348759494]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := (((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ s17_d_5_3)) ++ ((s17_d_5_4 ++ s17_d_5_5) ++ (s17_d_5_6 ++ (s17_d_5_7 ++ s17_d_5_8)))) ++ (((s17_d_5_9 ++ s17_d_5_10) ++ (s17_d_5_11 ++ (s17_d_5_12 ++ s17_d_5_13))) ++ ((s17_d_5_14 ++ s17_d_5_15) ++ (s17_d_5_16 ++ (s17_d_5_17 ++ s17_d_5_18))))) ++ ((((s17_d_5_19 ++ s17_d_5_20) ++ (s17_d_5_21 ++ s17_d_5_22)) ++ ((s17_d_5_23 ++ s17_d_5_24) ++ (s17_d_5_25 ++ (s17_d_5_26 ++ s17_d_5_27)))) ++ (((s17_d_5_28 ++ s17_d_5_29) ++ (s17_d_5_30 ++ (s17_d_5_31 ++ s17_d_5_32))) ++ ((s17_d_5_33 ++ s17_d_5_34) ++ (s17_d_5_35 ++ (s17_d_5_36 ++ s17_d_5_37))))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 s17_l_5_3)) (LevelN_append (LevelN_append s17_l_5_4 s17_l_5_5) (LevelN_append s17_l_5_6 (LevelN_append s17_l_5_7 s17_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_9 s17_l_5_10) (LevelN_append s17_l_5_11 (LevelN_append s17_l_5_12 s17_l_5_13))) (LevelN_append (LevelN_append s17_l_5_14 s17_l_5_15) (LevelN_append s17_l_5_16 (LevelN_append s17_l_5_17 s17_l_5_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_19 s17_l_5_20) (LevelN_append s17_l_5_21 s17_l_5_22)) (LevelN_append (LevelN_append s17_l_5_23 s17_l_5_24) (LevelN_append s17_l_5_25 (LevelN_append s17_l_5_26 s17_l_5_27)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_28 s17_l_5_29) (LevelN_append s17_l_5_30 (LevelN_append s17_l_5_31 s17_l_5_32))) (LevelN_append (LevelN_append s17_l_5_33 s17_l_5_34) (LevelN_append s17_l_5_35 (LevelN_append s17_l_5_36 s17_l_5_37))))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 908 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w4,w6,w8,w5,w179,w131],[w4,w6,w8,w5,w15,w131,w273],[w274,w4,w6,w8,w5,w15,w131],[w103,w4,w6,w149,w5,w15,w131],[w106,w4,w6,w149,w8,w15,w131],[w4,w6,w278,w149,w5,w15,w131],[w4,w6,w278,w5,w15,w131],[w386,w4,w6,w149,w5,w15,w131],[w386,w4,w6,w5,w15,w131],[w4,w6,w149,w5,w15,w131,w273],[w4,w6,w5,w15,w131,w273],[w274,w4,w6,w149,w5,w15,w131],[w274,w4,w6,w5,w15,w131],[w65,w4,w6,w149,w131],[w106,w4,w6,w149,w15,w131],[w282,w4,w6,w149,w5,w15,w131],[w4,w6,w5,w15,w131,w296],[w387,w4,w6,w5,w15,w131],[w4,w6,w277,w76,w5,w131],[w106,w4,w6,w277,w5,w15,w131],[w282,w4,w6,w277,w5,w131],[w4,w6,w214,w5,w15,w131],[w4,w6,w214,w15,w131],[w4,w6,w5,w15,w131,w281]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 437 [12826817581315695274,12695385667150358101,12770881134108809987,3450586431093671860,2009432469673140657,3145969446513944240,12155931866535670315,4268140473692097371,7735812728209693563,13021510386764329394,12847444970142020020,3133163092421489073,211863456244763406,17560010438538656571,13020944663915350786,1966695604481537201,12949735375864313419,11812993756296624387,10055316082755517323,1025513857075606458,10379329331689582639,6783898043601384767,16139901583723068223,8870714663420951568,1004830630579239707,8428399500560707521,13776235537515393071,554078213806208693,13197547448588507931,7721053097144568691,12157672303111117595,809256104604945211,13092721040976568923,6566725904963252450,2716263273461406491,802297907974916939,803246176257903451,1980206265467079499,12876404309624560507,3797461903035016624,2859590167534717774,8879756490373902923,17739409750174410287,16365555355257342931,4542757807608947123,12932963954519151870,800368716748299063,12949169101572649138,476873212243492]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w4,w6,w5,w15,w281],[w324,w4,w6,w76,w5,w131],[w106,w324,w4,w6,w5,w15,w131],[w4,w6,w76,w5,w131,w194],[w4,w6,w220,w5,w15,w131],[w4,w6,w8,w272,w5,w15,w131],[w103,w4,w6,w8,w76,w5,w131],[w103,w106,w4,w6,w8,w5,w15],[w4,w6,w272,w5,w15,w131],[w4,w6,w5,w388,w15,w131],[w103,w4,w6,w76,w5,w15,w131],[w103,w4,w6,w76,w5,w131],[w103,w65,w4,w6,w5,w131],[w103,w106,w4,w6,w5,w15],[w73,w4,w8,w76,w5,w15,w131],[w73,w4,w8,w5,w15,w131],[w153,w4,w6,w76,w5,w15,w131],[w153,w4,w6,w5,w15,w131],[w4,w6,w8,w5,w15,w131,w156],[w286,w4,w6,w8,w5,w15,w131],[w106,w4,w6,w8,w76,w15,w131],[w282,w4,w6,w8,w76,w5,w131],[w4,w8,w76,w5,w105,w131],[w73,w4,w8,w76,w5,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 434 [16263592397922049563,809305476979244841,2716249241048756962,803263570675807410,6566442744440561727,17632071602261396258,12514794003561659347,7660379266460237602,3551955487806344054,13164670539888544542,4259885501608839974,2474659764069169979,3394336598332128079,2368735602733174654,13093006117568624565,13219386183038383798,820318530605396915,13135692940204252027,12830222241438049716,13093005832011100710,2747542194921846453,13225653414039715906,1115502315664264053,7486661664405691131,6124990816377253735,7072672486110487842,12746508242522939615,12949173512571433217,2454773075665471475,6582896725531438951,16285328645451987122,2645502718318346512,13166989892518586546,2368730036941796532,13963326754148103358,1004832802338642977,12949345076775497698,11653274588031463856,5716686274553387835,7281006730504352284,2364941472770631003,2716404615517576859,11164672588151721458,3521721394026979362,2021555630749275893,2469926698550516494,2288]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w4,w6,w278,w8,w76,w5,w131],[w4,w6,w278,w76,w5,w131],[w4,w6,w76,w5,w285,w131],[w153,w4,w6,w8,w76,w5,w131],[w153,w4,w6,w76,w5,w131],[w389,w4,w6,w76,w5,w131],[w4,w6,w8,w76,w5,w131,w156],[w286,w4,w6,w8,w76,w5,w131],[w106,w4,w6,w8,w76,w131],[w129,w6,w8,w5,w15,w131],[w4,w6,w390,w8,w5,w15,w131],[w4,w6,w8,w5,w391,w15,w131],[w4,w6,w8,w154,w5,w15,w131],[w4,w293,w6,w5,w15,w131],[w282,w4,w60,w6,w5,w15,w131],[w288,w4,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w289],[w4,w6,w5,w15,w289],[w4,w392,w6,w76,w5,w131],[w106,w4,w392,w6,w5,w15,w131],[w45,w6,w5,w15,w131,w290],[w4,w6,w76,w5,w15,w131,w290],[w4,w6,w76,w5,w131,w290],[w65,w4,w6,w5,w131,w290]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 496 [6569353312408289794,2475582707154488875,1019320994879396699,13380773501939178251,17633480087780990505,2716239513810604813,5434474767883175966,17501619393362488139,3111793699852103652,803263570675871970,2355631869215305951,2357439031396737627,2715716703018454823,4394592901012595698,10376896505205476895,17685523474623291536,6848836976671129608,17478279042465490014,11113664507724627173,12821679073851644412,18222122987782088435,5887923540539972092,5703201950182520603,1348180156991321789,8910939986810287802,7732771892685863697,5449359563683425075,250859330912695472,10443847876704338403,2167193728340662543,12770866134206097082,1014351914226398384,3545198297212172826,6571087418658730430,4268017559514015343,3128609843865148171,12685280239198319211,5408271259033142966,7417628375355775819,1234725881508092763,13237123507016708272,4102932690154831920,11761414329880020847,14989868206086558513,701105950298697482,6939021686899803166,13144712113371677872,5827698761093480550,1258598480]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w4,w6,w5,w196,w15,w131],[w4,w6,w5,w196,w131],[w40,w102,w45,w6,w5,w15,w131],[w101,w40,w45,w6,w5,w15,w131],[w40,w45,w6,w76,w15,w131],[w40,w45,w6,w76,w131],[w282,w40,w45,w6,w5,w15,w131],[w4,w6,w76,w5,w291,w15,w131],[w40,w4,w76,w5,w105,w15,w131],[w40,w4,w6,w5,w15,w131,w156],[w286,w40,w4,w6,w5,w15,w131],[w106,w40,w4,w6,w76,w15,w131],[w282,w40,w4,w6,w76,w5,w131],[w4,w6,w76,w5,w291,w131],[w4,w393,w6,w76,w5,w131],[w40,w4,w76,w5,w105,w131],[w40,w4,w6,w76,w5,w131,w156],[w286,w40,w4,w6,w76,w5,w131],[w106,w40,w4,w6,w76,w131],[w40,w4,w6,w5,w391,w15,w131],[w40,w4,w6,w154,w5,w15,w131],[w45,w4,w293,w6,w5,w15,w131],[w45,w4,w6,w5,w15,w131,w294],[w58,w102,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 368 [11629902160710776427,16162016842224155243,6563628202465868449,1564549735201546977,17573395433278805969,3768307838669086981,1010130890073047280,10055140503927524783,16155695033512491451,12686309469295869653,8571159425729972996,10754841769941177056,15339302043698657773,15777023527409890046,3479993245647506938,262233201811453360,363477662449771322,11212612842598783824,65786151879875328,14177578553456067086,8599745554499810996,12876548190218234757,5786850312017042176,6558461196281776987,153315950148825312,11212566360345303822,2493757827734084352,12713789939692358656,12707921206504796912,4340421382710570761,607719914066684975,4325989264428126219,11791764537387609916,7717923956022991700,13020827888790756227,10343492339808418578,3871059443893844134,70210554]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w101,w58,w4,w6,w5,w15,w131],[w58,w45,w6,w5,w15,w131,w108],[w58,w45,w6,w5,w15,w108],[w58,w45,w4,w6,w76,w15,w131],[w58,w45,w4,w6,w76,w131],[w394,w4,w6,w5,w15,w131],[w394,w4,w6,w5,w15],[w45,w4,w6,w295,w5,w15,w131],[w45,w4,w6,w5,w15,w131,w296],[w158,w102,w4,w6,w5,w15,w131],[w101,w158,w4,w6,w5,w15,w131],[w158,w45,w6,w5,w15,w131,w108],[w158,w45,w6,w5,w15,w108],[w158,w45,w4,w6,w76,w15,w131],[w158,w45,w4,w6,w76,w131],[w395,w4,w6,w5,w15,w131],[w395,w4,w6,w5,w131],[w102,w45,w6,w5,w72,w15,w131],[w45,w4,w6,w5,w15,w131,w263],[w305,w45,w4,w6,w5,w15,w131],[w101,w102,w4,w6,w5,w15,w131],[w102,w45,w6,w5,w15,w131,w108],[w102,w45,w6,w5,w15,w108],[w297,w102,w45,w4,w6,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 420 [4861904334729452362,3524406865550406775,11101222742035835705,18064942067996485945,10456788314194966950,11821378560130779849,1139657737489100991,17946291461803275307,11101899749567603725,12731990579282400761,5447017651177567304,2202737072625363275,10707622720044604955,2169360776502844174,11665046917722546665,5416635311207449195,539204916231593771,6596202259448717195,18193315559341158427,949120683970785307,9867392422311379828,13915551665396846227,11390130323734983540,17956170431930376415,12878053884661698486,11037763821012957314,5313422785961852203,10304284296441598176,15490616462506785178,13020089826472073611,16866800269239495172,4468109722345610753,11592706421788942817,804905773372137822,17707462655178655803,12987021715604202765,8395771576948852662,9852637232647194439,1114440319525139371,9842768585581740794,14348995737555087593,2159928688219659766,17489870356958017938,30633034720]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w118,w102,w45,w4,w6,w5,w131],[w102,w6,w5,w72,w15,w131],[w102,w4,w6,w248,w5,w15,w131],[w102,w249,w4,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w263],[w305,w4,w6,w5,w15,w131],[w102,w6,w5,w15,w131,w108],[w102,w6,w5,w15,w108],[w118,w102,w4,w6,w5,w131],[w102,w4,w6,w5,w15,w131,w173],[w120,w102,w4,w6,w5,w15,w131],[w163,w6,w5,w15,w131,w108],[w163,w6,w5,w15,w108],[w4,w6,w5,w15,w131,w396],[w4,w163,w6,w5,w15,w131,w173],[w120,w4,w163,w6,w5,w15,w131],[w4,w46,w6,w5,w15,w131,w169],[w118,w4,w6,w5,w15,w131,w169],[w4,w6,w76,w15,w131,w169],[w4,w6,w76,w131,w169],[w4,w6,w5,w397,w15,w131],[w101,w45,w4,w6,w125,w15,w131],[w45,w4,w6,w5,w238,w15,w131],[w101,w297,w45,w4,w6,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 419 [17873468466655858320,6567648573648306717,1971181406288760667,17706495226147905018,13236276897828018410,12806578880239417267,4277095304517061472,12806595830507869881,12731926516120107937,1012038309680613477,823168600298453883,823044975485677323,9830244734114436553,10441661641176243979,2157434373714676494,9712025088762346243,10356308196619411211,10793259784649552060,12225486041590906635,16555055599927539128,3122552181909856944,12804192995842154251,13284395358507396881,11004746210685460917,816694675893631243,12963905728853586399,11063294926055279488,9273449650050537867,2160375282838401208,810252699788500931,4254572013694845112,6578515176840733114,3593759713502387003,9920921865694157592,17483721093753724763,2159404671476972395,7779041141183961876,10693310593412226918,16809379286613727595,2602505237590985024,7369368792438012095,10649133955756072596,13122259760291756411,4268122850951973765,8897305905246976875,3119634656175817835,3415225392]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w101,w120,w45,w4,w6,w5,w15],[w101,w45,w4,w6,w76,w15,w131],[w101,w45,w4,w6,w76,w131],[w101,w4,w6,w250,w5,w15,w131],[w101,w4,w234,w6,w5,w15,w131],[w101,w4,w6,w125,w15,w131],[w4,w6,w5,w238,w15,w131],[w101,w4,w46,w6,w5,w15,w131],[w101,w118,w4,w6,w5,w15,w131],[w101,w120,w4,w6,w5,w15],[w101,w4,w6,w76,w15,w131],[w101,w4,w6,w76,w131],[w297,w45,w6,w15,w131,w108],[w45,w46,w6,w5,w15,w131,w108],[w118,w45,w6,w5,w15,w131,w108],[w45,w6,w5,w15,w108,w173],[w120,w45,w6,w5,w15,w108],[w45,w111,w6,w5,w15,w131,w108],[w157,w45,w6,w5,w15,w131,w108],[w45,w6,w76,w15,w131,w108],[w45,w6,w76,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 515 [13805671502729922489,7583097193749461065,15181805433936726937,10574337091676220303,16074747031474235708,17996274820353464129,4296913142469657629,4293121910574800788,17743966586439355071,7235954987680283491,6582962732287440475,11054994836606465611,3817394017457093483,7755675418824400667,4940696979063978843,14408518494747237179,13792008031556027451,7399667137375389292,17565794011792698219,5316011631338022452,7691982420213621862,4332058768514136159,14164883247451640777,11261637294996527091,13385940950389145446,16068894313193687224,5448433497183721297,6980350786534499147,6168073374955151606,4897928784455736820,17317760883362317172,16133850131716956155,4112319851638798385,16071648617490821913,4041450650296283233,8761595263783209144,17831040064632123807,16072493328439395869,16097539868023371361,18113212114326239537,10055202951440492485,4839667001387903220,12884643713494071476,13387963407678552248,14969802901691774132,17488673663797365241,8205375953277037369,8266013560600750576,7815776280208770975,10865421839926386568,10901882728840010180,2159651105472110411,5503240835333473399,8774187385325059996,14959912815647289823,15500823058489659252,233]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w45,w6,w125,w15,w131,w108],[w282,w45,w6,w5,w15,w108],[w45,w6,w5,w217,w15,w131,w108],[w297,w45,w6,w15,w108],[w45,w46,w6,w5,w15,w108],[w118,w45,w6,w5,w15,w108],[w45,w111,w6,w5,w15,w108],[w45,w6,w5,w15,w108,w194],[w113,w45,w6,w5,w15,w108],[w157,w45,w6,w5,w15,w108],[w45,w6,w76,w15,w108],[w45,w6,w76,w108],[w45,w6,w125,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 506 [4554147026879613835,1041632728478644086,6312186267228390553,5164277979192096153,795879891765249140,16679629566695144315,8205352497209628595,10058993415561644867,2158037069621038739,1123403876284338952,14928933361343848338,2374609906576596534,9318141935656696235,4224283727654206136,4071504099461790387,3146763738791255979,9980504098437956063,3535111369629371960,10133037717566881651,5816055179824471544,17575330497742912783,656947987494153168,12365212857050922255,14569671786815889887,12342478419587607319,4115718909071581099,2160239974324349747,12370534404185355240,18216967771835440910,8192925130036582685,8134507612623229407,3668103959979979235,9479393180119158479,13197782900190836535,9763401431150839674,16359921579877955692,3681437386176182513,2197702854258946871,11044130165611536863,17907363888071850511,14479323108306278941,11465667399015805407,11664158236923600443,10430262563407907783,12878246031827639151,3142590722237827467,3112755496864031199,9180573232278571215,16819288682008665335,17491033035072467632,18022828184380103197,2015017833367516872,14670978729442384121,4259827668328586745,18229324306577666527,17776234786645844447,17983187741040409373,2159679949475215814,10923763443213138322,17562664119489469945,16130519461510748189,4187775339664634001,8908647738828693983,16072943282484654559,189481316801]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w45,w6,w5,w217,w15,w108],[w302,w45,w6,w5,w15,w108],[w45,w4,w6,w298,w15,w131],[w282,w297,w45,w4,w6,w15,w131],[w187,w45,w4,w6,w5,w15,w131],[w70,w45,w4,w6,w15,w131],[w45,w4,w6,w5,w15,w131,w311],[w45,w4,w46,w6,w76,w131],[w189,w45,w4,w6,w5,w15,w131],[w189,w4,w6,w5,w15,w131],[w45,w312,w6,w5,w15,w131],[w45,w4,w6,w5,w15,w131,w207],[w45,w4,w6,w5,w15,w207],[w118,w45,w4,w6,w76,w131],[w172,w45,w4,w6,w5,w15,w131],[w45,w314,w6,w5,w15,w131],[w45,w4,w6,w76,w15,w131,w173],[w45,w4,w6,w76,w131,w173],[w45,w4,w6,w5,w300,w15,w131],[w175,w45,w4,w6,w5,w15,w131],[w175,w4,w6,w5,w15,w131],[w45,w4,w6,w301,w15,w131],[w45,w4,w6,w5,w179,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 495 [16109579968135779464,4248314383520807457,14946385806688383759,4832164083797799161,13172925414956398891,8578943268431863282,3708123984064780152,14356382660800313259,13205952089425649286,576593255920770546,12913086614238628622,17487669488761308340,628831090899017596,6605124801804941488,11503633763185655899,2454467779258420730,13969929709329440625,12697044551465632292,13317136336636928130,16087614394357121714,3904369089489143233,8943575747569130995,13432948662366596003,17488795934743835575,13020384510726867997,13093574358821286324,16381833975301879992,6056771684951345905,4004747951962567979,17634901932308822199,12912131409752131085,1022514699758318933,17491085827163754039,18220932831667670045,13371946748585438237,3110730333887929842,12878194328903205343,13970073813752480948,16099078943331758780,18428463778082058561,18325673786518416231,1966695671671815197,13020904377768686363,16106857924860773172,1006678620285825233,3112218100378850695,11511727753095578296,17847111307626547611,12505046654729520669,4629957675576319899,1154278160953191182,1130133211664216354,1953290104887701919,6587476918660095867,17823824421712501627,10063931085480130343,12721261826840176826,6980425911157239560,12684337631941932214,17924220256580769429,603727748045417228]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w45,w4,w6,w5,w179,w131],[w120,w45,w4,w6,w76,w15,w131],[w120,w45,w4,w6,w76,w131],[w45,w6,w76,w72,w15,w131],[w45,w4,w6,w76,w105,w15,w131],[w73,w45,w4,w6,w76,w15,w131],[w45,w4,w6,w76,w15,w131,w156],[w282,w45,w4,w6,w76,w131],[w45,w6,w76,w72,w131],[w45,w4,w198,w6,w76,w131],[w45,w4,w6,w76,w105,w131],[w73,w45,w4,w6,w76,w131],[w117,w45,w4,w6,w76,w131],[w45,w4,w6,w76,w131,w156],[w286,w45,w4,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 524 [6176235746305911296,15122821478439271227,16176215599317768153,18357198749330961072,577229112809129485,11292509931035841835,16190705506822516880,14780246430907909248,1100194458082683648,16069067730496953435,1115871789829914065,18239002347846835707,18005665274569394588,2662277375834394141,13087347452856076331,5256301438516392626,11105298208585212383,3460084497707610923,12730020213920827467,3136087786834453842,16094058756454239019,196382134157988577,7401301261180160811,13220869821349229238,10572667390332367074,13393974367937487097,17490138299954503156,3129471732962774557,2159724369263714783,17497011966230835358,16080962957128752413,16275775811325443297,1089308030470413566,3099079908682404064,2157271506938502642,8205292624174188575,4805587278415732212,2157752171842695647,11516538836416699313,6848208877599113112,13381850217005840818,17428820175279987593,700787694057093555,66742527732133931,2159955816918348255,1009299864058135663,16159055229639921160,522210977204983536,11465070010652745756,17487723764416978424,13969932438998266089,10312665571162594806,17488603919437802283,11259758534371286813,6061267060501129984,3133975318913616223,3110662559707029262,17603429509311955632,15735410255186216298,16083194130520905375,11274886871791688929,16112962025307470808,16441308229945462737,9596640796385338032,685306617895267115,3117706944895265691,2159210125333804645,4583455897495]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w180,w45,w4,w6,w5,w15,w131],[w54,w4,w322,w6,w5,w15,w131],[w61,w54,w6,w5,w15,w108],[w4,w6,w398,w5,w15,w131],[w399,w4,w6,w5,w15,w131],[w4,w6,w323,w76,w5,w131],[w106,w4,w6,w323,w5,w15,w131],[w54,w4,w6,w214,w5,w15,w131],[w54,w4,w6,w214,w15,w131],[w54,w4,w6,w5,w15,w281],[w324,w54,w6,w5,w15,w108],[w54,w249,w4,w6,w5,w15,w131],[w102,w54,w6,w5,w15,w108],[w4,w6,w5,w15,w131,w325],[w67,w6,w5,w15,w131,w108],[w67,w6,w5,w15,w108],[w67,w4,w52,w6,w15,w131],[w118,w67,w4,w6,w5,w131],[w67,w4,w6,w5,w15,w131,w173],[w120,w67,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 464 [12889829792243955515,7727598475813594289,4463594554109363035,16720602661714814264,13831082148724179216,13020162208719965056,13236760362686198961,13067390272637744051,8409544005749159864,13295102954027510562,2787869878490657201,4039150533676755051,4039150683466910539,9168056988527213439,1106586940949089195,12817908006097268214,2549307551919055281,17344222133611072347,12804264096634708013,4277051582781545249,2537812900322675515,17552156343870367154,3823828977317777453,1045681669307335158,3675745679657986059,412828250553759755,13300734998942760623,7375077083081208624,10585870250434146335,16720599538041141259,13450015627511813296,4285321292829629345,13279772859773990071,9851777569713048452,6930463990454741115,3313102173032544348,17896363797229264768,17431347049810927661,2200211328179154989,14527489656339228811,16153845627223967173,9300741376633144031,6671452725264119900,16264203728017612681,4581866279993931184,10754406742937785333,4593722154551301113,5849602036845859829,9716524994407042907,3314472776651202334,6176874267279191393,9858430123242360453,1274995312357760877,10958066520541364959,13087792537615281658,3116976149754807]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w67,w4,w6,w76,w131],[w4,w52,w6,w5,w15,w131,w400],[w297,w4,w6,w5,w15,w131,w400],[w120,w4,w6,w5,w15,w400],[w4,w6,w76,w5,w131,w400],[w4,w6,w401,w5,w15,w131],[w54,w4,w349,w6,w5,w15,w131],[w54,w4,w6,w310,w5,w15,w131],[w302,w4,w6,w348,w5,w15,w131],[w302,w4,w349,w6,w5,w15,w131],[w4,w6,w310,w5,w15,w131],[w302,w4,w6,w5,w217,w131],[w302,w4,w52,w6,w5,w15,w131],[w302,w297,w4,w6,w5,w15,w131],[w302,w4,w6,w76,w5,w131],[w54,w52,w6,w5,w15,w131,w108],[w297,w54,w6,w5,w15,w131,w108],[w118,w54,w6,w5,w131,w108],[w54,w6,w5,w15,w108,w173],[w120,w54,w6,w5,w15,w108],[w54,w111,w6,w5,w15,w131,w108],[w157,w54,w6,w5,w15,w131,w108],[w54,w6,w76,w5,w131,w108],[w106,w54,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 479 [9563476609361013640,10093375380661657358,12819532820661854014,17344978528161050101,12733277838981951789,1946035779204063413,4277027919114256624,1953219893951929115,13051017993230182203,9553632353197976390,13284294120306685540,8120476230952188807,5420991772039229672,6605181652928018443,6104547611983659308,4277130311348106680,6103155649140619803,11615029116232758603,8337209581678737947,13295951787635198811,4268105609043204980,9821037367836745557,1309978510241762107,6034562775955651131,12691712584443428891,13021228022708352437,5816165240318123893,13061670569804936629,3915090576426755664,3684752865357247557,831004488572788558,13067206968848351967,12925944397432559286,16643193947000099568,9300135230133764831,17762810411991904643,4086230572919788077,7304098673267369611,16097651046270295961,206996226765798434,17754095418135262009,13045609901972705837,6142565083753961656,10055143113687927691,4975246332618375353,12913707354986741944,13065150476478197232,10430093606981072096,9828701784953439686,1382028075011967046,6655347634773251669,17752189372922035097,65405741]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w54,w6,w125,w5,w15,w131,w108],[w54,w6,w5,w217,w131,w108],[w54,w52,w6,w5,w15,w108],[w297,w54,w6,w5,w15,w108],[w118,w54,w6,w5,w108],[w54,w111,w6,w5,w15,w108],[w54,w6,w5,w15,w108,w194],[w113,w54,w6,w5,w15,w108],[w157,w54,w6,w5,w15,w108],[w54,w6,w76,w5,w108],[w54,w6,w125,w5,w15,w108],[w101,w54,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 468 [7374847478701548667,9691949501652328203,6968769616986977157,828865214291534006,11241793207726884296,17691713771249701193,4840792574309114669,3310395973279342438,9452481422719901539,1022549769690036607,6670725996427838773,3311053068841556316,9443119528667366307,3665699409292212363,9503490204185349692,3312410201974081592,16081861379086158800,16092188588550012722,17230200477754519874,1386548893351871199,17984055147068730412,3759931219463840813,16096760015729385227,7202150801316170290,16097041540383432502,17072068857162495810,1228182199089364847,4818603343825352757,16082607790962696041,7316209978980916034,4818738794497662731,17527238852058044012,1261559932911804344,4818691359804438067,10440201041396837999,3510647516406558201,1360026562771941151,3513778775423652657,12736372212633564750,10054721075162909568,1359907354233778361,5971504668301869234,6672465687179616051,18321452061615801055,16092819355261736237,14434845450050778706,8882674421271911573,17625220169069461688,2250202082431917846,17594990086276263414,17678086424270921574,10838295531018224993,812205281122210527,6223991647242236772,10792253763895649880,14300105231040472649,64907531819081573]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w54,w6,w5,w217,w108],[w4,w52,w6,w402,w5,w15,w131],[w352,w4,w52,w6,w5,w15,w131],[w352,w4,w6,w5,w15,w131],[w54,w52,w6,w55,w5,w15,w131],[w54,w6,w55,w5,w15,w131],[w138,w54,w4,w52,w6,w5,w131],[w138,w54,w4,w6,w5,w131],[w54,w4,w6,w5,w15,w131,w358],[w379,w54,w4,w6,w5,w15,w131],[w54,w4,w6,w5,w15,w131,w403],[w54,w4,w121,w6,w5,w131],[w106,w118,w54,w4,w6,w5,w131],[w54,w4,w6,w76,w5,w131,w173],[w54,w4,w6,w215,w5,w15,w131],[w120,w331,w4,w6,w5,w15,w131],[w120,w327,w4,w6,w5,w15,w131],[w327,w4,w6,w5,w15,w131],[w54,w4,w6,w301,w5,w15,w131],[w120,w54,w4,w6,w5,w179,w131],[w54,w4,w6,w5,w179,w131],[w120,w54,w4,w6,w76,w5,w131],[w120,w106,w54,w4,w6,w5,w15],[w54,w6,w76,w5,w72,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 353 [17873526601728178187,9275366192473387309,16137855383780690024,3510052383460552802,5971503772628173535,7805546342896236133,9346294898114309622,5411949386879671115,6564870960741833499,6560385090469985115,16084804062298416687,12012983576035195024,17730605822326660971,5056963914162095117,14127218527174713195,17659423011917021407,1048109677669987885,2532912744881305786,804756706422012578,4287773469261902559,13070254653347247713,13150517183570622136,6914698749554075317,17946669890280579327,16082967731926436752,1565034022134037554,9378103090752201439,1359877473753899743,9635771221247667704,13190909696894526175,12804217209436484021,6583002812269245879,3124226397520485243,6583121296494032427,13484585975164548879,13432931088039126709,3310152023120631315,13068192300546087841,13309747345549931445,7740292943635767989,17703791034705829723,16089023004735677997,3311188249482837282,9587592434968714166,16090119805188444895,135310484156300386]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w54,w4,w6,w76,w5,w105,w131],[w73,w54,w4,w6,w76,w5,w131],[w106,w54,w4,w6,w76,w131],[w54,w4,w328,w6,w5,w15,w131],[w138,w4,w6,w5,w15,w131,w108],[w4,w6,w5,w15,w108,w358],[w379,w4,w6,w5,w15,w108],[w4,w6,w5,w15,w131,w359],[w228,w4,w6,w5,w15,w131,w108],[w228,w4,w6,w5,w15,w131],[w157,w4,w52,w5,w15,w131,w108],[w157,w4,w52,w5,w15,w131],[w282,w4,w52,w6,w5,w15,w108],[w4,w52,w6,w5,w217,w15,w131],[w4,w6,w298,w5,w15,w131,w108],[w4,w6,w5,w15,w403,w108],[w4,w6,w299,w5,w15,w131,w108],[w297,w4,w111,w5,w15,w131,w108],[w282,w297,w4,w6,w5,w15,w108],[w297,w4,w6,w5,w217,w15,w131],[w70,w4,w6,w5,w15,w131,w108],[w4,w6,w5,w15,w108,w311],[w404,w4,w6,w5,w15,w108],[w188,w4,w6,w5,w15,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 457 [17891439923055074080,9561805242823329325,5971739218338841232,7740346614178808932,13020100087105213849,3311900594110096788,795930067588920835,8888816019665738634,7124478261647326011,5073149240711712957,4296892410052155572,12932952433360586673,4290708566338255719,2189558637742760331,16096243648501663921,8614131618398388066,4257704256170181734,4259080453204784353,4257222937405534567,13310304798306429787,5443580345151760312,6564923667775167259,16769875451989158763,12181669414539590416,13559804737579262687,16407071332717281724,3544809771401026320,8277382748362092977,7640125817549468945,12685474639361299898,3977243653024495537,4788134799295592630,1959542698352002996,16085560133779175271,10023643344719795058,1006363062295442315,232810023175814105,8277426677818190067,6437244872435875620,5899436246559308667,13066745122998135322,12770978880690010904,1420239424098630487,11640463132886283131,6164039649836839307,12759737381932856385,6153952378655045816,113741892475]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w157,w4,w46,w5,w15,w131,w108],[w4,w46,w6,w76,w5,w131,w108],[w106,w4,w46,w6,w5,w15,w108],[w4,w46,w6,w125,w5,w15,w131],[w4,w121,w6,w5,w15,w131,w108],[w4,w6,w5,w15,w207,w108],[w4,w6,w5,w15,w131,w190],[w4,w6,w109,w5,w15,w131,w108],[w4,w6,w109,w5,w15,w131],[w118,w4,w111,w5,w15,w131,w108],[w118,w4,w111,w5,w15,w131],[w118,w4,w6,w76,w5,w131,w108],[w106,w118,w4,w6,w5,w15,w108],[w118,w4,w6,w125,w5,w15,w131],[w118,w4,w6,w5,w217,w131,w108],[w118,w4,w6,w5,w217,w131],[w314,w6,w5,w15,w108],[w4,w111,w5,w15,w108,w173],[w4,w6,w76,w5,w15,w108,w173],[w4,w6,w76,w5,w108,w173],[w65,w4,w6,w5,w108,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 488 [16087068490174511898,18064503263024596338,12977248629259532077,17546765938259333187,8879756491168363053,12729193396501574367,10949393140185766641,10030514054334608095,9778857774785885107,7435919193434616753,9023919782465125191,5801444716030964091,12746184799960675643,16373731680625144625,13215649514342005665,4268115794857522099,16083264027814935462,8902362452416394274,5899495303374484251,13411215164243119676,5425596399685430182,8897769721842205407,2895242485976053939,9430317914912776172,4263830415927021044,16073658326950294451,17382381676838962562,12013933523109017389,17586014215083174507,803943052808254490,7506926294756540351,4270463513160187151,9430321027609013748,13194271672014876148,6577444780988902897,6353999309976574059,17705151736134573855,17561147087347439405,13405856344221354029,9635092424549948325,1015475073080287595,13271539116928590203,13147049337873948518,3594207722212647859,4184867781087815441,3312435870007164527,15026122400262591400,440780662964235770,11220769013385099332,8265904422308971231,8073062179034115575,6302319657647759480,435867159962871429,1836186639562070]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w4,w6,w215,w5,w15,w108],[w4,w6,w5,w300,w15,w108],[w120,w127,w6,w5,w15,w108],[w127,w6,w5,w15,w108],[w4,w6,w301,w5,w15,w108],[w120,w4,w6,w5,w336,w108],[w120,w4,w6,w5,w179,w108],[w4,w6,w5,w179,w15,w108],[w4,w6,w5,w179,w108],[w120,w4,w111,w5,w15,w108],[w120,w157,w4,w5,w15,w108],[w120,w4,w6,w76,w5,w15,w108],[w120,w4,w6,w76,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 492 [2512787800177979787,1374492990625223753,1593697538022250325,8869089809118474635,3558604997485533109,6996085895360680881,1374040849428550367,1617831835065546555,17830756836856164659,10583275703220783405,1403783189120284262,10583198621989279665,10583224900743278904,7438604595194885739,17823831942160071483,6553970970110949159,8149680548601340639,8671502492915953943,10583196595442389817,1663822055323807230,6226070908569720790,15066040175613906453,8133920025931754999,8634439608733032817,7184287484588463719,6873259074900774699,13992110283573519037,13142261695067290453,1024147902771709506,3133681141714474630,3127219941564469937,1665803627843511933,1418812961596727723,7895618472949710623,4280455097427308022,16074652050326266591,1707281048996282256,1373776966634795387,4268135308393342833,4265921694683313078,12912296919738409911,12642649175779389713,2501898212120649490,4405329336746337779,1114678731037602737,3312243905549381115,15649431149999218554,16118657467107800135,16088201436490856866,11736229339282979490,3421927035]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w120,w65,w4,w6,w5,w108],[w120,w4,w6,w125,w5,w15],[w159,w4,w6,w5,w15,w131,w108],[w218,w4,w6,w5,w15,w131,w108],[w4,w111,w5,w15,w131,w194],[w4,w111,w6,w76,w5,w131,w108],[w65,w4,w111,w6,w5,w131,w108],[w106,w4,w111,w6,w5,w15,w108],[w4,w111,w6,w125,w5,w15,w131],[w101,w4,w111,w6,w5,w15,w131],[w282,w4,w111,w6,w5,w15,w108],[w4,w111,w6,w5,w217,w15,w131],[w302,w4,w111,w6,w5,w15,w131],[w218,w4,w6,w5,w15,w131],[w4,w6,w5,w196,w131,w108],[w113,w157,w4,w5,w15,w131],[w4,w223,w6,w5,w15,w131,w108],[w4,w304,w6,w5,w15,w131,w108],[w157,w4,w6,w76,w5,w131,w108],[w65,w157,w4,w6,w5,w131,w108],[w106,w157,w4,w6,w5,w15,w108],[w157,w4,w6,w125,w5,w15,w131],[w101,w157,w4,w6,w5,w15,w131],[w282,w157,w4,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 382 [16098263544561006181,4928442565712015520,8598903197352223367,4931829579575862869,6980429578388128231,10932335622822670769,3310459019364251577,8901499966290072026,4523215881365711643,4257730835231531319,11736174760394044983,12889208678923929933,7086560871244291840,12904102157769109518,266520567076698890,4734607714554948080,3311015964762350303,12950453057006255163,6366036753628474867,4060929334177901617,9422553980209737210,13020089826472056203,13238244111627823620,8148613717208249778,1880844854459700839,8159180117561761595,4268105212040905648,1662707471819553558,7427301175729190414,12085857868484391227,13581499638852031563,6563270400061976755,17496208065000824642,14461867353907345933,5336185396493233659,4299580797742703206,17628412871827124531,14623394909169220397,17691700209802056113,591117101]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w157,w4,w6,w5,w217,w15,w131],[w302,w157,w4,w6,w5,w15,w131],[w4,w223,w6,w5,w15,w131],[w157,w4,w6,w76,w5,w131],[w4,w6,w76,w5,w15,w108,w156],[w4,w6,w5,w15,w108,w156],[w286,w4,w6,w5,w15,w108],[w4,w6,w199,w5,w15,w131,w108],[w4,w6,w199,w5,w15,w131],[w4,w6,w76,w5,w15,w131,w183],[w4,w6,w5,w15,w131,w183],[w99,w4,w6,w76,w5,w15,w131],[w99,w4,w6,w5,w15,w131,w108],[w99,w4,w6,w5,w15,w131],[w106,w4,w6,w76,w15,w108],[w282,w4,w6,w76,w5,w108],[w4,w6,w76,w5,w217,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 485 [17433745893620102427,2176517664369483459,13164614464795515723,17490888156186770214,3310394238308633389,16121796932692980443,17503717492706663602,18141105259538475821,9273109128422308365,6582953577021135627,12950300111211611273,2304486159181984696,6320867456937300915,10643044695421967227,13309184409111869755,3310906281940990131,4923862871109745436,6153737382066535307,12732977399448943463,2191220814902702384,16336729272527204583,13410412489644094896,6582967111451089829,2259535269072690043,817949449097623142,7731385937785724939,13143604556035569451,11797807951068052435,7726899816402369051,13020949631608777547,7731338403915412662,2157418527096269643,3312537349313465095,10050703458776591148,9214978324812233611,1043612425244843626,13021713714804067083,14318833599823710196,12876047202357916856,13102608182916204743,3312537565704367600,14271498656849493864,4343488137264291688,7473014979468509919,795812674767705684,6125790453755690089,4900048533381935839,2189808108522626918,8770625540154403672,4924483558046152619,13360905122742460277,2186391459164369078,6428639912784243575,13009002555351741451,6]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w4,w6,w76,w5,w217,w131],[w102,w6,w76,w5,w131,w108],[w4,w198,w6,w76,w5,w131,w108],[w4,w6,w76,w5,w105,w131,w108],[w73,w4,w6,w76,w5,w131,w108],[w117,w4,w6,w76,w5,w131,w108],[w4,w6,w76,w5,w108,w156],[w286,w4,w6,w76,w5,w108],[w4,w6,w199,w76,w5,w131,w108],[w4,w6,w199,w76,w5,w131],[w4,w6,w76,w5,w131,w183],[w305,w4,w6,w76,w5,w131],[w99,w4,w6,w76,w5,w131,w108],[w99,w4,w6,w76,w5,w131],[w106,w4,w6,w76,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 507 [3122881764006779691,13093461660289408779,17561141005941781940,5430016631469968429,7738956006401880847,16094751921877326171,12733172447488031234,9430268288961475648,5623707354397289981,13887143760107258591,3311774911062652357,6281941713046968780,3310387815982843764,3310566902469733355,17996032004714647436,17353178518565071405,17306539470675189037,16079860383145751768,6714286984505103570,89979531262478495,8366271107863601067,8205289678362014279,15194964350171480247,12734313917164015864,829867885260953456,8295539451463719033,13631823619055908779,10828806307003516763,13224177673719859304,5383942821253033458,835732708413798260,7369181045241640715,814290295350307703,14161928487736038111,1152127601634643576,1021009982252386291,2331458206504263691,14041995978663318239,13123308262908320599,2164924495455711413,17343568698655882615,7053445647168899026,3327586688368931510,8596082402629405547,3312131834994764635,13140108925108706050,6577671062761661877,2196208261474665183,17892288916051124108,7743660422908429479,6248381519032634252,818913010465151325,2159693556196491999,10173053021292694743,8266577566948522623,10872498362820118315,5063238297956858948,14309260466073585222,10647575206048648003,18357480283609161532,16113085579924548909,15195016697194348722,3311239600112066415,110]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w101,w4,w6,w76,w131,w108],[w129,w6,w5,w15,w108],[w4,w328,w6,w5,w15,w108],[w4,w6,w5,w391,w15,w108],[w106,w4,w6,w125,w15,w108],[w4,w6,w125,w5,w217,w15,w131],[w4,w306,w6,w125,w5,w15,w131],[w307,w4,w6,w125,w5,w15,w131],[w4,w6,w199,w125,w5,w15,w131],[w309,w4,w6,w5,w15,w131],[w240,w6,w5,w15,w108],[w4,w405,w6,w5,w15,w108],[w4,w6,w154,w5,w15,w108],[w282,w4,w6,w5,w217,w108],[w161,w4,w6,w5,w15,w131],[w4,w198,w6,w5,w15,w108],[w138,w4,w52,w6,w5,w15,w108],[w138,w4,w6,w5,w15,w108],[w4,w306,w6,w5,w15,w108],[w4,w52,w6,w5,w15,w108,w359],[w4,w6,w5,w15,w108,w359]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 481 [17565362637538046180,11260296783286881325,11181864349304069222,5633429603228608156,3311406927286822041,17430191759093326990,3111416158560356141,5489312122500234043,2182524942888198879,5240959473352422326,1217118887512956686,4848479820414927995,4996287371321576254,4259921142320161811,13394513596289156244,4880010508439747395,5072095186180662855,13358949408388634036,3313149210872393201,3313209924214540667,6103140244311665598,8409544016107644085,824923216799292251,3340794471785064283,17848017641184224635,16077380572111378221,3311758907037430962,16347881084290196828,12346825777567440477,13067118131549496747,8469879306952333399,4275344511014593931,17688266145247680437,16009719111040199725,8901284653557740859,8135022055122107195,13410342718228837718,13093288711712105909,11592104503585192342,14042042429067157357,12876225828767554407,4256659946588909754,3170021700321291761,3110732873350378923,4263520388666381451,3101802509144088379,17500739744791726891,10949021516937768433,11592172718875442059,3122431272237084158,1004832319315971569,12770887026471014825,3726560720649272083,304819570697268]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w406,w4,w6,w5,w15,w108],[w228,w4,w52,w6,w5,w15,w108],[w228,w4,w6,w5,w15,w108],[w4,w52,w111,w5,w15,w108],[w157,w4,w52,w5,w15,w108],[w4,w52,w6,w5,w217,w15,w108],[w302,w4,w52,w6,w5,w15,w108],[w4,w6,w298,w5,w15,w108],[w4,w6,w5,w15,w108,w407],[w4,w6,w299,w5,w15,w108],[w297,w4,w111,w5,w15,w108],[w297,w4,w6,w5,w217,w15,w108],[w302,w297,w4,w6,w5,w15,w108],[w70,w4,w6,w5,w15,w108],[w4,w408,w6,w5,w15,w108],[w4,w6,w5,w15,w108,w409],[w410,w4,w6,w5,w15,w108],[w188,w4,w6,w5,w15,w108],[w4,w46,w111,w5,w15,w108],[w157,w4,w46,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 467 [5843154565207161585,7383435070962360664,10024471002118074593,3113186992184851323,1007621665213983573,16077494625869422505,12327848475301377266,10511792054299844523,1014349088561377601,16100137709920784708,17562928250794489842,3314617299030340397,3665729696663550767,17650415504708015640,10462208895495509805,12937539005519098591,1203317845546180152,12914833142408492121,3906655740911399858,1288938957818803003,4703793715837735995,13059131543664682555,12746167209392026499,1005308967393959418,5961275248904081881,1022529054511936181,14964104986461155607,16911918479923404598,11094665146619969729,3311055757666082633,8133408066700489543,6536194965571393717,8133235580650327096,2166448509344676533,13543132408102784683,13453017040893293242,869953027177320624,16241800133458209553,8337099160272180147,1014775787259409526,15426873875877781291,13147046219357829911,870098026201058147,1004605448696028996,13889401145937485818,16080994228740419856,9359022001889155200,1535975116773175633,1249013513035098929,18315560313891188963,58250885787759372]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_22 : List (List Nat) := [[w4,w46,w6,w76,w5,w108],[w4,w46,w6,w125,w5,w15,w108],[w101,w4,w46,w6,w5,w15,w108],[w4,w121,w6,w5,w15,w108],[w4,w6,w5,w15,w108,w190],[w4,w6,w5,w15,w190],[w4,w6,w109,w5,w15,w108],[w4,w6,w109,w5,w15],[w118,w4,w111,w5,w15,w108],[w118,w4,w6,w76,w5,w108],[w118,w4,w6,w125,w5,w15,w108],[w101,w118,w4,w6,w5,w15,w108],[w118,w4,w6,w5,w217,w108],[w113,w4,w111,w5,w15,w108],[w159,w4,w6,w5,w15,w108],[w218,w4,w111,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_22 : LevelN true s17_T 6 s17_d_6_22 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 458 [12325836556591661752,3790116329423419599,13543132955714784811,12336118814934431602,6412894949260325599,8277522708545765855,18387628492565711896,9155322227900068747,3694501185294904825,17436847228539307,278974897787452219,13623160440442654514,9173900598045588978,16658238547831437113,1529836166692336563,4878655392633485368,17561288923450045366,17934243361671329409,4036315103370601303,278989110675496814,16097900519653242473,13238533549611792899,16135287218001360824,2176672509361863986,13065417774115849183,18231661924456461106,3098826184098570301,4013612938667240236,4481890785204936494,1431899756448440222,3110628535845338611,1023089809067152351,279006783861940022,16135287226591284790,7007024004570423090,1432005309665370092,16729513133152060105,12988630576407950000,16101128099736834290,5854112184210782467,17357637532676467467,17487806178740568016,18019991912107958589,10377383394699108304,2158786644167361503,4047453200960380681,16084749964311008223,3314372108073274643,3110774847342632724,4286690949920140168,3110645320891216561,1202655761624250831,4463840322979231254,1770723864283810017,3598725704253380529,7184287484415665783,3102444962611000459,12745094222370253653,3310340198631340720,2584787176356176164,14057329975463951025,259545196846898]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_23 : List (List Nat) := [[w218,w4,w6,w5,w15,w108],[w4,w111,w5,w15,w108,w194],[w4,w111,w6,w76,w5,w15,w108],[w4,w111,w6,w76,w5,w108],[w65,w4,w111,w6,w5,w108],[w4,w111,w6,w125,w5,w15,w108],[w4,w111,w6,w125,w5,w15],[w101,w4,w111,w6,w5,w15,w108],[w101,w4,w111,w6,w5,w15],[w4,w111,w6,w5,w217,w15,w108],[w302,w4,w111,w6,w5,w15,w108],[w4,w6,w76,w5,w15,w108,w194],[w4,w6,w76,w5,w108,w194],[w65,w4,w6,w5,w108,w194],[w4,w6,w220,w5,w15,w108],[w4,w6,w5,w221,w15,w108],[w113,w127,w6,w5,w15,w108],[w4,w6,w303,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_23 : LevelN true s17_T 6 s17_d_6_23 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 510 [17600825478920451467,12912585746955711037,16071987159073627634,17009581135960609858,17528640814419370867,3536279481065361981,6065783896437945535,12692233995994414577,16096214690154330242,14493674232698763043,18067967674987286222,1007322775299286285,17489576079366532069,13012213975040635453,16117146781803739834,13747721070976875555,17359896774941228538,17032278165661151805,9422316291206597301,8939270365754265359,12739199779481217295,16130188732802687210,8156621318277108128,10439140049299914231,12370009448685157046,17766946532729721055,5281230641633387565,17803819006020776875,16117163897691771709,4268012828358329010,3737894314873660383,4463976749016532930,12744986899507882771,13205362433414195890,12358226957420479411,1417414538151142367,16074239338134127327,3534282468498786579,10677466122149098284,17524266135421879007,3737897013265974077,12500545135286343541,8770254359833882103,8304065359999638286,7306651580601157478,3311954882858022757,3737819880991665096,10031965581270730312,11830379995254894961,6137032139301204339,13273198161997937559,12937496741399180211,1601947619630978584,3903290754337923923,1259654651248196483,3737812967540429535,1614385547812233497,13225774354230885198,6554833674421898104,16268178287210601975,4463831466317549888,12949947018461410739,3]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_24 : List (List Nat) := [[w113,w4,w6,w5,w344,w108],[w113,w4,w6,w5,w196,w108],[w4,w6,w5,w196,w15,w108],[w4,w6,w5,w196,w108],[w113,w157,w4,w5,w15,w108],[w113,w4,w6,w76,w5,w15,w108],[w113,w4,w6,w76,w5,w108],[w113,w65,w4,w6,w5,w108],[w113,w4,w6,w125,w5,w15],[w113,w101,w4,w6,w5,w15],[w4,w223,w6,w5,w15,w108],[w4,w304,w6,w5,w15,w108],[w157,w4,w6,w76,w5,w15,w108],[w157,w4,w6,w76,w5,w108],[w65,w157,w4,w6,w5,w108],[w157,w4,w6,w125,w5,w15,w108],[w101,w157,w4,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_24 : LevelN true s17_T 6 s17_d_6_24 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 509 [1661293023134432753,12889696270789629463,3737843750177306227,1756810063843815706,4284739307612567355,7545372127771407931,13143709521265699723,1592045618640117602,1258301672810833451,17754231751990895464,9040832400920662401,4463830737710260703,17378007891041182163,13705544321245901117,13222344065576812018,17742951344898470835,3311055375460154241,4482171661394066329,12642649175779389715,3654819716637384466,16442073856880802703,8655767168951991059,4465172485065538319,12915746176095215396,8594062137428440135,6070280212343388943,8521900619552487339,9529043302188185206,7823560736972899686,8968749826610316971,13192747514671575270,1004556777346582394,3310533712963041046,5301712467309310964,4270603953282479027,7438604141716078366,13143548664295618363,3482090909676571464,13065702505731760351,16121794002967041042,4890835238743046467,3864615367734770635,14142065010824907550,3101901741604803376,4890789021136843532,7646545434306446009,3311269624323170203,17489579953112259567,13012196314134074429,1052623622884948937,8799466052925670367,13590724847438192539,16121774013800749979,13891832303560970323,13530010401426575232,1006233213817899706,1482646035121355850,4080788012952468985,18064848136710044615,1341]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_25 : List (List Nat) := [[w157,w4,w6,w5,w217,w15,w108],[w302,w157,w4,w6,w5,w15,w108],[w102,w6,w76,w5,w15,w108],[w4,w6,w76,w5,w105,w15,w108],[w73,w4,w6,w76,w5,w15,w108],[w73,w4,w6,w5,w15,w108],[w4,w6,w199,w5,w15,w108],[w4,w6,w76,w5,w15,w108,w183],[w4,w6,w5,w15,w108,w183],[w305,w4,w6,w5,w15,w108],[w99,w4,w6,w76,w5,w15,w108],[w99,w4,w6,w5,w15,w108],[w101,w4,w6,w76,w15,w108],[w4,w6,w76,w5,w217,w108],[w302,w4,w6,w76,w5,w108],[w102,w6,w76,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_25 : LevelN true s17_T 6 s17_d_6_25 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 501 [2261663468924441987,9851768477439622863,17389487828224764174,9803048225199564093,3836487161287216025,12993974938653715593,2157597914648590016,12921636139122423962,4464343285928504114,17461545494156425317,1020932086692620829,1680932397705834719,1536088406165600433,2022617970216513945,16261106357285887147,13311147091993424560,16336720476434315440,12876548604526801136,1381251634223721968,8530580889415180075,13652493366267003575,5971700306700870111,12878979779411177654,8612159513205041347,18425034473196993894,1424612973992440381,4279638470603256755,6077954677674955743,12768568897190960699,12733478743070620531,9550229964607174259,6762750721371626904,6043698701404689119,1043697385180672702,9170565874343185245,14029479855009515656,1035240903813748936,9798283978941003903,13926220223238247391,13198649996138537192,16598164088420550258,10688131792045102672,7190369399479034822,2584979590819607263,7196592036070725993,13096198521450339936,13333909047157518562,12880047591596799106,13228922276612323762,12876843927507512131,7368280276445664834,12356108659203422088,16102414271307356535,16101133312432046691,7382164467396686001,16809190763218067211,12831563876008850880,15813895245619519296,7196635922465808139,16094907791788863674,4464267757084342819,4466554740059040996,6694106054644403046,10953206121929]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_26 : List (List Nat) := [[w4,w198,w6,w76,w5,w108],[w4,w6,w76,w5,w105,w108],[w73,w4,w6,w76,w5,w108],[w117,w4,w6,w76,w5,w108],[w4,w6,w199,w76,w5,w108],[w4,w6,w76,w5,w108,w183],[w305,w4,w6,w76,w5,w108],[w99,w4,w6,w76,w5,w108],[w101,w4,w6,w76,w108],[w4,w306,w6,w125,w5,w15,w108],[w237,w4,w6,w5,w15,w108],[w307,w4,w6,w125,w5,w15,w108],[w101,w4,w6,w125,w15,w108],[w4,w6,w199,w125,w5,w15,w108],[w309,w4,w6,w5,w15,w108],[w4,w6,w125,w5,w217,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_26 : LevelN true s17_T 6 s17_d_6_26 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 506 [12325836556591661752,16335051387583967711,8349523263942949552,3167224584867068336,4463887129040104363,5047955643980570502,11212707127539970527,13380961671681569759,16112519558136729074,16112503179055252803,1005574831577363315,11202536113916075846,10960666891578886840,8843579042236672811,14583745270056959479,3119899682092527841,13129083267119291291,9904505933923028474,15055782841494809387,8823641778666275807,3101791837400325931,15055782848761891627,13380953914819785183,17491153207748083186,10428339190601078589,17344121586961827883,6565671077763860029,13795615461945838347,12930924331025691322,14029104124485875570,13193363240175923896,7367321447022145778,8923809454419852663,16103385531227493087,13142774608416961411,7451056906506067826,1041605338483491807,3133018369231609643,13218259208277057399,13219860068305067890,15338094196703127154,10126197225269410181,3110857025102148756,10152870568464944733,12102817832099405196,18312726625368962015,14351690775509558333,17566716817622036712,9502427962880600125,8051736704429842283,14500627361275854328,14106346485708526531,10898136551319354873,6932130482968490975,2899737978118356470,9502463538482396662,13989270310728178361,10055150237629591931,16080970555724153057,16094473049877991043,16650362242387024466,17775953172574232336,3310815187962149661,13132327702297811358,3116747567427436019,10655434452533108491,8698551550653054448,4988602115758454613,2159242339004197751,16093744550377294604,9536420336836579777,1687]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_27 : List (List Nat) := [[w101,w129,w6,w5,w15,w108],[w101,w4,w6,w250,w5,w15,w108],[w101,w4,w234,w6,w5,w15,w108],[w4,w234,w6,w5,w15,w108],[w4,w6,w5,w238,w15,w108],[w411,w4,w6,w5,w15,w108],[w161,w4,w6,w5,w15,w108],[w302,w4,w6,w5,w217,w108],[w302,w240,w6,w5,w15,w108],[w302,w4,w6,w348,w5,w15,w108],[w302,w4,w349,w6,w5,w15,w108],[w4,w349,w6,w5,w15,w108],[w4,w6,w310,w5,w15,w108],[w208,w6,w55,w5,w15],[w138,w208,w4,w6,w5,w15],[w208,w4,w6,w298,w5,w15],[w70,w208,w4,w6,w5,w15],[w208,w4,w46,w6,w76,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_27 : LevelN true s17_T 6 s17_d_6_27 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 467 [4464108003829447497,7184995806078057273,4261317777258996196,16072858561755209572,9502483835337814675,17560849117238345211,16089315968400738365,3313418833379400608,10460548132679901653,12327404498088276276,5239528498289126315,1588615279144560198,4279180942564352787,15983709639029332027,1273186146997285149,7398195384322711893,12747064230061124369,13119884614869337192,3528733407370885986,1598204859183948559,7138171590649159903,16347832705827824607,8685113297361170941,13237502650354808423,8337732872127987187,16534224835951441723,10655250996071032192,12769274908525015988,1005863791721231043,4912898117021118922,12802347634722689451,13225713301073892274,17803589108404423544,3521641122161966109,4268139155897266545,17489524134648435383,1144326876613256765,8736409967134347473,17848011172531966943,10930482015236619021,6091975202600325499,3106941343834133317,8876797935343046923,1024766325044247307,8938294052096525637,13074195444265587067,3843757650237277272,13970543236582808241,3101585398417977527,3101716495932805301,4674933287046305067,3508501649192108212,85]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_28 : List (List Nat) := [[w353,w4,w6,w5,w15],[w208,w4,w121,w6,w5,w15],[w118,w208,w4,w6,w76,w5],[w208,w4,w6,w76,w5,w105,w15],[w73,w208,w4,w6,w76,w5,w15],[w208,w4,w198,w6,w76,w5],[w208,w4,w6,w76,w5,w105],[w73,w208,w4,w6,w76,w5],[w117,w208,w4,w6,w76,w5],[w138,w4,w6,w55,w5,w15,w131],[w4,w52,w6,w329,w5,w15,w131],[w4,w6,w329,w55,w5,w15,w131],[w4,w6,w329,w5,w15,w131],[w352,w4,w6,w55,w5,w15,w131],[w4,w6,w55,w5,w15,w131,w359],[w412,w4,w6,w55,w5,w15,w131],[w412,w4,w6,w5,w15,w131],[w282,w4,w6,w55,w5,w15,w131],[w4,w6,w264,w5,w15,w131],[w4,w357,w52,w6,w5,w15,w131],[w4,w357,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w413],[w414,w4,w6,w5,w15,w131],[w282,w4,w6,w5,w15,w358]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_28 : LevelN true s17_T 6 s17_d_6_28 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 507 [844774509083186147,3678901433723032543,5842034114847649329,12744999862017241877,1115556765312807097,16396261235853684964,10019934228377261378,4463270300521214293,16071952136525635561,6344212347370913171,811789273524342965,6137012013617426655,1202790039355591435,12744923821585945867,17357067875209467210,3317834289529993997,833369311689093816,16103761808447974187,13384337185918532243,9505338175746404025,1004506885584959643,14328959636442160075,9618646829232355761,4925171836036586524,8956617855669652604,8938408975655640140,16071952166909173628,13261741375011991715,10655388135373978032,12875987811701010622,4464985538032611506,1396924187510618394,6595818491129471579,16099077007780011945,13092732038240647312,5414938330037723314,13237121331380990539,12800320148050349557,1770160238062596870,1419050711265252257,13441991065163702651,4277130379421594803,11808270071692158833,12949737551768664978,1014067872038657703,6567572836071483578,16068978785472179051,12818856589850227107,11766581165717955250,17489645262379576171,1204910506150437901,12732022908121672609,12013943627841844148,5443509632812913003,1232661708968499995,4196775506098762043,13432948666876537403,24973916181430]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_29 : List (List Nat) := [[w4,w268,w6,w5,w15,w131],[w268,w6,w5,w15,w131],[w4,w6,w5,w332,w15,w131],[w4,w6,w5,w332,w131],[w4,w52,w6,w5,w15,w207],[w4,w240,w52,w6,w5,w15,w131],[w282,w4,w415,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w213],[w4,w6,w5,w15,w213],[w333,w4,w6,w5,w15,w131],[w4,w6,w5,w334,w15,w131],[w4,w6,w5,w334,w131],[w297,w4,w240,w6,w5,w15,w131],[w4,w6,w362,w5,w15,w131],[w416,w4,w6,w5,w15,w131],[w4,w6,w50,w76,w5,w131],[w106,w4,w6,w50,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_29 : LevelN true s17_T 6 s17_d_6_29 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 398 [6209890420753564650,10061571421251959537,13165910329446304395,556107560663250869,16097653140179918496,11430383769407788707,7328967062777107424,12690764119576503734,1635113130547759876,1250705863056943646,16230421007953781471,5932666645657097014,2530771278415049019,13087868296410423057,2176651721072047266,8870819260272259979,12731873730921368347,7711204771224662964,16365555355794220722,12948044516352975283,8863117226561970355,7735781959040441115,8870738556167084907,4468470724234523104,13309978933278519519,8870819179917354421,9575304427332123,12836867188746561202,6586051758238207523,10516102713217858315,13249625426074017824,1968548999166030773,741867648652357104,13164833750216478251,17302302532050844454,12157672234390624829,2387588860424702779,16334591179178316722,2964971646561756848,154655453933685536,4774863139986121695,187183075533791]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_30 : List (List Nat) := [[w70,w4,w6,w76,w131],[w4,w6,w76,w5,w131,w311],[w4,w335,w6,w5,w15,w131],[w4,w46,w76,w5,w105,w131],[w106,w4,w46,w6,w76,w131],[w4,w129,w46,w6,w5,w15,w131],[w4,w312,w6,w76,w5,w131],[w106,w4,w312,w6,w5,w15,w131],[w4,w121,w6,w5,w15,w131,w207],[w4,w121,w6,w5,w15,w207],[w4,w121,w6,w363,w5,w15],[w118,w4,w6,w5,w15,w131,w364],[w365,w118,w4,w6,w5,w15,w131],[w118,w4,w121,w6,w76,w131],[w4,w121,w6,w205,w5,w15,w131],[w4,w6,w205,w5,w15,w131],[w189,w4,w121,w6,w5,w15,w131],[w4,w121,w6,w5,w15,w131,w364],[w4,w6,w5,w15,w131,w364],[w365,w4,w121,w6,w5,w15,w131],[w365,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_30 : LevelN true s17_T 6 s17_d_6_30 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 458 [2309824007075930146,8277347126324452174,3068041010241023477,17297018898179039262,2450533390059265053,433511437635597419,6557274738663744075,13310970783497005915,6587476918624628904,1346584774111734651,1945751519556741890,17343397495486677531,7728781846637431357,8277345266918547563,5793048913691103415,17994763365078065163,4464592646916704045,5400065223282516682,30235481840665055,5400577591355814041,13227140237380600287,11808239151813407826,6747482387099399229,12733148716837614517,12746070828792418048,12949294040518620129,3360775130541306035,3629394400069595314,1980247878135389723,17429407012153265947,17441102093945671488,13022074825074678589,4680289407678352129,2715919074245915147,16071978084658623008,12733565866434802099,3402666864138214176,3725566656905150902,13020810523388133855,12919449759058605233,13127794294284743092,7131366119427126452,255345507905560363,4465953307876924914,17848855468567492203,16108033961496916624,4464881101473888435,13020386673022166683,13020949621222609843,17586340353956885427,12156266200427113277,7740345945962474347,4265458667597048379,4268132299208646503]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_31 : List (List Nat) := [[w4,w121,w6,w76,w131],[w106,w118,w4,w6,w5,w15,w207],[w118,w4,w6,w76,w5,w207],[w365,w118,w4,w6,w5,w15,w207],[w118,w4,w6,w5,w179,w207],[w256,w4,w6,w5,w15,w131],[w4,w6,w76,w5,w131,w207],[w106,w4,w6,w5,w15,w207],[w4,w6,w313,w5,w15,w131],[w4,w6,w5,w15,w207,w190],[w256,w4,w6,w5,w15,w207],[w256,w4,w6,w5,w15],[w4,w6,w76,w5,w207],[w4,w6,w313,w5,w15,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_31 : LevelN true s17_T 6 s17_d_6_31 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 459 [16081047216096272171,3124093105324553907,3112055450746182443,2643859418144562955,17992970656688419403,4463630991149214525,13092529278279348443,1962438306116449712,2500108162664871346,3231089032214436638,6569415618628287698,13092568509413264939,810918081994813664,18031835049706070706,6562325966770844385,1980233296742965083,12809327279646407451,12804713934656812725,16658238547772513073,17493070617869595875,841080177878055997,13053439294007937911,5815748786786757446,14800810843326909185,7450273956571111271,13097557547781239775,2682803239584379187,13020948536315196341,7456689106709623985,12949173512549221343,8917654412398660371,12949831466184571659,813751513719505075,4268135962251038235,4464107245838470667,17811160043361645440,8337208988658675995,4267774121648305079,1543676889216038459,12761824013373875125,3870093702548360048,1084028545616788254,16193189300085321911,9240809320804531696,14114012660323365603,14114011864684945596,2462074201181241597,8995706451262135195,8720058978815565773,18357761859282788107,803649675361247025,6560351841961501298,4465263439464619787,9061769600386140973,12948894611946976523,13092334330284209584,247062418911456]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_32 : List (List Nat) := [[w365,w4,w6,w5,w15,w207],[w4,w6,w5,w179,w207],[w4,w6,w370,w5,w15,w131],[w417,w4,w6,w76,w5,w131],[w118,w4,w6,w363,w76,w5],[w118,w4,w6,w5,w72,w131],[w118,w4,w76,w5,w105,w131],[w73,w118,w4,w76,w5,w131],[w106,w118,w4,w6,w76,w131],[w118,w366,w4,w6,w5,w15,w131],[w118,w4,w129,w6,w5,w15,w131],[w118,w4,w6,w5,w391,w131],[w314,w4,w6,w76,w5,w15,w131],[w314,w4,w6,w76,w5,w131],[w65,w314,w4,w6,w5,w131],[w4,w6,w5,w72,w15,w131,w173],[w73,w4,w76,w5,w15,w131,w173],[w174,w4,w6,w76,w5,w15,w131],[w4,w6,w76,w5,w300,w131],[w4,w6,w76,w5,w72,w131,w173],[w102,w4,w6,w76,w5,w131,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_32 : LevelN true s17_T 6 s17_d_6_32 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 492 [12761823738496630259,4464672196202795187,4265464941752761165,4283965266482945895,13745513240628175118,4267774121551967845,1302123111231250187,15267033468869390866,10019964584945825205,3322331730713393331,4268087624166689559,8337203215026038603,12758217336503282466,12857000642894672421,7054144587415911632,1354751317837490982,810069882444648676,12877395181517779935,16741299333124264466,5827462392468861617,6248386740968863163,17739924183973765813,17344007744603216701,796621854656883773,12836859887256018978,12961084509837198770,3102518332233921982,812348886553375408,13798252954924216502,13665011504025332507,17729352642385892752,826461058971880509,12961143470343651342,16076515521980951375,7748493686433773779,12573869107373274459,3124155892638136923,7716174303918238555,17679842871008637291,63632837493853469,13021249802903859284,12475622544492911028,17846952912898547470,3006633004762642477,16333749267148883138,9731703426853578066,8133257181127858447,17782513665095175672,2454938001870168720,12847480470570228571,12833863843962847922,13021508397005451701,5429998901574444209,2159106751686029794,16069490130050915117,11229776200100853522]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_33 : List (List Nat) := [[w4,w76,w5,w105,w131,w173],[w73,w4,w76,w5,w131,w173],[w4,w6,w418,w76,w5,w131],[w4,w6,w76,w5,w131,w419],[w420,w4,w6,w76,w5,w131],[w174,w4,w6,w76,w5,w131],[w4,w6,w5,w330,w15,w131],[w421,w4,w6,w5,w15,w131],[w4,w127,w6,w5,w336,w131],[w4,w127,w6,w5,w179,w15,w131],[w4,w127,w6,w5,w179,w131],[w120,w337,w4,w6,w5,w15,w131],[w176,w4,w127,w6,w5,w15,w131],[w176,w4,w6,w5,w15,w131],[w175,w4,w127,w6,w5,w15,w131],[w337,w4,w127,w6,w5,w15,w131],[w337,w4,w6,w5,w15,w131],[w327,w4,w127,w6,w5,w15,w131],[w4,w127,w6,w76,w5,w15,w131],[w4,w127,w6,w76,w5,w131],[w65,w4,w127,w6,w5,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_33 : LevelN true s17_T 6 s17_d_6_33 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 496 [13744618835140558491,5918504928286543397,794129840979853906,5481994339236178416,9419311626401307426,6558467287979797339,12836666673169390373,2488722147337352624,5434549683503751835,6561225836608310123,8266301088841588594,16106667450831319563,5434474781305260499,2158280711793371979,2649455944156766029,7124467111262734194,1232661503613473558,7740380952485645083,10041667671412525915,1966748242873621323,2166894526320429841,16802357430480536042,1089310264690028017,16283624225501525687,7161217019789616464,1393219039466449803,16075553102759597839,13138603064067953042,72244601445883733,13190915126244070367,125324485781256997,12695485849931427312,16116334376807098884,16103565409514096337,16175657739240062163,3419238030721940210,16089441653400210944,18090386536018151121,12011300004038258161,17632918253872064186,6566911792031456573,7578984414008015739,3942438972104749238,4463268507311222257,16140124765039821805,11769514097051545827,1093879890816656351,796924094839842295,17850349139909087006,4464443679080326320,17809965233229290334,508640705671808432,16133566088846238687,7741959025548392675,869109026044049167,16099404256039198526,7876878533851765536,33008352550690]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_34 : List (List Nat) := [[w106,w4,w127,w6,w5,w15],[w4,w6,w177,w5,w15,w131],[w4,w6,w177,w5,w131],[w120,w327,w4,w6,w5,w179,w131],[w120,w4,w6,w5,w179,w207],[w4,w6,w5,w15,w315,w131],[w255,w4,w6,w5,w15,w131],[w4,w6,w76,w5,w179,w131],[w4,w6,w5,w179,w315,w131],[w327,w4,w6,w5,w179,w131],[w4,w6,w177,w5,w179,w131],[w255,w4,w6,w5,w179,w131],[w255,w4,w6,w5,w131],[w4,w6,w76,w116,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_34 : LevelN true s17_T 6 s17_d_6_34 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 430 [5750111141866799100,16267278995702170435,16419847940639010817,6596413955223993842,12732438875636871856,12817274754720706999,8888713800207502853,12817257025156899552,13245613367830426293,17296389978104979312,13092173290160565821,2164295229573578224,7006317853122955551,1663814060789808625,4255371562451673378,6569619302198261607,13433009216858154422,7757068511044395702,13165726187551352506,13432948685930380792,13447831272901615621,16097833460167848886,17572864524217706850,410587009487609344,6569075287320082475,6155091059482424287,6579842207424229600,5404695258111139643,13165715718716480256,11321471904766546101,11724606375076453163,7286367213293056677,11987198351136448315,6582924815584573986,12778315571145192885,8039733899857933749,6584049305764437771,12877395180049345294,2251225536304166322,13093386909271468554,6561183174702874099,16072040143213290463,7490576211705704659,4268093996404124203,1109561024040615413,16577200351730150916,17770990763788549616,2188958592179154749,10445582762631034336,5434555345397482511,821378707679]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_35 : List (List Nat) := [[w4,w6,w116,w5,w15,w131],[w120,w4,w6,w5,w72,w15,w131],[w120,w4,w76,w5,w105,w15,w131],[w120,w4,w5,w105,w15,w131],[w120,w4,w6,w76,w5,w15,w156],[w120,w4,w6,w5,w15,w156],[w120,w106,w4,w6,w76,w15],[w4,w6,w76,w116,w5,w131],[w4,w6,w116,w5,w131],[w4,w6,w177,w76,w5,w131],[w120,w4,w6,w76,w5,w72,w131],[w120,w102,w4,w6,w76,w5,w131],[w120,w4,w76,w5,w105,w131],[w120,w4,w6,w76,w5,w156],[w120,w106,w4,w6,w76],[w338,w4,w6,w5,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_35 : LevelN true s17_T 6 s17_d_6_35 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 470 [17352156027861327755,16124872375192759581,13742068919440374896,5425547952719901111,482003267513266283,16097237787469380427,12172453532061843187,8879764449065423839,17504365018363921840,2315442974137385037,63933309896487903,13236556182336942082,18392122596725038638,4259910416347935519,3404147033445448533,351064284099975995,12949298581918036913,6125708991357732791,16086311359607684592,5078749428874240516,18114286283419559269,16082439980829376589,16106566474508661764,18145529594891961571,17294475961956006445,13021805067902174989,351257741411636916,16113965198655561224,14780236599212768004,12542171707779971051,4471713234884288619,6582999007336128491,12848966217420712747,16189945835872731205,14775003405766034866,5616188527283492274,16071949724140919776,16419845738615247843,6120477646139632388,6557545480512869599,3310182344835859679,16082721478891489201,4464670183088059412,16136483167194374318,16981435917419873044,67190145717829666,4464512358720465678,16162844806005147518,18239006525952777079,806695278272925175,12971038072449141538,4674892809895955268,938120364556345358,4633288570405078558,3395155734018016260,18381614706937339,17767067724145890527,15429987496290722125,7828064727979925588,2666734749271985653,335365]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_36 : List (List Nat) := [[w120,w4,w129,w6,w5,w15],[w4,w6,w5,w72,w105,w15,w131],[w73,w4,w6,w5,w72,w15,w131],[w4,w6,w5,w72,w15,w131,w156],[w106,w4,w6,w76,w72,w15,w131],[w4,w6,w5,w72,w285,w15,w131],[w316,w4,w6,w5,w72,w15,w131],[w4,w6,w5,w72,w15,w131,w183],[w318,w4,w6,w5,w15,w131],[w102,w4,w6,w5,w105,w15,w131],[w73,w102,w4,w6,w5,w15,w131],[w4,w198,w5,w105,w15,w131],[w168,w4,w6,w76,w5,w15,w131],[w4,w6,w5,w105,w15,w131,w156],[w286,w4,w6,w5,w105,w15,w131],[w106,w4,w6,w76,w105,w15,w131],[w267,w4,w6,w76,w5,w15,w131],[w282,w4,w6,w76,w5,w105,w131],[w267,w4,w6,w5,w15,w131],[w4,w244,w6,w76,w5,w15,w131],[w4,w6,w76,w5,w15,w131,w320],[w73,w117,w4,w5,w15,w131],[w73,w4,w6,w5,w15,w131,w156],[w286,w73,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_36 : LevelN true s17_T 6 s17_d_6_36 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 327 [14410533225300262780,8954194993596346852,4996664285409332351,16275802900489438431,12803951641402597248,759730690846556850,9413007799837653138,4274959760874447305,5407428450770844555,11651580884281609045,3146188459499030939,9085132438361911472,8879738899878591275,13165240745828921786,7434100921178209094,16094557840130294192,4467200477875445616,2356145331898428197,16285028488686989826,1504086512106184832,17461931240358797115,13410404353382088509,12836563994336693943,5428328398559506608,12949092937106064741,4622065318032975406,1953290701190681781,4255456501695821179,4283611203612291508,4463098847286059579,16111265624832576357,12972078984460483264,2499549559879920454,6566831332619510274,11652981826959487666,73318047298037]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_37 : List (List Nat) := [[w106,w73,w4,w6,w76,w15,w131],[w282,w73,w4,w6,w76,w5,w131],[w4,w244,w6,w5,w15,w131],[w4,w6,w76,w5,w15,w213],[w286,w4,w6,w5,w15,w156],[w106,w4,w6,w76,w15,w156],[w282,w4,w6,w76,w5,w156],[w171,w4,w6,w5,w15,w131],[w4,w283,w6,w5,w15,w131],[w286,w4,w6,w383,w5,w15,w131],[w286,w4,w384,w6,w5,w15,w131],[w4,w129,w6,w76,w15,w131],[w4,w240,w6,w76,w5,w131],[w4,w6,w422,w76,w5,w131],[w4,w6,w76,w154,w131],[w102,w6,w76,w5,w72,w131],[w4,w6,w76,w5,w72,w105,w131],[w4,w6,w5,w72,w105,w131],[w73,w4,w6,w76,w5,w72,w131],[w117,w4,w6,w5,w72,w131],[w4,w6,w76,w5,w72,w285,w131],[w316,w4,w6,w76,w5,w72,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_37 : LevelN true s17_T 6 s17_d_6_37 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 481 [5404513089629801249,137960456745321797,10055307714598212032,1709515643290340106,12877395707606771633,12833887515046978994,6574729550719048481,7375539532738049458,5989571154739049051,4280021306762941509,13021142808767122932,821356125536805044,6582902853106746368,5618052910661612319,13198771451184503618,11651298474545520208,8866346002949649592,16085658831053077371,797222830196637618,795954119406567647,7281743022058847035,12948344667693079387,7729667122457680802,13236839839174210667,11743728920234422967,10649974381728741915,1028160879117715772,5425505404249879624,11100803125882797556,5617187223931179999,3311568680285037618,13054626163556635996,13066162338756711604,1031977328832941650,13066267145986330708,10588733821628077750,6135274150080228187,2656942422315163438,13066270614613020144,7734566107785065812,11246296982055401877,10542745700747048121,16096513719427838649,17438697206799373537,16081961752817867789,9666096558635874240,700240331334715803,12893891467971571755,8939073947970887465,16135248509587170527,16275758983688198436,16081117505726196486,16275926649887963984,12838390358710007223,17343566832538553842,11176846545219718685,712095586394103554,3960336427]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_38 : List (List Nat) := [[w262,w4,w6,w76,w5,w131],[w4,w6,w76,w5,w72,w131,w156],[w106,w4,w6,w76,w72,w131],[w4,w6,w76,w5,w72,w131,w183],[w318,w4,w6,w76,w5,w131],[w102,w4,w6,w248,w76,w5,w131],[w4,w6,w248,w76,w5,w131],[w102,w249,w4,w6,w76,w5,w131],[w102,w67,w4,w6,w76,w131],[w4,w6,w76,w5,w131,w263],[w102,w4,w6,w76,w5,w105,w131],[w102,w4,w6,w5,w105,w131],[w73,w102,w4,w6,w76,w5,w131],[w117,w102,w4,w6,w5,w131],[w106,w102,w4,w6,w76,w131],[w4,w6,w264,w76,w5,w131],[w4,w6,w76,w5,w131,w265],[w4,w198,w76,w5,w105,w131],[w106,w4,w198,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_38 : LevelN true s17_T 6 s17_d_6_38 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 510 [16479269347204801202,12848197052961267488,2656889734004098338,16128038976415010348,5232660358657449185,17611437340956657479,833360447023895652,11695276644598823950,5619700490325465328,5617628099196721409,16088497198629517042,3809767443064209121,6281265779081377233,8599786225317294772,13218259208326549067,7113266473470123890,12926420698207888822,2463076616712128949,10526283567134011995,8237729454849126914,12692046308182979109,6577012448082218485,16094670096523021193,818397579950010932,6595534335458675547,3809913713766478056,795808171166627253,13079743825472258567,5432661347133253472,15072969634216196200,6595026847042690844,6600977765979184987,13380694586911819184,10101004110110768830,11172601616790021087,16109326478731860827,17703821227150143696,13260859043022364973,16555055602290361781,13789840641122566832,843930084147638453,12953414142832363038,807074452424333696,5815945155287144848,13559758707905596308,5616183036243544843,12683743701131529025,17344121586926608130,10786124063028869437,6301980821893611560,8282646416050815019,7278975886051276811,3809870326347654576,3098559170827275017,207740812845757104,153135252065891551,4629726788923099918,10967636243810832934,6940241502097124848,12817256652646986975,176]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_39 : List (List Nat) := [[w168,w4,w6,w76,w5,w131],[w117,w4,w76,w5,w105,w131],[w4,w6,w76,w5,w105,w131,w156],[w286,w4,w6,w76,w5,w105,w131],[w106,w4,w6,w76,w105,w131],[w267,w4,w6,w76,w5,w105,w131],[w267,w4,w6,w76,w5,w131],[w4,w244,w6,w76,w5,w131],[w4,w6,w76,w5,w131,w320],[w73,w117,w4,w76,w5,w131],[w73,w4,w6,w76,w5,w131,w156],[w286,w73,w4,w6,w76,w5,w131],[w106,w73,w4,w6,w76,w131],[w4,w321,w6,w76,w5,w131],[w117,w4,w121,w6,w76,w131],[w117,w4,w6,w76,w5,w213],[w4,w6,w76,w5,w131,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_39 : LevelN true s17_T 6 s17_d_6_39 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 468 [5425708902446669858,2205482121628579672,14042112858552705247,11592022017593261567,3521568764763262458,5616184771108093430,2453070001409303267,12827682061880613664,5774868307065568958,310173055447984928,3364827596508233103,10877722521936259854,17949370588509775071,12685248936623985485,27388829026156768,16097081053980975083,6822988981771133764,6074784298182770354,5437376234446267527,16351293653306713419,307616309779019633,2025526925428317982,2313755607027733215,8597454474297747458,451731056623480837,1010152635442393567,1010147880913102084,5617590587592324358,4463167287811842739,12746795826769779691,6084556756840295170,2343083402283054082,16088622732466827499,165687940959435076,296971532352413454,7867208045347866181,5616235352364736588,17357635705817418884,9573115838455626,5400573399467733129,13233614161844945375,4962767718210253906,4463670519592528683,12838712362481615579,804837074838769136,818347873533997538,6570247039335735986,6569415617991802066,13092568508356300331,9275005901522039008,12745822817281248135,12723215064051527861,17761306809931727872,17759019664052839501,575392573]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_40 : List (List Nat) := [[w4,w6,w76,w5,w213],[w117,w4,w6,w381,w76,w5],[w106,w117,w4,w6,w76,w131],[w171,w4,w6,w76,w5,w131],[w423,w4,w6,w76,w5,w131],[w286,w4,w6,w76,w5,w156],[w106,w4,w6,w76,w156],[w4,w283,w6,w76,w5,w131],[w286,w4,w6,w383,w76,w5,w131],[w4,w6,w383,w76,w5,w131],[w286,w4,w384,w6,w76,w5,w131],[w286,w4,w6,w76,w154,w131],[w4,w129,w6,w76,w131],[w101,w106,w4,w6,w76,w131],[w379,w106,w4,w6,w76,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_40 : LevelN true s17_T 6 s17_d_6_40 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 489 [3124138231732052523,16100574215854193879,16079468347116976755,2530784692361362996,14861304489749646119,17856052037985983243,12745797323427874125,4962708738908302544,1018572959195902653,7208932740615068507,10804791774324973323,12992314278614542623,16096064080933075211,17346217456125570628,792645631998663981,9604210018697682718,4975219794426661643,12748512627577785099,13192414459893460464,13601116194798833136,6056822708408503792,2711723462256538144,796744787526077707,3106933033774489778,2656971722252573531,4928539667981448260,5064965615456829670,5424105566381557318,3888388645722608863,795858736997785355,807637404426841590,6920637915257058527,3167145123677211398,2159001990316383067,2450723239110323151,5958513763164719424,5827424018922679054,2719381861073859254,11178648624920657584,5125901278359790126,8238573882530723074,10758525221690323493,5617592603671638815,13021390147589987205,1032544177522794325,11393892189634422107,17599016470825221180,5423655446385032749,4962690047375892292,16465527413953351161,16069094781414100464,11045372021060954708,5084815099133453028,5619178276833478244,1103645809813553349,5064314550978916437,4617401230011286532,1120]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_41 : List (List Nat) := [[w380,w106,w4,w6,w76,w131],[w340,w4,w6,w5,w15,w131],[w106,w4,w6,w250,w5,w15,w131],[w106,w4,w268,w6,w5,w15,w131],[w106,w268,w6,w5,w15,w131],[w106,w4,w6,w5,w332,w131],[w106,w4,w385,w6,w5,w15,w131],[w4,w6,w424,w5,w15,w131],[w425,w4,w6,w5,w15,w131],[w106,w4,w283,w6,w5,w15,w131],[w106,w4,w6,w383,w5,w15,w131],[w4,w6,w5,w15,w426,w131],[w341,w4,w6,w5,w15,w131],[w4,w427,w6,w5,w15,w131],[w4,w6,w428,w5,w15,w131],[w4,w6,w5,w377,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_41 : LevelN true s17_T 6 s17_d_6_41 := levelStep_fast (nl := 908) (nx := s17_x_5) (decHints s17_P 355 [5833925781919496512,7224370014160421045,12997470184253181428,5429682106323415734,8897721181398123851,6576537683888921387,1962228785475068127,11911450897142034873,13308616543584386107,13818094054903855891,449062200151224259,1156392522693350321,11608638525795447056,1014348979136510737,4700404581149515616,2210516310927063226,13021185979431231711,8882359997655898948,12012994163750177604,12746413432062129333,12818557642896226231,17848807354120033203,11741630460686187474,5063272331417975611,12991493225538364086,13165225361223890356,1034168869976257204,8897721237232773995,13054622288886173227,13020383387397098296,13237583116428333489,16077464628859105713,339089985837358240,1031459921739560629,13021907228995048823,5428901687802033331,82829708145845]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := (((((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ (s17_d_6_3 ++ s17_d_6_4))) ++ ((s17_d_6_5 ++ s17_d_6_6) ++ (s17_d_6_7 ++ (s17_d_6_8 ++ s17_d_6_9)))) ++ (((s17_d_6_10 ++ s17_d_6_11) ++ (s17_d_6_12 ++ (s17_d_6_13 ++ s17_d_6_14))) ++ ((s17_d_6_15 ++ (s17_d_6_16 ++ s17_d_6_17)) ++ (s17_d_6_18 ++ (s17_d_6_19 ++ s17_d_6_20))))) ++ ((((s17_d_6_21 ++ s17_d_6_22) ++ (s17_d_6_23 ++ (s17_d_6_24 ++ s17_d_6_25))) ++ ((s17_d_6_26 ++ s17_d_6_27) ++ (s17_d_6_28 ++ (s17_d_6_29 ++ s17_d_6_30)))) ++ (((s17_d_6_31 ++ s17_d_6_32) ++ (s17_d_6_33 ++ (s17_d_6_34 ++ s17_d_6_35))) ++ ((s17_d_6_36 ++ (s17_d_6_37 ++ s17_d_6_38)) ++ (s17_d_6_39 ++ (s17_d_6_40 ++ s17_d_6_41))))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 (LevelN_append s17_l_6_3 s17_l_6_4))) (LevelN_append (LevelN_append s17_l_6_5 s17_l_6_6) (LevelN_append s17_l_6_7 (LevelN_append s17_l_6_8 s17_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_10 s17_l_6_11) (LevelN_append s17_l_6_12 (LevelN_append s17_l_6_13 s17_l_6_14))) (LevelN_append (LevelN_append s17_l_6_15 (LevelN_append s17_l_6_16 s17_l_6_17)) (LevelN_append s17_l_6_18 (LevelN_append s17_l_6_19 s17_l_6_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_21 s17_l_6_22) (LevelN_append s17_l_6_23 (LevelN_append s17_l_6_24 s17_l_6_25))) (LevelN_append (LevelN_append s17_l_6_26 s17_l_6_27) (LevelN_append s17_l_6_28 (LevelN_append s17_l_6_29 s17_l_6_30)))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_31 s17_l_6_32) (LevelN_append s17_l_6_33 (LevelN_append s17_l_6_34 s17_l_6_35))) (LevelN_append (LevelN_append s17_l_6_36 (LevelN_append s17_l_6_37 s17_l_6_38)) (LevelN_append s17_l_6_39 (LevelN_append s17_l_6_40 s17_l_6_41))))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 813 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w40,w6,w8,w5,w15,w131],[w4,w52,w6,w8,w5,w15,w131],[w120,w4,w6,w8,w5,w15,w131],[w4,w6,w149,w8,w5,w15,w131],[w4,w6,w149,w5,w15,w131],[w158,w4,w6,w5,w15,w131],[w4,w6,w277,w5,w15,w131],[w324,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 424 [11430391739463712395,13105789514115297307,16866841117053324088,11646768930738573744,12833934348795361819,11784548150578256673,12252616761155840651,11653804809264474658,4733312958023209742,12758165009940460059,1016565707829655473,10061572638920717195,1953237442763012282,63526564891922914,17415471552617647643,32926807936998291,5407357248877894427,10435448424809367968,12805053210452102413,1946031885806947080,2169329501390090779,17811572865224669759,14120948498751827954,13898861256816917823,16427665519656062762,1946031894561948400,1975703008144239662,8867054420093284786,4121798486239297051,12396934103585907123,12745867689639751200,3323955098524027430,1220677881920717071,12865406907572139698,12833881394651470625,2471109170484615969,8872442070924660251,5751393526556566770,12905938991867371707,17415899909352371425,1980206292689006390,8897738591304265499,4049723298542001691,3389836276695425459,8087372534]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w4,w6,w5,w15,w131,w194],[w103,w4,w6,w8,w5,w15,w131],[w103,w4,w6,w5,w15,w131],[w4,w6,w8,w76,w5,w15,w131],[w4,w6,w8,w76,w5,w131],[w65,w4,w6,w8,w5,w131],[w106,w4,w6,w8,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 444 [3534816763019730459,2174428417655681307,13020398550340842417,7717799431094186209,11784543486406757915,1366756388528241291,12905938973626523392,13348420922719801569,17573521951063939953,15985442364558529220,12806180942942771741,5421009577774381848,12856406116718808567,3538451691550191462,1386329216615922999,12761813421445460445,2452479854648168881,1289423346644119951,13513930352030202658,2372185521052760971,2014511665092107170,16078327976742466274,13022934243199220464,13164702768772877860,2315507094274634278,2282202281162044401,16182006315373225470,11221011768932940690,8007568550576896955,10313278469028470534,17458482883914266355,18069087138513464371,2603238660843185381,12458630434395152142,16315290344025148096,279930036912268976,1006574244031168642,5415666154987397042,1797185088342674210,4548068872825121874,13410342726893814228,1962191866724029171,8008002605757428763,692940612752740360,13022937593886307568,13239976177352112836,18070621277362910135,281590047649761]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w282,w4,w6,w8,w5,w15,w131],[w58,w4,w6,w5,w15,w131],[w4,w60,w6,w5,w15,w131],[w61,w4,w6,w5,w15,w131],[w4,w392,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w290],[w113,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 414 [4296910934245191051,2673760635303826418,2414528726701188085,16304320318859825377,12860915727005853424,12306826099446577075,12209160434414952494,10511435235859241595,858514144357308685,1946875416308736318,10606321515263729674,16900783103717980721,16175540107546919680,11574427694525821232,15208076567742644641,11869882500277474143,16896114514477071008,1013607959007600129,3943004896611011562,9439696700314905379,12865556084845412914,3796616963082054438,3416247737879798879,3072196737045304116,3396410065633256106,11607379388175155468,1233487597167393297,1878417835512503827,1781765884224346650,6925393557206907515,5409690344504234463,12525331259273426145,7740314059873602366,12326879538175452858,15065617601679976986,16213487790114606611,14778864]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w40,w45,w6,w5,w15,w131],[w40,w4,w6,w76,w5,w15,w131],[w40,w4,w6,w76,w5,w131],[w65,w40,w4,w6,w5,w131],[w106,w40,w4,w6,w5,w15,w131],[w282,w40,w4,w6,w5,w15,w131],[w58,w45,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 415 [16767376723925053664,751923037024751104,16072936952701237550,10826899336330189841,13826365307236454879,10327895196768890370,16071669215917247992,5425433865643241761,17703768242611729120,13513939226102330744,13394019686543309707,11575296616597207963,14337648187628707867,17639068123983380993,17573234865271041986,12745330010565407261,4674767131905116932,13492234425992254176,52842098188692464,16090248967342334431,4319480137635461665,2891318325616339744,1093300627300163112,5827740401387179561,9286985728956374512,17374747857864113666,12254822489634381841,2097986564810585108,17450444777671735947,1174114651810631910,8863331987127361365,18054650398005795089,4274297168367517755,1993039453760431409,1234292370166970907,6587476610906328594,15604740815257801083,1986106272373370642,17446364964886457488,11531758217537461748,17949558169788608666,13330496090073465163,6321268121753]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w4,w6,w429,w5,w15,w131],[w158,w45,w4,w6,w5,w15,w131],[w48,w4,w6,w5,w15,w131],[w102,w45,w4,w6,w5,w15,w131],[w102,w4,w6,w5,w15,w131],[w4,w163,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w169]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 453 [12804218288921460251,41853686187078068,12545781585542716969,1984710070181239691,13236608954600436146,13272635262354186679,135680873539905457,16107177776822411424,13334600194681948465,10532566987627860401,648690084359774431,1053334200240699657,5451812517304516499,11869985249986061498,12012984676979026507,13412878512245680747,16145028263843897767,16862860251052973713,17981737209587383813,4746593418988433632,2159887211096710644,17945453188745824691,17431615067402508699,4746528579374773277,17490181819791572953,6565056514856041268,8888714305087455003,13293231395095494411,13297309563764652939,13478072474692746171,10330008329716078989,10067146852273483965,9635552114793750488,10995621600934205112,11959758066368944280,12185493443252424127,13517989227409410232,16824056876049078201,13744960708296607153,16827058284771445136,5166917462837335106,5899597079400397131,13378298607195190890,18157477818439277201,13009655313195420052,16110566892752898964,656846807240515153]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w101,w45,w4,w6,w5,w15,w131],[w101,w4,w6,w5,w15,w131],[w45,w6,w5,w15,w131,w108],[w45,w6,w5,w15,w108],[w297,w45,w4,w6,w15,w131],[w45,w4,w46,w6,w5,w15,w131],[w118,w45,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 492 [17945138292083424068,11026533690888019712,13767112848936582980,15068474342815078041,1593694730090793289,10692072353130215951,12948324809517884446,4251674435731725809,16845140921668036703,4744939768014279121,14973137025283726651,11473830038134584929,14655902802401545026,17598725154749566132,2157480106319018486,11598077431072718708,8883272529160534907,14649282389033448628,2159131623454014644,17616383451934553095,5124516344967061408,5529492947098127307,2159358147176477899,8795332936283239543,8205454018191685484,2159960841136818041,10484243721672505827,13387961142674717036,14253695993983507639,2161008602139981510,14973284621846085607,5749913223310186998,14600507801030216596,10059362310688538678,217070965953135360,11097120927215157727,5120022765943558201,3461322106605014521,5545232085067993097,6980350930972577337,16169626886480530934,12748004069522709152,17679842871005979057,626298914228643101,17712474751346018318,16068859186246651664,1009943769350605185,1959540850537729544,11513485377349466515,10055187665062672572,62007281254982536,11597951054636285748,17706675478509763072,17939345207631637464,2157473845143950207,15888840352714579719,18268304274726965035]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w45,w4,w6,w5,w15,w131,w173],[w120,w45,w4,w6,w5,w15,w131],[w45,w4,w6,w76,w15,w131],[w45,w4,w6,w76,w131],[w282,w45,w4,w6,w5,w15,w131],[w61,w54,w4,w6,w5,w15,w131],[w4,w6,w323,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 461 [17678668353254832708,1338096284673473512,4945267004218257,10031965217152516931,4629756737345501363,1045110882527874830,11574260082610058059,10019611681390373264,16478675746800287115,17298282190833840128,1953335471259115484,8908400160666939450,34667548769205115,4612767362196521027,17429169280776078336,17998900775950989069,9707627106444425579,13168481792090123147,14927176918516746646,10237209424586061970,3151265808724732811,18139295039770835096,10511167397581737788,9619454825798426431,17834145247311943933,12799756991980084460,10362549635540761026,13517483456452250621,16139768140551673529,18138735388615373921,11221766555786000683,17360173259582061499,16098712758809217565,14541439161714984865,17562289918985248249,17697241465649845277,3677385714396670493,1461563531717818832,13237687575574511906,3262937683056898995,11365389818600562167,12836534658080427819,4296961369246797345,12116978925371962680,9403898106778486202,9634060025049582466,12805617997288320539,1963149295754850744,5412159199446676062,1975703145583168283,16072814335688907627,2175135124858977953,17343889071825780959,31602701]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w324,w54,w4,w6,w5,w15,w131],[w53,w4,w6,w5,w15,w131],[w102,w54,w4,w6,w5,w15,w131],[w67,w4,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w400],[w302,w54,w4,w6,w5,w15,w131],[w302,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 412 [2489806572125432450,5840924810304139743,16285567254917935282,2919942636590707121,2157426592459372635,12014068485394171979,11575581774585576043,12157672419341609611,66017597382597243,9865713430244239390,5442985047502094826,9633726416577427547,13284361427477698712,16743123070076132997,9634801490105069747,13305968141057885368,13297872663774501761,16107045501680269444,2157259304867891121,12817118226818391947,18136522565355100570,16130519461510752269,15197655456518343296,5830006842654821784,2159115912051260248,2258649224623126523,1984544941618213808,6378595439872161960,16738617308754557755,9706817977451041968,1033494029830370699,2159922099880141403,13284305571449166684,9592250553765223301,9634801492525865048,12805635756742731022,13224243863115133363,2158834739211187124,15598267349288418204,16081606795702326658,6581267293986585281,13068533383776416693,600527847353439679]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w54,w6,w5,w15,w131,w108],[w54,w6,w5,w15,w108],[w54,w4,w52,w6,w5,w15,w131],[w297,w54,w4,w6,w5,w15,w131],[w118,w54,w4,w6,w5,w131],[w54,w4,w6,w5,w15,w131,w173],[w120,w54,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 483 [17873520829292132363,8897707640823188253,7400957179338929800,6655436370598147768,2157424312506565087,2158927493703267836,16858770908637164829,2256514198845644555,2158848600119336032,9654407394286659181,13814428359741742582,17891426899039482088,11177362926396730141,17850293683276942987,18126911336236211449,2160551204866621368,16139754402680528845,6633272242752491473,13271578136010678751,4476007015233289103,16899161525982197176,1084887631581524400,18094887818682562774,17789745252354671071,2965916720479043101,11028486429855571725,10240606001466137378,2160287320679505755,2429930400564979134,10017608775754613275,12856424677784062755,13412373685482104502,17593748773829190065,1020403191044312093,1018721514283605491,10027467651462779433,1039077212264379043,3684844849685799730,10330035448795303531,6593652188666944397,2158130460552734744,2531904676682653692,6128253530573572899,14636122950871396794,12831137398188112675,3829521037752213937,16300975162194206198,17428701730103513680,6602907534098600480,3395145167003393530,6391685223854235483,15399198968545943029,17428749547029456564,4942131160443867686,16085662664180478431,6004278496458944961,2473377615061055037,10312662738983132661,34]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w54,w4,w6,w76,w5,w131],[w106,w54,w4,w6,w5,w15,w131],[w4,w52,w6,w5,w15,w131,w108],[w297,w4,w6,w5,w15,w131,w108],[w4,w46,w6,w5,w15,w131,w108],[w118,w4,w6,w5,w15,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 488 [17708050241147309675,10715392516978051106,13351915858546964555,16106099232762026116,10067877008499913409,13310563649668561083,13527559534766818747,12734975768589029855,6611035710455412155,16140371034273061075,13092163888155244529,4295574087059476656,5022789272622096219,17450289531405016459,11050544219521670941,5444034114889838933,6447812418173766987,5832678687844474201,13319661838061724127,13085578930886221296,13969899734875812056,17676964018419504157,18383114338164666141,4258745515280924433,16077901185534722783,13410490036361892610,2070728952623672817,10948615505636433081,13969927462412747487,5985640744408027434,16085511756213923317,122471832029640962,3503851019365888059,10709210128338373390,18022900019627573059,17055610195086979117,9508432197732387728,17496535064572518156,17405023845354748957,5859610896916389648,13236415618732015902,1158233322324619543,17411376009115761531,1991051598953058605,18100298895340728762,17316672556420168369,7735894823839207452,3311345660710849409,1359870722980385121,4265387252713725495,10461284807575343839,796627449725719263,5860815149187711455,13920058081751982929,14969141485892647451,1360035402146107644,1741640442187054863,7715279621039545339,585927191387]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w4,w6,w5,w15,w108,w173],[w120,w4,w6,w5,w15,w108],[w4,w111,w6,w5,w15,w131,w108],[w4,w111,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w108,w194],[w113,w4,w6,w5,w15,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 436 [2158037215649927985,1779171548000582413,1374463283907714835,17359040350734396922,7074581503906103853,4122802325443787639,4045040701908150547,10020008556139909944,4436659108249183185,1218145306709663071,16076481638033881983,17762754984625004562,12822361658607260205,10055197917671791416,15238478903691645745,3534898122519204707,1275366615330926897,3310764609751609779,5993718757541766707,2754834863581248315,17806976875630394251,1373928968048031517,3665742175534007390,10055157774565473047,1946363256089589681,17371266529107841759,11648616370543854381,16117004497277103601,951067714814679858,17074041129213492929,12086126082713993951,4467828605609032331,1015314400782021107,12011357536136770538,13311136066291235435,17503806107849231272,16230412211907641645,1397086813897679105,16085470161512812851,4284738752785094706,4279603232608319291,4265844901481178683,4903889882795021267,1235162732760355095,12024946452350481171,4257717228775608737,13120027712312865083,3236787]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w157,w4,w6,w5,w15,w131,w108],[w157,w4,w6,w5,w15,w131],[w4,w6,w76,w5,w15,w131,w108],[w4,w6,w76,w5,w131,w108],[w65,w4,w6,w5,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 448 [3311342972066036619,4014874766953763652,1259736004327345035,3548448604012088890,3311060717109538579,1950924151664665377,7218693246283354547,17889106668532744927,13593040134747643654,3310268545772863599,13308615404746044100,12961844275979597745,1016657026881991092,12805899443973593963,13236556186632370353,12903062598365098721,17861753508224577009,8003427551184820998,13308339969800079088,14631837882151319739,17346662605695718351,3554988676450110749,15072984726687113009,2367524709389754331,5971627399853659424,12731459727824647088,5971550102428825533,13093744085352918516,16106330182630999539,13158872677931632978,13135816601831959740,8708627648312470708,6618964020348529659,13166110598984651487,10990682732216049525,3313446166818699707,11514503119774661093,17358239990581643592,16075086430419809581,3312357173443211874,10605411647921977170,4818680274780757872,7124551351614291135,17681941219848150899,9668656061983712813,13352527096052277983,8740188215447342269,7124636837766018251,9654456523869665788,6755325497656955167,18115366597660375896,17875341152085567157,17362933851490960401,1106957849904673013,1104563743685271407,8371611587670388223,5528051767961390930,997695731275]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w106,w4,w6,w5,w15,w108],[w4,w6,w125,w5,w15,w131,w108],[w4,w6,w125,w5,w15,w131],[w101,w4,w6,w5,w15,w131,w108],[w282,w4,w6,w5,w15,w108],[w4,w6,w5,w217,w15,w131,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 498 [2106512743544932537,17596605305905187652,13276804369669154349,13351845483806323843,2130723017205694931,17427067821138133465,16126058529642208541,806953441484497938,16126206659297033019,8986030789924616786,7833083818662720223,8902344927383796539,1114392379507832756,1653948033830559216,16075307986514424132,16085516001696250930,10055262223975404370,16666490143159924921,5262225214389566352,8581315202316225339,1051062159388045679,5424505811358421007,1121413435560859572,17298124962250362768,12930643388947638061,17734983115563355313,3312240773836234593,16088878710595220563,8277465164713522258,5240373070555204421,10440693910177887417,3539344923186099403,12988637946741996307,4945220798736918388,13633204904380316175,7810050340042961843,4270738405015665014,11052875506435471051,3259312202377943224,3725409358750387029,10644627907814043125,7735134732350336501,9428404066445349816,15602472362899068973,8503604299731535186,3665696266509102583,5971539683781620670,3311961791692518747,18095458266182497687,6321004080978958109,9621889886405486203,16096730475471526687,17522929659828432930,17610258914547523430,3311183004658222381,8897815112254973463,6320723511518738614,8277399991072876213,11249415406172222857,2181]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w4,w6,w5,w217,w15,w131],[w302,w4,w6,w5,w15,w131,w108],[w4,w52,w6,w5,w15,w108],[w297,w4,w6,w5,w15,w108],[w4,w46,w6,w5,w15,w108],[w118,w4,w6,w5,w15,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 447 [12824195620633358840,18111361513812616888,16118934538924269445,6615838374562428674,6896518577447639914,3311752552053399387,13021518900148614725,6225483194944531957,13814346910590426971,6897356749608290488,4916544519620023215,9684840044802106295,12947883378655702405,3311187720664973811,8337209042757183444,6168838522153745286,10056767597028375355,11290780510304014545,4148345195388800269,8277477067673235726,8277588824647216636,9430282730333548031,1374505091775081970,13079261670264725267,17999652657518320828,11060691348699965485,3518209513533596555,16072846254873786382,10634013032030550402,4121801704162825107,3524404825208508895,14684864250919202361,9430428466536037561,17489923821617934540,1117318291855554576,9299798879932780785,11146883072511834894,3310442862740482961,13948456258196409592,4042042449494355440,13011707675838439187,10583226008668286450,9419326636117850806,10440204341542271160,2175536809015899027,13343587228949517023,16084662709094486751,15123082293876591729,16084659843188441914,13298728236870417810,733520559378133695,18123250273071840527]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w4,w111,w6,w5,w15,w108],[w4,w6,w5,w15,w108,w194],[w113,w4,w6,w5,w15,w108],[w157,w4,w6,w5,w15,w108],[w4,w6,w76,w5,w15,w108],[w4,w6,w76,w5,w108],[w65,w4,w6,w5,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 451 [3565470689143158961,17558252862636635935,17542073737131712369,15177939014600744817,16117135785281642259,16105310764358636450,9430274713393689762,3716277951786856756,17395767033405300529,9956886630087469613,12262733035608206507,11736321452779741919,11736359656236120765,3332225978742001359,2512742775795798495,12889106655125405234,13218824528846335472,10440350243558224819,16394029729287746486,17570146193130115968,9430281567356187093,10583202606853200241,3311977493290999649,1217004538271293323,4410289835999047987,1374475424702086454,12889053861387375379,3311955191003819515,3311187786968561643,4044060632851113740,4124796652235502475,16084667702769278777,584897182381060802,16082476538152219363,16104367122937689474,13890441414760594354,18142402415102275056,3310366465420196909,13526764596449774748,14042147958863671992,14680495341883103226,13301587708263106255,12622198718643175355,14042166660899286513,10583225802802541245,16134477660653419397,3313720096872855458,18357480407136528444,2102603442317949997,14666139575063335647,15195087743139553208,16081223446643551124,13527049233298589394,11221206207322635163,15194880004115446713,13631827430722055672,1958494791399086539,2304659162379694815,17090595243080625649,16348009247746806495,13329389494575270032,2274239727366290623,1138171079907417985,16112241180340433135,11292145907680539314,2507]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w4,w6,w125,w5,w15,w108],[w101,w4,w6,w5,w15,w108],[w4,w6,w5,w217,w15,w108],[w302,w4,w6,w5,w15,w108],[w208,w4,w52,w6,w5,w15],[w297,w208,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 448 [10016279044740940025,8869548851699881911,18208070443279646969,2157241332911896900,2174659654149213966,3310958125413987039,2263390851199447870,16116744792202764790,8557648511858342818,14042045714588295903,1051277012462860414,17855381213984443339,7059242757224222253,4311684210002943773,16083396186227180255,1102869500823206626,16098182315237045168,16797742546844294370,15123614341852404912,10583401510750712273,3313702504670033511,8948072754414566362,7570038553189534667,14636299541133703627,17920377835544097718,13310526116701347761,4249061279886174399,18427356973513029755,3311183330004643357,17490998947910717288,12910657045773350957,11736127938598861698,7981186867782350446,15194911577039101801,1109713094004684933,17796869492121460579,17496751592656404013,2246717402240476973,4269181493250569139,5705488516791784159,3279414277269499382,1045636287938720472,8608681197057158651,18027331757715325663,7867211003738405691,16347898676476640136,4690415505158905487,1446853140943212923,12780984780830847252,15640325600745458456,16074777595162463808,2243342237339567858,9508078770866757442,16468416868895929395,9164248355933720080,5205930552066278387,10634006098653419583,17446717569071202579,283990160417]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w208,w4,w46,w6,w5,w15],[w118,w208,w4,w6,w5,w15],[w208,w4,w6,w76,w5,w15],[w208,w4,w6,w76,w5],[w65,w208,w4,w6,w5],[w4,w52,w6,w55,w5,w15,w131],[w4,w6,w55,w5,w15,w131],[w297,w4,w52,w6,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 469 [5843338128224489233,10020884195923022161,17875059866619416817,1446796846025758736,1031695817277764319,816547199136500497,3833600319871465397,1033778554421672827,3522306587656143075,5862778296257827788,9598722781646886165,16072028817133343507,13536653946708647154,8889455542575783349,13062087387336006411,13310594907469730909,10717239706448006066,17369182586507991227,2247491854884134701,5717868241701958722,4676371584313020245,12989875914351658254,13032095385895288253,11221206232579552333,3313445685664922043,278959560126095359,17676384386242847218,6121892681963726320,2301619853155693087,2271032879358086993,2252963068071976833,16275741873311125154,3506255782387715350,1880868837135027706,13021226667004443211,1244367745529691633,10379329493473599492,1720901781989415340,11957865223950487761,734272253053154123,5407357235601056675,6934968398197241008,16099111986032840927,9240814351594419971,1874587680523748063,12394199515432529019,16262973509621309201,2660003014046442673,2155551087171670302,30]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w4,w198,w6,w5,w15,w131],[w138,w4,w52,w6,w5,w15,w131],[w138,w4,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w358],[w379,w4,w6,w5,w15,w131],[w118,w4,w52,w6,w5,w15,w131],[w282,w4,w52,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 423 [282191497579702458,1013783880213355294,1054308208789299946,17968817164568488571,5434616135681036349,1245984492164434858,2160073754926112676,2371744343635713934,12758699849044070890,16275828597010380981,13432872860778017461,16923643714510920484,4464684628955593488,13672931467165413633,16076128694299139877,8011324482757983985,6564588177265928746,12830225099178910428,17874580766798749973,2157588030463335181,12758748259784147455,12257287051415953688,9293094593131269028,9292123693649381391,1014518561584660756,1431888155476300767,2395346179277351696,210133762256868319,1432050585862320618,306278454357212660,1981325167845339055,4689342326748342804,13410384857885946651,4463378511331374257,1383353002955053921,2789621988172345578,2353723504911342106,11644832951941593361,1055251053240078682,2614854931342564123,4710815725672193809,16073764177636430356,15695401045019660563,266825]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w4,w415,w6,w5,w15,w131],[w117,w4,w6,w5,w15,w131],[w4,w6,w298,w5,w15,w131],[w4,w6,w5,w15,w131,w403],[w380,w4,w6,w5,w15,w131],[w282,w297,w4,w6,w5,w15,w131],[w4,w6,w50,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 444 [3614505945929879067,12805055047309431609,3503882993613703940,220121888048490162,12689773423887495291,16937461917578959617,1959550386226413042,12833882195602672398,1432022901761095601,3472804966856516026,15865022279364518704,3326224025780269538,16152354550607649563,17871091676704415219,13164724496045934637,1955039748907803825,1955039542744560050,12830222222528656034,2162257796398059047,2463543767712076258,17598100176722780639,12771628598319165571,12804889403320910257,8868908968758156049,4630830990372129563,4878001252179686400,7722850784711532290,1984713163895386624,1016426901577720243,1946031892523064171,12916573603406037790,4765903666577091553,12805143569305285042,1993331147090943889,1019020593606547995,7740316755559977951,3313417449585751986,4765980296511766464,4476875999453782698,2790561548547854577,11685198545377737355,2644441179576998434,8868065314549719627,2584828352334262498,1306345312188702241]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w70,w4,w6,w5,w15,w131],[w118,w4,w46,w6,w5,w131],[w4,w6,w5,w15,w131,w311],[w404,w4,w6,w5,w15,w131],[w4,w46,w6,w76,w5,w131],[w106,w4,w46,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 390 [5415220708359809202,5413804081517667506,1306087533675498274,16327833378019748475,8133474736287178513,2495744243716513557,2532112744608539178,7718636576037667118,16262548948175768334,1014173161717639843,1579095416164191851,2157225049896065566,1521938356230247080,6492530475457976497,13437358902830279194,1522873367000152918,6130889008763429201,2208651795221516626,4515053146887551627,1922136311630969419,16074854867127894506,5766102901429964818,2584819901229229329,12876554052695886113,16082686256177163781,1039099158699619730,15860310852311392768,2584787067733746176,12827412840811799555,144680002051522033,51141265188106754,14952581848304443166,1055004751093735809,411717307498896155,5855011506120548113,12760867145480096533,514500020802770199,331856]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w4,w312,w6,w5,w15,w131],[w118,w4,w121,w6,w5,w15,w131],[w4,w121,w6,w5,w15,w131],[w118,w4,w6,w5,w15,w131,w207],[w118,w4,w6,w5,w15,w207],[w4,w6,w5,w15,w131,w207],[w4,w6,w5,w15,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 481 [17546930360057073179,9455521788646189085,10031400618238195763,12840829009339396323,9308363425407265574,1959544655810802351,16080976794728735154,17420168737716316451,2500108344168275786,207645726299239195,18096553035215019547,15149533067260707389,12012993626189477944,5938958347702115099,2513490119076226015,12908459070708380380,16108023690588012024,14357086499107635,16275905641811426755,4680235268263042877,7717880151396840159,15863000187785032880,4465235535784069963,3737815333498773315,1953156726076948727,15860272368594328322,13897020497234370524,2243935285930626509,8133979331387199274,14217330836623318811,1961379408786444732,2357276426415224078,16069037779943673099,802222249897758499,12911287328474557388,16072814688456093921,8920534765257473059,16263873941618236955,12817986975900244775,14068666943041043664,3926918084138045922,5996282178847443797,13309123358172427212,5886515950761754096,1953239601786963227,822781572400920501,4308907681090778079,16072165503977601997,825071273656954947,14704909007745500491,1951947193406516422,10511186933075522318,3652160079128240688,13120075554930967519,15113167420252077265,14793518027474522548,5606247328543753183,14028657607647]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w417,w4,w6,w5,w15,w131],[w118,w4,w6,w363,w5,w15],[w120,w118,w4,w6,w5,w15,w131],[w118,w4,w6,w76,w5,w131],[w106,w118,w4,w6,w5,w15,w131],[w314,w4,w6,w5,w15,w131],[w120,w4,w6,w5,w15,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 435 [16264944537667603227,1982777844277818547,3594352837853819163,11392758017501254174,6031363485048520178,3522293256745444629,16263639664773836315,5900191716821057008,16263383520794333411,17460830782403429723,9960363385765078077,14711586988336218346,12978144541825675706,12804214025793284609,122417544281925559,2584832617435238418,13673507273835687721,15861854132197703109,13849659416340905408,18028998972747759101,13349759067306844989,13092001559026613744,197471580412198386,18235883082148069596,3030063689092557101,144911500682478559,6560361131724112386,1027911279647437067,17560929393950006075,17877913138404258365,6170408379102463293,16094712715187392347,6449992648329527635,4465232296973483461,13239672230538853267,14763131626231648503,18321732951101952337,12758164555558095696,12745621354317328824,3560964879314668308,1952224272319216401,1378721137536413982,1950536793638957361,16076462102777893297,17605660706336535123,16695101356274452237,2162266904200969888,2371063745777611234,25158594797088]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w4,w6,w76,w5,w15,w131,w173],[w4,w6,w76,w5,w131,w173],[w65,w4,w6,w5,w131,w173],[w4,w6,w215,w5,w15,w131],[w4,w6,w5,w300,w15,w131],[w120,w4,w127,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 437 [8644676475415772659,15799241019798528685,18022035417225622056,4820299856233981245,1954867591993604020,6057751882698437147,2615224381569647186,2480118592920560199,153158031913862111,12512475287316062125,3312198306036482292,13343355534839596882,16072031912984919545,3332668140088732755,17497960048695394530,7196555345751369021,5424602745737688128,2676586295680336114,2789176579783855653,6345365720626522962,3325960067733401078,16510849697177687007,5422937258983576643,4463501611286336002,2465737581541241110,1243400513777627615,1952224353168595787,12772684748018529307,1635205847885918481,17632895330553062367,1445906722857684864,13897880967576817988,2384850760318689076,1950429733186523733,12805622130820190641,12761883792773946135,6043589568140873233,7732928727991067992,4514037382902030561,8140995885726741411,7196547961573303263,2512748901202276773,4463142030711173401,1953216105096893798,1081145458199067409,23]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_23 : List (List Nat) := [[w4,w127,w6,w5,w15,w131],[w4,w6,w301,w5,w15,w131],[w120,w4,w6,w5,w336,w131],[w120,w4,w6,w5,w179,w15,w131],[w120,w4,w6,w5,w179,w131],[w4,w6,w5,w179,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_23 : LevelN true s17_T 7 s17_d_7_23 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 429 [4410099221112500970,15942003659791733715,17850733148682038737,17631675040562902589,7196653514726020669,14284844859187228923,15986964160157315551,11791444861255138769,1036918450480683569,18289361151672055567,15933127519840044861,14767456070539452426,1005903163954315328,2512855000249904988,556840275377648763,5339591346445658699,176730101313962218,1010130130333007979,17582303634979599387,11773499104858424451,14184825961035245582,5572444905217333932,25871599267929877,1536306159883190357,11574267134414831098,3904936045205956277,1612040135762964959,2162858142154078843,13236390797722233345,7196486817993789975,12250048288987614885,7481006878205045581,1017007432317484534,16072801841500396522,14915969941341344883,6596477627558049213,13246578918623015391,14226346615784807925,12861056459280130732,13087931944196201126,464960810093329909,21761909743115083,15908075540186813957,14252807694642912036,13374044]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_24 : List (List Nat) := [[w4,w6,w5,w179,w131],[w120,w4,w6,w76,w5,w15,w131],[w120,w4,w6,w76,w5,w131],[w120,w65,w4,w6,w5,w131],[w120,w106,w4,w6,w5,w15],[w4,w6,w76,w5,w72,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_24 : LevelN true s17_T 7 s17_d_7_24 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 448 [13339081587862389242,13949686505501089661,11574440989383863804,16115917899577477709,1209003175162348147,13964664354151406784,17339040362976763660,17703826806322222909,7740330982312515389,3613984629130180272,12753858833919472607,12840571224643538765,727399443034217389,8882240111054291386,15797281956664869855,17730113513110928251,16202617153988610109,2161979132037447152,4463595444021593055,338978610250768248,17907402494420507422,10511124470692044720,16069084569305741133,4629705091004107395,5599236043048223952,7734026628676730944,13164109729781206272,1033591573744389638,5571201229947974656,2689300219175261397,4840795999091827205,5931844694459748182,5423658520363942917,16694844949277970864,72075206428656656,1452960354385478576,4877653157824437060,14407089979045192626,16145422548785553254,288314505422192112,16335487526394115512,6599380659077112048,3143264006030568379,2317956595096739598,12819544051939224352,13632161984487274904,9893119232750826678,2971810672034156047,13166673093626383147,13054621600740756374,27098047730]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_25 : List (List Nat) := [[w4,w6,w5,w72,w15,w131],[w102,w4,w6,w76,w5,w15,w131],[w4,w198,w6,w76,w5,w15,w131],[w4,w6,w76,w5,w105,w15,w131],[w4,w6,w5,w105,w15,w131],[w73,w4,w6,w76,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_25 : LevelN true s17_T 7 s17_d_7_25 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 429 [13695332786443619256,5731262340099537842,11088139066262928262,4463546153394421263,3136281613255752265,4464566826390209503,9707592107413024759,11389495772198939467,9707591785431932431,17695733080969156281,8922464926739162413,9800431109702596651,13282716967679092875,10570717664545928626,841097742225094955,6595871262807907083,818416568235851099,795905513476393819,13092107809382402907,6569392152013812402,6557489663613864747,12219355796542109148,1562943684828070560,12733277791590490144,16086721388788785333,16078571476344764307,14042134706316229267,12869385535665155579,2748285586893642529,153267381874188062,14501022987738357922,2234597178679716843,7740320743079624180,10655276248695486130,3666408355212225374,10019976505216664323,1964116671718105883,1953181517809300078,17459078527265217387,12803806240768647745,13164498584004244657,738010766198813873,1890931430988610331,7731356108700385408,483767985392366768,841979797699906379,17332452749439393564,2157729725724494365,3029496680153276351,4464674580262155698,4463348851835920340,13897862297262743370,18140744818341310475,5012029]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_26 : List (List Nat) := [[w73,w4,w6,w5,w15,w131],[w117,w4,w6,w76,w5,w15,w131],[w4,w6,w76,w5,w15,w131,w156],[w4,w6,w5,w15,w131,w156],[w286,w4,w6,w76,w5,w15,w131],[w286,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_26 : LevelN true s17_T 7 s17_d_7_26 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 429 [16900618144104556730,11869918123132692145,12086055338355959482,16145034470867275425,14041961662549991873,13550756139736108573,2729462995193078186,3035386746832585259,15803739826194949378,6566911447628722867,4464670435206892331,2356984274420490810,17344025332393488430,1881929733000468797,12705462738897776395,10655247387491229568,7707540274260098555,4995057146532924171,6531309330654516660,812529562919664398,13135711185803825654,12735533625473980084,13020105211308273845,13165265581730345142,5906910432278074805,16085539233757208388,16085603377124454738,2295215064198919762,13669844703843054661,1962338762843091891,5905729499843050043,13000497209559800660,7707159638310218580,6103621406698026565,12878230317692073067,1027073032910413957,3110680208598567771,16094469974179654491,17658433111857167507,4464111445794446160,5833657906829286314,17489926740096271972,11797375728838502973,810069262080123871,15828531957201112666,11332230695846297387,13059043586326877531,4275522801052699101,4923649307392193851,68047957]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_27 : List (List Nat) := [[w106,w4,w6,w76,w15,w131],[w282,w4,w6,w76,w5,w131],[w4,w6,w76,w5,w72,w131],[w102,w4,w6,w76,w5,w131],[w4,w198,w6,w76,w5,w131],[w4,w6,w76,w5,w105,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_27 : LevelN true s17_T 7 s17_d_7_27 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 474 [5063808289489542982,13149198874229570374,12990271063959450717,17346334406422544612,5833634910459144509,3311936769876513013,4466888991607314085,6129213429452049258,17757048897688089871,4464891667949111357,15806989577175652026,2158828082010086213,17704692331830810060,13022076801294636093,5428486110956571460,1039006868595627188,3110680946382229291,17825194124611169115,18416308886863066413,6302116171598232125,6614167106830536299,13516950983407025589,6574677910026296249,2161182169596926905,13527570505522686778,12961196166405143481,16211186104786435575,1511718395341311897,15203224213177218015,16212166495805461471,15798049909537568335,5457038484105408299,16209784829719789071,4808132728682701049,14114047543780291551,6609977199719404272,3744095219559972336,5493820696608097247,14114012151382400909,13383453494878270901,11077616325608257947,16514132192331012539,16094663352404923103,17706117299636664003,6043561927748983869,818264237281918458,12411349758340959067,6574702452142968329,813495611677158187,16071987580563837663,3620314524033093618,16068914804701392960,6560437381234560451,7417992550884171787,16099029435728125698,13241672985388627891,11194292758112378633,11239926912772034345,16135161189367833311,4463631126609526787,18285249944753401869,9502326193628646717,2107120295643979306,12856442123636102111,2252345454730701604,16518625428043021812,72968238846943]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_28 : List (List Nat) := [[w73,w4,w6,w76,w5,w131],[w117,w4,w6,w76,w5,w131],[w4,w6,w76,w5,w131,w156],[w286,w4,w6,w76,w5,w131],[w106,w4,w6,w76,w131],[w4,w129,w6,w5,w15,w131],[w101,w106,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_28 : LevelN true s17_T 7 s17_d_7_28 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 452 [17501147445541597408,4641808996154912833,26740401431723504,10105498983202757646,17393710023990702816,4467856562917780781,2165197739678815199,4465833461521563871,13339870170020072621,16080431446619930098,15942177260799389907,17095084417127538652,17671546655855334367,6557840133480242955,11258424791464664875,17345510472682422315,4463263750490629677,15266921318683115552,10517508089048072712,15914595978310277899,2160550655377466335,5904425672362625954,17818669906216112628,7124546227353892397,15266933623764334967,5905421011030719985,17798424430774812084,5905595558491841853,16419855194781775535,18281552680987606597,5466045339728637501,18280309574486128311,6592775017218137661,10249612603059364575,16420112412880528351,4465842277267334154,2734456512677088075,13092723560317837099,16101664021292555586,16081577970068911202,17615629643603622611,15800285414805474896,16419917279188070628,5684632636209643004,7732951816829133791,14105058747483219124,15801657606149979635,18357762639087231711,12983382927556427069,16420083854879879405,4895933146695683510,4908239531142140377,4734588212002812957,8882422600500028443,12746430796778126836,16463888396033766471,11100803125878078961,1030906359022900191,13014528597647537119,17598681623901967432,4268930399319964438,13334669988054582196,280593434509816899]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_29 : List (List Nat) := [[w379,w106,w4,w6,w5,w15,w131],[w4,w6,w430,w5,w15,w131],[w380,w106,w4,w6,w5,w15,w131],[w4,w328,w6,w5,w15,w131],[w286,w106,w4,w6,w5,w15,w131],[w4,w6,w5,w391,w15,w131],[w4,w240,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_29 : LevelN true s17_T 7 s17_d_7_29 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 384 [4557065527202224961,17659040698231544081,13262891236227159376,4878606364884351811,16419952804613907515,10019976505533873742,12746370302936498971,13236556169660285409,1955045687124145329,5412054746455022443,2009866690871630619,1446861899642567076,12976061585377613115,4877649240705089969,12158098656886481924,16077362394403632095,2160497326379891616,12820075019092575455,12011358022962662311,13424007533748419179,4677625836401752996,1818204370914465214,4878595648971731935,6069519364179342623,7222441448388773189,13289888597865219291,5400905881479341810,7124489394099799179,12805040077637829967,4922808086467776341,6072176639128992597,13000587778172671045,3266593268836944708,6796732477635833221,5887791194019067181,5428163283871180059,13077141280190345445,16103600499396621655,4464845000987768595,3348198629762529]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_30 : List (List Nat) := [[w302,w282,w4,w6,w5,w15,w131],[w404,w282,w4,w6,w5,w15,w131],[w4,w6,w422,w5,w15,w131],[w417,w282,w4,w6,w5,w15,w131],[w4,w405,w6,w5,w15,w131],[w286,w282,w4,w6,w5,w15,w131],[w4,w6,w154,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_30 : LevelN true s17_T 7 s17_d_7_30 := levelStep_fast (nl := 813) (nx := s17_x_6) (decHints s17_P 315 [13205744956411841368,13059100094408929107,6580805989630819155,4707811007466377957,16517888083653054836,6030933773539517713,12745671498865501531,16262750265485963704,14933357684984781653,1980191971546450715,1980206676714396523,4268837930906884971,4910427874766691301,13048400724341429527,5840697804591092145,4466035512240198581,16086384942579759839,741867656265488242,12086108506024552378,11937449327395781227,4263647386433553678,7707131506016199192,6061374186336793915,1005117847266219054,10040316954712313619,15296992186326793717,1970921152161201753,15816177709678179749,8886926655612091221,6473162875197936821,3998528479]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := ((((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ ((s17_d_7_3 ++ s17_d_7_4) ++ (s17_d_7_5 ++ s17_d_7_6))) ++ (((s17_d_7_7 ++ s17_d_7_8) ++ (s17_d_7_9 ++ s17_d_7_10)) ++ ((s17_d_7_11 ++ s17_d_7_12) ++ (s17_d_7_13 ++ s17_d_7_14)))) ++ ((((s17_d_7_15 ++ s17_d_7_16) ++ (s17_d_7_17 ++ s17_d_7_18)) ++ ((s17_d_7_19 ++ s17_d_7_20) ++ (s17_d_7_21 ++ s17_d_7_22))) ++ (((s17_d_7_23 ++ s17_d_7_24) ++ (s17_d_7_25 ++ s17_d_7_26)) ++ ((s17_d_7_27 ++ s17_d_7_28) ++ (s17_d_7_29 ++ s17_d_7_30)))))
set_option maxRecDepth 16384 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 (LevelN_append s17_l_7_1 s17_l_7_2)) (LevelN_append (LevelN_append s17_l_7_3 s17_l_7_4) (LevelN_append s17_l_7_5 s17_l_7_6))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_7 s17_l_7_8) (LevelN_append s17_l_7_9 s17_l_7_10)) (LevelN_append (LevelN_append s17_l_7_11 s17_l_7_12) (LevelN_append s17_l_7_13 s17_l_7_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_15 s17_l_7_16) (LevelN_append s17_l_7_17 s17_l_7_18)) (LevelN_append (LevelN_append s17_l_7_19 s17_l_7_20) (LevelN_append s17_l_7_21 s17_l_7_22))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_23 s17_l_7_24) (LevelN_append s17_l_7_25 s17_l_7_26)) (LevelN_append (LevelN_append s17_l_7_27 s17_l_7_28) (LevelN_append s17_l_7_29 s17_l_7_30)))))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 205 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w4,w6,w8,w5,w15,w131],[w40,w4,w6,w5,w15,w131],[w45,w4,w6,w5,w15,w131],[w54,w4,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w108],[w4,w6,w5,w15,w108],[w208,w4,w6,w5,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 205) (nx := s17_x_7) (decHints s17_P 372 [10070603714090974859,12833888649120460782,8428837563115093457,4551519759877557019,13679454187969491387,8870819120228266423,14833388564910439487,17920549638082716666,5450674980152839105,17540296464221737968,8868554834661849780,10055119497995423371,12617426143416027774,3386990798916568825,9155337680949801240,11816407474888049663,17505737267141661945,11598299108616878506,13238864305770264955,10029036481840607976,3335793535457406798,18392698666960482527,17632923018440359840,6916861584970510084,8037323590974488528,12630624085289669879,10046180535292480394,3397386886521560939,3344920441516686211,8006990650790579851,17973635676448020696,7563426272579378945,7749924170185514603,4896231637704936222,13598495167111437947,8866461490340648444,8897865046696247054,18163544723967054303,18307659387504812018,8069266436037054251,8906140652919045307,18261898352096210811,16103740932210019300,2440812588279772961,13813436855409360825,3354043693105919926,14685026851637147951,2159018607238378431,17795058540909551602,13096410305561148303,18426532712647171580,11419874642605347613,17446700839918870155,17676440504597721885,17446782220959208221,569884500]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w4,w52,w6,w5,w15,w131],[w297,w4,w6,w5,w15,w131],[w4,w46,w6,w5,w15,w131],[w118,w4,w6,w5,w15,w131],[w4,w6,w5,w15,w131,w173],[w120,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 205) (nx := s17_x_7) (decHints s17_P 408 [12741318722155575482,2183015320533352360,16102886029531946765,17430261181189249825,12013949333385399179,16075522573919706987,4488816797719439169,11648914340058212543,12804204306342864049,16481117054543548168,7722619887525006321,14695380943157488411,5404796399357812507,6860546984549343022,17634743601960532981,121627021476252555,13411859501149997851,11685333579149180712,12029429525280456975,1039138672404921967,15632640427293941242,18056603794392170347,8355275388609868197,17298861346341460506,10320193923757208861,17415673440000733630,18356473186794390557,17848247696405275933,13713988613682880504,4014871527237093873,3345035376949664539,2160816763829172591,17776197843942498259,12781742527936883571,9213463368711141041,1953174546102533570,12925087054780960561,17417866234608482231,1274877263942982642,12740435384938377499,14263510658570908391,13020383500621559823,12934076341698004465,17849936519598552753,15235575075063773708,5406643781391333555,5329124363387995322,17325874818955504491,1367540732486197097,4417254850124044861,1043587296562492511,16695232906810493450,2158193849275190512,9939980596706332743,62198189691]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := [[w4,w6,w76,w5,w15,w131],[w4,w6,w76,w5,w131],[w65,w4,w6,w5,w131],[w106,w4,w6,w5,w15,w131],[w282,w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelN true s17_T 8 s17_d_8_2 := levelStep_fast (nl := 205) (nx := s17_x_7) (decHints s17_P 263 [16108174766543486907,8205430683634366321,13526192384979479289,13544286226108445414,17600594340515799003,8205513569881677660,17776240701418194942,7358316305514916827,12818571326796296671,5735886969487882173,16480560765866589620,11461216691846610163,13001817168377460410,17502320346586947067,15833452260746058598,12114112908893157055,8205477147308242303,14419960534511435188,5469654672203431071,2242347636143906411,1089390773316584689,8934876755652491007,17362449437738081867,10511234355309649483,5206688509497500912,9171685340060226015,7729390464733263031,17424678461368612111,5832673772694347235,16697534853964559631,5833585888016327856,5425566008497123967,5439009470717753295,14969109239578917678,6512091940206752508,18360982852748574159,17675394109408270621,5705249749929290013,12709049971866989273,1043553211702030822,8871645997967203007,12819410468865010462,48674742]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := (s17_d_8_0 ++ (s17_d_8_1 ++ s17_d_8_2))
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append s17_l_8_0 (LevelN_append s17_l_8_1 s17_l_8_2))
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 18 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w4,w6,w5,w15,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 18) (nx := s17_x_8) (decHints s17_P 44 [5425583983049842571,5727334038968512815,5436683950263870455,13235915940794675019,13708821990305940471,12699952467129202356,459896436660]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 18226291993552672848
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,4,20),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,10,[5,1,2,4,0],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,10,[5,1,2,4,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,11,12,15,22,27,30,42,43,52,53,55,58,60,61],[0,3,5,7,9,10,13,20,23,26,28,31,36,38,39,44])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,64,2048,4096,32768,4194304,134217728,1073741824,4398046511104,8796093022208,4503599627370496,9007199254740992,36028797018963968,288230376151711744,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,8,32,128,512,1024,8192,1048576,8388608,67108864,268435456,2147483648,68719476736,274877906944,549755813888,17592186044416]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w15,w131,w431]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [241632]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18226291993552672848
def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133856__k13

theorem PEqualNP.Outside.V_meta_133856__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291993552672848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291993552672848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133856__k13.upper, PEqualNP.Outside.V_meta_133856__k13.lower⟩
