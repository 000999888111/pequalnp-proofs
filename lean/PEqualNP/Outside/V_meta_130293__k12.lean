import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130293__k12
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
def w0 : Nat := 18446744069414584320
def w1 : Nat := 18446462603027742720
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18422818335611355050
def w7 : Nat := 3689348813882916864
def w8 : Nat := 18446744072277895850
def w9 : Nat := 17361641479790960800
def w10 : Nat := 281105609588650
def w11 : Nat := 18085043208171727530
def w12 : Nat := 17361641477096079360
def w13 : Nat := 18446727516610621680
def w14 : Nat := 1085102592318504960
def w15 : Nat := 3689348814455579170
def w16 : Nat := 18446744073456906480
def w17 : Nat := 18446650250148948650
def w18 : Nat := 5787213827046133840
def w19 : Nat := 1085102592486935050
def w20 : Nat := 18446727516610560000
def w21 : Nat := 6124988953138320640
def w22 : Nat := 18422537230001766400
def w23 : Nat := 18446744073709486080
def w24 : Nat := 4042322160
def w25 : Nat := 4289396650
def w26 : Nat := 14757395255531667456
def w27 : Nat := 6148914689804861440
def w28 : Nat := 18442521884617670400
def w29 : Nat := 18446727516610601120
def w30 : Nat := 281470681743360
def w31 : Nat := 264913582878960
def w32 : Nat := 18085043209519168250
def w33 : Nat := 3689348814741897216
def w34 : Nat := 3689348814691381296
def w35 : Nat := 1083695196212432650
def w36 : Nat := 14757395259776105724
def w37 : Nat := 18445336677345591210
def w38 : Nat := 1085102596360827120
def w39 : Nat := 12731870419232006304
def w40 : Nat := 71777214294589440
def w41 : Nat := 18422818331321958400
def w42 : Nat := 1085086039514480640
def w43 : Nat := 14757395257822316680
def w44 : Nat := 18229723555195321596
def w45 : Nat := 18374967890207113200
def w46 : Nat := 1083695200249511850
def w47 : Nat := 723401731075648170
def w48 : Nat := 18374686483949813760
def w49 : Nat := 13527612320434006698
def w50 : Nat := 1083695197554630410
def w51 : Nat := 18422818335611289600
def w52 : Nat := 18446744070762025040
def w53 : Nat := 1347440720
def w54 : Nat := 281470681787050
def w55 : Nat := 6148914691152302160
def w56 : Nat := 12659530246579202730
def w57 : Nat := 57421771435671756
def w58 : Nat := 17339123139398922400
def w59 : Nat := 18446744073709529770
def w60 : Nat := 4294945450
def w61 : Nat := 18446738553244920490
def w62 : Nat := 6148914691236495360
def w63 : Nat := 280375465148160
def w64 : Nat := 868082074056920076
def w65 : Nat := 17361553176610775200
def w66 : Nat := 17361658038237327600
def w67 : Nat := 18422553765625859850
def w68 : Nat := 18442521884628156320
def w69 : Nat := 14757395259825520622
def w70 : Nat := 12297923206033615530
def w71 : Nat := 3472328295419215872
def w72 : Nat := 18446727512315658240
def w73 : Nat := 18446744069414646000
def w74 : Nat := 17361641481138380960
def w75 : Nat := 1085086036819640320
def w76 : Nat := 6148909172203540560
def w77 : Nat := 1085097073538173450
def w78 : Nat := 18446518897164091392
def w79 : Nat := 12297917687000660730
def w80 : Nat := 13889313185719185648
def w81 : Nat := 71776119077928960
def w82 : Nat := 18446744073625336570
def w83 : Nat := 13455272147612773034
def w84 : Nat := 17723342345244569840
def w85 : Nat := 6147507294872556800
def w86 : Nat := 18085043205308416000
def w87 : Nat := 361700864106168320
def w88 : Nat := 18446650245854003200
def w89 : Nat := 217020518463700992
def w90 : Nat := 4294963440
def w91 : Nat := 281470681805040
def w92 : Nat := 18446462603027804400
def w93 : Nat := 17361641481138339840
def w94 : Nat := 1085102592571146240
def w95 : Nat := 14699973487531969536
def w96 : Nat := 14757382013288497344
def w97 : Nat := 14738254669346963370
def w98 : Nat := 18446656872988516512
def w99 : Nat := 3689348814741905954
def w100 : Nat := 18446550907555369040
def w101 : Nat := 17361376567555584240
def w102 : Nat := 17578661999602102512
def w103 : Nat := 3472328296227680304
def w104 : Nat := 13889313184910721216
def w105 : Nat := 12316969972951591662
def w106 : Nat := 57646071807790284
def w107 : Nat := 18446742978492890880
def w108 : Nat := 3689348814725067314
def w109 : Nat := 3689348814152405008
def w110 : Nat := 14757395259826630382
def w111 : Nat := 1085102592571148810
def w112 : Nat := 6148914691236515920
def w113 : Nat := 12297917687000640170
def w114 : Nat := 3689348813882929200
def w115 : Nat := 12321755120571230890
def w116 : Nat := 18446744009268330240
def w117 : Nat := 4210752250
def w118 : Nat := 18446479155831767040
def w119 : Nat := 12297829383820475130
def w120 : Nat := 11574427655439708400
def w121 : Nat := 11574427654092267680
def w122 : Nat := 18446475848706886668
def w123 : Nat := 13245679143948
def w124 : Nat := 225176545447116
def w125 : Nat := 18445320141721477280
def w126 : Nat := 5714873652877459456
def w127 : Nat := 1085097077580475050
def w128 : Nat := 17361658016762494970
def w129 : Nat := 3684563666264391680
def w130 : Nat := 3472331603352498994
def w131 : Nat := 88304527626320
def w132 : Nat := 18446550907555348480
def w133 : Nat := 14757395259237129436
def w134 : Nat := 795741901202000394
def w135 : Nat := 18446515585744306176
def w136 : Nat := 14757395259826633980
def w137 : Nat := 3472331607647465520
def w138 : Nat := 71777214294589610
def w139 : Nat := 6124989296735704400
def w140 : Nat := 1080880407521591040
def w141 : Nat := 1085086039514542320
def w142 : Nat := 275951648832250
def w143 : Nat := 5787213825698693120
def w144 : Nat := 12659530243715891200
def w145 : Nat := 56294136348672
def w146 : Nat := 18446744073709547760
def w147 : Nat := 61680
def w148 : Nat := 18446479160126668800
def w149 : Nat := 93823560581120
def w150 : Nat := 18446556426588323840
def w151 : Nat := 9838263505978427528
def w152 : Nat := 723401728380766730
def w153 : Nat := 67555025218437360
def w154 : Nat := 6124895494649937920
def w155 : Nat := 93458488382720
def w156 : Nat := 18442505391958978800
def w157 : Nat := 14757170082422194176
def w158 : Nat := 18229723554925833452
def w159 : Nat := 14757395255536123972
def w160 : Nat := 17361658016762491120
def w161 : Nat := 18445055228138618880
def w162 : Nat := 18445336677334449920
def w163 : Nat := 18422801799987261600
def w164 : Nat := 17363048873454469120
def w165 : Nat := 16535624093450
def w166 : Nat := 18446744069414649770
def w167 : Nat := 18446462963805061120
def w168 : Nat := 23925738098196480
def w169 : Nat := 281105609523200
def w170 : Nat := 360293469173863680
def w171 : Nat := 18446738554676574970
def w172 : Nat := 14757395259809791742
def w173 : Nat := 16557098926080
def w174 : Nat := 264913582817280
def w175 : Nat := 1229782937960972288
def w176 : Nat := 17216961135462248174
def w177 : Nat := 17294086455919964160
def w178 : Nat := 9857404096456984780
def w179 : Nat := 18229710309516177648
def w180 : Nat := 18432387754677305088
def w181 : Nat := 3675217672255110912
def w182 : Nat := 17365863605790044400
def w183 : Nat := 12321754755499010730
def w184 : Nat := 278159262022908
def w185 : Nat := 6076574518398440532
def w186 : Nat := 18446518678120772352
def w187 : Nat := 18374910784321932288
def w188 : Nat := 3674993371882992384
def w189 : Nat := 18446687779573189836
def w190 : Nat := 71776995251257548
def w191 : Nat := 3689067338900635562
def w192 : Nat := 17361658015415074730
def w193 : Nat := 18445336674403635280
def w194 : Nat := 17361570837516296352
def w195 : Nat := 14757395259573989616
def w196 : Nat := 17363048876149350560
def w197 : Nat := 16535624113930
def w198 : Nat := 18427322003958202282
def w199 : Nat := 5714786453756510208
def w200 : Nat := 18445320141721436160
def w201 : Nat := 17361658012720234410
def w202 : Nat := 3689067335419703344
def w203 : Nat := 12731870419501490336
def w204 : Nat := 12658122851646898090
def w205 : Nat := 3689067335469118242
def w206 : Nat := 4294922320
def w207 : Nat := 18446744069414604880
def w208 : Nat := 8319119875789312080
def w209 : Nat := 4629771061906395216
def w210 : Nat := 5787406993200271440
def w211 : Nat := 18446669014861064874
def w212 : Nat := 14757320200978148010
def w213 : Nat := 18446744073456885920
def w214 : Nat := 18446650249896304800
def w215 : Nat := 17361553176863419050
def w216 : Nat := 18446727515178967200
def w217 : Nat := 1431654480
def w218 : Nat := 3684563667122271010
def w219 : Nat := 206411833322154
def w220 : Nat := 5859553999867367504
def w221 : Nat := 12370169555294268074
def w222 : Nat := 12297848147185150634
def w223 : Nat := 1083695195960115200
def w224 : Nat := 18446744069666901770
def w225 : Nat := 18446744070846238800
def w226 : Nat := 3689348814741909552
def w227 : Nat := 12297834901506009770
def w228 : Nat := 6148914689804882000
def w229 : Nat := 14757395258967653628
def w230 : Nat := 18446655767750290090
def w231 : Nat := 16535624155050
def w232 : Nat := 14757395258765525184
def w233 : Nat := 18422818335359037600
def w234 : Nat := 4919131753258701908
def w235 : Nat := 18422818331574275850
def w236 : Nat := 6148820867675934800
def w237 : Nat := 17339123139651239850
def w238 : Nat := 18445336677098516720
def w239 : Nat := 17361376911152967920
def w240 : Nat := 3689348813882929954
def w241 : Nat := 17361641477096140960
def w242 : Nat := 1085102592318508810
def w243 : Nat := 14757395258967654382
def w244 : Nat := 18422537230001831850
def w245 : Nat := 13527612320720333482
def w246 : Nat := 18085043209519147690
def w247 : Nat := 12659530246663416490
def w248 : Nat := 5787219346079109200
def w249 : Nat := 1080880404837195520
def w250 : Nat := 11040929262250
def w251 : Nat := 18446738554676554410
def w252 : Nat := 275951648811690
def w253 : Nat := 264569985495200
def w254 : Nat := 18422818679208738810
def w255 : Nat := 17361376911152906320
def w256 : Nat := 65450
def w257 : Nat := 18446743708620619520
def w258 : Nat := 71776338121261056
def w259 : Nat := 6148909172203520000
def w260 : Nat := 17506321826814554866
def w261 : Nat := 12731870419501494448
def w262 : Nat := 17072280789786094828
def w263 : Nat := 3038287259199220266
def w264 : Nat := 12153149036796881064
def w265 : Nat := 3617008641903833650
def w266 : Nat := 2459565876494606882
def w267 : Nat := 18388250265551646768
def w268 : Nat := 3526372316402430192
def w269 : Nat := 12320347724212513530
def w270 : Nat := 18374699729628957708
def w271 : Nat := 9857478863247690956
def w272 : Nat := 17721929451411927280
def w273 : Nat := 18086439546337095920
def w274 : Nat := 6144129251559101696
def w275 : Nat := 6124989245196096836
def w276 : Nat := 57434965575208140
def w277 : Nat := 12321755099096394490
def w278 : Nat := 3390945400458252
def w279 : Nat := 14754004313567183040
def w280 : Nat := 72056494543077120
def w281 : Nat := 13892690884632035520
def w282 : Nat := 4899991162510656512
def w283 : Nat := 18446556061516125440
def w284 : Nat := 12321567108377804800
def w285 : Nat := 18374967735588290508
def w286 : Nat := 18374742559042843392
def w287 : Nat := 18374950366740541440
def w288 : Nat := 71777149870080240
def w289 : Nat := 6148914326164296960
def w290 : Nat := 14757394382794312704
def w291 : Nat := 14757170958595522764
def w292 : Nat := 14699974363705298124
def w293 : Nat := 18446463685359501564
def w294 : Nat := 18375530908880142336
def w295 : Nat := 70932776479359228
def w296 : Nat := 18229445395933298688
def w297 : Nat := 18389322083230547712
def w298 : Nat := 18422724877122972330
def w299 : Nat := 18432332555757604044
def w300 : Nat := 18432388630850633676
def w301 : Nat := 3689292520605548544
def w302 : Nat := 18446727538079867040
def w303 : Nat := 3689348815230357584
def w304 : Nat := 14757395256879108176
def w305 : Nat := 1083678661930516480
def w306 : Nat := 18422801799987241120
def w307 : Nat := 17339139673680838570
def w308 : Nat := 5695451584726195978
def w309 : Nat := 18446727538079825920
def w310 : Nat := 18446650613789534890
def w311 : Nat := 17269879238818463658
def w312 : Nat := 14757395256609620032
def w313 : Nat := 18446744073423220462
def w314 : Nat := 18446744072850558156
def w315 : Nat := 14954993708538986410
def w316 : Nat := 18422593451123671040
def w317 : Nat := 18446727173013176320
def w318 : Nat := 3689348814690332704
def w319 : Nat := 14757395259775057132
def w320 : Nat := 3689348813933380354
def w321 : Nat := 14757395259018104782
def w322 : Nat := 18446727538085396480
def w323 : Nat := 16539913486250
def w324 : Nat := 18422818335611351200
def w325 : Nat := 18422553765625921450
def w326 : Nat := 18422818335611293450
def w327 : Nat := 1083678664625356800
def w328 : Nat := 18422801799987200000
def w329 : Nat := 18422553765625856000
def w330 : Nat := 18446727516610560080
def w331 : Nat := 1085098177344768522
def w332 : Nat := 71776338121261090
def w333 : Nat := 1085102593834375770
def w334 : Nat := 71776183502438410
def w335 : Nat := 11936128519545876720
def w336 : Nat := 18424507211240767392
def w337 : Nat := 5692636792008761088
def w338 : Nat := 4972049856345429248
def w339 : Nat := 6129492621485167872
def w340 : Nat := 14106333704182886640
def w341 : Nat := 14974415778037690608
def w342 : Nat := 217020522506023152
def w343 : Nat := 6148910276010135632
def w344 : Nat := 12321754828513454762
def w345 : Nat := 1085102596613468400
def w346 : Nat := 1085097073453959690
def w347 : Nat := 18446744052229144490
def w348 : Nat := 23925738098196560
def w349 : Nat := 18422818679208738730
def w350 : Nat := 1085102592318566640
def w351 : Nat := 14756269341876472968
def w352 : Nat := 17361641481133158560
def w353 : Nat := 281449206972330
def w354 : Nat := 18374967933156786090
def w355 : Nat := 71776338121261104
def w356 : Nat := 18374967735588290556
def w357 : Nat := 14757395255733783564
def w358 : Nat := 795741901218843146
def w359 : Nat := 18157383382340401914
def w360 : Nat := 14468034568457485050
def w361 : Nat := 18446738550381608960
def w362 : Nat := 4294966010
def w363 : Nat := 18374967933156786170
def w364 : Nat := 18446744069414648570
def w365 : Nat := 18446468117765816320
def w366 : Nat := 18085043209519104000
def w367 : Nat := 18084767257870400250
def w368 : Nat := 18446550903260446720
def w369 : Nat := 18446655764886978560
def w370 : Nat := 12659530246663372800
def w371 : Nat := 18446727173013237920
def w372 : Nat := 17339123135361843200
def w373 : Nat := 18446744073451663520
def w374 : Nat := 4037079200
def w375 : Nat := 1107620934052741120
def w376 : Nat := 18446479138651836170
def w377 : Nat := 252317450
def w378 : Nat := 22518345776558320
def w379 : Nat := 18446743708637265920
def w380 : Nat := 17361641481390718970
def w381 : Nat := 17361641477101322320
def w382 : Nat := 18446462603027808170
def w383 : Nat := 1085190896846110720
def w384 : Nat := 18446744069667228170
def w385 : Nat := 17361646996129054720
def w386 : Nat := 18446650246106647050
def w387 : Nat := 17578661999635788530
def w388 : Nat := 13889313185180209360
def w389 : Nat := 18446518897164100130
def w390 : Nat := 18446744072277916410
def w391 : Nat := 18446479158695037450
def w392 : Nat := 18446479160126671370
def w393 : Nat := 18397485201149198080
def w394 : Nat := 71776484150149120
def w395 : Nat := 6148909170771886080
def w396 : Nat := 12297818345838735600
def w397 : Nat := 6149091298860134640
def w398 : Nat := 6148826385277255680
def w399 : Nat := 17433981653959635184
def w400 : Nat := 16204198715998662896
def w401 : Nat := 18446481367739858944
def w402 : Nat := 18388477864455503616
def w403 : Nat := 18446730828030406896
def w404 : Nat := 268225002664176
def w405 : Nat := 18446465914447527936
def w406 : Nat := 16927600444379429626
def w407 : Nat := 18446674533894058224
def w408 : Nat := 211930866315504
def w409 : Nat := 6148839632388030464
def w410 : Nat := 17361429550272086016
def w411 : Nat := 1085089346892005376
def w412 : Nat := 17361644792558186736
def w413 : Nat := 17361588498421838064
def w414 : Nat := 14757382014147490032
def w415 : Nat := 3689560744749232368
def w416 : Nat := 3689348817925239024
def w417 : Nat := 12297834898642698240
def w418 : Nat := 12297829383904688890
def w419 : Nat := 12297917684137328640
def w420 : Nat := 2863332090
def w421 : Nat := 12297829382473054970
def w422 : Nat := 1085367505901383920
def w423 : Nat := 13527612320703494842
def w424 : Nat := 18446518897164103728
def w425 : Nat := 12297923206033636090
def w426 : Nat := 225176545459452
def w427 : Nat := 71776183502438400
def w428 : Nat := 6148826386708889600
def w429 : Nat := 17578661999652630768
def w430 : Nat := 13889313184910733552
def w431 : Nat := 18084954904991562490

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1080317444951510782
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s1_QM : List Nat := [1,256,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12321004141244383228
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,8,18,19,20,21,25],[0,17,24])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,16,256,262144,524288,1048576,2097152,33554432]
def s2_QM : List Nat := [1,131072,16777216]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 8 3 8 2396745 16777215 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 1736164148113840152
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,2,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s3_d_2 : List (List Nat) := [[w151,w176,w2],[w3,w4,w260],[w3,w261,w4],[w3,w262,w2],[w263,w4,w2],[w264,w4,w2],[w265,w3,w2],[w152,w18,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 8 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w151,w3,w4,w2],[w3,w4,w176,w2],[w266,w3,w4,w2],[w121,w3,w4,w2],[w3,w4,w2,w32],[w152,w3,w4,w2],[w103,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 8) (nx := s3_x_2) (decHints s3_P 10 [581519483136]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 7 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 7) (nx := s3_x_3) (decHints s3_P 12 [451118976617130256]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 12609145457021333244
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s5_QM : List Nat := [1,2,256,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_3 : List (List Nat) := [[w21,w4,w2,w5],[w3,w2,w44,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 12317059986876202188
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,6,10,12,13,17,18,27,29],[0,1,4,5,8,9,16,26,28])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,64,1024,4096,8192,131072,262144,134217728,536870912]
def s6_QM : List Nat := [1,2,16,32,256,512,65536,67108864,268435456]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1504]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 628261734531467448
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,128,2048]
def s7_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,0,1,3]]
def s7_d_3 : List (List Nat) := [[w151,w4,w2,w5],[w153,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12465028069888666876
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,256,512,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12460524401540771052
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s9_QM : List Nat := [1,2,16,256,512,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12304021926451391168
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 16918593107414149834
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12304097792753725376
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (281470681808895,4,[3,1,2,0],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(93823560602965,3,[1,3,2],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(17361376567555522560,3,[0,1,3],false),(14757170082422194176,3,[0,2,3],false),(4919131752989213764,3,[2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(281470681808895,4,[3,1,2,0],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3)]),(1,[]),(0,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,8,10,11,13,14,22,25,31],[0,1,3,4,5,12,17,18,20,24,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,256,1024,2048,8192,16384,4194304,33554432,2147483648]
def s12_QM : List Nat := [1,2,8,16,32,4096,131072,262144,1048576,16777216,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 11 11 2047 10 11 2048 (ofL [36046397799139329,550024380480]) (ofL [1152921504606846975,1125899906842623]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,10,3,4,9,0,1,11,13,14,15,16,5,6,17,7],[18,8,19,20,12,21,22,23]]
def s12_d_3 : List (List Nat) := [[w3,w2,w5,w267]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w154,w21,w4,w2,w5],[w155,w21,w4,w2,w5],[w21,w104,w2,w5,w1],[w103,w21,w2,w5,w1],[w21,w4,w2,w48,w5],[w63,w21,w4,w2,w5],[w3,w104,w177,w5,w1],[w3,w104,w2,w48,w5],[w153,w103,w3,w5,w1],[w103,w3,w2,w48,w5],[w268,w3,w4,w5,w1],[w105,w4,w2,w5,w1],[w269,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 3 [1893]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 13 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w21,w4,w2,w5,w1],[w3,w104,w4,w2,w5,w1],[w3,w104,w2,w5,w1],[w103,w3,w2,w5,w1],[w3,w95,w4,w2,w5,w1],[w57,w3,w4,w2,w5,w1],[w3,w4,w177,w2,w5,w1],[w153,w3,w4,w2,w5,w1],[w3,w4,w2,w48,w5],[w63,w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 13) (nx := s12_x_4) (decHints s12_P 64 [1953209889065645824,13093287051286131384,13237041839605949218,915270040870925496,4819286302007917332,5165515346245]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 10 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 10) (nx := s12_x_5) (decHints s12_P 33 [3067569863202470624,4833307102690808331,6631488275]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 781386458359925464
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,512,2048]
def s13_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [45024]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12376080620017724352
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,8,9,11,13,15],[0,1,2,3,4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,128,256,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,4,8,16,32,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [36832]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12298392341016521388
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16927600315260922572
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,11,13,14,21],[0,5,10,12,18])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,2048,8192,16384,2097152]
def s16_QM : List Nat := [1,32,1024,4096,262144]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 5 5 32 1082401 33554431 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 12307488686614576064
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (361700864190383365,5,[1,4,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (281470681808895,4,[3,2,1,0],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(361700864190383365,5,[1,4,3],false),(93823560602965,3,[2,3,1],false),(4919131752989213764,3,[2,4,3],false),(14757395258967641292,5,[0,2,4,3],false),(6148914691236517205,6,[1,2,3,4],false),(868082074056920076,3,[0,4,3],false),(1085102592571150095,6,[0,1,4,3],false),(1085086035472220160,3,[0,1,3],false),(17361641481138401520,4,[0,1,3,4],false),(5787213827046133840,3,[1,3,4],false),(281470681808895,4,[3,2,1,0],false),(17361376567555522560,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(1,[]),(2,[]),(3,[(3,0,3)]),(0,[]),(4,[(2,2,3)]),(4,[(1,2,3)]),(0,[(1,0,1)]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(1,1,2)]),(9,[]),(0,[(2,0,2)]),(3,[]),(4,[]),(10,[]),(11,[]),(4,[(2,0,3),(1,4,2)]),(4,[(2,0,3),(3,4,2)]),(0,[(0,0,1)]),(6,[(2,2,3)]),(6,[(0,2,3),(3,4,1)]),(0,[(2,1,2)]),(4,[(0,0,2)]),(6,[(0,1,3)]),(4,[(2,0,2)]),(6,[(2,1,3)]),(4,[(2,0,3)]),(6,[(0,2,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,7,8,9,11,12,13,14,18,19,22,25,27,29,31],[0,1,2,3,5,10,17,20,24,28,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,256,512,2048,4096,8192,16384,262144,524288,4194304,33554432,134217728,536870912,2147483648]
def s17_QM : List Nat := [1,2,4,8,32,1024,131072,1048576,16777216,268435456,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 31 31 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[17,4,15,9,10,16,11,1,8,3,18,12,13,52,38,31],[39,51,37,40,41,44,45,48,27,34,35,42,43,46,6,49],[50,53,56,57,21,61,0,2,32,33,5,36,47,14,54,55],[60,64,66,67,25,29,58,59,22,62,63,23,65,28,68,30],[74,78,7,19,20,24,26,69,70,71,72,73,75,76,77,79],[80,81]]
def s17_d_3 : List (List Nat) := [[w3,w4,w270,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w64,w21,w178,w5,w1],[w21,w271,w2,w5,w1],[w21,w4,w272,w5,w1],[w154,w21,w4,w5,w13],[w155,w21,w4,w5,w13],[w21,w4,w273,w5,w1],[w21,w4,w5,w1,w122],[w123,w21,w4,w5,w1],[w57,w64,w21,w5,w1],[w21,w4,w179,w5,w1],[w21,w4,w2,w180,w1],[w181,w21,w4,w2,w1],[w21,w96,w4,w5,w1],[w21,w4,w48,w5,w13],[w63,w21,w4,w5,w13],[w106,w21,w2,w5,w1],[w21,w4,w5,w156,w1],[w21,w4,w182,w5,w1],[w57,w3,w5,w1,w122],[w81,w3,w4,w5,w122],[w123,w57,w3,w5,w1],[w123,w3,w4,w48,w5],[w57,w64,w105,w5,w1],[w106,w64,w3,w5,w1],[w64,w183,w4,w5,w1],[w3,w95,w96,w5,w1],[w105,w4,w5,w1,w13],[w274,w4,w2,w5,w1],[w275,w4,w2,w5,w1],[w3,w96,w4,w48,w5],[w63,w3,w96,w4,w5],[w276,w3,w5,w1,w13],[w277,w4,w5,w1,w13],[w278,w106,w3,w5,w1],[w3,w279,w4,w5,w1],[w280,w3,w4,w2,w5],[w3,w281,w4,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 5 [20212139964]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 37 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w282,w21,w4,w2,w5,w1],[w21,w178,w4,w2,w5,w1],[w154,w21,w4,w2,w5,w1],[w21,w4,w2,w5,w1,w283],[w155,w21,w4,w2,w5,w1],[w21,w284,w4,w2,w5,w1],[w64,w21,w4,w5,w1],[w21,w95,w4,w2,w5,w1],[w57,w21,w4,w2,w5,w1],[w21,w157,w4,w2,w5,w1],[w124,w21,w4,w2,w5,w1],[w21,w4,w5,w1,w13],[w21,w4,w2,w48,w5,w1],[w21,w4,w2,w5,w1,w107],[w63,w21,w4,w2,w5,w1],[w81,w21,w4,w2,w5,w1],[w3,w4,w5,w1,w122],[w123,w3,w4,w5,w1],[w57,w64,w3,w5,w1],[w64,w3,w4,w48,w5,w1],[w81,w64,w3,w4,w5,w1],[w57,w3,w95,w2,w5,w1],[w3,w95,w4,w5,w1,w13],[w57,w105,w4,w2,w5,w1],[w105,w4,w2,w5,w1],[w124,w57,w3,w2,w5,w1],[w57,w3,w4,w5,w1,w13],[w3,w4,w179,w5,w1],[w3,w4,w2,w5,w180,w1],[w181,w3,w4,w2,w5,w1],[w63,w3,w157,w4,w2,w5],[w3,w4,w2,w5,w285,w1],[w3,w4,w2,w286,w5,w1],[w124,w3,w4,w2,w48,w5],[w3,w96,w4,w5,w1,w13],[w3,w96,w4,w5,w1],[w3,w4,w48,w5,w13],[w63,w3,w4,w5,w13],[w3,w4,w287,w5,w1,w13],[w288,w3,w4,w5,w1,w13],[w106,w3,w4,w2,w5,w1],[w106,w3,w2,w5,w1],[w3,w4,w5,w156,w1],[w3,w4,w2,w48,w5,w107],[w289,w4,w2,w5,w1],[w3,w290,w4,w2,w5,w1],[w3,w291,w4,w2,w5,w1],[w63,w81,w3,w4,w2,w5],[w183,w4,w2,w5,w1],[w3,w292,w4,w2,w5,w1],[w3,w4,w182,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 37) (nx := s17_x_4) (decHints s17_P 239 [13252963537699556300,10454184300152688863,4256123412249562203,1277803189667359505,2068220643602715337,14137793517535606543,1953219852794291813,9377293508021021451,4405284070869087432,10761005497453727080,13164093782150535369,6465483745691547825,17466029557975925437,14540364760441118864,15294426383609612737,4623891699883604677,12446748922402819536,4625756756739404868,200248559299202915,4996694540756832688,349608781637370954,231527469456406064,10]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 51 = s17_d_5.length := by decide +kernel
def s17_d_6 : List (List Nat) := [[w21,w4,w2,w5,w1],[w64,w3,w4,w5,w1],[w3,w95,w4,w2,w5,w1],[w57,w3,w4,w2,w5,w1],[w3,w157,w4,w2,w5,w1],[w124,w3,w4,w2,w5,w1],[w3,w4,w5,w1,w13],[w3,w4,w2,w48,w5,w1],[w3,w4,w2,w5,w1,w107],[w63,w3,w4,w2,w5,w1],[w81,w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 51) (nx := s17_x_5) (decHints s17_P 357 [17000056503586822475,10788719355297336827,2022416141155678603,9693491537285790635,2168402825446825350,15378572665474564578,2550781400217132377,12751592885390951426,2501008237438809045,13672279775092291171,8943624069749613093,2307966648668262284,2724903188140119555,2329677512537284670,3446640490276217652,2452141976318491346,7817704449530844226,7480776966967888907,1081725122596879542,2049233845316810348,17361623893533901839,1108733240126172418,1423868631747844,17599034165016439612,7161642754431230993,4994427407625880847,13818239940023230242,17583252578010581579,2451453550810648672,289128016253039903,6985611250902707312,0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 11 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 11) (nx := s17_x_6) (decHints s17_P 27 [17022975347740949221,4013801423035379378,668057942835]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 786453085251308266
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,2048]
def s18_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 110339874523447688
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,128,256]
def s19_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 8191 3 13 8192 67117057 549755813887 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [53216]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 16918030148870662856
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s20_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w3,w4,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 48392427327450280
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (1085102592571150095,6,[1,0,4,3],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (3689348814741910323,5,[0,2,4,3],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(868082074056920076,3,[0,3,4],false),(14355442858917939,3,[0,4,2],false),(361700864190383365,5,[1,3,4],false),(2459565876494606882,3,[2,4,3],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,6,[1,0,4,3],false),(3689348814741910323,5,[0,2,4,3],false),(71777214294589695,4,[0,4,1,2],false),(6148914691236517205,6,[1,3,2,4],false),(12297829382473034410,4,[1,2,4,3],false),(281470681808895,4,[0,1,3,2],false),(4222189076152335,3,[0,4,1],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,1),(3,3,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(6,[(2,2,3)]),(7,[]),(8,[]),(9,[]),(10,[]),(8,[(0,1,3)]),(11,[]),(5,[(1,2,3)]),(8,[(3,1,3)]),(5,[(2,2,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,5,10,11,13,14,15,16,17,21,23],[0,1,2,4,6,8,9,12,18,20,24,25,26,29,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,1024,2048,8192,16384,32768,65536,131072,2097152,8388608]
def s21_QM : List Nat := [1,2,4,16,64,256,512,4096,262144,1048576,16777216,33554432,67108864,536870912,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 20 20 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[7,0,11,6,12,3,1,5,14,13,4,21,22,20,10,23],[24,26,27,16,17,25,28,18,2,8,9,29,30,31,32,33],[15,34,35,19]]
def s21_d_4 : List (List Nat) := [[w184,w185,w4,w5,w1],[w3,w44,w5,w1,w186],[w3,w44,w187,w1],[w3,w4,w44,w5,w293],[w3,w4,w44,w5,w294]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 8 [58889494801]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 5 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w185,w4,w44,w5,w1],[w188,w3,w44,w5,w1],[w3,w44,w5,w1,w189],[w295,w3,w4,w44,w5,w1],[w3,w4,w296,w44,w5,w1],[w184,w3,w4,w44,w5,w1],[w3,w4,w44,w5,w1,w107],[w81,w3,w4,w44,w5,w1],[w3,w4,w2,w5,w1,w186],[w3,w4,w2,w187,w1],[w190,w3,w4,w2,w5,w1],[w190,w3,w4,w2,w1],[w3,w4,w2,w5,w297,w1],[w4,w2,w5,w298,w1],[w3,w2,w5,w299,w1],[w3,w4,w5,w156,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 5) (nx := s21_x_4) (decHints s21_P 76 [14542327520535525,12783013654889292043,18095100140475908369,809241726587961603,7184932325977428258,1585398325265]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 16 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w3,w4,w44,w5,w1],[w3,w4,w2,w5,w300,w1],[w188,w3,w4,w2,w5,w1],[w3,w4,w2,w5,w1,w189],[w301,w3,w4,w2,w5,w1],[w3,w4,w2,w48,w5,w1],[w3,w4,w2,w5,w1,w107],[w63,w3,w4,w2,w5,w1],[w81,w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 16) (nx := s21_x_5) (decHints s21_P 243 [805584902506592485,13212282262759938816,2513171957519136378,10702267954708545824,588759890302009929,669136457138438321,8319134231981719985,4612461294938493542,16152226186585474201,14502229352590606466,7359446969125725733,2461370522990815032,74791775742601256,11043433801520199473,16616912785832419588,9296724065889335473,8920446836435810096,560530668428]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 9 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 9) (nx := s21_x_6) (decHints s21_P 22 [1945748772964482532,13237973445068391600,11]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 12298135141194907840
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[6,15,16,23,25],[2,4,9,11,13,18,20,22,24])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,32768,65536,8388608,33554432]
def s22_QM : List Nat := [4,16,512,2048,8192,262144,1048576,4194304,16777216]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 511 5 9 512 68853957121 35184372088831 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [135136]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 18369895817297197802
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,6,12,18],[0,2,4,8,16,20,24])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,64,4096,262144]
def s23_QM : List Nat := [1,4,16,256,65536,1048576,16777216]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 4 7 128 2113665 268435455 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_4 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12297919688455421132
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,12,17,19,29],[0,4,8,18,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,4096,131072,524288,536870912]
def s24_QM : List Nat := [1,16,256,262144,268435456]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 5 5 32 1082401 33554431 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w3,w4,w2,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 14974412471159922848
def s25_R : List Nat := [0,1,2,3,4,5]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,33,35),(2,1,5),(3,16,24),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18446462603027742720,5,[1,0,3,5,2],false) := mkSlice (w := 16) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (219043332147,5,[0,2,5],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18374966859414961920,6,[1,4,0,2,5],false) := mkSlice (w := 8) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (6148914691236517205,7,[1,4,3,5,2],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (14355442858917939,6,[0,4,5,2],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1095216660735,6,[1,0,2,5],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (1085102592571150095,5,[4,5,1,0,3],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (71777214294589695,8,[1,0,4,5,2],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (3689348814741910323,8,[4,0,3,2,5],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (281470681808895,7,[1,0,2,3,5],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (14757395258967641292,5,[5,0,4,3,2],false) := mkSlice (w := 2) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (17361641481138401520,5,[1,0,3,4,5],false) := mkSlice (w := 4) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (56294136361779,6,[0,2,3,5],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(18446462603027742720,5,[1,0,3,5,2],false),(219043332147,5,[0,2,5],false),(18374966859414961920,6,[1,4,0,2,5],false),(6148914691236517205,7,[1,4,3,5,2],false),(14355442858917939,6,[0,4,5,2],false),(1095216660735,6,[1,0,2,5],false),(1085102592571150095,5,[4,5,1,0,3],false),(71777214294589695,8,[1,0,4,5,2],false),(3689348814741910323,8,[4,0,3,2,5],false),(281470681808895,7,[1,0,2,3,5],false),(14757395258967641292,5,[5,0,4,3,2],false),(17361641481138401520,5,[1,0,3,4,5],false),(56294136361779,6,[0,2,3,5],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,4),(1,1,2)]),(1,[(1,0,1),(0,0,1)]),(2,[(1,2,4),(0,5,3)]),(3,[(0,3,4)]),(1,[(3,0,1),(1,3,2)]),(4,[]),(4,[(1,0,2),(0,4,3)]),(3,[(3,0,3),(0,3,4)]),(5,[]),(3,[(3,0,3),(0,5,4)]),(1,[]),(2,[(0,2,3)]),(0,[(1,1,2)]),(3,[(3,0,3)]),(1,[(2,0,2)]),(1,[(1,0,2)]),(3,[(2,3,4)]),(3,[(0,1,2)]),(6,[(1,3,4)]),(5,[(1,1,2)]),(5,[(2,1,3)]),(1,[(1,0,2),(0,3,1)]),(5,[(1,1,3),(0,4,2)]),(3,[(0,3,4),(0,0,3)]),(3,[(2,3,4),(0,0,3)]),(3,[(3,1,2),(0,0,3)]),(4,[(1,0,2)]),(3,[(0,0,3)]),(5,[(0,1,2)]),(7,[(1,1,3),(0,5,4)]),(3,[(2,3,4),(3,0,3)]),(5,[(1,1,3),(2,4,2)]),(7,[(1,1,3),(2,5,4)]),(2,[(2,2,4)]),(3,[(3,1,2),(3,0,3)]),(1,[(3,0,2)]),(2,[(0,0,4)]),(1,[(2,0,1),(3,3,2)]),(7,[]),(1,[(1,0,1)]),(5,[(0,1,3),(1,4,2)]),(2,[(3,0,4)]),(3,[(0,3,4),(3,5,2)]),(3,[(0,3,4),(1,5,2)]),(8,[]),(8,[(0,3,4),(1,5,1)]),(6,[]),(9,[(0,2,4),(1,5,1)]),(2,[(1,2,4)]),(10,[]),(8,[(1,1,4),(2,5,3)]),(8,[(1,1,3),(2,5,4)]),(8,[(1,1,3),(1,5,4)]),(2,[]),(9,[]),(11,[]),(7,[(0,3,4),(1,5,1)]),(3,[(1,3,4),(2,5,0)]),(3,[(3,3,4),(1,5,0)]),(1,[(3,0,1)]),(5,[(3,1,2)]),(3,[]),(3,[(3,1,4)]),(12,[(3,0,1),(1,4,3)]),(12,[(3,0,1),(3,4,3)]),(3,[(1,1,4)]),(3,[(0,3,4),(1,5,1)]),(12,[]),(4,[(3,0,3)]),(7,[(0,1,3)]),(7,[(2,1,3)]),(3,[(3,3,4)]),(8,[(2,3,4),(2,5,1)]),(3,[(1,3,4)]),(8,[(3,1,3),(1,5,4)]),(8,[(1,1,4),(0,5,3)]),(2,[(3,2,3)]),(3,[(1,2,4)]),(3,[(3,1,2)]),(7,[(3,1,4)]),(7,[(2,1,4)]),(1,[(0,0,1)]),(2,[(1,1,2),(0,5,3)]),(2,[(1,1,2)]),(3,[(2,1,3)]),(5,[(1,1,3)]),(3,[(3,1,3)]),(3,[(1,1,3)]),(8,[(1,1,2),(2,1,4)]),(7,[(1,1,3),(2,5,0)]),(7,[(1,1,3)]),(7,[(1,1,3),(2,1,4)]),(3,[(3,2,3)]),(7,[(2,1,3),(1,1,3)]),(3,[(0,1,3)]),(8,[(1,1,2),(3,3,4)]),(8,[(1,1,2),(0,3,4)]),(3,[(3,0,3),(2,5,4)]),(8,[(1,1,2),(3,5,4)]),(8,[(1,1,2),(2,3,4)]),(8,[(1,1,2),(1,3,4)]),(3,[(0,1,2),(3,0,3)]),(7,[(2,1,2),(3,0,3)]),(5,[(2,1,2)]),(7,[(0,3,4),(3,5,1)]),(7,[(3,1,3)]),(3,[(0,1,2),(2,2,4)]),(1,[(2,0,1)]),(3,[(3,1,4),(3,5,2)]),(5,[(0,2,3)]),(3,[(0,3,4),(3,5,1)]),(3,[(0,3,4),(0,1,2)]),(3,[(3,1,2),(0,3,4)]),(7,[(1,3,4),(2,5,0)]),(7,[(3,3,4),(1,5,0)]),(3,[(2,3,4),(0,1,2)]),(3,[(3,1,2),(2,3,4)]),(3,[(0,1,2),(0,2,3)]),(5,[(0,1,3)]),(1,[(0,0,2)]),(3,[(3,1,2),(1,5,4)]),(7,[(1,1,4)]),(5,[(3,1,3)]),(7,[(2,1,3),(2,1,2)]),(7,[(2,1,2),(3,1,4)]),(7,[(2,1,2),(1,1,4)]),(3,[(3,1,2),(3,5,4)]),(7,[(2,1,2),(3,1,3)]),(7,[(2,1,2),(1,1,3)]),(3,[(2,2,3),(3,1,2)]),(7,[(2,1,3),(1,5,0)]),(3,[(2,2,3),(1,5,0)]),(3,[(2,2,3),(1,5,4)]),(3,[(1,1,3),(2,5,0)]),(3,[(1,1,3),(2,5,4)]),(3,[(1,1,3),(0,5,2)]),(12,[(2,0,3)]),(12,[(1,0,3)]),(9,[(1,1,4),(0,5,2)]),(9,[(1,1,4),(2,5,2)]),(0,[]),(3,[(1,1,3),(0,5,4)]),(12,[(1,0,3),(2,4,1)]),(3,[(2,1,3),(1,5,0)]),(8,[(1,1,4),(0,1,4)]),(8,[(3,1,4),(2,1,4)]),(8,[(2,3,4),(1,1,4)]),(8,[(1,1,4)]),(8,[(0,3,4),(1,5,2)]),(12,[(0,1,3)]),(8,[(2,3,4),(3,1,4)]),(8,[(3,3,4)]),(12,[(3,1,3)]),(8,[(1,3,4),(3,3,4)]),(8,[(2,3,4),(0,3,4)]),(8,[(0,3,4),(1,3,4)]),(8,[(2,3,4),(3,3,4)]),(8,[(0,3,4),(1,5,0)]),(12,[(2,1,3)]),(12,[(1,1,3)]),(8,[(2,3,4)]),(9,[(0,2,4),(3,5,1)]),(9,[(3,2,4)]),(9,[(0,2,4)]),(5,[(3,2,3)]),(12,[(2,1,3),(3,1,3)]),(5,[(0,2,3),(1,4,1)]),(12,[(0,1,3),(1,4,0)]),(5,[(0,2,3),(3,4,1)]),(5,[(1,2,3),(2,4,1)]),(12,[(1,1,3),(2,4,0)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(3,[(3,1,4),(1,5,2)]),(5,[(1,2,3)]),(12,[(0,1,3),(3,4,0)]),(7,[(0,3,4)]),(1,[(0,1,2)]),(3,[(1,1,3),(2,5,2)]),(8,[(1,3,4)]),(8,[(3,1,3),(1,1,3)]),(8,[(1,1,4),(1,1,3)]),(8,[(1,1,3)]),(8,[(3,1,3)]),(9,[(2,1,2)]),(9,[(1,1,2)]),(9,[(3,1,2)]),(12,[(1,0,1)]),(8,[(1,1,3),(0,5,4)]),(7,[(1,1,4),(0,5,3)]),(8,[(1,1,3),(3,5,4)]),(12,[(3,0,1)]),(8,[(3,1,3),(0,5,4)]),(7,[(3,1,4),(1,5,3)]),(7,[(3,3,4),(2,5,1)]),(8,[(3,1,3),(3,5,4)]),(8,[(1,1,2),(3,1,3)]),(7,[(3,0,3),(3,1,4)]),(9,[(0,1,2)]),(8,[(1,1,2),(1,1,4)]),(3,[(0,2,4)]),(8,[(1,1,2),(0,5,3)]),(3,[(2,2,4)]),(8,[(1,1,2),(2,5,3)]),(7,[(1,3,4)]),(7,[(3,3,4)]),(7,[(2,3,4)]),(8,[(1,1,2),(2,5,0)]),(3,[(0,2,3)]),(8,[(1,1,2),(0,5,4)]),(8,[(1,1,2),(2,5,4)]),(3,[(2,2,3)]),(9,[(1,1,4)]),(3,[(0,1,4)]),(12,[(0,0,1)]),(3,[(2,1,4)]),(12,[(2,0,1)]),(9,[(2,1,4)]),(12,[(0,0,3)]),(9,[(3,1,4)]),(12,[(3,0,3)]),(8,[(1,1,4),(3,1,4)]),(8,[(2,1,4)]),(7,[(3,0,3),(1,1,3)]),(8,[(3,1,4)]),(8,[(0,3,4),(1,1,4)]),(8,[(0,3,4)]),(8,[(3,1,4),(1,5,3)]),(8,[(3,1,4),(3,5,3)]),(8,[(3,1,4),(0,3,4)]),(7,[(3,0,3),(1,5,1)]),(8,[(0,1,4)]),(7,[(3,0,3),(0,5,4)]),(7,[(3,0,3),(1,5,4)]),(7,[(3,0,3),(2,5,4)]),(7,[(3,0,3),(3,5,4)]),(7,[(3,0,3),(0,3,4)]),(7,[(3,0,3),(1,3,4)]),(7,[(3,3,4),(3,0,3)]),(7,[(2,3,4),(3,0,3)]),(9,[(2,2,4)]),(5,[(2,2,3)]),(9,[(1,2,4)]),(8,[(0,3,4),(3,5,1)]),(7,[(3,3,4),(0,3,4)]),(7,[(0,3,4),(1,5,2)]),(8,[(3,3,4),(0,3,4)]),(7,[(2,3,4),(0,3,4)]),(7,[(0,3,4),(1,3,4)]),(8,[(1,3,4),(2,5,1)]),(7,[(1,3,4),(2,5,1)]),(9,[(1,2,4),(2,5,1)]),(8,[(2,3,4),(1,3,4)]),(7,[(3,3,4),(1,3,4)]),(7,[(2,3,4),(1,3,4)]),(8,[(2,3,4),(1,5,1)]),(7,[(3,3,4),(2,3,4)]),(8,[(3,3,4),(1,5,1)]),(7,[(2,3,4),(1,5,1)]),(8,[(1,1,2)]),(7,[(3,0,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,7,13,15,17,19,21,23,24,25,26,28,30,32,34,35,38,42,43,46,47,48,49,50,51,54,55,56,57,62],[0,3,6,9,10,11,12,14,16,18,20,22,33,36,37,40,45,52,53,60])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,128,8192,32768,131072,524288,2097152,8388608,16777216,33554432,67108864,268435456,1073741824,4294967296,17179869184,34359738368,274877906944,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,4611686018427387904]
def s25_QM : List Nat := [1,8,64,512,1024,2048,4096,16384,65536,262144,1048576,4194304,8589934592,68719476736,137438953472,1099511627776,35184372088832,4503599627370496,9007199254740992,1152921504606846976]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 261 261 1048575 30 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[46,61,8,54,55,67,53,38,10,44,140,49,13,5,18,3],[16,12,41,48,160,179,73,147,71,50,75,2,45,26,163,109],[6,56,151,226,78,90,76,224,7,29,65,66,159,149,32,86],[118,162,60,87,158,182,183,22,85,113,43,79,105,137,176,62],[148,157,206,17,103,114,121,204,212,262,267,219,21,47,205,272],[58,242,261,9,57,240,68,264,265,266,15,278,104,138,155,156],[263,274,281,305,325,328,70,133,152,269,273,275,279,280,283,284],[300,302,324,329,332,139,164,199,271,276,282,27,291,293,303,304],[307,308,327,330,334,337,338,340,83,89,366,421,110,185,20,270],[285,286,288,290,296,313,314,316,319,321,30,333,335,336,341,343],[84,370,390,444,467,557,186,196,245,14,277,294,295,298,299,301],[306,310,317,320,326,331,350,353,354,355,369,440,441,442,453,458],[463,474,485,107,260,268,287,289,292,309,311,312,322,323,339,344],[347,349,352,357,361,363,364,381,396,401,406,409,414,415,425,427],[429,430,94,451,454,460,462,99,100,475,476,486,541,166,174,178],[207,208,19,28,318,342,346,348,351,59,358,360,362,368,373,374],[375,383,384,385,386,387,389,394,395,398,407]]
def s25_d_3 : List (List Nat) := [[w4,w2,w302,w0],[w35,w4,w125,w0],[w191,w9,w1,w0],[w50,w4,w125,w0],[w50,w4,w192,w0],[w10,w39,w97,w0],[w7,w126,w6,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 7 = s25_d_3.length := rfl
def s25_d_4_0 : List (List Nat) := [[w303,w2,w6,w1,w0],[w304,w2,w6,w1,w0],[w4,w2,w22,w193,w0],[w7,w194,w6,w1,w0],[w7,w74,w6,w1,w0],[w127,w4,w6,w13,w0],[w4,w65,w128,w6,w0],[w195,w2,w6,w1,w8],[w14,w7,w9,w6,w1],[w7,w2,w6,w29,w0],[w7,w9,w37,w1,w0],[w50,w7,w9,w1,w0],[w7,w9,w6,w29,w0],[w75,w7,w9,w6,w0],[w7,w9,w22,w6,w0],[w10,w7,w9,w6,w0],[w25,w10,w7,w2,w8],[w15,w2,w6,w29,w0],[w15,w9,w37,w1,w0],[w50,w15,w9,w1,w0],[w15,w9,w6,w29,w0],[w75,w15,w9,w6,w0],[w15,w9,w22,w6,w0],[w10,w15,w9,w6,w0],[w25,w10,w15,w2,w8],[w15,w74,w6,w1,w0],[w4,w2,w196,w22,w0],[w35,w4,w9,w22,w0],[w46,w26,w2,w1,w8],[w34,w9,w6,w1,w0],[w14,w4,w6,w29,w0],[w43,w2,w6,w29,w0],[w19,w4,w6,w29,w0],[w108,w9,w6,w1,w0],[w4,w44,w6,w29,w0],[w26,w2,w6,w29,w0],[w4,w2,w6,w125,w0],[w43,w9,w37,w1,w0],[w50,w43,w9,w1,w0],[w43,w9,w6,w29,w0],[w10,w43,w9,w6,w0],[w25,w10,w4,w9,w8],[w99,w9,w6,w1,w0],[w4,w158,w6,w29,w0],[w26,w9,w37,w1,w0],[w50,w26,w9,w1,w0],[w26,w9,w6,w29,w0],[w10,w26,w9,w6,w0],[w197,w4,w9,w6,w0],[w50,w4,w9,w22,w0],[w10,w50,w4,w9,w0],[w305,w50,w4,w9,w0],[w197,w50,w4,w9,w0],[w4,w9,w306,w6,w0],[w4,w307,w9,w6,w0],[w4,w9,w6,w125,w0],[w4,w9,w22,w41,w0],[w4,w9,w192,w6,w0],[w25,w10,w4,w9,w0],[w69,w9,w6,w1,w0],[w33,w9,w6,w1,w0],[w4,w9,w51,w1,w0],[w25,w10,w19,w4,w8],[w25,w10,w26,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_0 : LevelN true s25_T 4 s25_d_4_0 := levelStep_fast (nl := 7) (nx := s25_x_3) (decHints s25_P 10 [18167330672977442591,59105483729674193]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_1 : List (List Nat) := [[w25,w10,w43,w2,w8],[w25,w10,w69,w2,w8],[w25,w10,w159,w2,w8],[w129,w39,w6,w1,w0],[w39,w97,w6,w1,w0],[w10,w49,w97,w2,w0],[w7,w2,w6,w98,w0],[w7,w39,w198,w1,w0],[w7,w308,w39,w1,w0],[w7,w39,w6,w98,w0],[w7,w199,w39,w6,w0],[w7,w126,w39,w6,w1],[w7,w39,w22,w6,w0],[w10,w7,w39,w6,w0],[w3,w4,w2,w309,w0],[w35,w4,w11,w22,w0],[w35,w3,w4,w200,w0],[w121,w4,w201,w6,w0],[w202,w3,w2,w22,w0],[w130,w121,w6,w1,w0],[w10,w130,w121,w6,w0],[w25,w10,w4,w2,w310],[w33,w203,w6,w1,w0],[w3,w4,w160,w51,w0],[w7,w204,w9,w1,w0],[w15,w204,w9,w1,w0],[w7,w39,w311,w1,w0],[w7,w126,w3,w5,w98],[w205,w2,w11,w161,w0],[w191,w2,w11,w1,w0],[w35,w4,w11,w161,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_1 : LevelN true s25_T 4 s25_d_4_1 := levelStep_fast (nl := 7) (nx := s25_x_3) (decHints s25_P 12 [18311619588185521695,16068858799210823693,5699638718720]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4 : List (List Nat) := (s25_d_4_0 ++ s25_d_4_1)
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := (LevelN_append s25_l_4_0 s25_l_4_1)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 95 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := [[w15,w2,w11,w5,w1,w0],[w19,w4,w11,w5,w1,w0],[w4,w2,w11,w162,w1,w0],[w7,w2,w6,w1,w100,w0],[w206,w4,w2,w6,w1,w0],[w4,w2,w6,w1,w0,w207],[w131,w7,w2,w6,w1,w0],[w3,w26,w2,w5,w132,w0],[w7,w3,w2,w5,w132,w0],[w109,w18,w2,w6,w1,w0],[w26,w2,w6,w1,w0,w52],[w7,w2,w6,w1,w0,w52],[w312,w2,w6,w1,w0,w52],[w109,w2,w6,w1,w0,w52],[w4,w2,w22,w6,w0,w52],[w10,w4,w2,w6,w0,w52],[w53,w26,w2,w6,w1,w0],[w53,w7,w2,w6,w1,w0],[w53,w4,w2,w22,w6,w0],[w53,w10,w4,w2,w6,w0],[w7,w208,w2,w6,w1,w0],[w7,w209,w2,w6,w1,w0],[w7,w18,w58,w6,w1,w0],[w35,w7,w18,w6,w1,w0],[w7,w18,w2,w22,w6,w0],[w10,w7,w18,w2,w6,w0],[w18,w26,w58,w6,w1,w0],[w35,w18,w4,w2,w22,w0],[w35,w18,w26,w6,w1,w0],[w34,w18,w2,w6,w1,w0],[w18,w4,w2,w22,w41,w0],[w10,w18,w26,w2,w6,w0],[w25,w10,w18,w4,w2,w0],[w4,w2,w6,w193,w1,w0],[w18,w69,w2,w6,w1,w0],[w33,w18,w2,w6,w1,w0],[w18,w4,w2,w51,w1,w0],[w210,w4,w2,w6,w1,w0],[w18,w4,w66,w6,w1,w0],[w7,w2,w6,w1,w211,w0],[w7,w212,w2,w6,w1,w0],[w7,w2,w6,w17,w13,w0],[w7,w65,w2,w6,w1,w0],[w10,w7,w2,w6,w17,w0],[w7,w2,w6,w1,w0,w59],[w60,w7,w2,w6,w1,w0],[w4,w12,w6,w17,w13,w0],[w14,w4,w6,w17,w13,w0],[w4,w2,w163,w6,w17,w0],[w60,w4,w2,w6,w13,w0],[w4,w2,w6,w1,w0,w213],[w14,w4,w65,w6,w1,w0],[w10,w4,w65,w2,w6,w0],[w46,w4,w2,w1,w17,w0],[w127,w4,w2,w6,w1,w0],[w34,w2,w6,w1,w17,w0],[w4,w2,w6,w1,w214,w0],[w36,w2,w6,w1,w17,w0],[w4,w215,w2,w6,w1,w0],[w4,w2,w128,w6,w17,w0],[w25,w10,w4,w2,w17,w0],[w60,w10,w4,w2,w6,w0],[w69,w2,w6,w1,w17,w0],[w4,w74,w6,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 47 [18306976297500335947,2237199183077399776,17777167137559863176,13627864950727453633,4287697001889395186,18379157089913887547,4310491434721697659,7064891]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w110,w2,w6,w1,w17,w0],[w60,w110,w2,w6,w1,w0],[w7,w2,w6,w1,w8,w16],[w14,w7,w2,w6,w1,w8],[w7,w9,w2,w6,w1,w0],[w7,w9,w6,w1,w0,w8],[w7,w9,w6,w1,w0],[w19,w7,w6,w1,w0,w8],[w7,w2,w22,w6,w0,w8],[w10,w7,w2,w6,w0,w8],[w7,w2,w41,w6,w1,w8],[w25,w7,w2,w6,w1,w8],[w7,w2,w6,w1,w8,w23],[w30,w7,w2,w6,w1,w8],[w54,w7,w2,w6,w1,w0],[w15,w9,w2,w6,w1,w0],[w15,w9,w6,w1,w0,w8],[w15,w9,w6,w1,w0],[w53,w15,w2,w6,w1,w0],[w19,w15,w6,w1,w0,w8],[w15,w2,w22,w6,w0,w8],[w10,w15,w2,w6,w0,w8],[w15,w2,w41,w6,w1,w8],[w25,w15,w2,w6,w1,w8],[w15,w2,w6,w1,w0,w59],[w54,w15,w2,w6,w1,w0],[w4,w2,w196,w6,w1,w0],[w35,w4,w9,w6,w1,w0],[w35,w4,w2,w22,w0,w8],[w25,w35,w4,w2,w1,w8],[w4,w9,w6,w1,w13,w0],[w4,w2,w6,w1,w216,w0],[w217,w4,w2,w6,w1,w0],[w4,w2,w67,w1,w0,w8],[w26,w12,w2,w6,w1,w8],[w46,w4,w2,w1,w0,w8],[w4,w2,w6,w20,w0,w8],[w34,w2,w6,w1,w0,w8],[w4,w9,w6,w1,w0,w16],[w36,w2,w6,w1,w0,w8],[w24,w26,w2,w6,w1,w8],[w14,w4,w9,w6,w1,w0],[w43,w9,w2,w6,w1,w0],[w4,w2,w6,w29,w0,w8],[w4,w9,w6,w1,w0,w82],[w19,w4,w9,w6,w1,w0],[w4,w9,w44,w6,w1,w0],[w26,w9,w2,w6,w1,w0],[w4,w2,w6,w29,w0],[w4,w9,w2,w22,w6,w0],[w10,w4,w9,w2,w6,w0],[w26,w9,w6,w1,w0,w8],[w43,w9,w6,w1,w0,w8],[w43,w9,w6,w1,w0],[w4,w9,w6,w1,w0,w313],[w15,w4,w9,w6,w1,w0],[w4,w9,w37,w1,w0,w8],[w50,w4,w9,w1,w0,w8],[w4,w9,w6,w29,w0,w8],[w75,w4,w9,w6,w0,w8],[w4,w9,w22,w6,w0,w8],[w10,w4,w9,w6,w0,w8],[w4,w9,w41,w6,w1,w8],[w25,w4,w9,w6,w1,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 122 [16353050045881367183,17591011722071052511,16424698085172981746,16104942528713777116,13848558956141869328,4571982924466212293,2248419699190608895,12882088606933402623,13213483204330714804,12951384721655641012,10320848435847923187,215486519107904250,1725528502842838843,4271094009039419743,2440787771851225963,1034944853642178761,2238840141650231260,17545764605506897905,4544679922038554403,4559877910244037119,6868911809524]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := [[w4,w9,w6,w1,w0,w59],[w54,w4,w9,w6,w1,w0],[w4,w9,w158,w6,w1,w0],[w218,w4,w9,w6,w1,w0],[w26,w9,w6,w1,w0],[w4,w9,w6,w1,w0,w314],[w7,w4,w9,w6,w1,w0],[w4,w9,w37,w1,w0],[w50,w4,w9,w6,w1,w0],[w50,w4,w9,w1,w0],[w4,w9,w6,w1,w29,w0],[w4,w9,w6,w29,w0],[w75,w4,w9,w6,w0],[w4,w9,w22,w6,w0],[w10,w4,w9,w6,w1,w0],[w10,w4,w9,w6,w0],[w4,w9,w41,w6,w1,w0],[w25,w4,w9,w6,w1,w0],[w4,w9,w6,w1,w0,w23],[w30,w4,w9,w6,w1,w0],[w108,w2,w6,w1,w0,w8],[w133,w2,w6,w1,w0,w8],[w53,w43,w2,w6,w1,w0],[w19,w26,w6,w1,w0,w8],[w19,w43,w6,w1,w0,w8],[w19,w4,w22,w6,w0,w8],[w10,w19,w4,w6,w0,w8],[w19,w4,w41,w6,w1,w8],[w25,w19,w4,w6,w1,w8],[w19,w4,w6,w1,w0,w59],[w54,w19,w4,w6,w1,w0],[w4,w2,w22,w41,w0,w8],[w25,w10,w4,w2,w1,w8],[w10,w26,w2,w6,w0,w8],[w10,w43,w2,w6,w0,w8],[w25,w10,w4,w2,w0,w8],[w25,w10,w4,w2,w8],[w26,w2,w41,w6,w1,w8],[w25,w4,w2,w41,w1,w8],[w43,w2,w41,w6,w1,w8],[w69,w2,w6,w1,w0,w8],[w25,w26,w2,w6,w1,w8],[w25,w69,w2,w6,w1,w8],[w25,w159,w2,w6,w1,w8],[w25,w218,w4,w2,w1,w8],[w25,w43,w2,w6,w1,w8],[w33,w2,w6,w1,w0,w8],[w4,w2,w51,w1,w0,w8],[w99,w2,w6,w1,w0,w8],[w4,w74,w6,w1,w0,w8],[w111,w4,w6,w1,w0,w8],[w129,w49,w2,w6,w1,w0],[w49,w97,w2,w6,w1,w0],[w7,w39,w49,w6,w1,w0],[w7,w39,w2,w6,w1,w0],[w7,w39,w6,w1,w0],[w134,w7,w49,w6,w1,w0],[w219,w7,w2,w6,w1,w0],[w7,w49,w2,w22,w6,w0],[w10,w7,w49,w2,w6,w0],[w7,w83,w2,w6,w1,w0],[w7,w3,w315,w2,w1,w0],[w7,w3,w2,w6,w135,w0],[w7,w220,w2,w6,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 159 [13915917174649868124,2257699241226781925,17348083252217188849,13890143247520317314,934767948217253072,4269963850317602619,13776323190828551483,16788116579546878179,1295684155089817293,17374625613191820847,922507782607625987,14762394528691308415,6849122846459782384,6871602383068035069,17709776272517503486,3022143021334158581,17375133068680811167,10589228759885226509,17820629365020882751,9152707109114437522,358369824801256440,6850524030632066655,9188742091943228598,10661645156721291706,17469324353552576623,17892671918654050212,532404]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := [[w7,w221,w2,w6,w1,w0],[w129,w7,w3,w2,w22,w0],[w10,w7,w3,w97,w2,w0],[w7,w3,w2,w316,w1,w0],[w7,w222,w2,w6,w1,w0],[w35,w7,w3,w2,w22,w0],[w7,w76,w2,w6,w1,w0],[w7,w3,w2,w67,w1,w0],[w7,w2,w11,w6,w1,w0],[w46,w7,w3,w2,w1,w0],[w7,w3,w2,w6,w20,w0],[w7,w55,w2,w6,w1,w0],[w7,w56,w2,w6,w1,w0],[w7,w3,w2,w22,w41,w0],[w25,w10,w7,w3,w2,w0],[w7,w3,w2,w51,w1,w0],[w7,w70,w2,w6,w1,w0],[w3,w4,w2,w6,w317,w0],[w318,w3,w2,w6,w1,w0],[w3,w319,w2,w6,w1,w0],[w4,w58,w11,w6,w1,w0],[w56,w4,w58,w6,w1,w0],[w223,w3,w4,w2,w22,w0],[w3,w26,w2,w6,w1,w224],[w320,w3,w2,w6,w1,w0],[w3,w321,w2,w6,w1,w0],[w3,w26,w2,w164,w6,w1],[w3,w4,w2,w6,w322,w0],[w3,w4,w2,w164,w22,w0],[w35,w4,w11,w6,w1,w0],[w35,w3,w4,w12,w22,w0],[w35,w56,w4,w6,w1,w0],[w35,w14,w3,w4,w22,w0],[w4,w2,w6,w1,w0,w225],[w10,w76,w4,w2,w6,w0],[w3,w4,w2,w67,w13,w0],[w10,w3,w4,w2,w163,w0],[w3,w4,w2,w51,w13,w0],[w4,w2,w6,w1,w61,w0],[w323,w3,w4,w2,w1,w0],[w112,w4,w2,w6,w1,w0],[w226,w3,w2,w6,w1,w0],[w3,w4,w2,w324,w1,w0],[w3,w136,w2,w6,w1,w0],[w227,w4,w2,w6,w1,w0],[w10,w3,w4,w2,w67,w0],[w3,w4,w12,w67,w1,w0],[w14,w3,w4,w67,w1,w0],[w165,w3,w4,w2,w67,w0],[w113,w4,w2,w6,w1,w0],[w3,w4,w2,w325,w1,w0],[w228,w4,w2,w6,w1,w0],[w114,w3,w2,w6,w1,w0],[w3,w229,w2,w6,w1,w0],[w3,w4,w2,w326,w1,w0],[w4,w2,w6,w1,w230,w0],[w46,w4,w2,w11,w1,w0],[w4,w2,w11,w6,w20,w0],[w42,w4,w2,w11,w6,w0],[w26,w2,w11,w6,w1,w0],[w4,w2,w11,w22,w6,w0],[w10,w4,w2,w11,w6,w0],[w3,w4,w2,w37,w20,w0],[w42,w3,w4,w2,w37,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 32 [15864917840456977912,2368650134620868088,5747988076740873717,1025543848293709564,4057876859996]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_4 : List (List Nat) := [[w46,w3,w4,w2,w20,w0],[w46,w42,w3,w4,w2,w0],[w231,w3,w4,w2,w6,w0],[w46,w3,w4,w2,w22,w0],[w10,w46,w3,w4,w2,w0],[w327,w46,w3,w4,w2,w0],[w231,w46,w3,w4,w2,w0],[w46,w3,w26,w2,w1,w0],[w3,w26,w2,w6,w20,w0],[w3,w4,w2,w328,w6,w0],[w38,w3,w4,w2,w6,w1],[w38,w3,w4,w6,w1,w0],[w3,w4,w2,w6,w200,w0],[w3,w4,w2,w201,w6,w0],[w55,w232,w2,w6,w1,w0],[w34,w55,w2,w6,w1,w0],[w55,w26,w2,w6,w1,w0],[w55,w4,w2,w22,w6,w0],[w10,w55,w4,w2,w6,w0],[w34,w3,w2,w22,w6,w0],[w10,w34,w3,w2,w6,w0],[w3,w4,w2,w22,w233,w0],[w234,w36,w2,w6,w1,w0],[w3,w36,w2,w22,w6,w0],[w10,w3,w36,w2,w6,w0],[w3,w4,w2,w22,w235,w0],[w236,w4,w2,w6,w1,w0],[w56,w26,w2,w6,w1,w0],[w56,w4,w2,w22,w6,w0],[w10,w56,w4,w2,w6,w0],[w10,w3,w4,w237,w2,w0],[w3,w4,w2,w329,w1,w0],[w3,w4,w2,w22,w238,w0],[w130,w3,w2,w6,w1,w0],[w3,w4,w160,w6,w1,w0],[w3,w4,w239,w6,w1,w0],[w240,w3,w2,w6,w1,w0],[w3,w4,w241,w6,w1,w0],[w242,w3,w4,w6,w1,w0],[w3,w243,w2,w6,w1,w0],[w10,w33,w3,w2,w6,w0],[w10,w3,w4,w2,w51,w0],[w10,w70,w4,w2,w6,w0],[w10,w3,w4,w2,w244,w0],[w10,w130,w3,w2,w6,w0],[w10,w3,w4,w160,w6,w0],[w10,w3,w4,w239,w6,w0],[w10,w240,w3,w2,w6,w0],[w10,w3,w4,w241,w6,w0],[w10,w242,w3,w4,w6,w0],[w25,w10,w3,w4,w2,w166],[w10,w3,w243,w2,w6,w0],[w25,w10,w3,w4,w2,w167],[w25,w10,w3,w69,w2,w0],[w25,w10,w3,w159,w2,w0],[w25,w10,w3,w26,w2,w0],[w202,w3,w2,w6,w1,w0],[w3,w4,w2,w6,w330,w0],[w33,w3,w2,w51,w1,w0],[w168,w33,w3,w2,w1,w0],[w33,w245,w2,w6,w1,w0],[w4,w2,w246,w6,w1,w0],[w247,w4,w2,w6,w1,w0],[w30,w3,w4,w2,w51,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_4 : LevelN true s25_T 5 s25_d_5_4 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 24 [8030520370533956751,17474544859210533364,13799607572688237069,9542973643190933499,243103]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_5 : List (List Nat) := [[w169,w3,w4,w2,w51,w0],[w248,w4,w2,w6,w1,w0],[w137,w3,w2,w6,w1,w0],[w7,w3,w194,w5,w1,w0],[w331,w7,w3,w5,w1,w0],[w7,w3,w74,w5,w1,w0],[w111,w7,w3,w5,w1,w0],[w127,w3,w4,w5,w13,w0],[w77,w4,w11,w5,w1,w0],[w77,w3,w4,w28,w1,w0],[w14,w7,w3,w9,w5,w1],[w7,w3,w2,w5,w29,w0],[w7,w9,w11,w5,w1,w0],[w7,w9,w5,w6,w1,w0],[w7,w3,w9,w68,w1,w0],[w249,w7,w3,w9,w1,w0],[w7,w3,w9,w5,w29,w0],[w75,w7,w3,w9,w5,w0],[w15,w3,w2,w68,w1,w0],[w15,w3,w2,w5,w29,w0],[w15,w9,w11,w5,w1,w0],[w15,w9,w5,w6,w1,w0],[w15,w3,w9,w68,w1,w0],[w249,w15,w3,w9,w1,w0],[w15,w3,w9,w5,w29,w0],[w75,w15,w3,w9,w5,w0],[w15,w3,w74,w5,w1,w0],[w111,w15,w3,w5,w1,w0],[w138,w15,w3,w2,w1,w0],[w332,w15,w3,w2,w1,w0],[w15,w3,w2,w45,w1,w0],[w15,w3,w2,w28,w1,w0],[w15,w3,w2,w5,w20,w0],[w40,w15,w3,w2,w1,w0],[w19,w3,w4,w45,w1,w0],[w19,w3,w4,w28,w1,w0],[w19,w3,w4,w5,w20,w0],[w19,w3,w26,w12,w5,w1],[w34,w3,w9,w5,w1,w0],[w19,w3,w36,w5,w1,w0],[w14,w3,w4,w5,w29,w0],[w3,w43,w2,w68,w1,w0],[w19,w3,w4,w68,w1,w0],[w3,w43,w2,w5,w29,w0],[w19,w3,w4,w5,w29,w0],[w108,w3,w9,w5,w1,w0],[w333,w3,w4,w5,w1,w0],[w4,w2,w5,w6,w29,w0],[w3,w4,w44,w5,w29,w0],[w3,w26,w2,w5,w29,w0],[w43,w9,w11,w5,w1,w0],[w3,w43,w9,w68,w1,w0],[w3,w43,w9,w5,w29,w0],[w62,w4,w9,w5,w1,w0],[w99,w3,w9,w5,w1,w0],[w138,w3,w4,w9,w1,w0],[w26,w9,w11,w5,w1,w0],[w4,w9,w11,w37,w1,w0],[w170,w4,w9,w11,w1,w0],[w3,w26,w9,w68,w1,w0],[w4,w9,w5,w6,w29,w0],[w3,w4,w158,w5,w29,w0],[w3,w26,w9,w5,w29,w0],[w33,w3,w9,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_5 : LevelN true s25_T 5 s25_d_5_5 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 39 [18316106686814878911,3455095030463414085,8285355663106704118,18270845270250356543,9162566153727409956,16105699939065811954,6121605217357126176,3679]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_6 : List (List Nat) := [[w40,w3,w4,w9,w1,w0],[w19,w3,w133,w5,w1,w0],[w19,w99,w3,w5,w1,w0],[w138,w19,w3,w4,w1,w0],[w334,w19,w3,w4,w1,w0],[w19,w33,w3,w5,w1,w0],[w40,w19,w3,w4,w1,w0],[w4,w84,w11,w5,w1,w0],[w335,w3,w4,w5,w1,w0],[w7,w3,w2,w5,w98,w0],[w7,w39,w83,w5,w1,w0],[w7,w39,w5,w6,w1,w0],[w7,w3,w39,w336,w1,w0],[w7,w337,w3,w39,w1,w0],[w7,w3,w39,w5,w98,w0],[w7,w199,w3,w39,w5,w0],[w7,w126,w3,w39,w5,w1],[w7,w21,w83,w2,w1,w0],[w7,w83,w2,w198,w1,w0],[w7,w338,w83,w2,w1,w0],[w7,w339,w3,w2,w1,w0],[w7,w21,w3,w2,w135,w0],[w3,w340,w2,w5,w1,w0],[w71,w3,w5,w78,w13,w0],[w7,w3,w341,w5,w1,w0],[w342,w7,w3,w5,w1,w0],[w7,w343,w2,w5,w1,w0],[w7,w3,w344,w2,w1,w0],[w7,w2,w5,w1,w61,w0],[w7,w112,w2,w5,w1,w0],[w7,w139,w3,w2,w1,w0],[w7,w113,w2,w5,w1,w0],[w7,w21,w2,w11,w1,w0],[w7,w2,w11,w28,w1,w0],[w140,w7,w2,w11,w1,w0],[w7,w2,w11,w5,w20,w0],[w42,w7,w2,w11,w5,w0],[w14,w7,w2,w11,w5,w1],[w7,w2,w11,w5,w1,w16],[w7,w2,w11,w37,w1,w0],[w170,w7,w2,w11,w1,w0],[w47,w7,w2,w28,w1,w0],[w47,w140,w7,w2,w1,w0],[w47,w7,w2,w5,w20,w0],[w47,w42,w7,w2,w5,w0],[w7,w3,w2,w28,w20,w0],[w42,w7,w3,w2,w28,w0],[w7,w85,w3,w2,w1,w0],[w140,w7,w3,w2,w20,w0],[w7,w21,w3,w2,w20,w0],[w38,w7,w3,w2,w5,w1],[w38,w7,w3,w5,w1,w0],[w7,w3,w115,w2,w1,w0],[w141,w4,w11,w5,w1,w0],[w141,w3,w4,w28,w1,w0],[w141,w3,w4,w5,w20,w0],[w345,w3,w4,w5,w1,w0],[w4,w2,w1,w61,w116,w0],[w4,w2,w5,w20,w61,w0],[w4,w9,w5,w1,w61,w0],[w346,w4,w5,w1,w61,w0],[w4,w2,w1,w61,w347,w0],[w250,w4,w2,w1,w116,w0],[w3,w4,w2,w20,w116,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_6 : LevelN true s25_T 5 s25_d_5_6 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 14 [5754467000356863756,10662165632431127033,12635455]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_7 : List (List Nat) := [[w348,w112,w4,w2,w1,w0],[w139,w79,w4,w2,w1,w0],[w114,w3,w2,w45,w1,w0],[w34,w3,w2,w45,w1,w0],[w113,w4,w2,w349,w1,w0],[w350,w3,w4,w5,w1,w0],[w85,w4,w2,w11,w1,w0],[w21,w4,w2,w11,w20,w0],[w26,w2,w11,w28,w1,w0],[w26,w2,w11,w5,w20,w0],[w4,w2,w11,w37,w20,w0],[w170,w4,w2,w11,w20,w0],[w42,w4,w11,w5,w0,w16],[w42,w4,w2,w11,w37,w0],[w38,w4,w11,w5,w1,w0],[w34,w2,w11,w5,w1,w0],[w351,w2,w11,w37,w1,w0],[w205,w2,w11,w37,w1,w0],[w26,w2,w11,w37,w1,w0],[w4,w352,w11,w37,w1,w0],[w35,w4,w11,w37,w1,w0],[w4,w2,w37,w1,w251,w0],[w252,w4,w2,w37,w1,w0],[w4,w2,w11,w161,w37,w0],[w353,w4,w2,w11,w37,w0],[w4,w2,w11,w354,w1,w0],[w33,w2,w11,w5,w1,w0],[w40,w4,w2,w11,w1,w0],[w4,w66,w11,w5,w1,w0],[w47,w26,w2,w28,w1,w0],[w47,w26,w2,w5,w20,w0],[w47,w38,w4,w5,w1,w0],[w85,w3,w4,w2,w20,w0],[w42,w85,w3,w4,w2,w0],[w3,w26,w2,w28,w20,w0],[w152,w42,w3,w4,w28,w0],[w42,w3,w4,w28,w0,w16],[w38,w3,w4,w28,w1,w0],[w85,w3,w26,w2,w1,w0],[w34,w3,w2,w28,w1,w0],[w33,w3,w2,w28,w1,w0],[w3,w4,w66,w28,w1,w0],[w38,w3,w4,w5,w20,w0],[w34,w3,w2,w5,w20,w0],[w42,w38,w3,w4,w5,w0],[w38,w3,w26,w2,w5,w1],[w38,w21,w3,w4,w2,w1],[w38,w34,w3,w5,w1,w0],[w140,w38,w3,w4,w1,w0],[w38,w3,w232,w5,w1,w0],[w38,w21,w3,w4,w1,w0],[w38,w3,w26,w5,w1,w0],[w355,w34,w3,w2,w1,w0],[w40,w34,w3,w2,w1,w0],[w38,w3,w36,w5,w1,w0],[w3,w36,w2,w356,w1,w0],[w40,w3,w36,w2,w1,w0],[w38,w3,w357,w5,w1,w0],[w62,w115,w4,w2,w1,w0],[w33,w3,w115,w2,w1,w0],[w33,w3,w203,w5,w1,w0],[w358,w33,w3,w5,w1,w0],[w137,w3,w2,w5,w0,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_7 : LevelN true s25_T 5 s25_d_5_7 := levelStep_fast (nl := 95) (nx := s25_x_4) (decHints s25_P 16 [3447501662368578363,17351383359622984632,94309607]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (((s25_d_5_0 ++ s25_d_5_1) ++ (s25_d_5_2 ++ s25_d_5_3)) ++ ((s25_d_5_4 ++ s25_d_5_5) ++ (s25_d_5_6 ++ s25_d_5_7)))
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append (LevelN_append s25_l_5_0 s25_l_5_1) (LevelN_append s25_l_5_2 s25_l_5_3)) (LevelN_append (LevelN_append s25_l_5_4 s25_l_5_5) (LevelN_append s25_l_5_6 s25_l_5_7)))
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 511 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := [[w4,w2,w32,w5,w1,w0,w52],[w7,w18,w2,w32,w5,w1,w0],[w7,w2,w32,w5,w1,w0,w8],[w15,w2,w32,w5,w1,w0,w8],[w4,w9,w32,w5,w1,w0,w8],[w19,w4,w32,w5,w1,w0,w8],[w4,w2,w5,w1,w171,w0,w8],[w142,w4,w2,w5,w1,w0,w8],[w4,w2,w86,w32,w5,w1,w8],[w4,w2,w86,w5,w1,w0,w8],[w117,w4,w2,w32,w5,w1,w8],[w87,w4,w2,w5,w1,w0,w8],[w4,w2,w11,w32,w5,w1,w0],[w4,w2,w11,w5,w1,w0,w8],[w7,w49,w2,w32,w5,w1,w0],[w7,w3,w2,w359,w5,w1,w0],[w7,w3,w360,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w171,w0],[w142,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w86,w5,w1,w0],[w7,w3,w2,w5,w1,w0,w82],[w117,w7,w3,w2,w5,w1,w0],[w87,w7,w3,w2,w5,w1,w0],[w3,w4,w2,w32,w45,w1,w0],[w3,w4,w2,w32,w28,w1,w0],[w3,w4,w2,w32,w5,w20,w0],[w3,w36,w2,w32,w5,w1,w0],[w3,w4,w2,w5,w1,w361,w0],[w362,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w32,w363,w1,w0],[w3,w4,w2,w5,w1,w0,w364],[w3,w4,w2,w5,w1,w365,w0],[w3,w4,w2,w32,w162,w1,w0],[w4,w2,w86,w11,w5,w1,w0],[w3,w4,w2,w86,w162,w1,w0],[w108,w3,w2,w5,w1,w0],[w3,w172,w2,w32,w5,w1,w0],[w117,w3,w172,w2,w5,w1,w0],[w3,w172,w2,w5,w1,w0],[w33,w3,w2,w32,w5,w1,w0],[w3,w4,w2,w366,w5,w1,w0],[w40,w3,w4,w2,w32,w1,w0],[w70,w4,w2,w32,w5,w1,w0],[w3,w4,w101,w32,w5,w1,w0],[w3,w4,w2,w367,w5,w1,w0],[w18,w4,w2,w6,w1,w100,w0],[w4,w2,w6,w1,w100,w0],[w7,w3,w2,w5,w1,w100,w0],[w3,w4,w2,w5,w1,w368,w0],[w206,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w207],[w3,w4,w2,w5,w1,w369,w0],[w131,w4,w2,w6,w1,w0],[w131,w7,w3,w2,w5,w1,w0],[w3,w4,w2,w5,w132,w0],[w7,w143,w3,w2,w5,w1,w0],[w18,w4,w2,w6,w1,w0,w52],[w109,w18,w3,w2,w5,w1,w0],[w4,w2,w6,w1,w0,w52],[w7,w3,w2,w5,w1,w0,w52],[w109,w3,w2,w5,w1,w0,w52],[w109,w3,w2,w5,w1,w0],[w3,w133,w2,w5,w1,w0],[w53,w4,w2,w6,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 160 [2449411770597246201,17325895068545682315,8871013177237408736,2252659626194558763,14208632733253547874,11033698113263850230,2300199974514849055,4679845533719967708,2288388397070117691,16284205927814428210,12947920255407042783,13699945923822304115,13166229340084497395,16355542282980618935,18095247103502285596,3455092281683763013,1008312652739621814,1005355734281170772,2274873710237458308,13020156908938416633,3456226513286248308,37688304]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w53,w7,w3,w2,w5,w1,w0],[w18,w144,w4,w2,w6,w1,w0],[w7,w3,w144,w2,w5,w1,w0],[w7,w18,w2,w6,w1,w0],[w18,w4,w58,w6,w1,w0],[w35,w18,w4,w2,w6,w1,w0],[w35,w18,w4,w6,w1,w0],[w18,w4,w2,w6,w1,w13,w0],[w18,w4,w2,w6,w1,w0,w16],[w14,w18,w4,w2,w6,w1,w0],[w18,w4,w2,w22,w6,w0],[w10,w18,w4,w2,w6,w1,w0],[w10,w18,w4,w2,w6,w0],[w18,w4,w2,w41,w6,w1,w0],[w25,w18,w4,w2,w6,w1,w0],[w18,w4,w2,w6,w1,w0,w23],[w30,w18,w4,w2,w6,w1,w0],[w7,w208,w3,w2,w5,w1,w0],[w7,w209,w3,w2,w5,w1,w0],[w34,w18,w3,w2,w5,w1,w0],[w3,w370,w4,w2,w5,w1,w0],[w18,w62,w4,w2,w5,w1,w0],[w33,w18,w3,w2,w5,w1,w0],[w40,w18,w3,w4,w2,w1,w0],[w210,w3,w4,w2,w5,w1,w0],[w18,w3,w4,w66,w5,w1,w0],[w7,w2,w6,w1,w17,w0],[w4,w58,w2,w6,w1,w17,w0],[w35,w4,w2,w6,w1,w17,w0],[w4,w2,w6,w17,w13,w0],[w4,w65,w2,w6,w1,w17,w0],[w4,w65,w2,w6,w1,w0],[w77,w4,w2,w6,w1,w17,w0],[w4,w12,w2,w6,w1,w17,w0],[w4,w2,w6,w1,w17,w0,w16],[w24,w4,w2,w6,w1,w17,w0],[w14,w4,w2,w6,w1,w17,w0],[w10,w4,w2,w6,w17,w0],[w4,w2,w41,w6,w1,w17,w0],[w25,w4,w2,w6,w1,w17,w0],[w4,w2,w6,w1,w88,w17,w0],[w4,w2,w6,w1,w0,w59],[w60,w4,w2,w6,w1,w17,w0],[w60,w4,w2,w6,w1,w0],[w7,w2,w6,w1,w0,w8],[w15,w2,w6,w1,w0,w8],[w4,w58,w2,w6,w1,w0,w8],[w35,w4,w2,w6,w1,w0,w8],[w4,w2,w6,w1,w13,w0,w8],[w31,w4,w2,w6,w1,w0,w8],[w4,w12,w2,w6,w1,w0,w8],[w4,w2,w6,w1,w0,w8,w16],[w24,w4,w2,w6,w1,w0,w8],[w14,w4,w2,w6,w1,w0,w8],[w4,w9,w2,w6,w1,w0,w8],[w4,w9,w2,w6,w1,w0],[w4,w9,w6,w1,w0,w8],[w4,w9,w6,w1,w0],[w4,w2,w6,w1,w0,w8,w82],[w53,w4,w2,w6,w1,w0,w8],[w19,w4,w2,w6,w1,w0,w8],[w19,w4,w6,w1,w0,w8],[w4,w2,w22,w6,w0,w8],[w10,w4,w2,w6,w1,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 558 [3412526764218007775,3106106819238425591,4540459792367099691,4304334473465381875,4674471139843767183,15280145091905582013,4304522344045460539,17706949081084311743,2485349448689389440,6911898152577790015,5745605473004669893,14398614761798532033,15632627504809363915,67693791048091231,12896936145764446543,17969276698532164175,4267147119929627165,6898468306177472303,9547442040324225993,12992760745463145464,12856466284713050802,9801255526051787379,5702237981150766072,1295935800476853493,17561424672975711035,4266300076671571213,12759044112212276239,12948889414032685299,1343753563229184950,17776389108567862075,8645890403931763485,17776749733051219819,2460857102172049365,17501669462427795745,16084027837551370196,17502667874885039424,15052921320594829109,7772486435004134333,7734640666612299447,4268259031122676015,8038198632095021871,1869942955662333950,358125089824992107,17892664955127525455,8040315596777205671,3437647633524139761,18180765803095996920,10745013250903686966,11469794125199047615,18069487594426316790,7775462006936018907,16411046173197230559,15968058728007474672,1918283795334646619,13646434477915480027,5761825755657073843,17869670686013651132,4277354347877527355,1025654388820308447,4268072102137975007,16713904536620382993,14984869843030494523,16094885370912529652,17711375164960012657,2160777482103408413,10157225124558196711,13902265161821780431,13021234113455914192,6632777761234099699,6687102253922812383,12105059370924605919,14976753493516160059,15253852329030316990,2160847451866262012,885271733716585513,14973638603937518047,17865972327592623327,13020692200556321627,7418752073735937531,17960294969473545839,2157979701772015901,3034849814998277898,2301894343884251615,9190603420646442751,17383658295378529532,11664195344933838106,17874658427912370356,7711849022069109376,107]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w10,w4,w2,w6,w0,w8],[w4,w2,w41,w6,w1,w0,w8],[w4,w2,w41,w6,w1,w8],[w25,w4,w2,w6,w1,w0,w8],[w25,w4,w2,w6,w1,w8],[w4,w2,w6,w1,w0,w8,w23],[w30,w4,w2,w6,w1,w0,w8],[w4,w2,w6,w1,w0,w8,w59],[w54,w4,w2,w6,w1,w0,w8],[w54,w4,w2,w6,w1,w0],[w7,w49,w2,w6,w1,w0],[w71,w7,w3,w2,w6,w1,w0],[w7,w3,w2,w102,w6,w1,w0],[w89,w7,w3,w2,w6,w1,w0],[w7,w3,w80,w2,w6,w1,w0],[w129,w7,w3,w2,w6,w1,w0],[w7,w3,w97,w2,w6,w1,w0],[w7,w3,w2,w6,w1,w78,w0],[w145,w7,w3,w2,w6,w1,w0],[w7,w3,w58,w2,w6,w1,w0],[w35,w7,w3,w2,w6,w1,w0],[w7,w3,w2,w6,w1,w13,w0],[w31,w7,w3,w2,w6,w1,w0],[w7,w3,w12,w2,w6,w1,w0],[w7,w3,w2,w6,w1,w0,w16],[w24,w7,w3,w2,w6,w1,w0],[w14,w7,w3,w2,w6,w1,w0],[w7,w3,w2,w22,w6,w0],[w10,w7,w3,w2,w6,w1,w0],[w10,w7,w3,w2,w6,w0],[w7,w3,w2,w41,w6,w1,w0],[w25,w7,w3,w2,w6,w1,w0],[w7,w3,w2,w6,w1,w0,w23],[w30,w7,w3,w2,w6,w1,w0],[w35,w3,w4,w58,w2,w1,w0],[w3,w4,w2,w6,w1,w371,w0],[w253,w3,w4,w2,w6,w1,w0],[w3,w4,w372,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w0,w373],[w374,w3,w4,w2,w6,w1,w0],[w375,w3,w4,w2,w6,w1,w0],[w3,w4,w58,w12,w6,w1,w0],[w14,w3,w4,w58,w6,w1,w0],[w3,w4,w2,w6,w1,w376,w0],[w165,w3,w4,w2,w6,w1,w0],[w223,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w0,w224],[w377,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w164,w6,w1,w0],[w35,w3,w4,w12,w6,w1,w0],[w35,w14,w3,w4,w6,w1,w0],[w35,w3,w4,w2,w22,w0],[w25,w35,w3,w4,w2,w1,w0],[w76,w4,w2,w6,w1,w13,w0],[w76,w4,w2,w6,w1,w0],[w31,w3,w4,w2,w6,w13,w0],[w3,w4,w12,w6,w1,w13,w0],[w14,w3,w4,w6,w1,w13,w0],[w10,w3,w4,w2,w6,w13,w0],[w3,w4,w2,w163,w6,w1,w0],[w3,w4,w2,w6,w13,w0,w23],[w3,w4,w2,w6,w1,w72,w0],[w3,w4,w2,w6,w1,w0,w146],[w90,w3,w4,w2,w6,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 404 [16110772942104857565,10511292634872149921,9952375633779565556,2159979382138676143,18181277269542137770,17699087290597329437,2368765083001151404,1352680276974964209,17915847057263782647,12817238071194913610,17415947022406208240,9358436014017686301,4246998964678303220,12817012151579136223,1789820988144221427,11525266226824935343,3034858591923073734,7749477228604731871,11664172382468306287,17372871623173191347,12807628995668713457,16080369387811309809,3167153903372794801,16076473991462993707,12804228379316191153,18397450255955926519,16076505918704917377,12880082844869587040,12794615424367332849,2157704980757082801,3106219002823670668,7202539226052866879,12644965299800629019,18135850409734708730,945177266437683288,17415931989775728047,17681378406689288181,16741556986235616154,13279135859688277745,4968236178120505479,16107271817915687135,9782345585570738369,16110775023016480248,17397153759585874464,2806500905008966941,15122836323092629871,8339346113951561652,1365005269299456827,15122853425498739167,5411852001289924967,10444170476869243359,17414552181973936919,15122831834173352954,16074191296895042238,3323081144905179361,10326223936768843254,17910716821902889207,2161357908373104264,17946692717679533854,17359282707061571472,8715558054218239816,8579660469729685807,16135263451968966652,16275792991194962881,7087369429758332792,10336216471342014364,985758313958465326,17369765965916266975,18311071906023595549,610293880758038]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := [[w173,w3,w4,w2,w6,w1,w0],[w31,w3,w4,w2,w254,w1,w0],[w31,w3,w4,w2,w67,w1,w0],[w3,w4,w2,w67,w6,w1,w0],[w3,w4,w2,w67,w1,w0],[w174,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w0,w73],[w147,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w118,w0],[w31,w3,w4,w12,w6,w1,w0],[w31,w14,w3,w4,w6,w1,w0],[w31,w10,w3,w4,w2,w6,w0],[w4,w12,w2,w11,w6,w1,w0],[w4,w2,w11,w6,w1,w0],[w24,w3,w4,w12,w6,w1,w0],[w3,w4,w12,w2,w37,w1,w0],[w46,w3,w4,w12,w2,w1,w0],[w46,w3,w4,w2,w6,w1,w0],[w46,w3,w4,w2,w1,w0],[w3,w4,w12,w2,w6,w20,w0],[w3,w4,w2,w6,w1,w20,w0],[w3,w4,w2,w6,w20,w0],[w42,w3,w4,w12,w2,w6,w0],[w14,w3,w4,w12,w2,w6,w1],[w3,w4,w12,w2,w6,w1,w16],[w3,w4,w12,w6,w1,w0,w16],[w3,w4,w12,w2,w22,w6,w0],[w10,w3,w4,w12,w2,w6,w0],[w55,w4,w2,w6,w1,w0,w16],[w55,w4,w2,w6,w1,w0],[w34,w3,w2,w6,w1,w0,w16],[w34,w3,w2,w6,w1,w0],[w24,w3,w4,w2,w6,w1,w16],[w14,w3,w4,w6,w1,w0,w16],[w3,w4,w2,w22,w6,w0,w16],[w10,w3,w4,w2,w6,w0,w16],[w3,w4,w2,w233,w6,w1,w0],[w91,w3,w4,w2,w6,w1,w0],[w24,w3,w36,w2,w6,w1,w0],[w3,w36,w2,w6,w1,w0],[w3,w4,w2,w235,w6,w1,w0],[w3,w4,w2,w6,w1,w92,w0],[w24,w14,w3,w4,w2,w6,w1],[w24,w14,w3,w4,w6,w1,w0],[w24,w3,w4,w2,w22,w6,w0],[w24,w10,w3,w4,w2,w6,w0],[w14,w56,w4,w2,w6,w1,w0],[w56,w4,w2,w6,w1,w0],[w3,w4,w237,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w148,w0],[w14,w3,w4,w2,w22,w6,w0],[w10,w14,w3,w4,w2,w6,w0],[w3,w4,w2,w22,w41,w0],[w3,w4,w2,w128,w6,w1,w0],[w3,w4,w255,w2,w6,w1,w0],[w169,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w0,w166],[w256,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w167,w0],[w25,w10,w3,w4,w2,w1,w0],[w10,w3,w4,w2,w6,w0,w23],[w10,w30,w3,w4,w2,w6,w0],[w253,w10,w3,w4,w2,w6,w0],[w10,w3,w4,w2,w128,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 370 [12950398950549090783,16109642048388325219,13203279839839367921,1047364406368532150,4548065043918224047,2158897538905993695,17428667602609070447,17428714034112099000,12812492432824296122,13136751579186192164,16077277554362152630,206967666974323167,16090194948159970800,7743595168084654545,5413377265257877867,17510803573661750983,17559869057421164589,206927083373285421,3427289859652260599,12695077814872911729,17352266070217407291,17428854674489844237,2666939327379124446,13165363955523194475,16093891457182439926,18442767197868523010,13213611832748489493,3310166476378353139,2383213400721723152,2390835128646512118,8133391114078454495,3311010900454072160,16130692560396423489,3311855325184652562,3110651633338362737,10519388305127504159,10461290269395513807,3312504375994178423,9733087607588577153,13164480404571886303,12950965903795860403,13399651021086478835,8196482249927079199,16136729454765485553,1438916964481105666,4583786108282475231,8580959670952795122,2098097033986534251,3310465543577663119,2512752075736052002,16099998686232371044,16098611798046471024,1510237354324783906,16079382148310785373,1005834196110669168,16081542764922199895,8133331732665136418,7359690119134056216,2512752834046392255,16080965523298463223,8172664292687870242,8133248889000829663,431062296281884202,17789832031703054006,17468059075632493101,2914074682439184157,1318010515679]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_4 : List (List Nat) := [[w165,w10,w3,w4,w2,w6,w0],[w10,w3,w4,w255,w2,w6,w0],[w169,w10,w3,w4,w2,w6,w0],[w10,w3,w4,w2,w6,w0,w166],[w256,w10,w3,w4,w2,w6,w0],[w10,w3,w4,w2,w6,w167,w0],[w25,w10,w3,w4,w2,w0],[w3,w4,w2,w6,w238,w1,w0],[w378,w3,w4,w2,w6,w1,w0],[w25,w3,w4,w2,w41,w1,w0],[w3,w4,w2,w6,w1,w379,w0],[w25,w3,w69,w2,w6,w1,w0],[w3,w69,w2,w6,w1,w0],[w3,w4,w2,w380,w6,w1,w0],[w3,w4,w381,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w382,w0],[w33,w3,w2,w6,w1,w0,w23],[w33,w3,w2,w6,w1,w0],[w3,w4,w93,w2,w6,w1,w0],[w94,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w51,w6,w1,w0],[w3,w4,w2,w51,w1,w0,w23],[w3,w4,w2,w51,w1,w0],[w168,w3,w4,w2,w1,w0,w23],[w30,w3,w4,w2,w6,w0,w23],[w30,w70,w4,w2,w6,w1,w0],[w70,w4,w2,w6,w1,w0],[w3,w4,w2,w66,w6,w1,w0],[w3,w4,w101,w2,w6,w1,w0],[w3,w4,w2,w244,w6,w1,w0],[w7,w2,w5,w1,w17,w0,w8],[w15,w2,w5,w1,w17,w0,w8],[w4,w2,w5,w17,w13,w0,w8],[w77,w4,w2,w5,w1,w0,w8],[w4,w9,w5,w1,w17,w0,w8],[w19,w4,w5,w1,w17,w0,w8],[w54,w4,w2,w5,w17,w0,w8],[w4,w2,w5,w1,w88,w17,w8],[w4,w2,w5,w1,w88,w0,w8],[w60,w4,w2,w5,w1,w17,w8],[w149,w4,w2,w5,w1,w0,w8],[w7,w49,w2,w5,w1,w17,w0],[w7,w3,w2,w5,w1,w211,w0],[w7,w3,w212,w2,w5,w1,w0],[w7,w3,w2,w5,w17,w13,w0],[w7,w3,w65,w2,w5,w1,w0],[w77,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w88,w0],[w7,w3,w2,w5,w1,w0,w59],[w60,w7,w3,w2,w5,w1,w0],[w149,w7,w3,w2,w5,w1,w0],[w3,w4,w12,w5,w17,w13,w0],[w14,w3,w4,w5,w17,w13,w0],[w60,w3,w4,w2,w5,w13,w0],[w3,w4,w2,w5,w1,w0,w213],[w383,w3,w4,w2,w5,w1,w0],[w14,w3,w4,w65,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w384],[w3,w4,w2,w385,w5,w1,w0],[w77,w3,w4,w12,w5,w1,w0],[w4,w2,w11,w5,w1,w17,w0],[w3,w4,w2,w28,w1,w17,w0],[w127,w3,w4,w2,w5,w1,w0],[w34,w3,w2,w5,w1,w17,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_4 : LevelN true s25_T 6 s25_d_6_4 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 252 [1006852946582698434,2534956780774879959,1004967935094239967,3311609035487049975,3665691169380294499,9286324635201363848,13190465142399116832,7724482202837333490,16101263616085790198,1733307853127416114,1007523045716828639,3098742174409482008,17798491062629380831,8009667286705418162,1007173404226089662,16641221976840367928,1005902747074207611,1477426399217920808,3665669459570389007,18389005880959639854,3110794309094278189,3403346868235009071,17353408558136979340,17713246020079531053,16102354345964790317,16102635810408329010,16099079450592639265,17714751764379333809,6750365828805261069,6720547077811789661,17799402149526858603,1502187367664010285,17450883225921516017,8371614146971505535,1004358650918319025,5587740023251334536,13349478004279295827,1960457502861031346,3312449787327068085,9160593989089550244,411603330031113461,10786295933021255295,12556844813459330059,16072589769906073072,18177337006415355458,197]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_5 : List (List Nat) := [[w3,w4,w2,w5,w1,w214,w0],[w3,w36,w2,w5,w1,w17,w0],[w3,w4,w2,w5,w1,w386,w0],[w56,w4,w2,w5,w1,w17,w0],[w3,w4,w215,w2,w5,w1,w0],[w3,w4,w2,w1,w17,w257,w0],[w3,w4,w2,w1,w88,w257,w0],[w99,w3,w2,w5,w1,w0],[w3,w4,w74,w5,w1,w0],[w111,w3,w4,w5,w1,w0],[w3,w110,w2,w5,w1,w17,w0],[w60,w3,w110,w2,w5,w1,w0],[w3,w110,w2,w5,w1,w0],[w4,w2,w84,w5,w1,w0,w8],[w4,w2,w5,w1,w150,w0,w8],[w7,w27,w2,w5,w1,w0,w8],[w15,w27,w2,w5,w1,w0,w8],[w27,w4,w9,w5,w1,w0,w8],[w19,w27,w4,w5,w1,w0,w8],[w175,w7,w2,w5,w1,w0,w8],[w7,w3,w2,w5,w1,w8,w16],[w14,w7,w3,w2,w5,w1,w8],[w7,w3,w9,w2,w5,w1,w0],[w7,w3,w9,w5,w1,w0,w8],[w7,w3,w9,w5,w1,w0],[w19,w7,w3,w2,w5,w1,w0],[w19,w7,w3,w5,w1,w0,w8],[w19,w7,w3,w5,w1,w0],[w7,w3,w2,w5,w1,w8,w23],[w30,w7,w3,w2,w5,w1,w8],[w54,w7,w3,w2,w5,w1,w0],[w175,w15,w2,w5,w1,w0,w8],[w15,w3,w9,w2,w5,w1,w0],[w15,w3,w9,w5,w1,w0,w8],[w15,w3,w9,w5,w1,w0],[w15,w3,w2,w5,w1,w0,w82],[w53,w15,w3,w2,w5,w1,w0],[w19,w15,w3,w2,w5,w1,w0],[w19,w15,w3,w5,w1,w0,w8],[w19,w15,w3,w5,w1,w0],[w15,w3,w2,w5,w1,w0,w59],[w54,w15,w3,w2,w5,w1,w0],[w15,w3,w2,w387,w5,w1,w0],[w15,w3,w388,w2,w5,w1,w0],[w15,w3,w2,w5,w1,w389,w0],[w15,w3,w2,w5,w1,w13,w0],[w31,w15,w3,w2,w5,w1,w0],[w15,w3,w12,w2,w5,w1,w0],[w15,w3,w2,w5,w1,w0,w16],[w24,w15,w3,w2,w5,w1,w0],[w14,w15,w3,w2,w5,w1,w0],[w15,w3,w2,w5,w1,w0,w23],[w30,w15,w3,w2,w5,w1,w0],[w3,w4,w9,w5,w1,w13,w0],[w3,w4,w2,w5,w1,w216,w0],[w217,w3,w4,w2,w5,w1,w0],[w79,w4,w2,w5,w1,w0,w8],[w3,w4,w2,w45,w1,w0,w8],[w3,w4,w2,w5,w1,w0,w390],[w3,w4,w2,w5,w1,w391,w0],[w31,w19,w3,w4,w5,w1,w0],[w3,w4,w2,w28,w1,w0,w8],[w3,w4,w2,w5,w20,w0,w8],[w19,w3,w4,w12,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_5 : LevelN true s25_T 6 s25_d_6_5 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 191 [1005941908144125823,15568376768954472210,18266846207654969293,16098132192651304721,10591132478130222720,10059325227761899513,16109535155630870607,17722147559298691472,13276572243425360431,17594985078984667831,16139770678578974943,14591422197165572434,3311362744647548365,18155186565814607701,18401685999491485919,2290988586978922485,3310927834826210759,18157364944124907397,13809494400503993055,18181840614901796298,16970704681802126637,11523580353913827551,17771027520380911284,1598200350892881197,14079060740186229631,3310924604999692786,3521678629034659670,4503430499926364340,4110387194373628383,3904049727893375472,7124488111584062960,16070078081640477655,16070359556023777378,3313069187343120738,180291500981638]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_6 : List (List Nat) := [[w55,w4,w2,w5,w1,w0,w8],[w34,w3,w2,w5,w1,w0,w8],[w3,w4,w9,w5,w1,w0,w16],[w119,w4,w2,w5,w1,w0,w8],[w3,w36,w2,w5,w1,w0,w8],[w24,w19,w3,w4,w5,w1,w0],[w14,w3,w4,w9,w5,w1,w0],[w3,w4,w2,w68,w1,w0,w8],[w3,w4,w2,w5,w29,w0,w8],[w3,w4,w9,w5,w1,w0,w82],[w19,w3,w4,w9,w5,w1,w0],[w3,w4,w2,w5,w29,w0],[w4,w9,w11,w5,w1,w0,w8],[w3,w4,w9,w68,w1,w0,w8],[w3,w4,w9,w5,w29,w0,w8],[w75,w3,w4,w9,w5,w0,w8],[w3,w4,w9,w5,w1,w0,w59],[w54,w3,w4,w9,w5,w1,w0],[w4,w9,w11,w5,w1,w0],[w3,w4,w9,w68,w1,w0],[w3,w4,w9,w5,w1,w29,w0],[w3,w4,w9,w5,w29,w0],[w75,w3,w4,w9,w5,w0],[w3,w4,w9,w5,w1,w0,w23],[w30,w3,w4,w9,w5,w1,w0],[w108,w3,w2,w5,w1,w0,w8],[w3,w133,w2,w5,w1,w0,w8],[w53,w19,w3,w4,w5,w1,w0],[w87,w19,w4,w5,w1,w0,w8],[w19,w3,w4,w5,w1,w0,w59],[w54,w19,w3,w4,w5,w1,w0],[w19,w3,w4,w5,w1,w392,w0],[w19,w3,w4,w5,w1,w0,w23],[w30,w19,w3,w4,w5,w1,w0],[w62,w4,w2,w5,w1,w0,w8],[w33,w3,w2,w5,w1,w0,w8],[w40,w3,w4,w2,w1,w0,w8],[w99,w3,w2,w5,w1,w0,w8],[w3,w4,w74,w5,w1,w0,w8],[w111,w3,w4,w5,w1,w0,w8],[w138,w3,w4,w2,w1,w0,w8],[w27,w4,w2,w11,w5,w1,w0],[w27,w3,w4,w2,w393,w1,w0],[w27,w3,w4,w2,w5,w132,w0],[w143,w3,w4,w84,w5,w1,w0],[w7,w3,w2,w84,w5,w1,w0],[w3,w4,w12,w84,w5,w1,w0],[w27,w56,w4,w2,w5,w1,w0],[w87,w120,w3,w4,w5,w1,w0],[w7,w120,w3,w2,w5,w1,w0],[w14,w120,w3,w4,w5,w1,w0],[w394,w27,w3,w4,w2,w1,w0],[w7,w3,w2,w5,w1,w150,w0],[w27,w70,w4,w2,w5,w1,w0],[w7,w27,w49,w2,w5,w1,w0],[w7,w27,w3,w2,w5,w1,w16],[w14,w7,w27,w3,w2,w5,w1],[w7,w27,w3,w2,w5,w1,w23],[w30,w7,w27,w3,w2,w5,w1],[w395,w3,w4,w2,w5,w1,w0],[w396,w3,w4,w2,w5,w1,w0],[w76,w27,w4,w2,w5,w1,w0],[w397,w3,w4,w2,w5,w1,w0],[w398,w3,w4,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_6 : LevelN true s25_T 6 s25_d_6_6 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 224 [17633331907599331513,359056085033679785,18355654894497427467,16108203985265156084,14985215320903253602,8277343792152391154,3976100621236041713,16086284121305768176,4392261838925197682,17758501495170338061,8277570132929152301,18203490311875145207,14985215367572326189,1670269569204694518,14962082018938189775,11816164353661939195,18262905141075304428,14876197839178831149,14974485747049748976,3310289624667904496,157617319446495285,15046686742414225616,5971553400870415856,2521280076351209477,1584879822066155534,18226074644967977311,17025908967642160971,790675893121286879,17297088745153131231,16962858520118519853,3314282784094354959,4411871738147585400,16086198359537844959,9286240406085352322,12118611015251992056,3311696997004474507,18118789833302805432,5971511382160406573,18338903402528916495,16075086493714679341,16112897463398825074,16112897464741002370,1007002785552645506,70876120030057]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_7 : List (List Nat) := [[w27,w3,w4,w2,w45,w1,w0],[w27,w3,w4,w2,w28,w1,w0],[w27,w3,w4,w2,w5,w20,w0],[w34,w27,w3,w2,w5,w1,w0],[w27,w3,w36,w2,w5,w1,w0],[w33,w27,w3,w2,w5,w1,w0],[w40,w27,w3,w4,w2,w1,w0],[w7,w3,w39,w49,w5,w1,w0],[w7,w3,w39,w2,w5,w1,w0],[w7,w3,w39,w5,w1,w0],[w134,w7,w3,w49,w5,w1,w0],[w134,w7,w3,w2,w5,w1,w0],[w134,w7,w3,w5,w1,w0],[w219,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w399,w5,w1,w0],[w7,w3,w400,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w401,w0],[w7,w3,w83,w2,w5,w1,w0],[w7,w83,w2,w5,w1,w0],[w7,w3,w2,w402,w1,w0],[w7,w3,w2,w5,w1,w135,w0],[w7,w3,w2,w5,w135,w0],[w71,w3,w2,w102,w5,w1,w0],[w71,w3,w2,w5,w1,w78,w0],[w71,w7,w3,w5,w1,w13,w0],[w31,w71,w7,w3,w5,w1,w0],[w71,w7,w3,w5,w1,w0,w16],[w24,w71,w7,w3,w5,w1,w0],[w3,w80,w2,w102,w5,w1,w0],[w7,w220,w3,w2,w5,w1,w0],[w7,w3,w12,w102,w5,w1,w0],[w14,w7,w3,w102,w5,w1,w0],[w7,w3,w2,w5,w1,w403,w0],[w404,w7,w3,w2,w5,w1,w0],[w7,w3,w221,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w405,w0],[w89,w3,w80,w2,w5,w1,w0],[w89,w7,w3,w5,w1,w13,w0],[w31,w89,w7,w3,w5,w1,w0],[w89,w7,w3,w5,w1,w0,w16],[w24,w89,w7,w3,w5,w1,w0],[w3,w80,w2,w5,w1,w78,w0],[w145,w3,w80,w2,w5,w1,w0],[w7,w3,w406,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w407,w0],[w408,w7,w3,w2,w5,w1,w0],[w7,w3,w80,w12,w5,w1,w0],[w14,w7,w3,w80,w5,w1,w0],[w7,w409,w3,w2,w5,w1,w0],[w7,w3,w2,w5,w78,w13,w0],[w7,w3,w410,w2,w5,w1,w0],[w411,w7,w3,w2,w5,w1,w0],[w258,w7,w3,w2,w1,w78,w0],[w258,w7,w3,w2,w1,w0],[w30,w7,w3,w2,w5,w78,w0],[w7,w3,w222,w2,w5,w1,w0],[w7,w3,w2,w412,w5,w1,w0],[w7,w3,w413,w2,w5,w1,w0],[w145,w7,w3,w2,w5,w0,w23],[w7,w3,w414,w2,w5,w1,w0],[w7,w76,w3,w2,w5,w1,w0],[w31,w7,w3,w2,w5,w13,w0],[w7,w3,w12,w5,w1,w13,w0],[w14,w7,w3,w5,w1,w13,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_7 : LevelN true s25_T 6 s25_d_6_7 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 120 [13524836905153114767,13814723369010852535,10583320552032185855,17407221259046979312,2254383612640045357,13744337213357370872,16941962771599592958,10583208564386396971,17883215505292509110,17345775453325883423,10012294417049680720,14496512951264645855,1008013966248497909,3673152848651280281,13396289095838176303,13741484647219015153,3671228461637040050,16111924528931619577,3159607161776724624,17488896872194170747,6168838547164564013,94114479469913]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_8 : List (List Nat) := [[w7,w3,w2,w5,w13,w0,w23],[w7,w3,w2,w5,w1,w72,w0],[w7,w3,w2,w5,w1,w0,w146],[w90,w7,w3,w2,w5,w1,w0],[w173,w7,w3,w2,w5,w1,w0],[w7,w415,w3,w2,w5,w1,w0],[w7,w3,w79,w2,w5,w1,w0],[w31,w7,w3,w2,w45,w1,w0],[w7,w3,w2,w45,w1,w0],[w174,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w0,w73],[w147,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w118,w0],[w31,w7,w3,w12,w5,w1,w0],[w31,w14,w7,w3,w5,w1,w0],[w7,w3,w2,w11,w5,w1,w0],[w7,w12,w2,w11,w5,w1,w0],[w7,w2,w11,w5,w1,w0],[w47,w7,w12,w2,w5,w1,w0],[w24,w7,w3,w12,w5,w1,w0],[w7,w3,w12,w2,w28,w1,w0],[w7,w3,w2,w28,w1,w0],[w7,w3,w12,w2,w5,w20,w0],[w7,w3,w2,w5,w1,w20,w0],[w7,w3,w2,w5,w20,w0],[w42,w7,w3,w12,w2,w5,w0],[w14,w7,w3,w12,w2,w5,w1],[w7,w3,w12,w2,w5,w1,w16],[w7,w3,w12,w5,w1,w0,w16],[w3,w195,w2,w5,w1,w0,w16],[w7,w55,w3,w2,w5,w1,w0],[w24,w7,w3,w2,w5,w1,w16],[w14,w7,w3,w5,w1,w0,w16],[w91,w7,w3,w2,w5,w1,w0],[w24,w416,w3,w2,w5,w1,w0],[w7,w3,w119,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w92,w0],[w24,w14,w7,w3,w2,w5,w1],[w24,w14,w7,w3,w5,w1,w0],[w7,w3,w56,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w148,w0],[w7,w62,w3,w2,w5,w1,w0],[w7,w3,w93,w2,w5,w1,w0],[w94,w7,w3,w2,w5,w1,w0],[w40,w7,w3,w2,w1,w0,w23],[w40,w7,w3,w2,w1,w0],[w30,w7,w3,w2,w5,w0,w23],[w7,w3,w70,w2,w5,w1,w0],[w7,w3,w2,w66,w5,w1,w0],[w7,w3,w101,w2,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w225],[w3,w417,w4,w2,w5,w1,w0],[w3,w79,w4,w2,w5,w13,w0],[w3,w4,w2,w5,w13,w0,w73],[w4,w2,w11,w5,w1,w13,w0],[w3,w4,w2,w28,w1,w13,w0],[w4,w12,w11,w5,w1,w13,w0],[w47,w4,w12,w5,w1,w13,w0],[w3,w4,w12,w28,w1,w13,w0],[w3,w4,w12,w5,w20,w13,w0],[w141,w3,w4,w12,w5,w1,w0],[w3,w4,w12,w5,w13,w0,w23],[w3,w4,w12,w5,w1,w0,w146],[w90,w3,w4,w12,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_8 : LevelN true s25_T 6 s25_d_6_8 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 142 [3133127765020512133,8875233867481077263,16103614611587814685,1093102691706336162,2161100186747492822,17416184743009116124,16107737558856722989,5971522540356368802,3313139557669404097,16134759131568594890,3670911842318679970,3310918282812993017,17849189538513215275,16071990241109429037,6409417033501242034,3312858081195897567,16116744766178385691,3313119765403138978,4826047706772470155,16108019034101854969,3133146254572124560,9780044738852163451,10667894699703793048,16117026209404184331,14640625948906799520,15903019229221925599,4239903732934]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_9 : List (List Nat) := [[w3,w36,w2,w5,w1,w13,w0],[w14,w3,w4,w5,w13,w0,w23],[w90,w14,w3,w4,w5,w1,w0],[w62,w3,w4,w2,w5,w13,w0],[w3,w4,w2,w5,w72,w0,w23],[w4,w2,w5,w1,w13,w61,w0],[w3,w4,w2,w1,w13,w116,w0],[w3,w4,w2,w5,w1,w61,w0],[w4,w2,w5,w1,w72,w61,w0],[w4,w2,w5,w1,w61,w0],[w250,w4,w2,w5,w1,w72,w0],[w3,w4,w2,w1,w72,w116,w0],[w3,w4,w2,w5,w72,w20,w0],[w112,w3,w4,w2,w5,w1,w0],[w112,w4,w2,w5,w1,w0],[w226,w3,w2,w5,w1,w0],[w3,w136,w2,w5,w1,w13,w0],[w3,w418,w4,w2,w5,w1,w0],[w90,w3,w136,w2,w5,w1,w0],[w3,w136,w2,w5,w1,w0],[w3,w227,w4,w2,w5,w1,w0],[w3,w79,w4,w2,w45,w1,w0],[w3,w79,w4,w2,w254,w1,w0],[w3,w419,w4,w2,w5,w1,w0],[w420,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w45,w1,w0,w73],[w3,w4,w2,w45,w1,w118,w0],[w31,w139,w3,w4,w2,w1,w0],[w31,w14,w3,w4,w45,w1,w0],[w139,w3,w4,w2,w1,w0],[w3,w4,w2,w45,w1,w0,w16],[w14,w3,w4,w2,w45,w1,w0],[w3,w113,w4,w2,w5,w1,w0],[w113,w4,w2,w5,w1,w0],[w31,w114,w3,w2,w5,w1,w0],[w228,w3,w4,w2,w5,w1,w0],[w114,w3,w2,w5,w1,w0,w73],[w114,w3,w2,w5,w1,w0],[w3,w4,w12,w5,w1,w0,w73],[w14,w3,w4,w5,w1,w0,w73],[w3,w421,w4,w2,w5,w1,w0],[w3,w229,w2,w5,w1,w0],[w147,w14,w3,w4,w5,w1,w0],[w3,w4,w2,w5,w1,w230,w0],[w31,w34,w3,w2,w5,w1,w0],[w14,w422,w3,w4,w5,w1,w0],[w3,w4,w2,w11,w28,w1,w0],[w3,w4,w2,w11,w5,w20,w0],[w42,w3,w4,w2,w11,w5,w0],[w3,w4,w2,w11,w37,w1,w0],[w4,w2,w11,w28,w1,w0],[w4,w2,w11,w5,w1,w20,w0],[w4,w2,w11,w5,w20,w0],[w42,w4,w2,w11,w5,w0],[w14,w4,w2,w11,w5,w1,w0],[w4,w12,w11,w5,w1,w0,w16],[w4,w12,w2,w11,w37,w1,w0],[w4,w2,w11,w5,w1,w0,w16],[w4,w2,w11,w37,w1,w0],[w4,w2,w11,w5,w1,w251,w0],[w252,w4,w2,w11,w5,w1,w0],[w87,w4,w2,w11,w5,w1,w0],[w4,w2,w11,w5,w1,w0,w23],[w30,w4,w2,w11,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_9 : LevelN true s25_T 6 s25_d_6_9 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 198 [2711413108139310908,3312221792980033389,8794951708434415595,17420731552025912031,17564846833597885485,4336402060427495949,3310391685463458527,11100807803095698508,18059680092757008607,13406651911824288301,17986427891702692313,3311191803031396125,14042091048398096236,13824377359649698343,14042086898729219683,11253923047359323640,3311450706733298367,10509588564384210812,12406849216840670713,17986427894387046243,15619291979242777645,17354446050436763614,14052039033251426077,16069617522851274500,16104832422528230402,17782128672760528322,14041956493907979309,11591984937058512383,131412624471109111,3313139555283161823,16131645374872084253,14673535981180551106,7867214410124439025,8277400379670909663,3312629385399097854,13631827430718860445,17356079102848662923,7848980280879600685,15194895313861858015,530922620188367]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_10 : List (List Nat) := [[w47,w4,w2,w28,w1,w0],[w47,w4,w2,w5,w1,w20,w0],[w47,w4,w2,w5,w20,w0],[w47,w42,w4,w2,w5,w0],[w47,w4,w12,w5,w1,w0,w16],[w3,w4,w12,w5,w1,w92,w0],[w85,w3,w4,w12,w2,w1,w0],[w3,w4,w2,w28,w1,w20,w0],[w3,w4,w2,w28,w20,w0],[w42,w3,w4,w2,w28,w0],[w14,w3,w4,w2,w28,w1,w0],[w3,w4,w12,w28,w1,w0,w16],[w85,w3,w4,w2,w1,w0],[w3,w4,w2,w28,w1,w0,w16],[w3,w4,w2,w28,w1,w0,w23],[w30,w3,w4,w2,w28,w1,w0],[w14,w3,w4,w2,w5,w20,w0],[w3,w4,w12,w5,w20,w0,w16],[w259,w3,w4,w2,w5,w1,w0],[w259,w3,w4,w2,w5,w20,w0],[w3,w4,w2,w5,w20,w0,w16],[w42,w3,w4,w12,w5,w0,w16],[w34,w3,w12,w2,w5,w1,w0],[w38,w3,w4,w2,w5,w1,w0],[w38,w3,w4,w2,w5,w1],[w34,w3,w12,w5,w1,w0,w16],[w38,w3,w4,w12,w5,w1,w0],[w38,w3,w4,w5,w1,w0,w16],[w38,w3,w4,w5,w1,w0],[w91,w3,w4,w12,w5,w1,w0],[w33,w3,w12,w2,w5,w1,w0],[w40,w3,w4,w12,w2,w1,w0],[w3,w4,w12,w66,w5,w1,w0],[w34,w55,w3,w2,w5,w1,w0],[w91,w34,w3,w2,w5,w1,w0],[w24,w34,w3,w2,w5,w1,w0],[w34,w3,w423,w2,w5,w1,w0],[w34,w3,w2,w5,w1,w424,w0],[w34,w3,w2,w5,w1,w0,w23],[w30,w34,w3,w2,w5,w1,w0],[w3,w36,w2,w5,w1,w0,w16],[w91,w14,w3,w4,w5,w1,w0],[w33,w3,w2,w5,w1,w0,w16],[w3,w4,w93,w5,w1,w0,w16],[w40,w3,w4,w2,w1,w0,w16],[w3,w425,w4,w2,w5,w1,w0],[w3,w119,w36,w2,w5,w1,w0],[w3,w36,w2,w5,w1,w92,w0],[w24,w14,w3,w36,w5,w1,w0],[w234,w3,w36,w2,w5,w1,w0],[w426,w3,w36,w2,w5,w1,w0],[w14,w3,w36,w2,w5,w1,w0],[w3,w36,w2,w5,w1,w0,w23],[w30,w3,w36,w2,w5,w1,w0],[w236,w3,w4,w2,w5,w1,w0],[w14,w3,w4,w5,w1,w92,w0],[w24,w38,w3,w4,w5,w1,w0],[w14,w38,w3,w4,w5,w1,w0],[w24,w33,w3,w2,w5,w1,w0],[w24,w94,w3,w4,w5,w1,w0],[w24,w40,w3,w4,w2,w1,w0],[w427,w14,w3,w4,w2,w1,w0],[w428,w3,w4,w2,w5,w1,w0],[w14,w33,w3,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_10 : LevelN true s25_T 6 s25_d_6_10 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 134 [16042630212079398909,1580960141097693392,18018321627536552287,16101229921232335583,17790027073658543042,16104359851619987501,16108863425981235890,3310621674766726146,3312928448479158075,1102025093688551086,1143401885954092533,3247063304012750691,18006199576598475487,16347945653074075437,17506300017444257500,16086626967278811949,3311521074456163570,17500986150338355118,84993291957775857,17920631673305166559,2713663064576621869,2174660984483753462,12365393720054309599,17500967628983631572,3312586839396030906,18091767886001659823,17500883652623453997,17234708369574538749,7461887200891630877]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_11 : List (List Nat) := [[w40,w14,w3,w4,w2,w1,w0],[w14,w3,w4,w101,w5,w1,w0],[w33,w62,w3,w2,w5,w1,w0],[w40,w62,w3,w4,w2,w1,w0],[w168,w62,w3,w4,w2,w1,w0],[w33,w3,w93,w2,w5,w1,w0],[w94,w33,w3,w2,w5,w1,w0],[w40,w33,w3,w2,w1,w0],[w33,w3,w245,w2,w5,w1,w0],[w33,w3,w2,w429,w5,w1,w0],[w33,w3,w430,w2,w5,w1,w0],[w40,w3,w4,w93,w2,w1,w0],[w3,w4,w2,w246,w5,w1,w0],[w40,w94,w3,w4,w2,w1,w0],[w3,w247,w4,w2,w5,w1,w0],[w3,w115,w4,w2,w1,w0,w23],[w3,w115,w4,w2,w1,w0],[w3,w4,w2,w66,w5,w0,w23],[w30,w137,w3,w2,w5,w1,w0],[w248,w3,w4,w2,w5,w1,w0],[w137,w3,w2,w5,w1,w0],[w3,w4,w2,w431,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_11 : LevelN true s25_T 6 s25_d_6_11 := levelStep_fast (nl := 511) (nx := s25_x_5) (decHints s25_P 42 [16104857834071797240,301160649531506674,278959560147001224,13781932810266927010,17450484117745140,17511085633731239782,8371617033189535805,131453070927962335]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (((s25_d_6_0 ++ (s25_d_6_1 ++ s25_d_6_2)) ++ (s25_d_6_3 ++ (s25_d_6_4 ++ s25_d_6_5))) ++ ((s25_d_6_6 ++ (s25_d_6_7 ++ s25_d_6_8)) ++ (s25_d_6_9 ++ (s25_d_6_10 ++ s25_d_6_11))))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 (LevelN_append s25_l_6_1 s25_l_6_2)) (LevelN_append s25_l_6_3 (LevelN_append s25_l_6_4 s25_l_6_5))) (LevelN_append (LevelN_append s25_l_6_6 (LevelN_append s25_l_6_7 s25_l_6_8)) (LevelN_append s25_l_6_9 (LevelN_append s25_l_6_10 s25_l_6_11))))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 726 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w18,w4,w2,w32,w5,w1,w0],[w4,w2,w32,w5,w1,w0,w8],[w7,w3,w2,w32,w5,w1,w0],[w31,w3,w4,w2,w32,w5,w1,w0],[w3,w4,w12,w2,w32,w5,w1,w0],[w24,w3,w4,w2,w32,w5,w1,w0],[w3,w4,w2,w5,w1,w171,w0],[w142,w3,w4,w2,w32,w5,w1,w0],[w142,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w86,w32,w5,w1,w0],[w3,w4,w2,w86,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w82],[w117,w3,w4,w2,w32,w5,w1,w0],[w117,w3,w4,w2,w5,w1,w0],[w87,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w32,w5,w1,w0,w23],[w30,w3,w4,w2,w32,w5,w1,w0],[w18,w3,w4,w2,w5,w1,w100,w0],[w3,w4,w2,w5,w1,w100,w0],[w131,w3,w4,w2,w5,w1,w0],[w143,w3,w4,w2,w5,w1,w0],[w18,w3,w4,w2,w5,w1,w0,w52],[w3,w4,w2,w5,w1,w0,w52],[w53,w3,w4,w2,w5,w1,w0],[w18,w3,w144,w4,w2,w5,w1,w0],[w3,w144,w4,w2,w5,w1,w0],[w18,w4,w2,w6,w1,w0],[w7,w18,w3,w2,w5,w1,w0],[w18,w3,w4,w2,w5,w1,w13,w0],[w18,w3,w4,w2,w5,w1,w0,w16],[w14,w18,w3,w4,w2,w5,w1,w0],[w18,w3,w4,w2,w5,w1,w0,w23],[w30,w18,w3,w4,w2,w5,w1,w0],[w4,w2,w6,w1,w17,w0],[w4,w2,w6,w1,w0,w8],[w7,w3,w2,w6,w1,w0],[w3,w4,w58,w2,w6,w1,w0],[w35,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w13,w0],[w31,w3,w4,w2,w6,w1,w0],[w3,w4,w12,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 726) (nx := s25_x_6) (decHints s25_P 1128 [16209775430756962785,17667355647437161489,2237478679500249869,6909360274469861566,127842359950955508,13708688001397232671,16001023513111426800,12745667634358116603,17659722649891747762,10019932201970773795,17681091589070451775,15820865438246920112,18226336758781428922,4900756081607413945,17531544986150659943,834012963916156805,5150541731234658571,11821739004651458468,4592279586920264287,5468198923462374465,12775387526365073371,6849494566800459764,14631615441950520500,7377317801893102143,16984274493075468511,10428447170225037120,4856964364832732171,5453175381095144355,803884909299256639,76729638221558655,16077528805847299687,795894360644514608,6578425666740843593,18352414064576411060,12750997073956941107,3406027878502299199,18182430136064749576,10428567568082467580,3544614815503802123,10355739272826825583,10426036709965070254,17938013748885587712,17586457553738336752,14172828809013813056,8099267014176738193,6558138307021086775,8213544325795079344,13195436939173387008,1291333934362000315,1006985500593994516,7316558587148708,12682316472885133633,12684828203088392349,15780818716036916852,4674696673823473887,6564417571384955640,1459606842941266753,17564283738821719655,12825248739251650676,8074673738274107665,13248005962296819581,17978215728177706995,13596926306665918385,17859903686690238396,3442715079072313265,9188733090120594362,12713445682146703322,5703522786329072883,17860083838101027786,8001678213244747204,3106106801619983316,6871190543698459515,13695195181067765756,3580847891306901729,13620844299010444784,17338922976828699807,6484017702390175005,828392306587201551,18284454516275184495,15560548590064324473,17777594911552959010,934323062335643557,2819941806221699487,2382919855039117983,7052624882061926174,14119572353460153599,3225688717180767020,14119572356002401343,14119572356002402175,8205430476133758575,16095018258767085012,2160164176404543601,18334681616618741687,15968911948636475244,17923147050698455759,16107157030216785782,15616140089724811649,5753909128059538685,1950373991661043167,656945973037227803,2158229034094165663,18419587862534781769,3144342541007239420,12806015346896123918,13238491491856021489,10057065360340290295,3094447766026097119,2157683677701217784,13015930118426458154,8159140034407063431,13897980966639975281,17843095426258170808,3137898379609082893,16077459303480017119,11664083865843427473,2158543266599025400,7707807268135612362,8606467806989361631,16121776102084100319,16079673788679240640,16080979820130726065,1005905664383251377,6940292938296397484,1005553822288706687,11664053589776588716,17760822500849051239,10664455264278712208,18167451777231944738,18175678937532268481,2497560421535853448,16941976313632270447,12817069450322451954,13969921685689135713,1445436629285047026,9417490763454562545,16097670119411557048,9726018036155938753,13970072567392717042,9515909139423510781,13470873893356035976,15122888609346037135,4264428449410391537,13021541822868164427,1004409228519411186,11664283001441869574,16095053587407511034,16108564369492539089,12619907441944492497,15789047112448800191,10880364509191338927,18136244051561545647,16121609162257840902,16121509741265139825,2157485558159241697,12622423116735261657,15933160307656891901,861789240126525919,7629625045223465439,12546450815510163935,495579]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w24,w3,w4,w2,w6,w1,w0],[w14,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w22,w6,w0],[w10,w3,w4,w2,w6,w1,w0],[w10,w3,w4,w2,w6,w0],[w3,w4,w2,w41,w6,w1,w0],[w25,w3,w4,w2,w6,w1,w0],[w3,w4,w2,w6,w1,w0,w23],[w30,w3,w4,w2,w6,w1,w0],[w4,w2,w5,w1,w17,w0,w8],[w7,w3,w2,w5,w1,w17,w0],[w3,w4,w2,w5,w17,w13,w0],[w3,w4,w65,w2,w5,w1,w17,w0],[w3,w4,w65,w2,w5,w1,w0],[w77,w3,w4,w2,w5,w1,w17,w0],[w77,w3,w4,w2,w5,w1,w0],[w3,w4,w12,w2,w5,w1,w17,w0],[w3,w4,w2,w5,w1,w17,w0,w16],[w24,w3,w4,w2,w5,w1,w17,w0],[w14,w3,w4,w2,w5,w1,w17,w0],[w3,w4,w2,w5,w1,w88,w17,w0],[w3,w4,w2,w5,w1,w88,w0],[w3,w4,w2,w5,w1,w0,w59],[w60,w3,w4,w2,w5,w1,w17,w0],[w60,w3,w4,w2,w5,w1,w0],[w149,w3,w4,w2,w5,w1,w0],[w27,w4,w2,w5,w1,w0,w8],[w7,w3,w2,w5,w1,w0,w8],[w15,w3,w2,w5,w1,w0,w8],[w15,w3,w2,w5,w1,w0],[w3,w4,w2,w5,w1,w13,w0,w8],[w31,w3,w4,w2,w5,w1,w0,w8],[w3,w4,w12,w2,w5,w1,w0,w8],[w3,w4,w2,w5,w1,w0,w8,w16],[w24,w3,w4,w2,w5,w1,w0,w8],[w14,w3,w4,w2,w5,w1,w0,w8],[w3,w4,w9,w2,w5,w1,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 726) (nx := s25_x_6) (decHints s25_P 1066 [3105020678929846747,14626814041091989983,11664124671601851567,12677102930040321644,3602232904445824810,17055091755965067471,18438264060105399024,17379142412028284701,1564355396508532509,17491788400549556913,6853905111679220491,13024321214643903986,6600578374221230565,17487465318408942047,10370415516629072413,17428928487493729013,1089458732288384496,17874647243900252904,10268737246021029804,16071362340433469919,2157771638683074513,16618034092925395583,17489872851613192481,17428678898525265722,18298652841636684331,2460928917916086045,2157958874623060418,17445289058241780808,7072373391140846365,206920404099400415,9637522848878750146,17654918955987567327,207007450520510509,11285046511228956152,17999130839814957512,7519877076712594620,2158842177556052072,17933860442890954282,206917543965699869,8448998580407418731,7780706569883315185,13793390420924233407,17424672334560490166,16116727148728753421,3310904250899233794,7119942516998088416,206917548260679014,3105085911786532718,17371192097321784031,2157983652542098701,1359888204476637130,2158370871056543219,12894825242667934447,16086028784869816822,4399448592844978305,5340691712042667510,206884305289746678,16340458947739659771,15128988321894485233,9419325925283630360,2158933821719705643,16116967648900543004,16109707855239522322,17793473598135859730,2431699428598792493,5616320740028768018,3311429043155046733,7850300894656827138,8020104039752674806,2783751806441692707,1018079742540251871,3311309967750013663,3311872921193746258,5752496096305930098,3312717343105167645,4210797679357386658,13700758283322866959,5778926514270498993,6147894358277325237,3311574189050372831,9417927182173351715,5993715178428651563,15560777234141033183,6900960347899900706,3311053965691641685,18014708649761628035,1373785091599213357,17924147356406451699,13356847419273201181,17784960148853164944,76846475711095597,10086993198950047491,11457506215706233344,4940643100162892968,17645998291786364519,17857018250722079533,1005566115727990672,10445029708320006029,13767859062471581604,4818581137031179775,7052360136840654323,18033631364246593367,17817048309934941229,10677459277184163596,16090572979493009823,3045242185704357217,6715251302158946527,12660232044311719699,18073190545403509495,7728985545073771309,15964449931762496983,16078125556089544527,4818746842933794098,11818804616060800940,18061306383407399647,17714333187521027341,10462735685933594141,16071962982257545951,1240572854727710848,16532482180888591011,11758324900493266417,795902449774350559,5574799549709435913,3665874081529098061,2679076426906144247,1904799638963663903,1005519738250328350,5971602878980349917,16126206663592096023,1968916160162627280,16076474046791868187,16126340429340848930,3313051596118422610,17811689444757135285,7124682713412591506,16075086461824119472,12926139437525455458,17951008667025060273,1953268105830144961,1969530928941507295,17753998242279150303,16111115261798479405,17495467365401229922,18258401172111961316,13596562651993005856,8277347792090873008,8277346923936280752,11290731768759513265,18324913903735918107,8277377718418353380,16093382321354252531,17496008654777611890,17442411613323734048,17568426894986020653,16079871525360980525,8277417596873755250,778686088179015500,17675767082401100511,5410563783228667693,17614386885492078031,6616055596031158317,9430283022093528560,18209586973324422645,16069196720828803117,17367037646137661570,7434873105188624157,16094540439937887728,17830559601153407601,16090184928388757549,14736586491941600113,1045643585574678010,1016543]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w3,w4,w9,w2,w5,w1,w0],[w3,w4,w9,w5,w1,w0,w8],[w3,w4,w9,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w8,w82],[w53,w3,w4,w2,w5,w1,w0,w8],[w19,w3,w4,w2,w5,w1,w0,w8],[w19,w3,w4,w2,w5,w1,w0],[w19,w3,w4,w5,w1,w0,w8],[w19,w3,w4,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w8,w23],[w30,w3,w4,w2,w5,w1,w0,w8],[w3,w4,w2,w5,w1,w0,w8,w59],[w54,w3,w4,w2,w5,w1,w0,w8],[w54,w3,w4,w2,w5,w1,w0],[w143,w27,w3,w4,w2,w5,w1,w0],[w27,w3,w4,w2,w84,w5,w1,w0],[w3,w4,w2,w84,w5,w1,w0],[w87,w27,w3,w4,w2,w5,w1,w0],[w27,w120,w3,w4,w2,w5,w1,w0],[w120,w3,w4,w2,w5,w1,w0],[w27,w3,w4,w2,w5,w1,w150,w0],[w3,w4,w2,w5,w1,w150,w0],[w149,w27,w3,w4,w2,w5,w1,w0],[w7,w27,w3,w2,w5,w1,w0],[w27,w3,w4,w2,w5,w1,w13,w0],[w31,w27,w3,w4,w2,w5,w1,w0],[w27,w3,w4,w12,w2,w5,w1,w0],[w27,w3,w4,w2,w5,w1,w0,w16],[w24,w27,w3,w4,w2,w5,w1,w0],[w14,w27,w3,w4,w2,w5,w1,w0],[w27,w3,w4,w2,w5,w1,w0,w23],[w30,w27,w3,w4,w2,w5,w1,w0],[w7,w3,w49,w2,w5,w1,w0],[w175,w7,w3,w2,w5,w1,w0],[w71,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w102,w5,w1,w0],[w89,w7,w3,w2,w5,w1,w0],[w7,w3,w80,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w78,w0],[w145,w7,w3,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w13,w0],[w31,w7,w3,w2,w5,w1,w0],[w7,w3,w12,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w0,w16],[w24,w7,w3,w2,w5,w1,w0],[w14,w7,w3,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 726) (nx := s25_x_6) (decHints s25_P 1086 [337852435443483825,5425649107740176459,16139511005579022521,11544819754794486610,17006736798245753567,16069458142334750400,3311482438099601282,17632925836112513817,17633372509255201325,17577474934781469997,17017183207535109677,13799837713613165279,17695451227072939445,16089958374561734434,16135287280325932946,17271581626587201137,13873670699271663098,17341442390101003982,13271527882038107938,17451388280257863404,3521630388064606509,3314247865681194484,3312541420450329832,4674592328790035449,4751590274278764024,11974507053954359792,1466784395356504799,3793005497080131769,4966078799257731348,17599297540985973739,17602369669978518691,9430284929435215917,11309618065822758079,3310679780115831643,17667056976567163765,4451295839421153003,3313029926276972318,5671258185703054138,17602932620554130667,1145520154420294819,4566154168950779568,14945808866210360826,3311577487684853532,16125470486684486535,3576882411654006178,7124656101032699633,11736337945432612690,7124449383485004278,3311714590331370685,16117479465296256810,4210605440910818722,3310725796581966303,15058412273151434726,306403863357477107,14978212808882812519,7124449406784689374,18348473353929150707,12690874566899137069,12889061537789718005,3310404872661844033,833369607236795173,12889095610802888927,17298397887225816899,5022322018147322669,795889247157169648,12755340979220148233,16203675348177246989,5971627068153867764,10199296294476448243,5971493776840063629,1004506176217393363,17583178981152317389,142609572098112001,8033008531524367130,13487710287111921578,14266475987637947419,12877676856231506655,8299564234959927223,16076473278766703029,3314283050315938994,2030547565998455547,3310211894117936625,16074490635020853068,17717406256750068658,12690998811713039405,18138461765704035837,17298685231750749229,15793551815880035117,1129328170385989469,1923845393372425713,16262693627123392314,1953159195687435440,16076474047297675487,14042147969167375906,16133018403104108028,5112098907482881986,16137010945841658667,14631644959937745618,3120200628669964043,13045623197576924027,12745389121908641264,1983041727018877105,827868444629081611,8866228236315204363,815910954456371935,6128004556396286687,12735004226732456971,17879163024754683376,15195019858293153665,1021753971648048637,11177421837146709771,2009715643035804383,12734456673674126047,13236841141296311792,10767594293185958583,828149894068411307,17666226586932415259,16192913190207327789,17393147484768710128,16117835451886147085,3313772876434111202,2174658841896004574,16348047053611523851,8006009452584614335,12731882721068522996,3310694242073425842,16086626944072521007,13069132619523683570,13772815919919083088,17500802278114668017,10317169446319173111,16113648535660050475,10761842988684106482,17343837965555534677,13295399000284585773,819623104796840114,3311833673916805605,17344891783160717277,2158719573951209005,1946383748990630057,17678071362793571295,3135270961585008701,4464562832591282008,279082705545846624,12732506138809856185,17488974593169309169,3110730395603746877,17311271835267105759,18361983895889515487,4464628064241172013,806493918200812832,10105846614349287609,16091711062086196108,14726519479709316627,4466692182201204173,4465241050560830337,16092120942844541857,4466748257162099475,9003045254144974816,17303919527153828831,16136747075539767869,16112660846234959826,18293867809982755363,1977908979126211885,17375976988047778783,5926165110771892797,17685703861226666795,8232004128815669821,1986923218574486443,5960434610080322527,4773240565766104031,11212799986165276587,4465340883030372783,11028104091806195522,16076500452855716619,16092126418153682211,10155966759593442595,6880511010230559455,5971770966776215039,3548260378915581434,18024495677987296223,45629]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_3 : List (List Nat) := [[w7,w3,w2,w5,w1,w0,w23],[w30,w7,w3,w2,w5,w1,w0],[w76,w3,w4,w2,w5,w1,w13,w0],[w76,w3,w4,w2,w5,w1,w0],[w31,w3,w4,w2,w5,w13,w0],[w3,w4,w12,w2,w5,w1,w13,w0],[w3,w4,w12,w5,w1,w13,w0],[w24,w3,w4,w2,w5,w1,w13,w0],[w14,w3,w4,w5,w1,w13,w0],[w3,w4,w2,w5,w13,w0,w23],[w3,w4,w2,w5,w1,w72,w13,w0],[w3,w4,w2,w5,w1,w72,w0],[w3,w4,w2,w5,w1,w0,w146],[w90,w3,w4,w2,w5,w1,w13,w0],[w90,w3,w4,w2,w5,w1,w0],[w173,w3,w4,w2,w5,w1,w0],[w31,w3,w79,w4,w2,w5,w1,w0],[w3,w79,w4,w2,w5,w1,w0],[w31,w3,w4,w2,w45,w1,w0],[w3,w4,w2,w45,w1,w0],[w174,w3,w4,w2,w5,w1,w0],[w31,w3,w4,w2,w5,w1,w0,w73],[w3,w4,w2,w5,w1,w0,w73],[w147,w3,w4,w2,w5,w1,w0],[w31,w3,w4,w2,w5,w1,w118,w0],[w3,w4,w2,w5,w1,w118,w0],[w31,w3,w4,w12,w5,w1,w0],[w31,w3,w4,w2,w5,w1,w0,w16],[w31,w14,w3,w4,w2,w5,w1,w0],[w31,w14,w3,w4,w5,w1,w0],[w3,w4,w12,w2,w11,w5,w1,w0],[w3,w4,w2,w11,w5,w1,w0],[w4,w12,w2,w11,w5,w1,w0],[w4,w2,w11,w5,w1,w0],[w47,w4,w12,w2,w5,w1,w0],[w24,w3,w4,w12,w5,w1,w0],[w3,w4,w12,w2,w28,w1,w0],[w3,w4,w2,w28,w1,w0],[w3,w4,w12,w2,w5,w1,w20,w0],[w3,w4,w12,w2,w5,w20,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_3 : LevelN true s25_T 7 s25_d_7_3 := levelStep_fast (nl := 726) (nx := s25_x_6) (decHints s25_P 1081 [3312404066729930229,1968967978400800534,17455377455744164831,9237972457094579167,17380481139481477816,4464530946809733949,17596653477626729779,5998229571308843821,3136804845705036767,6150776757127689183,18099388983942750687,2950142895371187592,7427334707974053450,8304058007699891062,14965707316525822687,18229651129076008015,16139509025915010218,2459004088080003331,6148124809403169075,18208965836623971295,4464204259867243487,16090476490553286611,4463316633916786738,13854162296629354288,14106481430175281971,17529099624055173124,4324366404114400317,4342371928959569199,13175618121228005855,15798466140524326725,4890702791380819782,3339493751471742455,16079044684484510687,4890814766878688835,11834882826334838441,18030771628639730940,4890650547056493729,4890660997214518780,17496688011658845983,6043662767518408765,1086843029944584032,4946018109134748726,2683566215552301231,8087886389337996788,16088333362226313545,5360523149752681283,13849628050341186079,14352398427585006147,830137810396897169,4917353771244231069,5484808489978521200,16104940372401189087,4463536121933218883,8531863407307592853,16128229464524178596,13809511937705093379,4679767957458599415,834309247834170383,7380084633550010635,16124362157511374783,1005642883421568882,171017205276991419,16293616223949312991,17671545380249018481,13852501291965479343,4540165081592242690,2478069610270297588,11592238150589669150,17503273099936411133,16069797704915669053,16069158076378129507,12734228114779796835,1126030776207868048,16158338033719930118,14990851343533364191,13555261839677579094,15592551661050991551,13333911486985007329,11762833108621475312,4351566904983225887,7451142077900142111,1213225254930039722,43066489156078345,12637646601360664071,89502242001849850,12970177673224384512,4601585837727024671,834506094279909147,302921036369948857,5404331253312157296,13131916228971135747,4463859073657008608,3908551425646592033,7059059761548286991,4464790184519820255,4950565826661669671,15203360651721073631,4466778855386841139,7790415867183149105,4464320534061465073,14173689276154556503,64386503353156785,13020700230206311168,2254918226040768196,837285660663674034,1492011170825093305,8558640735471487760,126593650295810615,13835421993716145948,16068962681578012150,4463664268075464819,15221591355407855783,7842805377299373824,437939802550157760,7783544728086614751,16069440553386706624,4464974657709084275,16071163380384034039,16090062878775832963,17547113910118040195,16478701843082632993,1004372046063394560,4463400511715139391,9502313820130836568,4463525585346903542,9502314714772123784,757694979954638857,16091095358578373360,16177279482873186960,8592287784145797874,15123084251655696637,1082288125762878964,17295846701299482101,4464404294910593085,17298101730788897000,5836617906741315901,13948737861185263088,9430534651843456500,364599088377626578,5833504086925033958,14068664824394669870,8035511362322891968,5277643459184774238,14736868044495680479,16888790110158852,16069082562144007135,968147604641679235,16190790262396737039,15489216182713571057,19104397823849408,6897136]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_4 : List (List Nat) := [[w3,w4,w2,w5,w1,w20,w0],[w3,w4,w2,w5,w20,w0],[w42,w3,w4,w12,w2,w5,w0],[w14,w3,w4,w12,w2,w5,w1,w0],[w14,w3,w4,w12,w2,w5,w1],[w3,w4,w12,w2,w5,w1,w0,w16],[w3,w4,w12,w2,w5,w1,w16],[w3,w4,w12,w5,w1,w0,w16],[w3,w4,w12,w2,w5,w1,w0,w23],[w30,w3,w4,w12,w2,w5,w1,w0],[w55,w3,w4,w2,w5,w1,w0,w16],[w55,w3,w4,w2,w5,w1,w0],[w34,w3,w2,w5,w1,w0,w16],[w34,w3,w2,w5,w1,w0],[w24,w3,w4,w2,w5,w1,w0,w16],[w24,w3,w4,w2,w5,w1,w16],[w14,w3,w4,w5,w1,w0,w16],[w3,w4,w2,w5,w1,w0,w16,w23],[w30,w3,w4,w2,w5,w1,w0,w16],[w91,w3,w4,w2,w5,w1,w0,w16],[w91,w3,w4,w2,w5,w1,w0],[w24,w3,w119,w4,w2,w5,w1,w0],[w3,w119,w4,w2,w5,w1,w0],[w24,w3,w36,w2,w5,w1,w0],[w3,w36,w2,w5,w1,w0],[w24,w3,w4,w2,w5,w1,w92,w0],[w3,w4,w2,w5,w1,w92,w0],[w24,w14,w3,w4,w2,w5,w1,w0],[w24,w14,w3,w4,w2,w5,w1],[w24,w14,w3,w4,w5,w1,w0],[w24,w3,w4,w2,w5,w1,w0,w23],[w24,w30,w3,w4,w2,w5,w1,w0],[w14,w3,w56,w4,w2,w5,w1,w0],[w3,w56,w4,w2,w5,w1,w0],[w14,w3,w4,w2,w5,w1,w148,w0],[w3,w4,w2,w5,w1,w148,w0],[w14,w3,w4,w2,w5,w1,w0,w23],[w30,w14,w3,w4,w2,w5,w1,w0],[w62,w3,w4,w2,w5,w1,w0,w23],[w62,w3,w4,w2,w5,w1,w0],[w33,w3,w2,w5,w1,w0,w23],[w33,w3,w2,w5,w1,w0],[w3,w4,w93,w2,w5,w1,w0,w23],[w3,w4,w93,w2,w5,w1,w0],[w94,w3,w4,w2,w5,w1,w0,w23],[w94,w3,w4,w2,w5,w1,w0],[w40,w3,w4,w2,w1,w0,w23],[w40,w3,w4,w2,w1,w0],[w30,w3,w4,w2,w5,w0,w23],[w30,w3,w70,w4,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_4 : LevelN true s25_T 7 s25_d_7_4 := levelStep_fast (nl := 726) (nx := s25_x_6) (decHints s25_P 1108 [1879068274273669599,13333913620300927967,217229003713278672,11799438129529267139,6986788558987315772,10364740698135457837,10655422219799544022,559254551617466584,15331051442710697487,3269883874517252770,342509901471151631,6430560383914753034,8020021383347022412,17297829892944379389,8349398229388901472,17392620871082841594,16230395608669965546,153138346880401920,4463963335540207725,3454610519982300087,7879397154395536884,1008717539024897028,3439596993637507199,4466326043803926003,4464790823614811945,10308174199952261321,4464208059388190788,17356852201905184711,17375977039402939576,17356601650777939762,4464275129599868408,4890656573680246777,14471055021475249651,7870642416795663864,16082618376508294111,4463166452844922019,2157569625261296968,4929820885807744030,11778715212131119289,12614014882938597690,16122620519407346143,12908406831201367426,18362268456097590090,5662114651024868497,11808231643314187550,836048784861052407,859355933153736991,10426344112371207149,15321039851087399851,16077022657163165406,7506930065931891778,2111859392007502111,4464396806370311668,15127258953535313034,4466625109116468721,2585012369955466202,3315827179895257524,4630831672902258580,862795789255676127,4465759794136805599,17673303520816940114,810084587293882941,17511185236268925172,8808462338140009889,10494147852426453983,3767092258570570507,16272560633167414815,4463810359997906416,16085518599386692330,13295435185318137840,3992001338178997149,4467554196441535402,11074441575931965570,5421754100446457856,1134377131357178320,6574674916432087482,13326269211164587295,18222091449717949727,17744991349896777553,17663003586723814737,837934211014892589,827323060671527439,17339123069757733275,11808167538359922848,15712954619861917453,18003618758385377529,12123120463897406269,2279367730989495040,835938743492745754,3472275940807659705,7469817889726039007,16085203394447933543,4464245342589549715,296689554209915042,18281200504023278047,4464674380170914621,5720662015701430107,16073098511808152308,11186373180946313217,17364540930916627365,17734924910005783613,6575006915133549373,5022739931095495748,6582942270364966747,13351816053608956639,7428041464449044656,1161348236267135862,17802567991721468895,17411395507592309821,15199852201802087485,8537263811198788575,14569201340586935974,16088621345163573187,4828779933040967523,12257693035380786143,18046169431582494943,306403863364799549,8532566333311316191,15626293944725355171,18217306291446872744,16547634571645018685,4466071300587315089,13564273264047381116,6510610068229039080,17346791592710500533,16509791355410312253,18171835364058420626,17430488042231007321,9998800151203995586,18420812342115820830,5902000661081357117,13882983202032659742,17294136195953802740,13333914704496547853,249500083127448272,17296641936010010874,13564276031186012989,15266941963009784394,3992005976777265475,3311386035097912138,5350333393726553985,3175846210094285791,17881696518300548978,17486566818467812157,3036027392187043133,2199558018674614826,17743984559220728294,11109804957475061579,16725843349573858495,16089740727824891378,2172357758295077299,2431822730745864021,17413787682830761461,57645]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_5 : List (List Nat) := [[w3,w70,w4,w2,w5,w1,w0],[w30,w3,w4,w2,w66,w5,w1,w0],[w3,w4,w2,w66,w5,w1,w0],[w30,w3,w4,w101,w2,w5,w1,w0],[w3,w4,w101,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_5 : LevelN true s25_T 7 s25_d_7_5 := levelStep_fast (nl := 726) (nx := s25_x_6) (decHints s25_P 124 [15946486745429839786,3311512027505038047,8531792694428613035,4845294921182296739,17617305441652305994,17303638516033470903,16087061328355775547,4320153066867382739,4198329463561510820,1874731057637437507,1309967245511414751,11315805031926722783,3677812958807077855,14114000444918199044,6]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := ((s25_d_7_0 ++ (s25_d_7_1 ++ s25_d_7_2)) ++ (s25_d_7_3 ++ (s25_d_7_4 ++ s25_d_7_5)))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append (LevelN_append s25_l_7_0 (LevelN_append s25_l_7_1 s25_l_7_2)) (LevelN_append s25_l_7_3 (LevelN_append s25_l_7_4 s25_l_7_5)))
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 220 = s25_d_7.length := by decide +kernel
def s25_d_8_0 : List (List Nat) := [[w3,w4,w2,w32,w5,w1,w0],[w18,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w6,w1,w0],[w3,w4,w2,w5,w1,w17,w0],[w3,w4,w2,w5,w1,w0,w8],[w27,w3,w4,w2,w5,w1,w0],[w7,w3,w2,w5,w1,w0],[w3,w4,w2,w5,w1,w13,w0],[w31,w3,w4,w2,w5,w1,w0],[w3,w4,w12,w2,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_0 : LevelN true s25_T 8 s25_d_8_0 := levelStep_fast (nl := 220) (nx := s25_x_7) (decHints s25_P 827 [1125362379093309409,12486702401554551070,5408560460189314452,5557244162339719951,8388815655143427615,3810883730838663775,7133472295105066079,18320403547307312116,13672242472747495205,432617148190022608,4539979181265977590,234173948617799410,1666136245146088511,13672094908841725758,67555027182087120,1508853144076994800,5744057168449363983,1188688031520878098,12898836183828758318,3467194152367693298,2158070704453629995,2440834393999092528,9161798526473598569,17763026258256421876,17469057674194014039,2166371234331816551,5841461122684883427,6867524704892216158,3593647357758217770,17834012610102216187,16364390407284285339,2175576437034198817,8428908446844449439,16276276104905466618,17789510946148317891,14665126579282055555,12104757401468247225,10732200855226468671,18108873987832872207,2253764362713714489,18140381779956025844,8846948144761323353,18122433183223969452,8787597066598347728,17062393067780054143,5052474180323082130,1114110942079350943,2265608997088333681,2279650235346112304,17059936121828401456,18131212763191552510,18402235795506189853,7417463075151773484,17614104925604540447,17902335584111631164,17666382160907179805,17418121651863660317,13357563188030151506,17416857533529256625,13371073986966788996,16653737244958515026,13054671675130181327,14941201222339369202,4031333610299334234,17590993296395809314,8069532390678009072,6166868490179968960,2175769439825618325,9808267700649998191,2531554934975372788,17525598740812341799,14937738337492087772,1053631833100000766,17455674605760486897,17470082225207333184,3995223216836725021,9880334426237319023,16553294867403311856,2473586840699674369,2158367253841518130,16341859788758967766,14492003278712156977,2441842640477327839,729003705206170398,12943872176023511519,17631718916619362068,13006168076357159889,4344801512481829108,1048372195022171979,16117974085761272841,16082625890325827185,1094645222092007073,2158261654183413619,14564064843037716394,17307597785145913139,16071238067064533040,17343889905317825681,1110970390167952157,12817029220403496419,1133647015502277299,9204162452289971196,2160516639209159608,5412747602053676022,18224577489893962207,13454867501296495468,17636368484112473594,2158588844094649536,17334103306178519034,17009859362214704152,2158947620346946678,17074331596304555963,12722645986387812148,6393]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_1 : List (List Nat) := [[w24,w3,w4,w2,w5,w1,w0],[w14,w3,w4,w2,w5,w1,w0],[w3,w4,w2,w5,w1,w0,w23],[w30,w3,w4,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_1 : LevelN true s25_T 8 s25_d_8_1 := levelStep_fast (nl := 220) (nx := s25_x_7) (decHints s25_P 345 [4895426117935161104,16112503006917362139,10089735080359166657,12623716334117789552,10320595627914567160,15844208978317482224,2247856635604237744,11888863237324012979,18152233349870178267,10961181165363523708,10311255843935396336,2260299003165907699,1485094937233726970,4709362185008968847,12866583459430647753,17530104277609019210,12625523381165481898,4925630803956493045,17704863381677231963,6588021996967628656,13725921067845139279,14935858795823298767,17612159425872599804,8140188017616981800,15124592740864585054,2479216397386638328,10189104807655841330,15122820495993024417,11309353622379388497,17497011585981715861,2158125670506554006,18135868284848955179,12659283913682668829,16293521876409196016,17929356930575397490,3931417525579128093,5594309643069233715,15933172117909952849,16140089619003658719,2177084937040503009,17447595102661038565,17643835934349861624,12462275036803577629,16106829062615216610,17524383705925745089,209768]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8 : List (List Nat) := (s25_d_8_0 ++ s25_d_8_1)
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := (LevelN_append s25_l_8_0 s25_l_8_1)
def s25_x_8 := toC16 s25_d_8
theorem s25_n_8 : 15 = s25_d_8.length := rfl
def s25_d_9 : List (List Nat) := [[w3,w4,w2,w5,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_9 : LevelN true s25_T 9 s25_d_9 := levelStep_fast (nl := 15) (nx := s25_x_8) (decHints s25_P 39 [5978385633635144169,2241982356437022583,3434262028176322206,16713689584662503230,1060515637]) s25_cfg s25_l_8 s25_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 10 := lowSearch s25_B s25_l_9 (by decide +kernel)

def T_raw : Nat := 14974412471159922848
def wit : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [8, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s25_T) (V := 12) (p0 := 32) (p1 := 33) (p2 := 49) (p3 := 53) (by decide +kernel) (by decide +kernel) s25_B (by change LowN true s25_R s25_T 10; exact s25_L) h hlt

end PEqualNP.Outside.V_meta_130293__k12

theorem PEqualNP.Outside.V_meta_130293__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974412471159922848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974412471159922848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130293__k12.upper, PEqualNP.Outside.V_meta_130293__k12.lower⟩
