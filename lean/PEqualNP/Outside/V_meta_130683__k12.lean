import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130683__k12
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
def w0 : Nat := 11719107999768421026
def w1 : Nat := 14757395258967641292
def w2 : Nat := 11574427654092267680
def w3 : Nat := 12297829382473034410
def w4 : Nat := 723401728380766730
def w5 : Nat := 17361641481138401520
def w6 : Nat := 18374966859414961920
def w7 : Nat := 16204198715729174752
def w8 : Nat := 15914838024376868060
def w9 : Nat := 17216961135462248174
def w10 : Nat := 2459565876494606882
def w11 : Nat := 5787213827046133840
def w12 : Nat := 8574984534393648896
def w13 : Nat := 17294086455919964160
def w14 : Nat := 18446462603027742720
def w15 : Nat := 18374686483949813760
def w16 : Nat := 15046755950319947984
def w17 : Nat := 15924728286089838592
def w18 : Nat := 2450238573325123328
def w19 : Nat := 15986934255957377024
def w20 : Nat := 17447774138291909154
def w21 : Nat := 18384294162584445474
def w22 : Nat := 12249977906276641280
def w23 : Nat := 12695841072718327856
def w24 : Nat := 11529479962335703280
def w25 : Nat := 16915778314696714944
def w26 : Nat := 13889366167627297008
def w27 : Nat := 14700029562624999168
def w28 : Nat := 15348501729628968192
def w29 : Nat := 3038287259199220266
def w30 : Nat := 4539697694678990592
def w31 : Nat := 3674993371882992384
def w32 : Nat := 18432332555757604044
def w33 : Nat := 57646071807790284
def w34 : Nat := 3675217672255110912
def w35 : Nat := 14757170082422194176
def w36 : Nat := 4539644918120845056
def w37 : Nat := 17524614461899665408
def w38 : Nat := 18215934597048041472
def w39 : Nat := 17678035916428738560
def w40 : Nat := 17316428875798958160
def w41 : Nat := 12259398667934507554
def w42 : Nat := 17307386354731069488
def w43 : Nat := 13902876966512554224
def w44 : Nat := 12252616777133591050
def w45 : Nat := 9838263505978427528
def w46 : Nat := 15924971278159633664
def w47 : Nat := 17207390840222969548
def w48 : Nat := 4957412933946328268
def w49 : Nat := 6196671613727866880
def w50 : Nat := 13889313184910721216
def w51 : Nat := 3472328296227680304
def w52 : Nat := 3689292520605548544
def w53 : Nat := 14916149568230969088
def w54 : Nat := 14699973487531969536
def w55 : Nat := 14699749187159851008
def w56 : Nat := 3746713415867891712
def w57 : Nat := 3674937296789962752
def w58 : Nat := 14771525306237779968
def w59 : Nat := 18216212550151634124
def w60 : Nat := 922126094231669964
def w61 : Nat := 768438411859724970
def w62 : Nat := 12249790989299875840
def w63 : Nat := 48038393173158570
def w64 : Nat := 17293822573129236480
def w65 : Nat := 67818908009165040
def w66 : Nat := 6124988953138320640
def w67 : Nat := 1080880403494997760
def w68 : Nat := 280375465148160
def w69 : Nat := 57421771435671756
def w70 : Nat := 18413248040372076424
def w71 : Nat := 16927600444109941482
def w72 : Nat := 18429010879589711808
def w73 : Nat := 18412967080791375872
def w74 : Nat := 17316604797659443280
def w75 : Nat := 18428729679490842624
def w76 : Nat := 18389041707765399552
def w77 : Nat := 12252792698994076170
def w78 : Nat := 18398611856975790080
def w79 : Nat := 47851476196393130
def w80 : Nat := 868082074056920076
def w81 : Nat := 14703351238792891404
def w82 : Nat := 18378908608601456640
def w83 : Nat := 67555025218437360
def w84 : Nat := 12731870419501494448
def w85 : Nat := 11574515958619894000
def w86 : Nat := 4919131752989213764
def w87 : Nat := 6148820867675914240
def w88 : Nat := 723671111424475050
def w89 : Nat := 1084241614581006336
def w90 : Nat := 18446744069414584320
def w91 : Nat := 868631824516907178
def w92 : Nat := 18446744072850505728
def w93 : Nat := 17216886076041068544
def w94 : Nat := 17433986065143693312
def w95 : Nat := 18432387754677305088
def w96 : Nat := 18432107379212156928
def w97 : Nat := 18432387750385680384
def w98 : Nat := 18442521880339415040
def w99 : Nat := 17577830751884279808
def w100 : Nat := 4543849493535981312
def w101 : Nat := 16204128071568064512
def w102 : Nat := 18441958634029907712
def w103 : Nat := 18378638171690500096
def w104 : Nat := 1013027384821874432
def w105 : Nat := 1292064332603784960
def w106 : Nat := 2459715993618874368
def w107 : Nat := 18422724877111787520
def w108 : Nat := 3038428546443422378
def w109 : Nat := 18432387754677239808
def w110 : Nat := 14974203843129114624
def w111 : Nat := 4294901760
def w112 : Nat := 4544130988929712128
def w113 : Nat := 17361641477096079360
def w114 : Nat := 18441958633174204416
def w115 : Nat := 1012758004506692106
def w116 : Nat := 723401731075648170
def w117 : Nat := 18422818331321958400
def w118 : Nat := 18442505391943188480
def w119 : Nat := 17577830752739983104
def w120 : Nat := 47851480480153770
def w121 : Nat := 3689573990428311552
def w122 : Nat := 17364456269824000170
def w123 : Nat := 18229710308707663872
def w124 : Nat := 14973359358066097920
def w125 : Nat := 18394107157844655872
def w126 : Nat := 13475050461413310208
def w127 : Nat := 4919056696431345664
def w128 : Nat := 12297829379609722880
def w129 : Nat := 9857404094175248588
def w130 : Nat := 11596945993147351280
def w131 : Nat := 18422818335600213760
def w132 : Nat := 9857478860965989580
def w133 : Nat := 12250071361912897280
def w134 : Nat := 6148820870539182080
def w135 : Nat := 72057589742960640
def w136 : Nat := 18422537229990625280
def w137 : Nat := 3684788551607713536
def w138 : Nat := 19365474975141068
def w139 : Nat := 18446650250148904960
def w140 : Nat := 17721934944843857920
def w141 : Nat := 6124988955990490880
def w142 : Nat := 15982149181922607104
def w143 : Nat := 18442521884633399280
def w144 : Nat := 6124895497502064640
def w145 : Nat := 12321567105525678080
def w146 : Nat := 15982242640411033344
def w147 : Nat := 17721934949122113280
def w148 : Nat := 17721934949137842160
def w149 : Nat := 18429010054955990784
def w150 : Nat := 4539908800911572736
def w151 : Nat := 2517136888881217536
def w152 : Nat := 3526583422635012336
def w153 : Nat := 1012758004473004032
def w154 : Nat := 13902613083721826544
def w155 : Nat := 17577830755976937456
def w156 : Nat := 17153834994050531328
def w157 : Nat := 66991774614945792
def w158 : Nat := 18379470802642862064
def w159 : Nat := 17221957393072525056
def w160 : Nat := 1220564491560874224
def w161 : Nat := 17149894301426122752
def w162 : Nat := 17357137537910501376
def w163 : Nat := 18379471558557237248
def w164 : Nat := 1225072557988839168
def w165 : Nat := 16208632014795964656
def w166 : Nat := 17212945383416659968
def w167 : Nat := 17221390019268968688
def w168 : Nat := 18442505391958978800
def w169 : Nat := 18384444280279138304
def w170 : Nat := 16927529799780401152
def w171 : Nat := 13455342789180059888
def w172 : Nat := 17197745777611374592
def w173 : Nat := 3746994885677285376
def w174 : Nat := 3732638567517454080
def w175 : Nat := 13522901937598562048
def w176 : Nat := 12316969678039416832
def w177 : Nat := 18445899583495864320
def w178 : Nat := 3377703156449280
def w179 : Nat := 4222128945561600
def w180 : Nat := 17198871677519003648
def w181 : Nat := 14766927878751518720
def w182 : Nat := 48038393161973760
def w183 : Nat := 3377754696109260
def w184 : Nat := 18374966855992357632
def w185 : Nat := 18443084899871293440
def w186 : Nat := 3602879701896396
def w187 : Nat := 14703126886881165312
def w188 : Nat := 18446744073693757440
def w189 : Nat := 13892690932950368460
def w190 : Nat := 18442521884617670400
def w191 : Nat := 12658122851635756800
def w192 : Nat := 17216698428919906304
def w193 : Nat := 18443349816876662784
def w194 : Nat := 1085086039514480640
def w195 : Nat := 15987028075795709952
def w196 : Nat := 18379189044211875840
def w197 : Nat := 71776123356119040
def w198 : Nat := 2459715994191571626
def w199 : Nat := 18374966855136771840
def w200 : Nat := 18432387750385745664
def w201 : Nat := 18432387753821601792
def w202 : Nat := 18442521880339480560
def w203 : Nat := 67555029497610480
def w204 : Nat := 18378925165699399680
def w205 : Nat := 18446744073709486080
def w206 : Nat := 4557642818603974656
def w207 : Nat := 18229710309516177648
def w208 : Nat := 4543286500632887040
def w209 : Nat := 8463941507328507904
def w210 : Nat := 3472275316997554176
def w211 : Nat := 2497996591033133738
def w212 : Nat := 14920160647600668672
def w213 : Nat := 9809403670794731690
def w214 : Nat := 9847684267636293802
def w215 : Nat := 2459715996482185898
def w216 : Nat := 17216886072605147136
def w217 : Nat := 14757170083281174528
def w218 : Nat := 1229857996809437184
def w219 : Nat := 8102240645108789488
def w220 : Nat := 8608630683423735808
def w221 : Nat := 18422818331322023850
def w222 : Nat := 17577830751884345328
def w223 : Nat := 13902613084779774192
def w224 : Nat := 13522901936742858752
def w225 : Nat := 13522901936742924202
def w226 : Nat := 2459715997913776128
def w227 : Nat := 3689573994723213312
def w228 : Nat := 3684788550752010240
def w229 : Nat := 18389323178443800576
def w230 : Nat := 1229858001104338944
def w231 : Nat := 17433986069186015472
def w232 : Nat := 9570879925299882
def w233 : Nat := 2814795580091050
def w234 : Nat := 2814795580047370
def w235 : Nat := 17207878189591560192
def w236 : Nat := 67553998705459200
def w237 : Nat := 12252792696141250560
def w238 : Nat := 12252792696141294090
def w239 : Nat := 868068831611584512
def w240 : Nat := 18442240478360371200
def w241 : Nat := 18085043208171727530
def w242 : Nat := 1083695200249511850
def w243 : Nat := 17294102944567852800
def w244 : Nat := 18422724877122972330
def w245 : Nat := 17216886076613765802
def w246 : Nat := 18445331179787430570
def w247 : Nat := 2825787844242090
def w248 : Nat := 12252616777132933120
def w249 : Nat := 18442240478376099840
def w250 : Nat := 3377754696056844
def w251 : Nat := 17578393771416158208
def w252 : Nat := 17723165732147036160
def w253 : Nat := 868082077290777804
def w254 : Nat := 18377781647853486080
def w255 : Nat := 1084258158795096012
def w256 : Nat := 17654379921067234560
def w257 : Nat := 723672160828129280
def w258 : Nat := 18378064183683710976
def w259 : Nat := 18377512271794055850
def w260 : Nat := 18378077429362904268
def w261 : Nat := 1084522866219483084
def w262 : Nat := 17361376563513262080
def w263 : Nat := 18378344559148859136
def w264 : Nat := 17510262533397689088
def w265 : Nat := 12252792699004562090
def w266 : Nat := 768438414544120490
def w267 : Nat := 17578658684998975488
def w268 : Nat := 11577242444125307050
def w269 : Nat := 4503595332403200
def w270 : Nat := 14973342865391616000
def w271 : Nat := 12658122847357501440
def w272 : Nat := 1080880407521591040
def w273 : Nat := 1080863914847109120
def w274 : Nat := 17365598688180633600
def w275 : Nat := 723578340130859690
def w276 : Nat := 868294008157031628
def w277 : Nat := 1081144290312257280
def w278 : Nat := 12658210808287723520
def w279 : Nat := 18422818335611355050
def w280 : Nat := 18229445395124846592
def w281 : Nat := 2831285402402730
def w282 : Nat := 3390945413090508
def w283 : Nat := 67818907993374720
def w284 : Nat := 6194127295133777920
def w285 : Nat := 18378925161421209600
def w286 : Nat := 6194127295149568240
def w287 : Nat := 14703140132560309260
def w288 : Nat := 67555029245030640
def w289 : Nat := 12252792696309680650
def w290 : Nat := 18374966855136706560
def w291 : Nat := 6193951377315655920
def w292 : Nat := 14703351235571616780
def w293 : Nat := 868082077290728460
def w294 : Nat := 1083695200249450250
def w295 : Nat := 17361641477096141040
def w296 : Nat := 1080880407521529600
def w297 : Nat := 18437173193497903104
def w298 : Nat := 18398892593229332480
def w299 : Nat := 14766740958338875392
def w300 : Nat := 14766740961777025194
def w301 : Nat := 1128731883717984170
def w302 : Nat := 4919131755279862988
def w303 : Nat := 13546546205026091008
def w304 : Nat := 13527405906596397056
def w305 : Nat := 19215357278211276
def w306 : Nat := 5787213829741015280
def w307 : Nat := 9838338562536295628
def w308 : Nat := 9857253684420542464
def w309 : Nat := 8589208918607200256
def w310 : Nat := 1085102592318504960
def w311 : Nat := 15982393050165739468
def w312 : Nat := 18432388630850633676
def w313 : Nat := 6849798080561217280
def w314 : Nat := 4957338169437323468
def w315 : Nat := 6129680572109488128
def w316 : Nat := 11592442324797358272
def w317 : Nat := 12316969970097193164
def w318 : Nat := 12316782030918254592
def w319 : Nat := 18427509951719211008
def w320 : Nat := 54308109123907824
def w321 : Nat := 57702365930717184
def w322 : Nat := 17365019228369584332
def w323 : Nat := 13889101254044418048
def w324 : Nat := 3472540227093983472
def w325 : Nat := 57420895262343168
def w326 : Nat := 1157513409570337008
def w327 : Nat := 9847684265343451136
def w328 : Nat := 12320347721359687920
def w329 : Nat := 14770681912099602672
def w330 : Nat := 57421774858276044
def w331 : Nat := 18442240474082181120
def w332 : Nat := 67835465092300800
def w333 : Nat := 12658210808539447040
def w334 : Nat := 13892479829939060940
def w335 : Nat := 17216961134889585868
def w336 : Nat := 18441940234389998796
def w337 : Nat := 12317044736887934156
def w338 : Nat := 4238681749585920
def w339 : Nat := 9857403802117472256
def w340 : Nat := 18442521884381737200
def w341 : Nat := 12261623976390429194
def w342 : Nat := 54308109111263232
def w343 : Nat := 18392435960303321088
def w344 : Nat := 1081708339780583424
def w345 : Nat := 71777214277877760
def w346 : Nat := 18374686483966525440
def w347 : Nat := 9982802564410378762
def w348 : Nat := 14920160651023220736
def w349 : Nat := 14771526398015176704
def w350 : Nat := 47851479048563370
def w351 : Nat := 3675217675691032320
def w352 : Nat := 9570882215914154
def w353 : Nat := 9838113388281462784
def w354 : Nat := 12259548785631472298
def w355 : Nat := 18389323174165610496
def w356 : Nat := 4544130989785415424
def w357 : Nat := 13522901939891404714
def w358 : Nat := 18085043209519168250
def w359 : Nat := 868068828377776128
def w360 : Nat := 18442505387664998400
def w361 : Nat := 14771526401451098112
def w362 : Nat := 48038393162017450
def w363 : Nat := 67818907993436400
def w364 : Nat := 18398705676252610560
def w365 : Nat := 57646075230342348
def w366 : Nat := 67555029496692720
def w367 : Nat := 12252792696141905930
def w368 : Nat := 14703351235370287116
def w369 : Nat := 3002399751580330
def w370 : Nat := 1085367505901322240
def w371 : Nat := 4279173120
def w372 : Nat := 922126097452944588
def w373 : Nat := 723578337436019370
def w374 : Nat := 4955161102054640844
def w375 : Nat := 18378908604322283520
def w376 : Nat := 18446462598732840960
def w377 : Nat := 12252793383336061610
def w378 : Nat := 18377782335216724650
def w379 : Nat := 18378345431232728268
def w380 : Nat := 868294004923223244
def w381 : Nat := 18442520853841248000
def w382 : Nat := 14973571340471959500
def w383 : Nat := 18377781652142882730
def w384 : Nat := 17723071910018088960
def w385 : Nat := 18378344610688466892
def w386 : Nat := 71776119077928960
def w387 : Nat := 14703351238805474508
def w388 : Nat := 18378908608617185280
def w389 : Nat := 18442520853825519360
def w390 : Nat := 18229723554386857164
def w391 : Nat := 217017207902896128
def w392 : Nat := 11574427651397386240
def w393 : Nat := 67555025202708480
def w394 : Nat := 17365863601763450880
def w395 : Nat := 17524350575887712256
def w396 : Nat := 6148914689804861440
def w397 : Nat := 17524614458678378496
def w398 : Nat := 17294086451893370880
def w399 : Nat := 1152640033925038080
def w400 : Nat := 1148435432724299520
def w401 : Nat := 1081145321104408320
def w402 : Nat := 12658122851646898090
def w403 : Nat := 4553983652483235840
def w404 : Nat := 12658210812577120170
def w405 : Nat := 14973624117030092748
def w406 : Nat := 18445896337356278988
def w407 : Nat := 24019196580986880
def w408 : Nat := 18422818334185269930
def w409 : Nat := 12320435685142756090
def w410 : Nat := 14770959040569474300
def w411 : Nat := 12252616774280806400
def w412 : Nat := 6126308387140403200
def w413 : Nat := 3743335719367802880
def w414 : Nat := 18432388629994982604
def w415 : Nat := 18378908604574924800
def w416 : Nat := 723401731075607050
def w417 : Nat := 18442521884617670640
def w418 : Nat := 12658122851646877610
def w419 : Nat := 14757170078986272768
def w420 : Nat := 4899991164792392704
def w421 : Nat := 19140590487470284
def w422 : Nat := 1081144286285725440
def w423 : Nat := 12321754752646840320
def w424 : Nat := 12297829379609766570
def w425 : Nat := 18432387754663935744
def w426 : Nat := 3675217675677662976
def w427 : Nat := 57420898684895232
def w428 : Nat := 922337200464252108
def w429 : Nat := 1152921500311879680
def w430 : Nat := 18374686479671623680
def w431 : Nat := 12297829379620864170
def w432 : Nat := 14757395255545037004
def w433 : Nat := 17361376567555522560
def w434 : Nat := 12297829379778152970
def w435 : Nat := 14757395255733783564
def w436 : Nat := 17365599783380582400
def w437 : Nat := 17361641477111808240
def w438 : Nat := 17365863666171248640
def w439 : Nat := 57421774656946380
def w440 : Nat := 47851478880788650
def w441 : Nat := 18374966855388368640
def w442 : Nat := 67818912035696880
def w443 : Nat := 57420898684947660
def w444 : Nat := 18389041704342847488
def w445 : Nat := 868082077278194700
def w446 : Nat := 723401731065162250
def w447 : Nat := 57421774858223820
def w448 : Nat := 67555029244969200
def w449 : Nat := 4278255360
def w450 : Nat := 4042322160
def w451 : Nat := 18374966859430690800
def w452 : Nat := 18374967950353367040
def w453 : Nat := 12297829382461893120
def w454 : Nat := 17361641481122672640
def w455 : Nat := 18446744073692839680

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[1,0,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12801]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7993448358971600622
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s1_QM : List Nat := [1,16,256,4096,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [2784]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 3241515293398019324
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s2_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [1504]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3097960864808839934
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13],[0,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192]
def s3_QM : List Nat := [1,256,1024,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 10 6 64 18300341342965825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_4 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 3083886901221665484
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,64,128,512,2048,8192]
def s4_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1504]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w1,w7],[w8,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w9,w5],[w10,w1,w5],[w2,w1,w5],[w11,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 786453085251308266
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12460524401540771052
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s7_QM : List Nat := [1,2,16,256,512,4096,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 3084119997686808268
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (12297641735351828480,4,[1,3,2],false) := mkSlice (w := 17) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,5,[1,3,2,4],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(11574427654092267680,4,[1,3,4],false),(12297641735351828480,4,[1,3,2],false),(17361376567555522560,4,[0,1,3],false),(6148914691236517205,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(5787213827046133840,3,[1,3,4],false),(1085086035472220160,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(6,[(0,0,2)]),(5,[(0,0,2)]),(5,[(0,1,2)]),(4,[(0,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,22,23,25,27,29],[0,1,4,5,8,16,17,20,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912]
def s10_QM : List Nat := [1,2,16,32,256,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 15 15 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,1,0,3,4,6,5,8,7,37,16,17,18,29,30,31],[34,45,15,20,21,22,26,27,28,33,36,38,40,9,10,19],[23,24,25,32,42,43,46,35,39,41,44,47,51,52,12,11],[48,49,50,53,54,55,13,56,57,58,59,14,60,61,62,63],[64,65,66,67]]
def s10_d_4_0 : List (List Nat) := [[w12,w3,w1,w13,w14],[w12,w3,w1,w5,w15],[w3,w1,w16,w15,w6],[w3,w1,w17,w5,w6],[w18,w3,w1,w5,w6],[w3,w1,w19,w13,w6],[w3,w1,w20,w6,w14],[w3,w1,w5,w6,w21],[w22,w23,w1,w6,w14],[w24,w22,w1,w6,w14],[w1,w25,w5,w6,w14],[w22,w26,w1,w6,w14],[w22,w27,w1,w5,w14],[w1,w28,w5,w6,w14],[w29,w1,w5,w15,w6],[w30,w3,w1,w5,w15],[w31,w3,w5,w15,w32],[w33,w31,w3,w5,w15],[w34,w3,w1,w5,w15],[w3,w26,w35,w1,w6],[w36,w3,w1,w6,w14],[w3,w26,w1,w15,w6],[w3,w27,w1,w5,w15],[w3,w1,w37,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w3,w1,w5,w38,w6],[w3,w1,w13,w39,w6],[w3,w1,w13,w38,w6],[w3,w1,w40,w15,w6],[w41,w1,w5,w15,w6],[w3,w1,w42,w15,w6],[w3,w43,w1,w15,w6],[w44,w1,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 32 = s10_d_4.length := rfl
def s10_d_5_0 : List (List Nat) := [[w12,w3,w1,w5,w6,w14],[w45,w3,w1,w13,w6,w14],[w45,w3,w1,w5,w15,w6],[w3,w1,w16,w6,w14],[w3,w1,w46,w5,w6,w14],[w3,w1,w19,w5,w6],[w10,w3,w1,w13,w6,w14],[w10,w3,w1,w5,w15,w6],[w3,w1,w47,w5,w6,w14],[w48,w3,w1,w5,w6,w14],[w22,w1,w47,w5,w6,w14],[w48,w22,w1,w5,w6,w14],[w49,w22,w1,w5,w6,w14],[w22,w50,w1,w5,w6,w14],[w51,w22,w1,w5,w6,w14],[w22,w35,w1,w5,w6,w14],[w52,w22,w1,w5,w6,w14],[w29,w1,w5,w6,w14],[w30,w3,w1,w5,w6,w14],[w3,w50,w1,w5,w15,w6],[w3,w1,w53,w5,w6,w14],[w51,w3,w1,w5,w15,w6],[w31,w3,w54,w1,w5,w14],[w3,w55,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 32) (nx := s10_x_4) (decHints s10_P 78 [14359873236664744834,7531762065118314674,13081645866606611483,14322674175226002096,5228037622928749703,7185232087609721975,655601707]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w56,w3,w1,w5,w6,w14],[w57,w3,w1,w5,w6,w14],[w3,w1,w58,w5,w6,w14],[w31,w3,w1,w5,w15,w14],[w31,w3,w1,w5,w15],[w34,w3,w1,w5,w6,w14],[w52,w3,w35,w1,w5,w6],[w3,w35,w1,w13,w6,w14],[w3,w35,w1,w5,w15,w6],[w52,w3,w26,w1,w6,w14],[w3,w26,w1,w6,w14],[w3,w27,w1,w5,w6,w14],[w52,w3,w1,w13,w6,w14],[w52,w3,w1,w5,w15,w6],[w3,w1,w5,w59,w6,w14],[w60,w3,w1,w5,w6,w14],[w61,w3,w1,w13,w6,w14],[w3,w1,w13,w59,w6,w14],[w60,w3,w1,w13,w6,w14],[w3,w1,w5,w6,w32,w14],[w33,w3,w1,w5,w6,w14],[w62,w3,w1,w5,w15,w6],[w63,w3,w1,w5,w15,w6],[w3,w55,w1,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 32) (nx := s10_x_4) (decHints s10_P 63 [12721625729833595249,15832252422056598318,10382991077850991731,14196432375457208076,11265195303961488497,235]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := [[w3,w1,w5,w15,w6,w32],[w33,w3,w1,w5,w15,w6],[w57,w3,w1,w5,w15,w6],[w3,w1,w64,w5,w15,w6],[w65,w3,w1,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 32) (nx := s10_x_4) (decHints s10_P 16 [13081884878017278027,12346774]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (s10_d_5_0 ++ (s10_d_5_1 ++ s10_d_5_2))
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append s10_l_5_0 (LevelN_append s10_l_5_1 s10_l_5_2))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 53 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := [[w45,w3,w1,w5,w6,w14],[w10,w3,w1,w5,w6,w14],[w22,w3,w1,w5,w6,w14],[w22,w1,w5,w6,w14],[w66,w1,w5,w6,w14],[w3,w50,w1,w5,w6,w14],[w51,w3,w1,w5,w6,w14],[w3,w54,w1,w5,w6,w14],[w31,w3,w1,w5,w6,w14],[w3,w35,w1,w5,w6,w14],[w52,w3,w1,w5,w6,w14],[w3,w1,w13,w5,w6,w14],[w3,w1,w13,w6,w14],[w67,w3,w1,w6,w14],[w3,w1,w5,w15,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 53) (nx := s10_x_5) (decHints s10_P 426 [3704122768033582632,1020171644536259110,7371267247177785668,2749520013721764067,1471698272827126939,2604250638455284289,8971698387150577678,14656543746217511864,339568437534344411,16287235333398220094,2180833065673170497,15798953804067652576,16236380365041791252,8148175307100198768,8370806680015601777,16152204455026192609,1012680105385202033,680350309660761609,12437884479281574684,1248401128260249088,13576978722132590789,16236940528194736981,12928564594727540176,4774709859363023716,1258647851668607298,5827940583361011975,337003929011224913,2163942020464557374,16157883506399991228,16446584968472198675,10738096876625409,15690572978688123702,3833495674411995952,209888]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := [[w3,w1,w5,w15,w6],[w68,w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 53) (nx := s10_x_5) (decHints s10_P 46 [6993920209579587083,3530740012576432655,1129328210124796943,3503290563801124695,2216745697828448]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := (s10_d_6_0 ++ s10_d_6_1)
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append s10_l_6_0 s10_l_6_1)
def s10_x_6 := toC16 s10_d_6
theorem s10_n_6 : 17 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 17) (nx := s10_x_6) (decHints s10_P 46 [2315325962302169723,48302720668608076,12754699625793023068,1322728371073373]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 3082760984134691528
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,512,2048,8192]
def s11_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s11_d_3 : List (List Nat) := [[w29,w50,w1,w6],[w69,w3,w50,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w3,w50,w1,w6],[w3,w54,w1,w5,w6],[w69,w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [13724886100]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 12 [135431396068235744]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3386195639074172670
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,0,3,1]]
def s12_d_3 : List (List Nat) := [[w1,w9,w5,w6],[w3,w1,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 646276407923050744
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,64,128,2048]
def s13_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12172289627275438316
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3082995180111462344
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (12297641735351828480,4,[1,3,2],false) := mkSlice (w := 17) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false),(12297829382473034410,5,[1,3,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(11574427654092267680,4,[1,3,4],false),(12297641735351828480,4,[1,3,2],false),(17361376567555522560,4,[0,1,3],false),(6148914691236517205,4,[1,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(4919131752989213764,3,[2,3,4],false),(14757170082422194176,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(0,1,2)]),(0,[(0,0,1),(0,1,2)]),(0,[(2,0,3),(3,4,2)]),(0,[(0,1,2),(3,4,0)]),(0,[(2,1,3)]),(5,[(0,0,2)]),(2,[(1,0,1)]),(0,[(0,1,2),(2,1,3)]),(2,[(0,2,3)]),(0,[(0,1,3)]),(0,[(2,2,3),(3,4,0)]),(4,[(0,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,22,23,25,27,29],[0,1,2,4,5,16,17,18,20,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912]
def s15_QM : List Nat := [1,2,4,16,32,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 23 23 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,3,4,0,6,1,8,5,9,7,19,26,23,24,25,27],[44,28,31,11,15,29,30,33,35,36,41,43,45,46,48,10],[32,34,37,38,39,40,42,47,50,20,14,16,18,49,54,12],[13,17,21,51,52,53,22,55,56,57,58,59,60]]
def s15_d_3 : List (List Nat) := [[w3,w50,w15,w70],[w30,w1,w71,w15],[w69,w29,w72,w14],[w29,w1,w15,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w3,w50,w6,w70,w14],[w3,w1,w5,w15,w70],[w3,w1,w5,w6,w73],[w12,w3,w1,w5,w15],[w45,w3,w50,w15,w6],[w3,w1,w74,w15,w6],[w69,w29,w5,w6,w14],[w29,w1,w5,w15,w6],[w3,w1,w5,w15,w72],[w3,w1,w5,w6,w75],[w30,w3,w1,w5,w15],[w30,w1,w71,w6,w14],[w69,w50,w71,w6,w14],[w50,w1,w71,w15,w6],[w29,w1,w6,w72,w14],[w69,w29,w50,w6,w14],[w29,w50,w1,w15,w6],[w69,w3,w50,w72,w14],[w3,w50,w1,w15,w72],[w3,w50,w1,w6,w75],[w69,w30,w3,w50,w14],[w30,w3,w50,w1,w15],[w69,w3,w50,w6,w76],[w69,w3,w50,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 15 [12732717049804022192,5234234732723]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w33,w3,w50,w15,w6],[w77,w1,w5,w15,w6],[w3,w1,w40,w15,w6],[w44,w1,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 0 []) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ s15_d_4_1)
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 s15_l_4_1)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 28 = s15_d_4.length := rfl
def s15_d_5_0 : List (List Nat) := [[w3,w1,w5,w6,w70,w14],[w12,w3,w1,w5,w6,w14],[w45,w3,w50,w6,w14],[w69,w45,w3,w5,w6,w14],[w45,w3,w1,w5,w15,w6],[w22,w3,w1,w5,w15,w6],[w3,w1,w74,w6,w14],[w3,w1,w5,w6,w78],[w79,w3,w1,w5,w15,w6],[w29,w1,w5,w6,w14],[w3,w1,w5,w6,w72,w14],[w30,w3,w1,w5,w6,w14],[w69,w3,w50,w5,w6,w14],[w3,w50,w1,w5,w15,w6],[w50,w1,w71,w6,w14],[w29,w50,w1,w6,w14],[w3,w50,w1,w6,w72,w14],[w30,w3,w50,w1,w6,w14],[w69,w3,w50,w6,w14],[w3,w50,w1,w15,w6],[w80,w3,w1,w15,w6],[w69,w3,w54,w5,w6,w14],[w3,w54,w1,w5,w15,w6],[w69,w3,w1,w5,w6,w76]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 28) (nx := s15_x_4) (decHints s15_P 136 [1153121706784764336,13064180729922093489,4843768556500070578,13502543209270159211,12326856861147443452,7405648566015212471,9287000688241222157,9006245482199785998,12738080822158626988,14469416623787808901,4946282588157427914,5237937247160523771,115508]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w3,w1,w5,w6,w76],[w69,w3,w1,w5,w15,w6],[w60,w3,w1,w5,w6,w14],[w3,w1,w13,w5,w15,w6],[w77,w1,w5,w6,w14],[w3,w81,w1,w5,w6,w14],[w3,w1,w5,w6,w82],[w83,w3,w1,w5,w15,w6],[w62,w3,w1,w5,w15,w6],[w63,w3,w1,w5,w15,w6],[w3,w55,w1,w5,w15,w6],[w33,w3,w1,w5,w15,w6],[w3,w1,w64,w5,w15,w6],[w65,w3,w1,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 28) (nx := s15_x_4) (decHints s15_P 29 [9024129947845538730,5489121877264909920,14447820]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (s15_d_5_0 ++ s15_d_5_1)
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append s15_l_5_0 s15_l_5_1)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 38 = s15_d_5.length := by decide +kernel
def s15_d_6 : List (List Nat) := [[w45,w3,w1,w5,w6,w14],[w22,w3,w1,w5,w6,w14],[w79,w3,w1,w5,w6,w14],[w3,w50,w1,w5,w6,w14],[w3,w50,w1,w6,w14],[w80,w3,w1,w6,w14],[w3,w54,w1,w5,w6,w14],[w69,w3,w1,w5,w6,w14],[w3,w1,w13,w5,w6,w14],[w83,w3,w1,w5,w6,w14],[w3,w1,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 38) (nx := s15_x_5) (decHints s15_P 341 [3975431320394403408,16157543647654466931,2383107930476294320,2907448653347239765,2958321968246789995,16545019488995071403,6656973713355998576,14324649555274047525,1646910161983648582,10126276025862329366,162836033575074562,2164177836584846849,1781371890207744251,16167396959841161246,1586874097720364101,410356346155434081,437236585295637532,850225043185711536,698304623705578240,6930202141777894204,5602866150812737889,1629459090384151842,7016936786066883598,8923785128360100065,16967231793442311540,11658409512826324156,4417402386612550204,3636]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 11 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 11) (nx := s15_x_6) (decHints s15_P 35 [3835750445333415195,13477778808740973342,4373807870710062640,30]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 3074490457668634824
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,23,31),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s16_B s11_B s11_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,11,14,15,17,19,21,23,25,27,29],[0,1,2,4,5,8,9,10,12,13,16,18,20,22,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912]
def s16_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [135136]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 3093457196460944110
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s17_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 3093690292926086894
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25,27,29],[0,4,8,16,20,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def s18_QM : List Nat := [1,16,256,65536,1048576,16777216,67108864,268435456,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s18_d_4 : List (List Nat) := [[w3,w84,w1,w6,w14],[w85,w3,w1,w6,w14],[w3,w26,w1,w6,w14],[w3,w27,w1,w5,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 4 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w3,w1,w9,w5,w6,w14],[w86,w3,w1,w5,w6,w14],[w87,w3,w1,w5,w6,w14],[w3,w35,w1,w5,w6,w14],[w52,w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 4) (nx := s18_x_4) (decHints s18_P 8 [1902137408]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 5 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 5) (nx := s18_x_5) (decHints s18_P 26 [16168540716943823426,4473728166387981841]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 3074549994505305838
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,19,21,23,25,27,29],[0,4,8,16,18,20,22,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912]
def s19_QM : List Nat := [1,16,256,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [736]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 7993589096459988718
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,27,31),(3,23,31),(4,15,31)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30],[0,4,8,12,16,20,24,28,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824]
def s20_QM : List Nat := [1,16,256,4096,65536,1048576,16777216,268435456,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [40928]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 16918030148870662856
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12306273760625339080
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w3,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12306344129369533128
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],false)]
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
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,7,9,11,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,17,18,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,4,16,32,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,1,3,4]]
def s23_d_4 : List (List Nat) := [[w11,w3,w1,w6,w14],[w3,w50,w1,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 12 [19791511560496]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 17215832976402345184
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,256,512,4096,65536,262144,1048576,16777216,268435456]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_4 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 12153223803587587240
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s25_B s14_B s14_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,7,10,11,13,14,15,19,21,23,27,29,31],[0,1,2,4,6,8,9,12,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,128,1024,2048,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s25_QM : List Nat := [1,2,4,16,64,256,512,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 38553859840866440
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,11,12,13,14,15,19,23],[0,1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,2048,4096,8192,16384,32768,524288,8388608]
def s26_QM : List Nat := [1,2,4,16,32,64,256,512,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w3,w1,w5,w6,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def stop_T : Nat := 9155535515197112320
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,32,33),(1,16,18),(2,33,37),(3,16,24),(4,2,18),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,8,[3,4,0,5,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,4,1,5,2],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,4,1,0,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,7,[3,1,0,5,2],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (11574427654092267680,6,[3,4,1,5],false) := mkSlice (w := 5) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,6,[3,0,1,4,2],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,5,0,1,2],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,4,1,5,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297641735351828480,5,[3,1,5,2],false) := mkSlice (w := 17) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446462598732840960,5,[3,0,1,2],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17294086455919964160,5,[4,5,0,1],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14757395255531667456,5,[3,0,4,2],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,5,0,2],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (13889313184910721216,5,[3,4,0,5],false) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,5,1,2],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (9838263505978427528,5,[3,4,5,2],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (13835269164735971328,4,[4,5,0],false) := mkSlice (w := 14) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (11529390970613309440,4,[4,5,1],false) := mkSlice (w := 13) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9799982325021313024,4,[4,5,2],false) := mkSlice (w := 11) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9259542123273814144,4,[3,4,5],false) := mkSlice (w := 7) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1085102592571150095,5,[4,5,3,0,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3689348814741910323,5,[3,5,4,0,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (71777214294589695,5,[1,4,0,5,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361376567555522560,4,[3,1,0,5],false) := mkSlice (w := 20) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (71776119077928960,4,[1,0,5,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,4,1,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2459565876494606882,4,[3,5,4,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (57421771435671756,4,[4,0,5,2],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131752989213764,4,[3,4,5,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (217020518514230019,4,[3,5,0,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (361700864190383365,4,[3,4,1,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (47851476196393130,4,[1,4,5,2],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4629771061636907072,3,[3,4,5],false) := mkSlice (w := 6) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (38281180957114504,3,[4,5,2],false) := mkSlice (w := 3) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (11574251045037015040,3,[3,1,5],false) := mkSlice (w := 21) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (47850746051952640,3,[1,5,2],false) := mkSlice (w := 17) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,8,[3,4,0,5,2],false),(12297829382473034410,8,[3,4,1,5,2],false),(17361641481138401520,7,[3,4,1,0,5],false),(18446462603027742720,7,[3,1,0,5,2],false),(11574427654092267680,6,[3,4,1,5],false),(18446744069414584320,6,[3,0,1,4,2],false),(18374966859414961920,6,[4,5,0,1,2],false),(6148914691236517205,6,[3,4,1,5,2],false),(12297641735351828480,5,[3,1,5,2],false),(18446462598732840960,5,[3,0,1,2],false),(17294086455919964160,5,[4,5,0,1],false),(14757395255531667456,5,[3,0,4,2],false),(14699973487531969536,5,[4,5,0,2],false),(13889313184910721216,5,[3,4,0,5],false),(12249977906276641280,5,[4,5,1,2],false),(9838263505978427528,5,[3,4,5,2],false),(13835269164735971328,4,[4,5,0],false),(11529390970613309440,4,[4,5,1],false),(9799982325021313024,4,[4,5,2],false),(9259542123273814144,4,[3,4,5],false),(1085102592571150095,5,[4,5,3,0,1],false),(3689348814741910323,5,[3,5,4,0,2],false),(71777214294589695,5,[1,4,0,5,2],false),(17361376567555522560,4,[3,1,0,5],false),(71776119077928960,4,[1,0,5,2],false),(5787213827046133840,4,[3,4,1,5],false),(2459565876494606882,4,[3,5,4,2],false),(57421771435671756,4,[4,0,5,2],false),(4919131752989213764,4,[3,4,5,2],false),(217020518514230019,4,[3,5,0,4],false),(361700864190383365,4,[3,4,1,5],false),(47851476196393130,4,[1,4,5,2],false),(4629771061636907072,3,[3,4,5],false),(38281180957114504,3,[4,5,2],false),(11574251045037015040,3,[3,1,5],false),(47850746051952640,3,[1,5,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(1,[(0,1,2)]),(2,[(0,1,2)]),(6,[(0,0,3),(1,5,1)]),(9,[(3,0,1)]),(6,[(0,0,3),(3,5,1)]),(9,[(3,0,1),(1,4,2)]),(6,[(0,0,1),(0,5,3)]),(12,[(0,0,1)]),(10,[(2,0,1),(0,4,3)]),(6,[(2,0,1),(0,0,3)]),(3,[(3,0,2)]),(7,[(0,1,2)]),(0,[(2,1,3),(3,0,2)]),(1,[(2,1,3),(0,1,2)]),(4,[(2,1,3),(0,1,2)]),(0,[(3,1,3)]),(10,[(0,0,3),(3,4,1)]),(12,[(2,0,1),(3,0,1)]),(0,[(0,3,4)]),(1,[(0,3,4),(3,5,0)]),(1,[(0,3,4)]),(0,[(0,3,4),(1,5,1)]),(3,[(0,3,4),(1,5,1)]),(9,[(1,2,3)]),(10,[(0,0,3),(1,4,1)]),(0,[(0,3,4),(3,5,1)]),(10,[(2,0,1),(0,0,3)]),(0,[(0,3,4),(0,5,1)]),(0,[(0,1,4),(0,5,3)]),(3,[(0,3,4),(3,5,1)]),(9,[(2,2,3)]),(10,[(3,1,3),(3,4,0)]),(9,[(3,0,1),(2,2,3)]),(6,[(0,1,4),(3,5,0)]),(2,[(3,0,3),(0,1,4)]),(4,[(2,1,3),(3,4,0)]),(6,[(2,0,1)]),(1,[(2,1,3),(3,5,4)]),(2,[(2,1,4),(3,0,3)]),(0,[(0,2,3)]),(1,[(2,2,3)]),(9,[(3,1,2)]),(0,[(0,2,3),(1,5,1)]),(1,[(0,1,2),(1,5,3)]),(3,[(0,2,3),(1,5,1)]),(9,[(1,1,2)]),(0,[(0,2,3),(3,5,1)]),(4,[(2,1,3),(0,4,2)]),(9,[(3,1,2),(1,0,1)]),(0,[(1,0,4)]),(3,[(1,0,4)]),(4,[(0,1,2),(1,4,3)]),(9,[(3,1,2),(1,0,3)]),(3,[(3,0,4)]),(5,[(3,0,4)]),(9,[(3,0,3)]),(9,[(3,0,3),(1,1,2)]),(2,[(0,3,4),(3,5,2)]),(1,[(1,0,3)]),(1,[(2,2,3),(0,3,4)]),(10,[(0,1,2),(3,4,3)]),(1,[(0,0,1)]),(10,[(0,2,3),(0,4,1)]),(12,[(0,2,3),(0,4,1)]),(0,[(0,2,3),(1,5,0)]),(1,[(2,0,3),(1,5,3)]),(3,[(0,2,3),(1,5,0)]),(5,[(1,0,1)]),(9,[(1,0,1)]),(1,[(0,3,4),(1,0,3)]),(1,[(2,0,3),(0,3,4)]),(6,[(0,1,2),(3,5,0)]),(12,[(0,1,2),(3,4,0)]),(9,[(1,1,2),(1,0,1)]),(9,[(3,0,2),(1,0,1)]),(6,[(3,0,1)]),(10,[(3,0,1)]),(12,[(3,0,1)]),(16,[(3,0,1)]),(9,[(2,0,2),(1,4,1)]),(1,[(2,1,3)]),(2,[(0,3,4),(3,5,1)]),(4,[(2,1,3)]),(11,[(1,0,1)]),(1,[(1,0,3),(3,1,3)]),(2,[(2,0,4)]),(1,[(2,0,3),(3,5,2)]),(1,[(2,0,3),(3,5,4)]),(1,[(2,0,3)]),(7,[(3,0,2)]),(4,[(2,0,3),(3,4,2)]),(4,[(0,0,1),(1,4,3)]),(0,[(0,2,3),(1,0,4)]),(3,[(0,2,3),(1,0,4)]),(5,[(1,0,4)]),(9,[(1,0,3)]),(3,[(0,2,3),(1,0,1)]),(11,[(2,0,1)]),(7,[(0,1,2),(1,5,0)]),(9,[(2,0,1),(1,4,2)]),(2,[(0,3,4),(0,1,2)]),(9,[(2,0,1),(1,1,2)]),(9,[(2,0,1)]),(0,[(0,2,3),(0,0,1)]),(2,[(0,3,4),(0,0,1)]),(0,[(0,2,3),(3,5,0)]),(1,[(0,0,1),(3,5,2)]),(3,[(3,0,1),(0,2,3)]),(4,[(0,0,1),(3,4,2)]),(1,[(0,0,1),(3,5,3)]),(4,[(0,0,1),(3,4,3)]),(1,[(0,0,3)]),(2,[(0,3,4),(0,0,4)]),(1,[(2,0,3),(1,5,4)]),(1,[(2,0,3),(2,3,4)]),(2,[(0,3,4),(3,5,0)]),(11,[(2,0,1),(1,4,3)]),(4,[(0,1,2)]),(9,[(3,0,2),(1,4,1)]),(9,[(3,0,2)]),(0,[(0,2,3),(1,0,1)]),(1,[(0,1,2),(1,5,0)]),(9,[(1,0,2)]),(9,[(2,0,2),(1,1,2)]),(9,[(1,1,2),(1,0,3)]),(12,[(0,1,2),(1,4,0)]),(9,[(1,1,2),(1,0,2)]),(11,[(2,0,2),(1,1,2)]),(23,[(0,2,3),(1,4,1)]),(9,[(2,1,2),(1,4,2)]),(9,[(1,1,2),(0,4,3)]),(8,[(1,1,2),(0,2,3)]),(9,[(1,1,2),(1,4,0)]),(0,[(0,0,1)]),(0,[(2,0,1),(3,5,0)]),(2,[(0,0,1)]),(4,[(0,0,1)]),(6,[(0,1,2),(1,5,0)]),(6,[(3,0,2),(0,5,1)]),(0,[(0,0,1),(3,5,4)]),(1,[(0,0,1),(3,5,4)]),(10,[(0,1,2),(1,4,0)]),(12,[(0,1,2),(2,4,0)]),(9,[(2,1,2),(1,0,2)]),(0,[(3,1,3),(0,5,2)]),(0,[(3,1,2),(0,5,3)]),(9,[(2,1,2),(1,0,3)]),(3,[(3,1,2),(0,5,3)]),(9,[(2,1,2)]),(0,[(0,1,4)]),(3,[(0,1,4)]),(3,[(0,1,4),(1,5,0)]),(2,[(0,1,2),(3,5,0)]),(0,[(1,0,1)]),(3,[(1,0,1)]),(4,[(0,1,2),(3,4,0)]),(0,[(3,1,4),(3,5,3)]),(2,[(0,1,2),(0,5,4)]),(3,[(3,1,4),(3,5,3)]),(3,[(3,1,4)]),(0,[(0,2,3),(2,0,1)]),(1,[(0,1,2),(0,0,1)]),(0,[(1,0,1),(0,5,3)]),(3,[(3,0,1)]),(0,[(2,0,1)]),(1,[(0,1,2),(3,5,0)]),(3,[(2,0,1)]),(9,[(2,0,2)]),(10,[(0,1,2),(0,0,3)]),(6,[(3,0,1),(0,1,2)]),(0,[(0,2,3),(0,0,4)]),(9,[(1,0,1),(3,0,3)]),(9,[(1,0,1),(1,0,3)]),(3,[(3,0,1),(1,0,4)]),(9,[(3,0,2),(1,0,3)]),(12,[(3,0,1),(0,1,2)]),(9,[(2,2,3),(2,4,0)]),(6,[(0,1,2),(0,0,1)]),(6,[(2,0,1),(0,1,2)]),(0,[(0,2,3),(0,1,4)]),(10,[(0,1,2),(3,4,0)]),(2,[(2,2,4),(0,3,4)]),(2,[(2,0,4),(0,3,4)]),(11,[(2,0,3)]),(0,[(0,3,4),(3,5,0)]),(17,[(0,1,2)]),(1,[(0,3,4),(1,5,0)]),(11,[(1,0,3)]),(11,[(2,0,3),(1,4,1)]),(9,[(2,0,3)]),(11,[(3,0,3)]),(0,[(0,3,4),(3,5,2)]),(3,[(0,3,4),(3,5,2)]),(5,[(2,1,4)]),(9,[(2,1,3)]),(6,[(0,1,4),(1,5,0)]),(1,[(3,0,2),(0,1,3)]),(2,[(3,0,2),(0,1,4)]),(6,[(2,0,1),(3,5,2)]),(12,[(3,0,2),(3,4,1)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,2),(1,0,1)]),(3,[(3,1,2),(1,0,1)]),(10,[(0,0,3),(3,4,2)]),(0,[(3,1,2),(2,0,1)]),(0,[(3,1,2),(0,3,4)]),(0,[(3,1,2),(0,0,3)]),(0,[(3,1,2),(0,3,4),(1,0,1)]),(0,[(3,1,2),(1,0,1),(2,1,3)]),(16,[(2,0,1),(3,0,2)]),(0,[(3,1,2),(0,0,1)]),(3,[(3,0,1),(3,1,2)]),(3,[(3,1,2),(2,0,1)]),(3,[(3,1,2),(1,0,4)]),(3,[(3,1,2)]),(3,[(3,0,4),(3,1,2)]),(10,[(0,0,3),(1,0,2)]),(3,[(0,1,4),(3,5,2)]),(0,[(0,1,4),(3,5,3)]),(16,[(2,0,1),(3,0,1)]),(2,[(0,1,2),(3,5,4)]),(3,[(0,1,4),(1,0,1)]),(0,[(2,1,3),(1,0,1)]),(10,[(2,0,1)]),(2,[(2,1,4)]),(14,[(2,0,1)]),(17,[(2,0,1)]),(2,[(2,1,4),(0,1,2)]),(10,[(0,2,3),(0,4,0)]),(3,[(3,1,4),(3,5,2)]),(10,[(0,1,3),(0,4,0)]),(16,[(0,0,1),(1,0,1)]),(19,[(0,1,2)]),(17,[(0,0,2)]),(3,[(3,1,4),(1,0,1)]),(0,[(2,3,4)]),(12,[(2,0,1)]),(18,[(2,0,1)]),(0,[(2,0,1),(3,5,3)]),(0,[(0,3,4),(1,0,1)]),(0,[(2,0,1),(0,3,4)]),(12,[(0,0,1),(3,4,2)]),(11,[(2,0,2)]),(0,[(0,1,3),(1,0,1)]),(0,[(3,1,3),(1,0,1)]),(0,[(0,3,4),(1,0,1),(3,1,3)]),(9,[(2,1,3),(1,0,2)]),(3,[(3,0,1),(3,5,2)]),(0,[(0,0,3),(3,5,1)]),(9,[(2,0,2),(1,4,3)]),(9,[(2,0,2),(3,4,3)]),(1,[(0,1,2),(3,5,3)]),(0,[(0,3,4),(3,1,3)]),(1,[(0,1,2),(0,3,4)]),(9,[(3,0,1),(1,0,3)]),(9,[(1,0,2),(1,0,3)]),(3,[(3,0,4),(3,5,2)]),(3,[(3,0,4),(1,5,1)]),(3,[(3,0,4),(3,5,1)]),(2,[(0,0,4)]),(2,[(0,1,2),(0,0,4)]),(14,[(0,0,2),(1,0,1)]),(2,[(0,1,2),(1,5,4)]),(2,[(2,2,4),(0,5,1)]),(10,[(0,0,3),(1,0,1)]),(9,[(2,1,3),(2,2,3)]),(9,[(2,1,3),(1,0,3)]),(1,[(0,3,4),(0,0,1)]),(8,[(0,2,3),(1,4,1)]),(9,[(1,2,3),(1,0,3)]),(9,[(2,2,3),(1,0,3)]),(0,[(0,3,4),(1,5,0)]),(9,[(2,0,3),(1,4,2)]),(1,[(0,3,4),(0,0,1),(0,1,2)]),(0,[(0,0,1),(3,5,2)]),(6,[(3,0,4),(3,5,1)]),(0,[(0,0,3),(3,5,4)]),(0,[(0,1,3)]),(10,[(0,0,1)]),(2,[(0,1,4)]),(0,[(0,0,3)]),(6,[(0,0,1)]),(1,[(1,0,4),(0,1,3)]),(0,[(1,0,4),(0,1,3)]),(1,[(0,3,4),(3,5,2)]),(2,[(2,2,4)]),(14,[(0,1,3),(3,4,2)]),(9,[(3,0,3),(3,4,1)]),(9,[(3,0,3),(3,4,2)]),(4,[(0,0,3)]),(1,[(0,3,4),(0,5,1)]),(12,[(0,1,3),(3,4,2)]),(1,[(0,3,4),(3,5,1)]),(1,[(0,1,3)]),(14,[(1,0,1)]),(14,[(0,0,1)]),(10,[(3,0,2),(3,4,1)]),(23,[(0,0,3)]),(2,[(0,1,4),(3,5,2)]),(2,[(0,0,4),(3,5,1)]),(2,[(2,3,4),(2,2,4)]),(2,[(2,3,4),(2,0,4)]),(4,[(2,2,3),(3,4,1)]),(2,[(2,2,4),(3,5,1)]),(2,[(2,2,4),(2,1,4)]),(2,[(2,2,4),(0,0,4)]),(4,[(2,0,3)]),(2,[(0,0,1),(1,5,4)]),(0,[(0,0,1),(3,5,3)]),(10,[(0,0,1),(3,4,3)]),(11,[(2,1,3)]),(8,[(0,2,3),(3,4,1)]),(1,[(0,3,4),(0,5,0)]),(10,[(0,0,1),(3,4,2)]),(0,[(0,0,1),(0,3,4)]),(12,[(0,1,3),(1,4,0)]),(1,[(0,0,3),(0,3,4)]),(11,[(3,0,1)]),(2,[(0,2,4)]),(4,[(0,0,3),(3,4,2)]),(4,[(0,1,3),(0,4,0)]),(12,[(3,0,3),(3,4,1)]),(0,[(0,0,3),(3,5,2)]),(1,[(0,0,3),(3,5,2)]),(2,[(0,2,4),(0,5,0)]),(16,[(0,0,1)]),(1,[(0,0,3),(3,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[18,19,22,23,24,25,28,29,31,33,35,40,42,47,49,50],[1,2,3,8,9,10,11,12,16,17,32,34,37,48,54,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [262144,524288,4194304,8388608,16777216,33554432,268435456,536870912,2147483648,8589934592,34359738368,1099511627776,4398046511104,140737488355328,562949953421312,1125899906842624]
def stop_QM : List Nat := [2,4,8,256,512,1024,2048,4096,65536,131072,4294967296,17179869184,137438953472,281474976710656,18014398509481984,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 363 363 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,6,12,9,14,16,4,17,29,18,5,2,11,20,30,24],[7,22,8,3,23,21,25,0,13,1,131,26,158,19,91,45],[39,32,47,130,179,35,88,31,34,43,72,28,65,87,155,184],[134,27,118,55,127,44,203,33,90,62,86,161,219,153,37,81],[89,102,50,42,121,66,80,132,227,228,259,301,239,112,320,314],[84,104,188,60,54,78,230,111,67,327,77,129,376,40,146,410],[225,295,321,315,370,375,52,159,125,160,366,369,371,372,379,386],[231,322,141,133,223,364,365,373,374,212,380,384,126,452,103,136],[157,63,56,61,36,367,368,377,382,144,390,412,418,477,138,181],[170,171,378,106,389,391,392,393,395,396,397,162,415,416,417,419],[443,449,451,191,456,458,459,460,196,473,479,480,483,484,488,498],[264,528,530,531,577,269,603,609,69,73,238,49,312,363,53,381],[383,92,398,400,401,407,408,409,411,413,414,420,427,430,438,442],[446,454,455,457,461,462,472,474,476,478,481,485,491,492,218,499],[500,503,504,506,511,522,524,525,527,529,532,544,547,549,290,572],[574,575,579,585,597,600,602,618,619,648,655,15,229,169,75,313],[38,114,385,387,388,394,399,402,404,406,425]]
def stop_d_2 : List (List Nat) := [[w88,w89,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [1044703]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w91,w6,w14,w92],[w93,w94,w95,w14],[w93,w5,w96,w97],[w34,w93,w98,w14],[w34,w93,w99,w14],[w100,w93,w14,w90],[w34,w93,w94,w14],[w68,w101,w102,w90],[w93,w94,w15,w6],[w93,w6,w103,w90],[w104,w93,w6,w90],[w105,w5,w14,w90],[w106,w5,w96,w97],[w33,w107,w98,w14],[w108,w5,w109,w90],[w3,w110,w5,w109],[w111,w112,w3,w95],[w34,w113,w114,w14],[w111,w34,w5,w114],[w111,w115,w34,w92],[w68,w116,w89,w90],[w33,w117,w118,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [11000618480]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 22 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w91,w35,w6,w14,w90],[w79,w35,w119,w14,w90],[w120,w121,w35,w5,w6],[w122,w123,w6,w14,w90],[w79,w124,w113,w14,w90],[w93,w5,w125,w14,w90],[w126,w93,w5,w14,w90],[w127,w128,w6,w98,w14],[w129,w130,w131,w14,w90],[w129,w113,w131,w14,w90],[w132,w5,w131,w14,w90],[w133,w35,w5,w131,w90],[w33,w134,w5,w131,w90],[w135,w134,w1,w5,w131],[w93,w5,w6,w136,w90],[w137,w134,w1,w5,w90],[w138,w134,w5,w131,w90],[w138,w5,w131,w139,w90],[w129,w128,w140,w6,w14],[w141,w129,w128,w98,w14],[w130,w128,w142,w6,w90],[w130,w93,w6,w14,w90],[w132,w128,w143,w14,w90],[w144,w128,w1,w98,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 10 [11355618447514046381,9]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w128,w145,w1,w98,w14],[w83,w128,w146,w14,w90],[w141,w129,w128,w140,w14],[w129,w128,w147,w14,w90],[w132,w128,w148,w14,w90],[w144,w128,w1,w140,w14],[w128,w145,w1,w140,w14],[w133,w128,w5,w96,w90],[w133,w128,w35,w143,w90],[w34,w134,w93,w5,w90],[w134,w128,w35,w6,w98],[w33,w134,w128,w143,w90],[w135,w134,w128,w1,w143],[w134,w128,w1,w15,w98],[w128,w101,w95,w14,w90],[w128,w93,w94,w6,w14],[w128,w93,w6,w98,w14],[w93,w5,w149,w14,w90],[w150,w93,w5,w14,w90],[w110,w93,w5,w6,w14],[w151,w5,w6,w14,w90],[w152,w93,w6,w14,w90],[w93,w5,w6,w97,w14],[w101,w93,w95,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 6 [4029455660]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w153,w93,w95,w14,w90],[w93,w5,w96,w95,w90],[w93,w5,w97,w95,w14],[w93,w5,w6,w76,w90],[w154,w93,w6,w14,w90],[w34,w93,w143,w14,w90],[w34,w93,w5,w15,w90],[w34,w93,w155,w14,w90],[w34,w154,w93,w14,w90],[w34,w101,w93,w14,w90],[w153,w34,w93,w14,w90],[w35,w93,w94,w6,w14],[w35,w93,w6,w98,w14],[w35,w156,w6,w14,w90],[w101,w6,w102,w14,w90],[w157,w101,w6,w14,w90],[w101,w93,w15,w6,w90],[w93,w94,w6,w14,w90],[w93,w94,w6,w14],[w153,w93,w15,w6,w90],[w68,w153,w93,w6,w90],[w93,w5,w158,w14,w90],[w93,w159,w5,w14,w90],[w160,w93,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 36 [16353233523265440319,5713394424165039919,1081983484055736154,9365270253429322480,17455804881011933357,2147207762493184]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w161,w5,w102,w14,w90],[w161,w93,w143,w14,w90],[w93,w162,w6,w14,w90],[w93,w5,w6,w163,w90],[w157,w164,w5,w14,w90],[w165,w93,w6,w14,w90],[w68,w164,w93,w5,w90],[w166,w93,w6,w14,w90],[w93,w6,w98,w14],[w167,w5,w6,w14,w90],[w156,w5,w6,w14,w90],[w93,w5,w6,w82,w90],[w156,w93,w6,w14,w90],[w93,w15,w6,w168,w90],[w65,w93,w15,w6,w90],[w106,w5,w96,w95,w90],[w106,w5,w97,w95,w14],[w106,w35,w6,w98,w14],[w35,w5,w6,w169,w90],[w170,w5,w95,w14,w90],[w171,w5,w95,w14,w90],[w128,w110,w5,w95,w14],[w172,w5,w95,w14,w90],[w152,w128,w95,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 20 [1245823575881882943,16352779356071450063,16081689003114475743,688]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w173,w128,w5,w95,w14],[w174,w128,w5,w14,w90],[w175,w5,w95,w14,w90],[w128,w154,w95,w14,w90],[w35,w5,w107,w95,w90],[w128,w35,w5,w15,w97],[w128,w35,w5,w96,w97],[w34,w176,w5,w14,w90],[w83,w175,w35,w14,w90],[w34,w128,w35,w98,w14],[w34,w35,w5,w107,w90],[w175,w154,w35,w14,w90],[w34,w128,w35,w99,w14],[w128,w6,w98,w177,w14],[w178,w128,w6,w98,w14],[w179,w128,w35,w6,w98],[w180,w5,w6,w14,w90],[w35,w6,w107,w168,w90],[w65,w35,w6,w107,w90],[w181,w5,w15,w6,w90],[w128,w1,w107,w98,w14],[w33,w107,w143,w14,w90],[w1,w15,w107,w98,w14],[w1,w107,w98,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 20 [11592251098395262789,17594821530026833747,67887150480169741,15]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w182,w33,w143,w14,w90],[w182,w1,w15,w98,w14],[w33,w135,w128,w143,w14],[w33,w128,w15,w98,w14],[w183,w128,w184,w98,w14],[w128,w6,w98,w185,w14],[w186,w128,w6,w98,w14],[w180,w5,w6,w82,w90],[w128,w187,w5,w6,w188],[w128,w189,w190,w14,w90],[w191,w189,w113,w14,w90],[w192,w5,w6,w107,w90],[w116,w6,w193,w14,w90],[w116,w194,w6,w76,w90],[w195,w5,w96,w95,w90],[w35,w195,w6,w196,w14],[w197,w198,w5,w95,w90],[w198,w5,w199,w95,w90],[w198,w5,w96,w97,w90],[w198,w5,w200,w95,w90],[w198,w201,w143,w14,w90],[w198,w35,w199,w143,w90],[w198,w35,w6,w202,w90],[w111,w198,w35,w6,w196]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 14 [17961147920421579933,43929862605128931]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w203,w198,w35,w6,w90],[w198,w35,w6,w118,w90],[w198,w35,w6,w204,w90],[w65,w198,w6,w96,w90],[w198,w5,w15,w201,w90],[w108,w5,w95,w90,w205],[w111,w108,w5,w95,w90],[w111,w206,w3,w5,w95],[w111,w4,w206,w35,w6],[w111,w206,w3,w207,w6],[w111,w208,w3,w5,w90],[w209,w5,w95,w14,w90],[w3,w110,w5,w95,w205],[w111,w3,w110,w5,w95],[w210,w3,w110,w5,w95],[w111,w211,w5,w95,w90],[w3,w212,w95,w14,w90],[w111,w152,w3,w95,w90],[w111,w173,w3,w5,w95],[w174,w213,w5,w14,w90],[w111,w174,w3,w5,w90],[w214,w113,w95,w14,w90],[w112,w3,w95,w14,w90],[w111,w3,w154,w95,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 9 [18442486760626474908,14624827354624029]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w3,w119,w95,w14,w90],[w3,w35,w95,w118,w90],[w215,w5,w96,w95,w90],[w121,w216,w5,w95,w14],[w106,w217,w5,w95,w90],[w106,w121,w113,w95,w14],[w218,w121,w113,w95,w14],[w121,w3,w5,w96,w97],[w111,w219,w3,w95,w90],[w111,w220,w3,w5,w95],[w111,w214,w35,w143,w90],[w111,w112,w3,w35,w6],[w34,w3,w35,w202,w90],[w111,w34,w3,w35,w196],[w203,w34,w3,w35,w90],[w34,w35,w113,w117,w14],[w34,w3,w35,w118,w90],[w34,w3,w35,w204,w90],[w34,w35,w5,w221,w90],[w111,w34,w35,w5,w117],[w111,w214,w35,w155,w90],[w214,w35,w119,w14,w90],[w34,w3,w35,w222,w90],[w111,w34,w112,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 10 [17577606492901289884,872207503]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w34,w3,w223,w35,w90],[w34,w224,w35,w113,w14],[w34,w225,w35,w5,w90],[w111,w34,w224,w35,w5],[w111,w115,w34,w35,w90],[w226,w121,w35,w5,w6],[w106,w227,w35,w5,w6],[w121,w3,w35,w6,w202],[w228,w35,w113,w6,w14],[w3,w35,w113,w6,w229],[w230,w121,w35,w5,w6],[w111,w121,w35,w231,w6],[w111,w115,w121,w35,w6],[w111,w228,w35,w5,w6],[w232,w201,w143,w14,w90],[w233,w178,w6,w14,w90],[w233,w179,w35,w6,w90],[w234,w35,w6,w202,w90],[w235,w6,w196,w14,w90],[w236,w237,w35,w6,w90],[w111,w237,w35,w6,w196],[w203,w238,w35,w6,w90],[w116,w239,w15,w6,w90],[w116,w35,w6,w240,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 17 [2249826530840493941,2159794739245462264,170411183250]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w116,w35,w6,w118,w90],[w241,w123,w15,w6,w90],[w113,w123,w6,w117,w14],[w3,w123,w6,w240,w90],[w239,w242,w6,w14,w90],[w239,w113,w6,w117,w14],[w3,w35,w243,w190,w90],[w242,w194,w35,w6,w90],[w194,w35,w113,w6,w117],[w63,w35,w6,w118,w90],[w35,w241,w6,w118,w90],[w35,w6,w244,w118,w90],[w35,w245,w6,w118,w90],[w35,w6,w118,w246,w90],[w247,w35,w6,w118,w90],[w63,w35,w6,w204,w90],[w248,w35,w6,w204,w90],[w3,w5,w201,w249,w90],[w233,w183,w184,w14,w90],[w233,w6,w185,w14,w90],[w233,w186,w6,w14,w90],[w234,w250,w6,w14,w90],[w77,w251,w6,w14,w90],[w1,w252,w6,w196,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 9 [17879017977101951455,34885452317]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w3,w251,w6,w196,w14],[w4,w194,w251,w6,w90],[w116,w253,w6,w254,w14],[w116,w255,w256,w14,w90],[w116,w113,w256,w96,w90],[w116,w257,w194,w1,w6],[w116,w194,w251,w6,w90],[w116,w253,w6,w258,w90],[w253,w6,w259,w14,w90],[w116,w6,w260,w14,w90],[w116,w261,w6,w14,w90],[w116,w262,w6,w96,w90],[w116,w194,w263,w14,w90],[w116,w89,w6,w14,w90],[w116,w194,w6,w96,w90],[w194,w1,w6,w259,w90],[w135,w116,w194,w1,w6],[w253,w242,w264,w14,w90],[w253,w113,w264,w117,w14],[w242,w251,w6,w14,w90],[w113,w251,w6,w117,w14],[w265,w251,w6,w14,w90],[w266,w267,w6,w14,w90],[w268,w189,w190,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 13 [6410665139928626439,48618229933]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_11 : List (List Nat) := [[w269,w194,w3,w1,w190],[w268,w270,w113,w6,w90],[w268,w267,w6,w14,w90],[w271,w189,w113,w6,w14],[w272,w189,w113,w117,w14],[w273,w1,w113,w117,w14],[w1,w113,w274,w117,w14],[w272,w271,w189,w113,w14],[w273,w271,w1,w113,w14],[w271,w1,w113,w274,w14],[w275,w113,w6,w96,w90],[w276,w242,w6,w14,w90],[w276,w113,w6,w117,w14],[w277,w1,w113,w117,w14],[w277,w3,w113,w96,w90],[w277,w278,w1,w113,w14],[w277,w3,w270,w113,w90],[w3,w243,w113,w96,w90],[w194,w1,w113,w15,w117],[w33,w279,w118,w14,w90],[w33,w113,w15,w117,w14],[w242,w1,w118,w14,w90],[w1,w113,w117,w118,w14],[w3,w280,w6,w118,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_11 : LevelN true stop_T 4 stop_d_4_11 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 16 [3193101189370738007,11357486782838952015]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_12 : List (List Nat) := [[w1,w15,w117,w118,w14],[w281,w1,w118,w14,w90],[w247,w282,w6,w14,w90],[w283,w1,w15,w117,w14],[w284,w1,w6,w285,w14],[w286,w287,w6,w14,w90],[w288,w289,w290,w96,w90],[w291,w292,w6,w14,w90],[w293,w294,w6,w14,w90],[w293,w295,w6,w117,w14],[w296,w1,w295,w117,w14],[w296,w271,w1,w295,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_12 : LevelN true stop_T 4 stop_d_4_12 := levelStep_fast (nl := 22) (nx := stop_x_3) (decHints stop_P 6 [16102354363576283215,224]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ (stop_d_4_3 ++ (stop_d_4_4 ++ stop_d_4_5))) ++ ((stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8)) ++ ((stop_d_4_9 ++ stop_d_4_10) ++ (stop_d_4_11 ++ stop_d_4_12))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append stop_l_4_3 (LevelN_append stop_l_4_4 stop_l_4_5))) (LevelN_append (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8)) (LevelN_append (LevelN_append stop_l_4_9 stop_l_4_10) (LevelN_append stop_l_4_11 stop_l_4_12))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 300 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w35,w5,w6,w297,w14,w90],[w121,w35,w5,w6,w298,w14],[w253,w113,w6,w298,w14,w90],[w272,w1,w113,w298,w14,w90],[w35,w299,w5,w6,w14,w90],[w35,w300,w113,w6,w14,w90],[w111,w35,w300,w5,w6,w90],[w79,w34,w35,w113,w14,w90],[w111,w79,w34,w35,w5,w90],[w79,w121,w35,w113,w6,w14],[w111,w79,w121,w35,w5,w6],[w35,w113,w122,w6,w14,w90],[w79,w113,w123,w6,w14,w90],[w79,w239,w113,w6,w14,w90],[w79,w272,w35,w113,w14,w90],[w79,w194,w35,w113,w6,w90],[w120,w35,w5,w6,w90],[w79,w113,w251,w6,w14,w90],[w272,w301,w1,w113,w14,w90],[w79,w272,w189,w113,w14,w90],[w302,w128,w303,w5,w6,w90],[w302,w128,w5,w125,w14,w90],[w302,w128,w126,w5,w14,w90],[w127,w93,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 66 [6752341639883978191,1005900225082094081,11210037767358812050,4590002617490600012,15024570409467984123,5486208898963582218,15912568597721865421,4674685791953601996,5827390753593053268,3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w127,w128,w5,w125,w14,w90],[w127,w128,w126,w5,w14,w90],[w127,w5,w6,w131,w14,w90],[w127,w128,w6,w143,w14,w90],[w83,w127,w128,w6,w14,w90],[w127,w128,w5,w15,w6,w90],[w304,w5,w6,w131,w14,w90],[w83,w128,w304,w6,w14,w90],[w302,w113,w6,w131,w14,w90],[w302,w5,w290,w131,w14,w90],[w302,w128,w290,w143,w14,w90],[w302,w128,w6,w98,w14,w90],[w302,w128,w6,w98,w14],[w302,w128,w6,w196,w14,w90],[w302,w128,w113,w290,w6,w14],[w305,w128,w5,w6,w14,w90],[w302,w5,w6,w107,w14,w90],[w135,w302,w128,w5,w6,w14],[w306,w93,w5,w6,w14,w90],[w141,w129,w5,w131,w14,w90],[w129,w5,w131,w14,w90],[w141,w130,w1,w131,w14,w90],[w130,w1,w131,w14,w90],[w144,w1,w5,w131,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 58 [14136044901250628431,93185013022129094,13899250381360156895,5827502789715229078,14489190949416471455,4554843407790318582,19053179072625521]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w145,w1,w5,w131,w14,w90],[w141,w1,w113,w131,w14,w90],[w133,w1,w5,w131,w14,w90],[w134,w35,w5,w6,w131,w90],[w134,w1,w5,w15,w131,w90],[w93,w5,w6,w131,w14,w90],[w128,w35,w5,w6,w136,w90],[w128,w1,w113,w290,w131,w14],[w33,w128,w5,w131,w14,w90],[w135,w128,w1,w5,w131,w14],[w138,w128,w5,w6,w14,w90],[w127,w1,w5,w131,w14,w90],[w307,w1,w5,w131,w14,w90],[w134,w35,w1,w5,w131,w90],[w134,w1,w5,w136,w131,w90],[w138,w128,w5,w131,w14,w90],[w129,w128,w148,w6,w14,w90],[w129,w130,w128,w6,w14,w90],[w141,w129,w128,w143,w14,w90],[w83,w141,w129,w128,w14,w90],[w308,w128,w5,w6,w14,w90],[w309,w128,w5,w6,w14,w90],[w129,w128,w143,w14,w90],[w129,w128,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 58 [18248369259707573237,1367457235791215571,14193955989327240977,18329895956619834895,12697633005583398050,3746782907322463667,14794203003196774087,10049987101846]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w310,w129,w128,w6,w14,w90],[w130,w128,w311,w6,w14,w90],[w141,w130,w128,w312,w14,w90],[w130,w128,w35,w6,w14,w90],[w52,w130,w128,w6,w14,w90],[w132,w128,w5,w6,w14,w90],[w144,w128,w35,w5,w6,w90],[w144,w128,w1,w143,w14,w90],[w128,w145,w1,w143,w14,w90],[w128,w146,w5,w6,w14,w90],[w141,w93,w5,w6,w14,w90],[w83,w141,w128,w35,w14,w90],[w141,w128,w1,w98,w14,w90],[w141,w128,w1,w98,w14],[w141,w128,w1,w196,w14,w90],[w141,w128,w1,w113,w290,w14],[w313,w128,w1,w6,w14,w90],[w141,w1,w5,w107,w14,w90],[w33,w141,w128,w5,w14,w90],[w135,w141,w128,w1,w5,w14],[w141,w129,w128,w148,w14,w90],[w129,w128,w148,w14,w90],[w141,w129,w130,w128,w14,w90],[w141,w129,w128,w113,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 68 [10319450959615516895,6987281787458484085,10156812774724457243,4717535976243283409,14926839570304618285,4896623697069204633,15525181088607783119,14741955875403264537,1103139952781061324]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w310,w141,w129,w128,w14,w90],[w144,w128,w1,w148,w14,w90],[w128,w145,w1,w148,w14,w90],[w141,w130,w128,w311,w14,w90],[w141,w132,w128,w5,w14,w90],[w141,w128,w1,w147,w14,w90],[w128,w1,w147,w14,w90],[w141,w313,w128,w1,w14,w90],[w134,w128,w5,w125,w14,w90],[w314,w128,w5,w6,w14,w90],[w133,w128,w5,w312,w14,w90],[w133,w128,w35,w5,w6,w90],[w133,w128,w1,w143,w14,w90],[w315,w128,w5,w6,w14,w90],[w134,w128,w5,w6,w76,w90],[w134,w35,w93,w5,w6,w90],[w134,w128,w35,w5,w95,w90],[w34,w134,w128,w35,w5,w90],[w134,w128,w35,w6,w143,w90],[w83,w134,w128,w35,w6,w90],[w134,w128,w1,w15,w143,w90],[w134,w128,w1,w6,w98,w14],[w33,w134,w128,w5,w6,w90],[w135,w134,w128,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 51 [13111849827322454239,11960504211783994463,16081927349405782239,2116643410831965024,17715314847064577529,5503644992147382245,4898107666003195791,17838655837488674500,773906]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w316,w128,w317,w6,w14,w90],[w128,w318,w5,w6,w14,w90],[w128,w317,w113,w6,w14,w90],[w128,w5,w6,w319,w14,w90],[w320,w128,w6,w76,w14,w90],[w321,w128,w5,w6,w76,w14],[w128,w113,w322,w6,w14,w90],[w128,w93,w5,w95,w14,w90],[w34,w128,w93,w5,w14,w90],[w128,w35,w101,w6,w14,w90],[w128,w101,w93,w6,w14,w90],[w153,w128,w93,w6,w14,w90],[w128,w93,w6,w143,w14,w90],[w83,w128,w93,w6,w14,w90],[w128,w93,w5,w15,w6,w90],[w323,w93,w5,w6,w14,w90],[w324,w93,w5,w6,w14,w90],[w55,w93,w5,w6,w14,w90],[w35,w93,w5,w95,w14,w90],[w93,w5,w6,w95,w14,w90],[w93,w5,w95,w14,w90],[w325,w93,w5,w6,w14,w90],[w34,w35,w93,w5,w14,w90],[w34,w93,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 71 [1008348657559861060,14322380162115145578,18289042465765601094,17074289520739571997,14048376710176627343,1126445741367156997,61062765322684667,500004042046391313,500173270176693903,12750094259685925087,13396924854050]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w34,w93,w5,w14,w90],[w35,w101,w93,w6,w14,w90],[w153,w35,w93,w6,w14,w90],[w35,w93,w6,w143,w14,w90],[w83,w35,w93,w6,w14,w90],[w35,w93,w5,w15,w6,w90],[w101,w93,w5,w6,w14,w90],[w101,w93,w6,w14,w90],[w153,w93,w6,w14,w90],[w326,w93,w5,w6,w14,w90],[w161,w93,w5,w6,w14,w90],[w93,w5,w6,w102,w14,w90],[w157,w93,w5,w6,w14,w90],[w164,w93,w5,w6,w14,w90],[w93,w13,w5,w6,w14,w90],[w93,w6,w143,w14,w90],[w83,w93,w5,w6,w14,w90],[w83,w93,w6,w14,w90],[w93,w5,w15,w6,w90],[w106,w35,w5,w95,w14,w90],[w106,w5,w6,w95,w14,w90],[w106,w5,w95,w14,w90],[w325,w106,w5,w6,w14,w90],[w106,w34,w35,w5,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 185 [14047748543527083810,1007732461458641055,18280285997372288826,15824340800550955549,8799468725341712399,13411529954256527839,7642028089948627664,1004759744876891949,3242858735342660970,15780852916633591630,13808563303889772507,1953982460096810480,3106906301512152079,16073293516640596447,9947874151557436337,1099158963174308383,17368872893030056656,17920349776919886621,15460593679611165469,13015140143869926898,16352586934690820816,3255353755369876798,6483793522305315295,12816978461756295947,10333773293977522911,3021943896717455638,2157539372786388464,1099142256309726988,501042230309400820,1224994063033168097,13970056763157536093,17715629377132624322,24002]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w106,w35,w6,w143,w14,w90],[w83,w106,w35,w6,w14,w90],[w106,w35,w5,w15,w6,w90],[w128,w35,w5,w125,w14,w90],[w128,w126,w35,w5,w14,w90],[w127,w128,w5,w95,w14,w90],[w34,w127,w128,w5,w14,w90],[w35,w170,w5,w6,w14,w90],[w128,w35,w5,w149,w14,w90],[w150,w128,w35,w5,w14,w90],[w128,w323,w5,w95,w14,w90],[w171,w35,w5,w6,w14,w90],[w128,w35,w110,w5,w6,w14],[w324,w128,w5,w95,w14,w90],[w35,w172,w5,w6,w14,w90],[w152,w128,w35,w6,w14,w90],[w173,w128,w35,w5,w6,w14],[w128,w55,w5,w95,w14,w90],[w34,w128,w5,w95,w14,w90],[w128,w35,w5,w15,w95,w90],[w128,w35,w5,w6,w97,w14],[w128,w35,w5,w97,w95,w14],[w176,w35,w5,w6,w14,w90],[w325,w34,w128,w5,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 75 [2663510702182756909,5696310387529426575,14048363788889966043,16088113360765136252,11460402065166693777,6444472370247757047,11508661255543496572,11095585007353165272,18166955125680764765,2159836371480288756,8943337362243358477,3251032060459873499]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w175,w35,w5,w6,w14,w90],[w128,w154,w35,w6,w14,w90],[w34,w128,w35,w143,w14,w90],[w83,w34,w128,w35,w14,w90],[w34,w128,w35,w5,w15,w90],[w34,w175,w35,w5,w14,w90],[w34,w327,w35,w5,w14,w90],[w34,w128,w35,w155,w14,w90],[w34,w128,w154,w35,w14,w90],[w128,w35,w6,w98,w14],[w328,w35,w5,w6,w14,w90],[w128,w329,w5,w6,w14,w90],[w128,w187,w5,w6,w14,w90],[w128,w35,w5,w6,w82,w90],[w128,w35,w5,w6,w107,w90],[w35,w5,w15,w6,w107,w90],[w35,w5,w6,w107,w90],[w182,w35,w5,w15,w6,w90],[w128,w35,w15,w6,w168,w90],[w65,w128,w35,w15,w6,w90],[w135,w128,w35,w5,w15,w6],[w128,w1,w107,w143,w14,w90],[w1,w15,w107,w143,w14,w90],[w1,w107,w143,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 108 [8013889402778393073,15122848925809811281,17713184236543745524,2553786648466399190,2157611096977075293,2158472897198415741,10588612908841819961,15122821784555991522,18203544327780547060,16110040736082676509,15712482093950790609,16091909437064585439,67793822651645889,964050279620276239,7421859376982442463,17795652930074604127,18014329101653372943,17352615231372718095,2644323869]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w182,w1,w15,w143,w14,w90],[w33,w128,w15,w143,w14,w90],[w33,w128,w143,w14,w90],[w135,w128,w1,w15,w143,w14],[w135,w128,w1,w143,w14],[w128,w1,w15,w98,w14],[w330,w128,w290,w143,w14,w90],[w183,w128,w6,w98,w14,w90],[w183,w128,w6,w98,w14],[w128,w1,w6,w331,w98,w14],[w179,w128,w1,w6,w98,w14],[w332,w128,w1,w5,w6,w14],[w128,w187,w5,w6,w82,w90],[w128,w1,w5,w6,w82,w188],[w332,w128,w1,w5,w6,w82],[w333,w1,w5,w6,w14,w90],[w128,w334,w5,w6,w14,w90],[w333,w1,w5,w14,w90],[w253,w128,w5,w290,w6,w14],[w128,w189,w5,w6,w14,w90],[w272,w128,w189,w5,w14,w90],[w253,w128,w6,w190,w14,w90],[w253,w128,w113,w290,w6,w14],[w272,w128,w1,w190,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 101 [9153558717604523165,16099838637464423921,4399440425182098128,18144998480009388207,4896115580953665526,1051275911176425467,16799597883052297467,9216328118185168448,1007037082033397283,14548592468151892317,17523501519969771339,1004613817210482205,1004671114838477709,6313217635962146781,265504224968510965]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w128,w1,w113,w290,w190,w14],[w128,w1,w113,w98,w190,w14],[w128,w189,w113,w6,w14,w90],[w272,w128,w1,w113,w290,w14],[w272,w191,w1,w113,w14,w90],[w272,w128,w189,w113,w14,w90],[w330,w128,w113,w290,w6,w14],[w335,w5,w6,w107,w14,w90],[w5,w6,w107,w32,w14,w90],[w33,w5,w6,w107,w14,w90],[w1,w6,w107,w168,w14,w90],[w65,w1,w6,w107,w14,w90],[w5,w6,w107,w336,w14,w90],[w305,w5,w6,w107,w14,w90],[w35,w1,w5,w6,w107,w90],[w182,w33,w5,w6,w14,w90],[w33,w128,w6,w168,w14,w90],[w33,w65,w128,w6,w14,w90],[w33,w135,w128,w5,w6,w14],[w128,w337,w5,w6,w14,w90],[w135,w128,w1,w6,w168,w14],[w65,w128,w6,w32,w14,w90],[w65,w135,w128,w1,w6,w14],[w135,w128,w5,w6,w32,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 48 [1957646621529611008,15554903083386354416,2159847324197461496,17440186949395550190,15712478720861786329,11506890120963760143,61939835708898165]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w283,w135,w128,w1,w6,w14],[w338,w135,w128,w1,w6,w14],[w135,w128,w335,w5,w6,w14],[w339,w128,w5,w6,w14,w90],[w330,w128,w6,w340,w14,w90],[w330,w288,w128,w6,w14,w90],[w320,w341,w6,w76,w14,w90],[w342,w3,w6,w76,w14,w90],[w3,w6,w76,w343,w14,w90],[w116,w113,w6,w76,w14,w90],[w3,w113,w6,w193,w14,w90],[w3,w6,w76,w193,w14,w90],[w3,w6,w193,w14,w90],[w344,w3,w113,w6,w14,w90],[w194,w3,w113,w6,w76,w90],[w69,w116,w194,w6,w14,w90],[w195,w5,w6,w95,w14,w90],[w195,w5,w95,w14,w90],[w35,w195,w6,w143,w14,w90],[w83,w35,w195,w6,w14,w90],[w35,w195,w5,w15,w6,w90],[w198,w34,w5,w95,w14,w90],[w198,w35,w5,w15,w95,w90],[w198,w121,w5,w95,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 58 [18311071209038103803,6049812035098702303,1089306231730077247,17999727584384851447,11267177287738510861,13694866928675446684,15694497095193660914,6742153485293318436,144294084]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w310,w198,w35,w95,w14,w90],[w111,w198,w35,w5,w95,w90],[w198,w113,w6,w95,w14,w90],[w198,w5,w290,w95,w14,w90],[w111,w198,w5,w6,w95,w90],[w198,w113,w95,w14,w90],[w310,w198,w95,w14,w90],[w198,w5,w97,w95,w14,w90],[w111,w198,w5,w95,w90],[w111,w325,w198,w5,w6,w90],[w198,w34,w35,w143,w14,w90],[w198,w34,w35,w5,w15,w90],[w198,w34,w35,w155,w14,w90],[w310,w198,w34,w35,w14,w90],[w111,w198,w34,w35,w5,w90],[w111,w198,w121,w35,w5,w6],[w198,w35,w290,w143,w14,w90],[w198,w35,w6,w98,w14,w90],[w111,w198,w35,w6,w143,w90],[w198,w35,w6,w196,w14,w90],[w111,w83,w198,w35,w6,w90],[w198,w35,w113,w15,w6,w90],[w310,w198,w35,w15,w6,w90],[w198,w35,w15,w6,w168,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 86 [873432219203443863,17505737264699875165,17996639870302324826,9304326879229787917,13916012974617247752,17996700181739913449,2158044207839661837,3011155464202132591,14541491112095309721,17847644719990634185,17428801865659490077,5606732986065062651,15865283246134522335]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w65,w198,w35,w15,w6,w90],[w198,w35,w5,w15,w290,w90],[w345,w198,w35,w5,w15,w90],[w198,w5,w6,w201,w14,w90],[w197,w198,w35,w5,w6,w90],[w198,w35,w5,w346,w6,w90],[w198,w35,w5,w199,w6,w90],[w108,w5,w95,w14,w90],[w108,w35,w5,w15,w6,w90],[w111,w108,w35,w5,w6,w90],[w111,w3,w35,w5,w149,w90],[w111,w150,w3,w35,w5,w90],[w206,w3,w5,w95,w14,w90],[w111,w206,w3,w35,w5,w6],[w111,w3,w323,w5,w95,w90],[w209,w35,w5,w6,w14,w90],[w347,w5,w95,w14,w90],[w347,w35,w5,w15,w6,w90],[w111,w347,w35,w5,w6,w90],[w3,w110,w5,w95,w14,w90],[w111,w3,w35,w110,w5,w6],[w3,w110,w5,w95,w14],[w210,w3,w35,w110,w5,w6],[w3,w35,w110,w5,w15,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 77 [17850491214692807135,10713952434569959949,17873763348730541487,3175088246159773201,10029323156198589151,17582861293230097119,207144761628631085,9223589752490438133,9188890828269903121,2158452565529165701,3312119209903353760,207060158457765760,16109426379845656457,192]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w111,w324,w3,w5,w95,w90],[w211,w5,w95,w14,w90],[w310,w211,w35,w6,w14,w90],[w111,w211,w35,w5,w6,w90],[w3,w35,w212,w6,w14,w90],[w152,w3,w95,w14,w90],[w111,w152,w3,w35,w6,w90],[w173,w3,w5,w95,w14,w90],[w111,w173,w3,w35,w5,w6],[w174,w3,w5,w14,w90],[w111,w3,w55,w5,w95,w90],[w3,w35,w348,w6,w14,w90],[w214,w35,w5,w95,w14,w90],[w214,w5,w95,w14,w90],[w3,w154,w95,w14,w90],[w3,w349,w5,w95,w14,w90],[w34,w3,w113,w95,w14,w90],[w111,w34,w3,w5,w95,w90],[w215,w5,w6,w95,w14,w90],[w121,w3,w113,w6,w95,w14],[w111,w121,w3,w5,w6,w95],[w3,w35,w113,w15,w95,w90],[w63,w35,w5,w15,w95,w90],[w65,w3,w35,w15,w95,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 118 [14254191951658615519,17374793855480700800,12695076156672761770,15830076775407340143,11290465960411138117,17634344572893922015,6678797546932597466,18138718492211347474,12441745206201909095,15528212872583206277,7491539110762448965,1258740982362441855,14641117661120238047,14965210888388800945,65]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w3,w35,w5,w15,w97,w90],[w350,w35,w5,w95,w14,w90],[w197,w3,w35,w5,w95,w90],[w3,w35,w5,w199,w95,w90],[w3,w35,w5,w6,w200,w90],[w215,w5,w95,w14,w90],[w351,w3,w5,w95,w14,w90],[w121,w245,w5,w95,w14,w90],[w111,w121,w3,w35,w5,w95],[w106,w121,w5,w95,w14,w90],[w218,w121,w5,w95,w14,w90],[w121,w3,w113,w95,w14],[w121,w3,w5,w97,w95,w14],[w198,w3,w113,w95,w14,w90],[w352,w35,w5,w95,w14,w90],[w3,w35,w5,w200,w95,w90],[w111,w353,w3,w5,w95,w90],[w111,w35,w245,w5,w95,w90],[w111,w198,w3,w5,w95,w90],[w116,w113,w95,w14,w90],[w111,w354,w35,w5,w6,w90],[w111,w3,w35,w5,w6,w355],[w111,w325,w34,w3,w5,w90],[w111,w325,w121,w3,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 85 [2727705577438368223,14254191908230984879,6719627676671253632,3428467888031318400,1359977189057048059,7002529176481770999,10461290269395463673,3437082733231152128,16075439563406702731,11282202190986005010,9140558750262432479,17431078032855473671,218]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w214,w35,w143,w14,w90],[w214,w35,w113,w6,w14,w90],[w310,w214,w35,w6,w14,w90],[w111,w214,w35,w5,w6,w90],[w112,w3,w35,w6,w14,w90],[w111,w3,w154,w35,w6,w90],[w3,w35,w349,w143,w14,w90],[w3,w35,w349,w5,w15,w90],[w34,w3,w35,w98,w14,w90],[w111,w34,w3,w35,w143,w90],[w34,w3,w35,w196,w14,w90],[w111,w83,w34,w3,w35,w90],[w3,w35,w119,w6,w14,w90],[w34,w35,w113,w279,w14,w90],[w34,w3,w35,w113,w15,w90],[w356,w3,w35,w6,w14,w90],[w310,w34,w3,w35,w15,w90],[w34,w3,w35,w5,w346,w90],[w111,w34,w35,w5,w279,w90],[w214,w35,w155,w14,w90],[w34,w214,w35,w113,w14,w90],[w310,w34,w214,w35,w14,w90],[w111,w34,w214,w35,w5,w90],[w3,w35,w349,w155,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 74 [3311469442225707298,18235883674360250321,8646369085163233258,16076675434019074668,10507229979188602065,9197459567455105215,1287785599160360440,3314106026705099764,5428352875350660418,7803451432424467564,2512841428235668299,5428745353439303672]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w34,w3,w35,w99,w14,w90],[w111,w34,w3,w35,w155,w90],[w34,w112,w3,w35,w14,w90],[w111,w34,w3,w154,w35,w90],[w111,w34,w121,w3,w35,w5],[w34,w357,w35,w113,w14,w90],[w34,w3,w35,w119,w14,w90],[w34,w356,w3,w35,w14,w90],[w111,w34,w357,w35,w5,w90],[w111,w34,w35,w245,w5,w90],[w111,w34,w35,w5,w358,w90],[w111,w4,w34,w35,w5,w90],[w111,w34,w3,w5,w207,w90],[w111,w359,w34,w3,w5,w90],[w111,w310,w34,w3,w35,w5],[w215,w35,w6,w143,w14,w90],[w215,w35,w5,w15,w6,w90],[w106,w121,w35,w113,w6,w14],[w111,w106,w121,w35,w5,w6],[w121,w3,w35,w6,w98,w14],[w111,w121,w3,w35,w6,w143],[w111,w83,w121,w3,w35,w6],[w218,w121,w35,w113,w6,w14],[w121,w35,w113,w6,w279,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 48 [2512887843185827312,9201467541021518583,2512940619779943927,2158780017878730744,18171991708611567585,3374606652835492397,1102552237222466015,3310201661643683028,2534948449576816403,4679242071422858127,3148121604952799]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w121,w3,w35,w113,w15,w6],[w3,w35,w5,w6,w229,w90],[w121,w227,w3,w35,w5,w6],[w111,w218,w121,w35,w5,w6],[w111,w121,w35,w245,w5,w6],[w111,w121,w35,w5,w358,w6],[w111,w4,w121,w35,w5,w6],[w111,w121,w35,w5,w6,w279],[w111,w121,w3,w5,w207,w6],[w111,w359,w121,w3,w5,w6],[w350,w35,w143,w14,w90],[w3,w35,w201,w143,w14,w90],[w3,w201,w143,w14,w90],[w233,w35,w6,w98,w14,w90],[w3,w6,w98,w177,w14,w90],[w178,w3,w6,w98,w14,w90],[w179,w3,w35,w6,w98,w90],[w3,w35,w199,w143,w90],[w3,w35,w6,w202,w90],[w111,w77,w35,w5,w6,w90],[w111,w3,w329,w5,w6,w90],[w111,w3,w187,w5,w6,w90],[w236,w3,w35,w5,w6,w90],[w111,w3,w35,w5,w6,w196]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 75 [16108042356828418783,17740487405366800690,10341159746653877037,16808597559407742451,14535023305196041393,3611312748523367930,16114774418272931756,8044323875643906866,5438937524505619966,5497526038215576907,17802531743989626639,18154342102242163531,342536169450517215]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w203,w3,w35,w5,w6,w90],[w237,w35,w6,w196,w14,w90],[w236,w3,w35,w6,w196,w90],[w111,w3,w35,w6,w196],[w203,w3,w35,w6,w90],[w116,w35,w5,w15,w6,w90],[w3,w5,w123,w15,w6,w90],[w239,w3,w5,w15,w6,w90],[w3,w35,w5,w6,w118,w90],[w116,w239,w6,w14,w90],[w116,w35,w6,w190,w14,w90],[w116,w194,w35,w6,w90],[w116,w35,w113,w15,w6,w90],[w241,w123,w6,w14,w90],[w113,w123,w6,w279,w14,w90],[w3,w123,w6,w190,w14,w90],[w3,w113,w123,w15,w6,w90],[w116,w239,w3,w6,w14,w90],[w239,w113,w6,w279,w14,w90],[w239,w3,w6,w190,w14,w90],[w239,w3,w113,w15,w6,w90],[w194,w3,w35,w6,w190,w90],[w3,w35,w113,w6,w240,w90],[w268,w35,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 111 [13783597831062089197,4328273658193406965,14460795748941422350,861525711241606340,17370910446788350431,16090301798363741981,16117565165837689122,16072974923015781409,10950643366873238305,2607019180753887263,17662707756469972360,17879151961249150871,16088034296079557149,2270365354737922097,4818680274792603416,12472792695496896628,10086232486271115181,451168259173965523,29691]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w3,w124,w113,w6,w14,w90],[w273,w3,w35,w113,w6,w90],[w3,w35,w243,w113,w6,w90],[w116,w194,w3,w35,w6,w90],[w194,w35,w113,w6,w279,w90],[w63,w35,w113,w15,w6,w90],[w3,w35,w113,w6,w118,w90],[w3,w35,w15,w6,w118,w90],[w3,w35,w6,w118,w90],[w283,w3,w35,w15,w6,w90],[w135,w3,w35,w113,w15,w6],[w3,w35,w15,w6,w204,w90],[w3,w35,w6,w204,w90],[w63,w310,w35,w15,w6,w90],[w63,w345,w35,w5,w15,w90],[w3,w35,w15,w6,w360,w90],[w44,w35,w5,w15,w6,w90],[w65,w44,w35,w15,w6,w90],[w65,w3,w187,w15,w6,w90],[w3,w35,w15,w6,w285,w90],[w65,w345,w3,w35,w15,w90],[w3,w35,w5,w15,w201,w90],[w3,w5,w15,w201,w90],[w3,w35,w361,w5,w15,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 89 [18094129723886733903,8881907311366946611,4017162686500192991,18141976785749689055,16123482588166747181,13812912649940106273,17519548937717938943,9194943223892180769,12102107742846524922,17671071802962820156,6282450769010959661,11164489706110050055,13023514865224650524,55614268096964]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w232,w5,w6,w201,w14,w90],[w3,w5,w201,w143,w14,w90],[w362,w35,w5,w346,w6,w90],[w363,w3,w35,w346,w6,w90],[w3,w35,w5,w199,w143,w90],[w63,w33,w143,w14,w90],[w63,w135,w1,w143,w14,w90],[w63,w1,w15,w98,w14,w90],[w1,w364,w143,w14,w90],[w33,w135,w3,w143,w14,w90],[w33,w3,w15,w98,w14,w90],[w365,w3,w143,w14,w90],[w135,w3,w1,w15,w98,w14],[w182,w135,w1,w143,w14,w90],[w350,w330,w143,w14,w90],[w366,w367,w1,w290,w14,w90],[w366,w3,w368,w290,w14,w90],[w233,w183,w6,w98,w14,w90],[w233,w183,w6,w14,w90],[w233,w1,w6,w331,w14,w90],[w233,w179,w1,w6,w14,w90],[w183,w3,w184,w98,w14,w90],[w3,w6,w98,w185,w14,w90],[w369,w1,w6,w98,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 66 [5971634544977720031,7763292612874536084,1728181262714306508,17496730216376175353,14273892879151410445,16303754218663330348,5971671048775484561,16114774419622983606,5971630298125769522,16726440425961462]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w186,w3,w6,w98,w14,w90],[w234,w1,w6,w202,w14,w90],[w250,w3,w6,w202,w14,w90],[w370,w77,w1,w6,w14,w90],[w253,w77,w6,w14,w90],[w194,w77,w1,w6,w14,w90],[w116,w1,w6,w82,w14,w90],[w3,w187,w5,w6,w90,w188],[w371,w3,w187,w5,w6,w90],[w266,w1,w6,w196,w14,w90],[w372,w3,w6,w196,w14,w90],[w272,w3,w1,w196,w14,w90],[w289,w1,w6,w196,w14,w90],[w373,w1,w6,w196,w14,w90],[w116,w1,w6,w196,w14,w90],[w253,w3,w6,w196,w14,w90],[w253,w3,w6,w196,w14],[w194,w3,w1,w6,w196,w14],[w83,w1,w252,w6,w14,w90],[w83,w3,w251,w6,w14,w90],[w374,w237,w6,w196,w14,w90],[w141,w237,w1,w196,w14,w90],[w237,w1,w6,w375,w14,w90],[w236,w237,w1,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 54 [134978117054049777,1259789588541451253,9673516340082978296,12735041160020602638,4275525697329689523,15659824852762134079,15856598697729701873,96423035]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w237,w1,w6,w196,w376,w14],[w111,w237,w1,w6,w196,w14],[w111,w3,w1,w6,w375,w196],[w377,w1,w6,w196,w14,w90],[w236,w3,w1,w6,w196,w376],[w203,w238,w1,w6,w14,w90],[w203,w3,w1,w6,w375,w90],[w373,w1,w190,w14,w90],[w1,w5,w6,w378,w14,w90],[w197,w373,w1,w5,w6,w90],[w3,w5,w6,w379,w14,w90],[w197,w380,w3,w5,w6,w90],[w116,w1,w381,w14,w90],[w116,w5,w251,w6,w14,w90],[w116,w272,w382,w5,w14,w90],[w1,w5,w6,w259,w14,w90],[w135,w116,w1,w5,w6,w14],[w194,w3,w5,w251,w6,w90],[w253,w3,w264,w143,w14,w90],[w3,w5,w6,w260,w14,w90],[w4,w239,w194,w6,w14,w90],[w135,w194,w3,w1,w5,w6],[w116,w253,w6,w383,w14,w90],[w116,w1,w113,w6,w254,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 43 [17638983319336908815,16085455089510388075,2160955823853796897,14254453333036110292,15090704396254573010,3312221539105320442,1820607342714837]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w116,w253,w256,w6,w14,w90],[w116,w113,w256,w312,w14,w90],[w116,w1,w256,w190,w14,w90],[w116,w253,w384,w6,w14,w90],[w116,w194,w1,w384,w6,w90],[w116,w257,w1,w113,w6,w14],[w116,w113,w251,w6,w14,w90],[w116,w253,w6,w190,w14,w90],[w116,w253,w272,w6,w14,w90],[w116,w253,w194,w6,w14,w90],[w116,w253,w6,w385,w14,w90],[w116,w253,w264,w6,w14,w90],[w116,w253,w251,w6,w14,w90],[w116,w251,w6,w14,w90],[w116,w253,w15,w6,w14,w90],[w386,w116,w253,w6,w14,w90],[w116,w253,w290,w6,w14,w90],[w345,w116,w253,w6,w14,w90],[w116,w272,w1,w190,w14,w90],[w116,w1,w290,w190,w14,w90],[w116,w1,w6,w240,w14,w90],[w116,w387,w6,w14,w90],[w116,w1,w6,w388,w14,w90],[w116,w1,w6,w388,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 88 [3314177495409418741,7124519113302602229,9760803928970088688,7201290053005827199,9759334541024589115,17890037101059517944,8710512789740156823,8871562736354940379,2271907687017229816,16282895294941755534]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w116,w272,w113,w312,w14,w90],[w116,w272,w382,w113,w14,w90],[w116,w276,w6,w14,w90],[w116,w262,w6,w312,w14,w90],[w116,w1,w389,w14,w90],[w116,w194,w390,w6,w14,w90],[w116,w239,w194,w6,w14,w90],[w391,w116,w194,w6,w14,w90],[w116,w194,w6,w312,w14,w90],[w116,w194,w1,w15,w6,w90],[w1,w113,w6,w259,w14,w90],[w116,w1,w6,w118,w14,w90],[w135,w116,w1,w113,w6,w14],[w253,w3,w113,w6,w258,w90],[w253,w113,w264,w279,w14,w90],[w253,w3,w264,w190,w14,w90],[w392,w3,w251,w6,w14,w90],[w113,w251,w241,w6,w14,w90],[w116,w3,w251,w6,w14,w90],[w113,w251,w6,w279,w14,w90],[w3,w251,w6,w190,w14,w90],[w393,w3,w251,w6,w14,w90],[w194,w3,w113,w251,w6,w90],[w253,w3,w290,w190,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 72 [17560583133347313008,16101529391384262401,17903778918363428194,9856118313552765469,7124590285616766893,16130758722522696697,15850347992575636322,15433268999647027935,16091395678747620273,15131921985944026722,9159509133814209823,15884349915]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w253,w265,w6,w14,w90],[w3,w113,w6,w260,w14,w90],[w253,w3,w6,w118,w14,w90],[w135,w253,w3,w113,w6,w14],[w253,w3,w394,w6,w14,w90],[w266,w52,w113,w6,w14,w90],[w266,w1,w190,w14,w90],[w3,w113,w395,w6,w14,w90],[w372,w396,w113,w6,w14,w90],[w3,w113,w397,w6,w14,w90],[w3,w398,w267,w6,w14,w90],[w399,w3,w1,w190,w14,w90],[w400,w3,w1,w14,w90],[w272,w268,w1,w190,w14,w90],[w268,w1,w190,w14,w90],[w272,w3,w189,w190,w14,w90],[w3,w189,w190,w14,w90],[w273,w3,w1,w190,w14,w90],[w3,w1,w274,w190,w14,w90],[w275,w1,w6,w190,w14,w90],[w276,w3,w6,w190,w14,w90],[w277,w3,w1,w190,w14,w90],[w3,w1,w243,w190,w14,w90],[w135,w3,w1,w113,w190,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 55 [17743966293241755665,16280920430086211117,17493418134159783680,6980395201484429101,12619775409947880947,2157514645938441714,39391357531566549]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w275,w1,w190,w14,w90],[w276,w3,w190,w14,w90],[w401,w3,w1,w190,w14,w90],[w194,w1,w241,w190,w14,w90],[w194,w3,w1,w240,w190,w90],[w269,w3,w1,w113,w190,w14],[w194,w265,w1,w6,w14,w90],[w272,w400,w3,w1,w14,w90],[w268,w382,w113,w6,w14,w90],[w268,w189,w113,w6,w14,w90],[w272,w268,w113,w312,w14,w90],[w52,w268,w113,w6,w14,w90],[w402,w189,w113,w6,w14,w90],[w272,w189,w113,w279,w14,w90],[w396,w189,w113,w6,w14,w90],[w403,w3,w113,w6,w14,w90],[w273,w1,w113,w279,w14,w90],[w1,w113,w274,w279,w14,w90],[w272,w3,w1,w118,w14,w90],[w135,w272,w3,w1,w113,w14],[w272,w268,w382,w113,w14,w90],[w272,w268,w189,w113,w14,w90],[w272,w402,w189,w113,w14,w90],[w272,w396,w189,w113,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 40 [17375764720029654843,9600416801245640493,2823180138819562997,16093445240520892279,15412427675105359730,11355595530540372473,17492670205670585025,59338893101]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w273,w402,w1,w113,w14,w90],[w402,w1,w113,w274,w14,w90],[w275,w113,w6,w312,w14,w90],[w276,w113,w6,w279,w14,w90],[w277,w1,w113,w279,w14,w90],[w277,w3,w113,w312,w14,w90],[w277,w404,w1,w113,w14,w90],[w277,w3,w405,w113,w14,w90],[w194,w3,w113,w263,w14,w90],[w3,w243,w113,w312,w14,w90],[w194,w1,w113,w15,w279,w90],[w135,w194,w3,w1,w113,w6],[w63,w113,w6,w32,w14,w90],[w63,w33,w113,w6,w14,w90],[w63,w1,w6,w118,w14,w90],[w63,w135,w1,w113,w6,w14],[w33,w113,w6,w244,w14,w90],[w33,w113,w15,w279,w14,w90],[w33,w3,w6,w118,w14,w90],[w33,w135,w3,w113,w6,w14],[w1,w241,w6,w118,w14,w90],[w1,w113,w279,w118,w14,w90],[w3,w390,w6,w118,w14,w90],[w1,w6,w244,w118,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 54 [14352404058296130860,8277349427162979824,16075326388415442430,3310757227151933826,18266451062610542392,10922878318766147629,17763005454927191965,17467261695832352269,9430515602983605293,11377269112605463033,4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w1,w15,w279,w118,w14,w90],[w3,w6,w32,w118,w14,w90],[w1,w279,w118,w14,w90],[w1,w6,w118,w246,w14,w90],[w247,w1,w6,w118,w14,w90],[w3,w6,w118,w406,w14,w90],[w282,w3,w6,w118,w14,w90],[w3,w35,w1,w6,w118,w90],[w283,w1,w6,w244,w14,w90],[w283,w1,w15,w279,w14,w90],[w283,w3,w6,w32,w14,w90],[w135,w1,w113,w6,w244,w14],[w135,w1,w113,w15,w279,w14],[w135,w3,w113,w6,w32,w14],[w182,w135,w1,w113,w6,w14],[w407,w135,w1,w113,w6,w14],[w135,w1,w113,w241,w6,w14],[w135,w3,w113,w390,w6,w14],[w350,w330,w113,w6,w14,w90],[w330,w113,w6,w408,w14,w90],[w63,w1,w6,w204,w14,w90],[w33,w3,w6,w204,w14,w90],[w248,w1,w6,w204,w14,w90],[w63,w33,w310,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 45 [3311200605216657887,17662542965342592952,16113255141591797983,18002019305530183888,17671866750096039763,17784606417510979629,6652364341388699693,394454134908843727,58471416484575]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w350,w330,w310,w6,w14,w90],[w63,w1,w6,w360,w14,w90],[w63,w1,w6,w285,w14,w90],[w33,w3,w6,w360,w14,w90],[w33,w3,w6,w285,w14,w90],[w135,w3,w1,w6,w360,w14],[w65,w44,w6,w32,w14,w90],[w65,w287,w6,w244,w14,w90],[w1,w6,w285,w244,w14,w90],[w1,w15,w285,w279,w14,w90],[w3,w6,w285,w32,w14,w90],[w135,w3,w1,w6,w285,w14],[w44,w1,w6,w285,w14,w90],[w65,w284,w1,w6,w14,w90],[w65,w396,w287,w6,w14,w90],[w409,w1,w6,w285,w14,w90],[w3,w410,w6,w285,w14,w90],[w65,w396,w1,w6,w285,w14],[w411,w1,w6,w285,w14,w90],[w412,w1,w6,w285,w14,w90],[w407,w283,w1,w6,w14,w90],[w3,w292,w290,w143,w14,w90],[w413,w3,w5,w6,w14,w90],[w288,w289,w6,w414,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 22 [18162437124915679813,13833922473967837663,18156035257605369343,1812182075]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w288,w289,w290,w312,w14,w90],[w288,w292,w6,w408,w14,w90],[w289,w1,w6,w415,w14,w90],[w288,w52,w289,w6,w14,w90],[w288,w396,w292,w6,w14,w90],[w288,w413,w3,w6,w14,w90],[w288,w52,w3,w6,w415,w90],[w416,w293,w6,w14,w90],[w416,w1,w6,w417,w14,w90],[w293,w295,w6,w279,w14,w90],[w293,w3,w6,w417,w14,w90],[w296,w3,w1,w417,w14,w90],[w296,w1,w295,w279,w14,w90],[w296,w418,w1,w295,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 300) (nx := stop_x_4) (decHints stop_P 29 [1005027155237854983,2160357688909475293,12503683473000597600,2369932756788679391,1012735502391381496,430815]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ stop_d_5_15)))) ++ ((((stop_d_5_16 ++ stop_d_5_17) ++ (stop_d_5_18 ++ stop_d_5_19)) ++ ((stop_d_5_20 ++ stop_d_5_21) ++ (stop_d_5_22 ++ stop_d_5_23))) ++ (((stop_d_5_24 ++ stop_d_5_25) ++ (stop_d_5_26 ++ stop_d_5_27)) ++ ((stop_d_5_28 ++ stop_d_5_29) ++ (stop_d_5_30 ++ stop_d_5_31)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 stop_l_5_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_16 stop_l_5_17) (LevelN_append stop_l_5_18 stop_l_5_19)) (LevelN_append (LevelN_append stop_l_5_20 stop_l_5_21) (LevelN_append stop_l_5_22 stop_l_5_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_24 stop_l_5_25) (LevelN_append stop_l_5_26 stop_l_5_27)) (LevelN_append (LevelN_append stop_l_5_28 stop_l_5_29) (LevelN_append stop_l_5_30 stop_l_5_31)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 758 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w35,w5,w6,w298,w14,w90],[w1,w113,w6,w298,w14,w90],[w35,w300,w5,w6,w14,w90],[w79,w34,w35,w5,w14,w90],[w79,w419,w35,w5,w6,w14,w90],[w79,w121,w35,w5,w6,w14,w90],[w79,w35,w113,w6,w14,w90],[w111,w79,w35,w5,w6,w90],[w1,w113,w122,w6,w14,w90],[w79,w253,w113,w6,w14,w90],[w79,w272,w1,w113,w14,w90],[w79,w194,w1,w113,w6,w14,w90],[w120,w1,w5,w6,w14,w90],[w79,w1,w295,w6,w14,w90],[w420,w302,w128,w5,w6,w14,w90],[w421,w302,w128,w5,w6,w14,w90],[w127,w302,w128,w5,w6,w14,w90],[w127,w128,w5,w6,w14,w90],[w128,w304,w5,w6,w14,w90],[w302,w5,w6,w131,w14,w90],[w302,w128,w6,w143,w14,w90],[w83,w302,w128,w6,w14,w90],[w302,w128,w113,w6,w14,w90],[w310,w302,w128,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 435 [13991209114702582272,16527326467561006069,12403666178972039089,17357160331569526108,2458409459736316914,16109954150808281685,13236883990012152096,5715598633239456455,5957219008983605851,5919051407682093538,2498393835023036965,18069264693493555019,4549746332838034339,11742506995309458684,4565618211841659183,2186320996157416018,13989813025176882780,5477493940195472837,4561122074897914779,14251376168648570305,12961462252742096213,795795068668852931,1364596576554472373,6031517128469667647,15345438418003070725,18266319010104299776,13740676791041127698,18072062176865866014,14973561942546697523,17357917271590554828,6678184292370889703,5060703905636236124,4788440827413380025,8954265293824522783,980923683268094495,899758916933574413,6913587414384463628,15879425569094103547,955903752881172960,7850331394261454204,6853090065855158528,16129064555152918009,18007068201115299936,7404168538607305741,17724981664644134134,11063366167417032601,12804210832778616644,17560589515972113331,10312042038056139733,13517884328078586297,17416201301883555355,6980327750976079373,1831408]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w302,w128,w5,w15,w6,w14,w90],[w386,w302,w128,w5,w6,w14,w90],[w302,w128,w5,w290,w6,w14,w90],[w345,w302,w128,w5,w6,w14,w90],[w306,w1,w5,w131,w14,w90],[w306,w128,w35,w5,w6,w14,w90],[w141,w1,w5,w131,w14,w90],[w134,w1,w5,w6,w131,w14,w90],[w128,w35,w5,w6,w131,w14,w90],[w128,w1,w113,w6,w131,w14,w90],[w128,w1,w5,w15,w131,w14,w90],[w128,w1,w5,w290,w131,w14,w90],[w128,w1,w5,w6,w136,w14,w90],[w134,w1,w5,w131,w14,w90],[w128,w1,w113,w131,w14,w90],[w310,w128,w1,w131,w14,w90],[w128,w1,w5,w136,w131,w14,w90],[w1,w113,w131,w14,w90],[w141,w129,w128,w5,w6,w14,w90],[w129,w128,w5,w6,w14,w90],[w141,w128,w1,w148,w6,w14,w90],[w141,w130,w128,w1,w6,w14,w90],[w130,w128,w1,w6,w14,w90],[w144,w128,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 370 [13092968931713142541,14127221680291034043,17562840488632126964,17984167492938469365,12748477658052625933,13491490775213962677,8603688207932242747,17782124185921207099,17073395336107284765,13587214454918457593,5588775775823394229,17606275147859706897,1006482563419796117,6985487324737933238,5732907445254484591,13645721824135280910,17392695541127732995,1099711421322339892,11472062119314790134,4283408409794862880,8023758610092724575,2783751766845666883,1454446076847857138,17653074749332087025,17560585786935446045,1108437531838783329,13186605091462140854,8602424722492950003,5707460822246570811,14221157848799273459,8602433518594390966,1106536365144108140,2160035630049064374,2186621723056781226,2250551811622457824,17662926401518564277,11498171569288847156,2160936090973380081,17415895668869996506,6980310170918313938,16112348522135031282,7823229601584880240,1869768155450225119,16102204801817230139,17562788697472890033,1039121723493669661,8338354198521013819,17417125630359871262,2158402810527779613,303003]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w128,w145,w1,w5,w6,w14,w90],[w141,w128,w35,w5,w6,w14,w90],[w141,w128,w1,w143,w14,w90],[w83,w141,w128,w1,w14,w90],[w141,w128,w1,w113,w6,w14,w90],[w310,w141,w128,w1,w6,w14,w90],[w141,w128,w1,w5,w15,w14,w90],[w386,w141,w128,w1,w5,w14,w90],[w141,w128,w1,w5,w290,w14,w90],[w345,w141,w128,w1,w5,w14,w90],[w141,w129,w128,w5,w14,w90],[w141,w128,w1,w148,w14,w90],[w141,w130,w128,w1,w14,w90],[w144,w141,w128,w1,w5,w14,w90],[w141,w128,w145,w1,w5,w14,w90],[w141,w128,w1,w113,w14,w90],[w310,w141,w128,w1,w14,w90],[w127,w134,w128,w5,w6,w14,w90],[w133,w128,w1,w5,w6,w14,w90],[w69,w134,w128,w5,w6,w14,w90],[w134,w128,w35,w5,w6,w90],[w134,w128,w1,w6,w143,w14,w90],[w134,w128,w1,w143,w14,w90],[w83,w134,w128,w1,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 293 [2697474877536730511,4176050690142810591,17617196764123214303,11358605126354034521,18288489850136015327,16139526618663372374,7418805981134340289,1948187219439096132,4556242021034144223,5077518717552555080,17383462057132628740,2157459183322777613,12786117332015233884,15399321015704686065,1217198044336077744,10363625857763604251,5731383345823906298,8626357494359053041,10878101435911531628,8546140828252224315,6883184347015647455,11513720434262666168,14102618570848176634,17562842011253155068,15635494339698810755,18045787299702503839,17560574886999166237,13527553175396573061,13221357745538988095,10439198179752113083,17417741059861432182,16076469343064547248,16095053622453953745,13722391049343465169,15122976626644727735,10339263054128035766,18275533749300475855,4920738898327281445,18405971943996510687,13171224387027762946,14679127690165597803,12820541729212001213,18113723555408184063,233]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w134,w128,w1,w5,w15,w6,w90],[w128,w317,w5,w6,w14,w90],[w128,w5,w6,w76,w14,w90],[w69,w128,w113,w6,w14,w90],[w128,w35,w93,w5,w6,w14,w90],[w128,w93,w5,w6,w14,w90],[w35,w93,w5,w6,w14,w90],[w93,w5,w6,w14,w90],[w106,w35,w5,w6,w14,w90],[w127,w128,w35,w5,w6,w14,w90],[w128,w323,w35,w5,w6,w14,w90],[w324,w128,w35,w5,w6,w14,w90],[w128,w55,w35,w5,w6,w14,w90],[w128,w35,w5,w6,w95,w14,w90],[w128,w35,w5,w95,w14,w90],[w128,w5,w95,w14,w90],[w325,w128,w35,w5,w6,w14,w90],[w34,w128,w35,w5,w6,w14,w90],[w34,w128,w35,w5,w14,w90],[w128,w35,w13,w5,w6,w14,w90],[w128,w35,w6,w143,w14,w90],[w83,w128,w35,w5,w6,w14,w90],[w83,w128,w35,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 462 [17563931992728648543,1005507181474340854,12805552435729608617,1154903873800841201,8068214106796989937,4429122978356534862,789114260197323191,1962850020707147255,12805734251583970823,14553979522581513169,8882491198967308767,2159408778313694235,8996817630558911577,18392946604819073567,12804937629040041501,1099143230714158577,5185833170886401524,17722191590424784173,18010422104049020701,4682089543182180234,14924353086527848671,11669439877429190619,17991861948357523999,12752803263275077440,12885364640932819983,17582861134353789648,1658132898456227885,11671019196564112095,1005446157691732191,207072067881983988,4485851220735277819,2180008211531889423,13671274399343438607,18139286266196771373,8646541195770585133,16090602783970888973,17642764539135915282,4543412041302597537,3312699752061990852,18091768315373386913,16127722267914060077,13019890227410882066,17607658102044167165,17419705479040524100,17429734262031991341,17735984131498852909,16095081266209823680,3311789149704288993,1090528073087352800,17833430851023347196,16086326363207593739,13903113576777841808,1099231546255111964,16437700771867148780,13904803526139101433,2512813632685572319,2512802933950787066,3310918831152017852,2512975804244352930,13768398995470669567,17524314442239885554,2160023436833681366,11510450304658669503,8058901741115064525,5148271401772379101,18438263836822789945,2796541339065380637,1027077064193154601,12695608104670012127,214365403503861407,16096760035340902395,13475578789550864178,17428715597300379069,16328468930554206960,17358014938231888368,4139306836525]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w128,w35,w5,w15,w6,w90],[w128,w1,w15,w143,w14,w90],[w128,w1,w290,w143,w14,w90],[w128,w1,w6,w98,w14,w90],[w128,w1,w6,w98,w14],[w328,w1,w5,w6,w14,w90],[w128,w81,w5,w6,w14,w90],[w128,w1,w5,w6,w82,w14,w90],[w128,w1,w5,w6,w82,w90],[w128,w1,w5,w6,w196,w14,w90],[w128,w1,w6,w196,w14,w90],[w380,w128,w5,w6,w14,w90],[w128,w1,w5,w381,w14,w90],[w422,w128,w1,w5,w6,w14,w90],[w422,w128,w1,w5,w14,w90],[w253,w128,w5,w6,w14,w90],[w128,w1,w5,w190,w14,w90],[w272,w128,w1,w5,w6,w14,w90],[w272,w128,w1,w5,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 469 [3313715841143534047,3665810447302090577,2493619755705118202,16076515536639851387,18244891271677363746,7778248150933018971,4818737184479623987,7999224855045864370,6065772841187316815,13600022030446739689,18425479716392026847,1243385979742749741,18105764348823879958,16500024501469040873,12816982063569227697,4818738481618530495,16499864951636008890,18126017611640130498,2158372184206930665,13545626328292353548,11075527904931496063,17602532329087316703,18157322024285144109,4663208288196575967,4940703791675280907,8337209034987090655,7382600116139459513,17367883788791445097,8337456154428535597,12745538805183032826,1029622468039898179,5961484716686199,10345813134715827633,1050399623366107464,7909362998475613286,1032377362104468406,3187383998983441979,4877646061554086841,8522576988262174324,1971210141206788923,15914726027174302431,6984453773713399611,13972201493530295054,1974295427083107789,15797461167082442564,17562297878560134619,15050778355942767520,32574196363795449,10914830192339073799,8338198603233518692,11990040099108570939,17560577590077093632,265965518946754320,989050736]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w128,w1,w113,w5,w290,w6,w14],[w253,w128,w113,w6,w14,w90],[w128,w1,w113,w6,w190,w14,w90],[w128,w1,w113,w190,w14,w90],[w128,w1,w190,w14,w90],[w272,w128,w1,w113,w6,w14,w90],[w272,w128,w1,w113,w14,w90],[w128,w1,w113,w290,w6,w14],[w128,w1,w5,w6,w107,w14,w90],[w1,w5,w15,w6,w107,w14,w90],[w1,w5,w6,w107,w14,w90],[w182,w1,w5,w15,w6,w14,w90],[w33,w128,w5,w15,w6,w14,w90],[w33,w128,w5,w6,w14,w90],[w128,w1,w15,w6,w168,w14,w90],[w65,w128,w1,w15,w6,w14,w90],[w65,w128,w1,w6,w14,w90],[w135,w128,w1,w5,w15,w6,w14],[w135,w128,w1,w5,w6,w14],[w128,w423,w1,w5,w6,w14,w90],[w330,w128,w5,w290,w6,w14,w90],[w330,w128,w5,w6,w14,w90],[w128,w1,w290,w6,w340,w14,w90],[w288,w128,w1,w290,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 381 [1006098982717317344,18018751592437332809,1962256465411324832,16076508422118554303,724827870310824400,17598785002558524206,8071642018666248123,4581206953482533696,9201904912990944153,4749603863114624503,6815323903808518942,15361199669928249316,3311196580344760932,6980363871671357413,13542432789704717241,10176731841973384251,11020788976904810299,13969884663448471040,16266015710599049650,4951697097003047792,17465767625822720735,18216808863297911069,16135172266439709485,3313016410420933474,1564191183115312982,16130220398357749149,6987725009010423650,70322630740882143,2236894408873231071,5904590683614831094,6989233361145427231,8931688870992146641,18284382212175295515,15433259591049135661,4907546347290125023,1005923255546310485,6065779034973773816,843689216146531577,18103305926713655084,267509938971960031,17565656779523650271,4283962173224064813,8134539828319173691,7124456213948677150,16075367969820994557,8277395310817228354,3935875585055075828,15856597247085175263,18284859897046483167,16089447209201792045,2427919978737022578,17924193673452642062,2169440637742534599,12806427239735704893,4304446679113531489,3310955924688225860,48291719]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w288,w128,w1,w6,w14,w90],[w320,w3,w6,w76,w14,w90],[w3,w113,w6,w76,w14,w90],[w321,w3,w5,w6,w76,w14,w90],[w3,w113,w322,w6,w14,w90],[w69,w116,w113,w6,w14,w90],[w69,w194,w3,w113,w6,w14,w90],[w69,w424,w5,w6,w14,w90],[w69,w3,w295,w6,w14,w90],[w35,w195,w5,w6,w14,w90],[w198,w35,w5,w6,w95,w14,w90],[w198,w35,w5,w95,w14,w90],[w198,w5,w6,w95,w14,w90],[w198,w5,w95,w14,w90],[w325,w198,w5,w6,w14,w90],[w198,w34,w35,w5,w6,w14,w90],[w198,w34,w35,w5,w14,w90],[w198,w121,w35,w5,w6,w14,w90],[w198,w35,w6,w143,w14,w90],[w83,w198,w35,w6,w14,w90],[w198,w35,w113,w6,w14,w90],[w310,w198,w35,w6,w14,w90],[w198,w35,w5,w15,w6,w90],[w198,w35,w5,w290,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 472 [1025488360591975351,3312182279860891872,8277518455903621527,3312184252855873547,16129411103950962887,3313086782134681202,8277438000713907464,548909121356922634,3311244718191278174,8251403240120285127,9430282730324811527,1953361278768328578,1950341179014873311,1953346238462091035,13464312096755489672,13509526781970944433,885007850674261179,874503011509751054,5577758670984281102,8872725567485697869,17868456893521828530,206921857584575583,11091234178388897998,9430408439440055467,9430528821471088123,1707076572186791948,17503666024876799921,1049655201498319121,16730303034194239359,17352251026198600137,6704740336369909751,9177505211790137625,17985204474054299846,13876399209294972945,18293866985616908169,2967302572950019597,3312907147903015369,10758834058273856569,11028447908600410335,5273143352636281336,17847993480783127163,16098448875766918123,14375302728721154288,17904392325215022064,16117164261760765709,16109109753394725104,16088537582487980434,2965279070396320386,3310683766031679262,10583352531785017689,18010140773426597531,2493280252351600941,13766927819742248879,15336253063996347103,16719945658435309188,3310725231183168720,17442329051381255434,16090602071873325088,16073894158172027778,1030508674386413714,16078535725474478971,6850521625669793042,3310373962280537588,16080715956529109400,12800038325754368930,11736180715192375223,9430444617263202501,11736235189221204222,4861431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w345,w198,w35,w5,w6,w14,w90],[w111,w198,w35,w5,w6,w90],[w108,w35,w5,w6,w14,w90],[w3,w35,w5,w149,w14,w90],[w150,w3,w35,w5,w14,w90],[w206,w3,w35,w5,w6,w14,w90],[w3,w323,w5,w95,w14,w90],[w3,w323,w35,w5,w15,w6,w90],[w111,w3,w323,w35,w5,w6,w90],[w347,w35,w5,w6,w14,w90],[w3,w35,w110,w5,w6,w14,w90],[w3,w35,w110,w5,w6,w14],[w324,w3,w5,w95,w14,w90],[w324,w3,w35,w5,w15,w6,w90],[w111,w324,w3,w35,w5,w6,w90],[w211,w35,w5,w6,w14,w90],[w152,w3,w35,w6,w14,w90],[w173,w3,w35,w5,w6,w14,w90],[w3,w55,w5,w95,w14,w90],[w310,w3,w55,w35,w6,w14,w90],[w111,w3,w55,w35,w5,w6,w90],[w34,w3,w35,w5,w95,w14,w90],[w34,w3,w5,w95,w14,w90],[w3,w419,w5,w6,w95,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 459 [3312846826209253666,1030494133448166746,14180069075500770015,14424456827229230292,3311433113458835391,16129974094633323929,16696206179888848786,1295544392350155297,2374174129549648607,18298371276734074760,2186967783300914957,1345184330939555618,1004906934276631310,12327008265318883259,17679648572494793643,17633597508746527021,2161086477218146861,3312672601138126592,11736287223232113419,12325456275501812810,18064442460559334069,134842287126870573,2331636312821149169,3312313807813259995,11736339044903280586,12804542366735327038,16103784333867797949,17690001625747342002,17906891750778616621,10384725364871067680,16103601623648502239,10031401894908129728,3352845119187187739,1004558401373077983,12889191280189431564,16095162362317508090,9808842535686812594,16540364594034477084,9621195680654905537,17851058222620602597,8924826810859932461,8078885654193615583,15842391884312589023,17990661956318296955,15793552278586772269,3077507545630182987,3311652859127455618,6536143825732832290,13293355185585841333,3312446101771987133,6110027874331871548,12325795111080161829,2471400815794597365,12836810086377266347,17495841075491515892,16103520235158559533,12397831168495517362,14042106827365953011,13069180237597780055,6164352538692700564,1020832512174502112,12406841592821977377,6612092748675621461,5531228806155990194,5409293197732856543,454854671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w121,w3,w5,w6,w95,w14,w90],[w3,w35,w113,w6,w95,w14,w90],[w3,w35,w5,w15,w95,w90],[w3,w35,w5,w290,w95,w14,w90],[w3,w35,w5,w6,w97,w14,w90],[w111,w3,w35,w5,w6,w95,w90],[w3,w419,w5,w95,w14,w90],[w121,w3,w35,w5,w95,w14,w90],[w121,w3,w5,w95,w14,w90],[w3,w35,w113,w95,w14,w90],[w310,w3,w35,w95,w14,w90],[w3,w35,w5,w97,w95,w14,w90],[w111,w3,w35,w5,w95,w90],[w3,w113,w95,w14,w90],[w354,w35,w5,w6,w14,w90],[w3,w35,w5,w6,w355,w14,w90],[w325,w34,w3,w5,w14,w90],[w325,w121,w3,w5,w6,w14,w90],[w111,w325,w3,w35,w5,w6,w90],[w214,w35,w5,w6,w14,w90],[w3,w154,w35,w6,w14,w90],[w3,w35,w349,w5,w6,w14,w90],[w34,w3,w35,w143,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 472 [16298284381796781487,9206165895841066481,14682542961143415519,12808469196047134193,2102610747072575793,2644191404210970402,5823962653281033244,2581370848261161183,2065829713941114356,1971782772473547691,17461101268010237051,7867209940074183981,14390343105905503731,18171457985411034612,16116989206473690188,872714199439788242,2065917674884956331,2049452229591047339,16081244985017687822,13631825063265041106,15937663383677752031,13987073558674169156,12370018739451901105,2025532355987569455,9303858250492277192,17836368755590094620,14220264296918027821,14449055872014254529,6163436871642284481,16502602254512230879,3313100639985893249,2241697867826913208,4738281472767299159,9380419555598439135,6904826491333975211,16268902768471571471,13903424447556881952,3311521074472942607,17144422226142093150,3310623872413092940,2025718430262419387,8200736963969143519,2030687889895120670,14618715734178398695,13992048200173437409,2702690475702354071,10932426397694631410,10245121881032854193,10714667292705027250,13376304374912169291,16105521731436686836,16347920565872229090,16089441690739225031,926575090352388578,13527344098126297979,10716750917391887867,16347868305276507849,10296036950617763324,2487546978555090206,3311711305576303435,1093795149606335900,10064379181310901116,11045974385435533083,4477898692290804043,17448513820240830283,5414438217664025133,324319]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w83,w34,w3,w35,w14,w90],[w34,w3,w35,w113,w6,w14,w90],[w310,w34,w3,w35,w6,w14,w90],[w34,w3,w35,w5,w15,w90],[w345,w34,w3,w35,w5,w14,w90],[w111,w34,w3,w35,w5,w6,w90],[w34,w214,w35,w5,w14,w90],[w34,w3,w35,w155,w14,w90],[w34,w3,w154,w35,w14,w90],[w34,w3,w35,w349,w5,w14,w90],[w34,w121,w3,w35,w5,w14,w90],[w34,w3,w35,w113,w14,w90],[w310,w34,w3,w35,w14,w90],[w111,w34,w3,w35,w5,w90],[w215,w35,w5,w6,w14,w90],[w3,w35,w5,w425,w14,w90],[w426,w3,w35,w5,w14,w90],[w3,w419,w35,w6,w143,w14,w90],[w3,w419,w35,w5,w15,w6,w90],[w106,w121,w35,w5,w6,w14,w90],[w121,w3,w35,w6,w143,w14,w90],[w83,w121,w3,w35,w6,w14,w90],[w121,w3,w35,w113,w6,w14],[w121,w3,w35,w5,w15,w6,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 410 [2471233690903913650,3311467518982222369,9164245585093594991,14042103761088754104,13471075440930976299,16515175776844431917,5413972490730810864,3399642367877755467,3311470316958703565,2474152630135672306,13672697545264941899,1968582308423393867,1147905496937968331,16074470714581659127,3311538668269599938,3312330315246881647,13971501894349900684,18068779116790502698,16140670118582054790,7786243338901172227,13021410976847557343,10583366903822334393,8210596123160474967,279024654700765003,5448280193653335220,5442789485491382347,4464391827981852552,1287783469023420256,16090079403879640562,6866595766153295377,17500847680610623365,16107409798726430207,15053490374444831761,11546661941273374347,9725671964432226079,16106838009672893407,12879658684384008338,13023244443904105428,14712680556629343732,279047521123426076,16158349231153294844,13619234913636040125,13623738499706848223,13478284273972378491,12361587120121293739,4464431183821737230,10502998352563424561,6389231431579472384,12370000654102174754,9280749006058364491,16112705995100892075,18122758950778487315,1966702709374705531,1006467513770375091,1431934941017595723,3396543817140766709,18083944678859603890,1432005309583271097,2440737384406531572,17359164320681762432,9453540016390138925,4465236648220365791,3118073697841857]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w111,w121,w3,w35,w5,w6],[w111,w3,w35,w13,w5,w6,w90],[w3,w35,w290,w143,w14,w90],[w3,w35,w6,w98,w14,w90],[w111,w3,w35,w6,w143,w90],[w77,w35,w5,w6,w14,w90],[w3,w329,w5,w6,w14,w90],[w3,w187,w5,w6,w14,w90],[w3,w35,w5,w6,w82,w90],[w3,w35,w5,w6,w196,w14,w90],[w111,w83,w3,w35,w5,w6,w90],[w3,w35,w6,w196,w14,w90],[w111,w83,w3,w35,w6,w90],[w116,w35,w5,w6,w14,w90],[w3,w5,w123,w6,w14,w90],[w239,w3,w5,w6,w14,w90],[w194,w3,w35,w5,w6,w90],[w3,w35,w113,w5,w15,w6,w90],[w116,w35,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 466 [16091711052690046451,16136747082616880659,4463388146423167634,17592149976320589602,16117870692914937133,15544195964267788035,3312803207334147278,18096116678779791801,13021916289514487289,5408430949559050516,10532955117667529186,2996075589688370143,4465639947259212001,18103949418879984290,18118262499704513503,14709846325353794338,11212786860811072708,12818589310285379343,13038729390597323193,18108124506868497919,9906831315325782348,6365929206066521686,16539999862211600162,815354487792149137,5900501812112306354,17455377256584206424,817811448517712569,16086341858186406667,2458500891590653473,2887132876809712351,4087216258915945419,13273429786102318419,3692373574113508856,4467328799855212467,17963994616428360451,16806470859947698477,16323334641592361249,16077353837882373059,5497895955049203251,4354501582707113020,14957262577060951007,4354749893970216132,2488159319116747743,14035484149010717659,4463647231958327538,16105676147395530627,3521676336300984865,9812640659611520507,13596678646730993887,12748206414297775612,5740870227080163504,14637226008551013046,2126632367968811728,14684863596928307080,17992136197380197171,3741771071605414768,8879325195332497896,3737868110059287519,1119203106647568394,3737739763996382594,9858652844866795404,16374523161079526367,18307098396975898872,177]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w3,w113,w123,w6,w14,w90],[w239,w3,w113,w6,w14,w90],[w3,w35,w113,w6,w190,w14,w90],[w272,w3,w35,w113,w6,w14,w90],[w194,w3,w35,w113,w6,w90],[w3,w35,w113,w15,w6,w90],[w310,w3,w35,w15,w6,w90],[w63,w35,w5,w15,w6,w90],[w3,w35,w15,w6,w168,w90],[w65,w3,w35,w5,w15,w6,w90],[w65,w3,w35,w15,w6,w90],[w135,w3,w35,w5,w15,w6,w90],[w3,w35,w5,w15,w290,w90],[w345,w3,w35,w5,w15,w90],[w350,w35,w5,w6,w14,w90],[w3,w35,w5,w6,w201,w14,w90],[w3,w5,w6,w201,w14,w90],[w427,w3,w5,w6,w14,w90],[w288,w3,w35,w6,w14,w90],[w197,w3,w35,w5,w6,w90],[w3,w35,w361,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 475 [1458587833143785517,17909462080508787247,3521685376140321853,16083548306783973387,16745782546870995504,4890842391273291249,9674822307005010677,17950631499305814045,4890667568800846653,18426552504656858630,4465956606100870205,17873748141381986484,4466519556358871890,4465569985240511444,3596180884342169571,16092238825329540600,2161503380426322082,3764432273858092883,15194893414743622623,16118732657892651008,4464003873521922387,4464443072700473157,6043660541663458133,17411725021802538327,1009284833204232103,16110470702283359515,8995024503813002992,4743099170974539255,6043554988692661428,10754020542211667896,14173607249337049037,1012673149455507026,5448046786762507739,6508791441339498421,15352214031030280059,2474118032403021308,11736325538421429215,11592209760716633267,1029917133828853263,8884475425612057404,13976568743838634975,6098682918236148703,16076458764012741813,3692471303391195235,2532343381828875147,17956430267394964978,1960074356244961837,12402420053286432993,16102376906440825724,4465719911159579858,14249640690358466898,16089985414683307514,18072022472460281379,13962113082098142081,13021916289512652282,1491003814226997428,12809561914126322507,1923231356930538676,15327077794797300494,16738555167644102851,9999052581623869986,13597423788488962272,12428296676814926652,16480310267512310765,10064379145753498416,641594059]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w3,w35,w5,w346,w6,w90],[w3,w35,w5,w199,w6,w90],[w428,w3,w5,w6,w14,w90],[w429,w3,w1,w5,w6,w14,w90],[w372,w3,w5,w6,w14,w90],[w63,w1,w15,w143,w14,w90],[w63,w1,w143,w14,w90],[w33,w3,w15,w143,w14,w90],[w33,w3,w143,w14,w90],[w3,w1,w430,w143,w14,w90],[w135,w3,w1,w15,w143,w14,w90],[w135,w3,w1,w143,w14,w90],[w3,w1,w15,w98,w14,w90],[w350,w1,w290,w143,w14,w90],[w350,w1,w143,w14,w90],[w330,w3,w290,w143,w14,w90],[w366,w3,w1,w290,w14,w90],[w197,w3,w1,w143,w14,w90],[w431,w1,w143,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 393 [2474233186377936377,17500722150876315699,15125536376497626972,3683465029964410364,8520230935165329186,10024507771428527947,14101303696953127819,13742089035720226128,12330516216185860274,4923196701154600267,9673158822948797430,17776762620683399401,6791966218763867709,5037590967337561787,10584104795154661214,10683347111679847214,16099010830962582123,9647306967789468771,6065771356185090157,1005624127469265385,13505093957422107421,17777627936744853430,13021793073266615869,3670781950638932470,17397650981893268447,521853936260073021,9378952271615146939,1853708168164588575,18119157777064487787,18167264770488590331,18425534760512912321,16345320002385380397,14965764802696761264,10511757849195838411,13351840911774935854,4749402372752239430,1217120593951570718,17718390828627366884,5409120178245946171,13772596165351631179,8349464968175971224,7714174341011988258,1255179542208859604,12736114540686304955,13457208251963061424,5475333715145707444,5425635914727115771,16455750498522522811,20330101701]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w3,w432,w143,w14,w90],[w233,w1,w6,w98,w14,w90],[w183,w3,w6,w98,w14,w90],[w3,w1,w6,w331,w98,w14,w90],[w179,w3,w1,w6,w98,w14,w90],[w424,w1,w6,w143,w14,w90],[w3,w1,w199,w143,w14,w90],[w3,w1,w6,w202,w14,w90],[w424,w1,w143,w14,w90],[w77,w1,w433,w6,w14,w90],[w77,w1,w113,w6,w14,w90],[w77,w1,w5,w6,w376,w14,w90],[w111,w77,w1,w5,w6,w14,w90],[w3,w81,w5,w6,w376,w14,w90],[w111,w3,w81,w5,w6,w14,w90],[w3,w187,w5,w6,w82,w14,w90],[w3,w1,w113,w6,w82,w14,w90],[w3,w1,w5,w6,w375,w14,w90],[w332,w3,w1,w5,w6,w14,w90],[w3,w1,w5,w6,w82,w376,w90],[w111,w3,w1,w5,w6,w82,w90],[w3,w187,w5,w6,w82,w90],[w65,w3,w1,w6,w82,w90],[w3,w1,w5,w6,w375,w82,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 345 [16293628464775176681,14176146226412211073,4662926606302516411,17686725658689005854,4464883482707460669,17449324158097974903,16072944826867229245,16115055915572262003,2514132564045306690,14136225782919806454,17058539673052066271,8592289454555914139,18157583777005388511,6967274992890355387,13527525400551548614,15914598463295635503,13526782258430132271,14180927834951478118,7865174814106238152,13021239284891086156,13380558506083749366,15621988611158461462,17960236518643912647,18145634017163073341,14974415648302547451,13118628832471986363,14829163814207275499,8336357197646351819,7111431225356759269,12732849827579032246,69592431806739376,7352194504271663192,17489266547365975595,4918457539436012093,9424644648635457339,2254943420962848245,17378172476322922180,4328716539097440033,9872802973804936010,2886250592770925141,2899739990082879713,3103264595376309215,4328716083867660768]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w3,w1,w5,w6,w82,w90,w188],[w371,w3,w1,w5,w6,w82,w90],[w332,w3,w1,w5,w6,w82,w90],[w237,w1,w5,w6,w196,w14,w90],[w3,w1,w398,w6,w196,w14,w90],[w288,w3,w1,w6,w196,w14,w90],[w3,w1,w433,w6,w196,w14,w90],[w3,w1,w113,w6,w196,w14,w90],[w3,w1,w113,w6,w196,w14],[w236,w3,w1,w5,w6,w14,w90],[w3,w1,w5,w6,w196,w376,w14],[w111,w3,w1,w5,w6,w196,w14],[w83,w373,w1,w6,w14,w90],[w83,w380,w3,w6,w14,w90],[w83,w370,w3,w1,w6,w14,w90],[w83,w116,w1,w6,w14,w90],[w83,w253,w3,w6,w14,w90],[w83,w272,w3,w1,w14,w90],[w83,w194,w3,w1,w6,w14,w90],[w83,w434,w1,w6,w14,w90],[w83,w3,w435,w6,w14,w90],[w203,w3,w1,w5,w6,w14,w90],[w237,w1,w6,w196,w14,w90],[w3,w1,w6,w375,w196,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 273 [17474674499087520479,9383317936174481744,8337417363104289503,17691229121050178619,1236101617611925565,3541865088291206971,17470507746573808683,13204749168724256829,9502361079368056898,12758894217099837451,1084061203547681456,17024156484647468543,17365615366741502956,7054884569592553695,16112491368700503822,12818822724050189699,14102266527996006637,8338249481584893757,16100795136869820462,6782288481913739651,6754765520512953944,1982674174659978525,12710270533670002561,6248577623310492406,11171246982410222443,8135223278320500211,2185310659343932686,4359798709364788955,17365615778026183659,10898956509412540639,16431732820219495391,16077359090358942100,17551617656635650451,13957814068533217597,6132663632371]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w236,w3,w1,w6,w196,w14,w90],[w3,w1,w6,w196,w376,w14],[w111,w3,w1,w6,w196,w14],[w203,w3,w1,w6,w14,w90],[w83,w424,w1,w6,w14,w90],[w1,w5,w252,w6,w14,w90],[w373,w1,w113,w6,w14,w90],[w373,w1,w5,w290,w6,w14,w90],[w380,w3,w5,w290,w6,w14,w90],[w3,w1,w113,w381,w14,w90],[w3,w334,w5,w6,w14,w90],[w3,w1,w5,w436,w6,w14,w90],[w422,w3,w1,w113,w6,w14,w90],[w276,w3,w5,w6,w14,w90],[w277,w3,w1,w5,w14,w90],[w370,w3,w1,w113,w6,w14],[w116,w1,w433,w6,w14,w90],[w3,w1,w433,w190,w14,w90],[w197,w3,w1,w433,w5,w6,w90],[w116,w253,w5,w6,w14,w90],[w116,w1,w5,w190,w14,w90],[w116,w272,w1,w5,w6,w14,w90],[w116,w272,w1,w5,w14,w90],[w116,w194,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 416 [16080452113173921268,9293058943485867265,17603235995501590543,13973577570055622528,16126782870789033491,4746755599652163149,16089459265241009626,16085782606536557825,16085830091678139955,16139787308764099841,14181234707563354515,14107301391641742836,16406872591773326803,16097618849681358288,11212621928584835808,16977334486922183135,12824489787994840043,2160354923484614299,12878922309979286468,8832648978038896498,9423144039125225003,14501018733069151079,3160184624143766495,12747413722687685087,2500948302447066610,196384531526556416,5814341471890775632,6582105258173647819,13126756011322887403,13599950239888605619,3101901708729168146,17487692529612505567,12813500420041204765,3102429487306961586,3119669815674682126,14029470062289204527,12876697478039253949,792680875614219058,13695313918642825995,2246001176184348530,4272389783230379131,3102434794807644759,4463278005099344096,4746631181783470025,5962130061387870911,9760064031300631989,16080952520640340959,12705181399598149713,12745310442397303282,12877891844971692306,17810443689556053618,16068890750447785245,9417790299886813603,15183372163623280427,11143]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w116,w1,w5,w15,w6,w14,w90],[w116,w1,w5,w290,w6,w14,w90],[w3,w113,w5,w251,w6,w14,w90],[w253,w272,w3,w5,w6,w14,w90],[w253,w194,w3,w5,w6,w14,w90],[w253,w3,w5,w264,w6,w14,w90],[w253,w3,w5,w251,w6,w14,w90],[w3,w5,w251,w6,w14,w90],[w253,w3,w5,w15,w6,w14,w90],[w253,w3,w5,w290,w6,w14,w90],[w194,w3,w1,w5,w190,w14,w90],[w272,w194,w3,w1,w5,w14,w90],[w3,w189,w5,w6,w14,w90],[w272,w268,w1,w5,w14,w90],[w272,w3,w189,w5,w14,w90],[w272,w3,w1,w437,w14,w90],[w239,w194,w3,w5,w6,w14,w90],[w194,w3,w1,w5,w15,w6,w90],[w3,w1,w5,w6,w118,w14,w90],[w135,w3,w1,w113,w5,w6,w14],[w116,w1,w113,w6,w383,w14,w90],[w116,w1,w113,w256,w6,w14,w90],[w116,w1,w113,w384,w6,w14,w90],[w116,w253,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 254 [9456987660774187999,9423293641421288118,16079290983805561703,12804668184655163555,5899465971206058460,12746624948746584322,5899464665536003258,16080976940751983284,12804668186639529379,2674572063936475602,1139970491178417439,16126159870491336954,18239330129673056849,15128113118684254052,12881881795757777887,11237522054702087603,3098524189076696027,16077378677280194319,12379211548180137554,13219618865485794219,4283961213458280678,5716956161030640095,5732175584483961681,14101529855187347121,5349712374889382588,17411828721756534813,17916409120786693104,15401952110096381213,13447077455562718393,1018362875909704464,8765094508921136095,18132581744442734439,18276697414091798736,4465031224614447677,3135384792467192587,12876881135816013943,4463823828593360370,1373580107]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w116,w253,w6,w14,w90],[w116,w1,w113,w6,w190,w14,w90],[w116,w1,w113,w190,w14,w90],[w116,w1,w6,w190,w14,w90],[w393,w116,w1,w6,w14,w90],[w116,w272,w1,w113,w6,w14,w90],[w116,w272,w1,w113,w14,w90],[w116,w1,w262,w6,w14,w90],[w116,w194,w1,w113,w6,w14,w90],[w116,w194,w1,w6,w14,w90],[w116,w1,w113,w15,w6,w14,w90],[w386,w116,w1,w113,w6,w14,w90],[w116,w1,w113,w290,w6,w14,w90],[w345,w116,w1,w113,w6,w14,w90],[w253,w3,w113,w6,w385,w14,w90],[w253,w3,w113,w264,w6,w14,w90],[w253,w3,w113,w251,w6,w14,w90],[w3,w113,w251,w6,w14,w90],[w253,w3,w113,w6,w190,w14,w90],[w253,w3,w6,w190,w14,w90],[w393,w253,w3,w6,w14,w90],[w253,w272,w3,w113,w6,w14,w90],[w253,w194,w3,w113,w6,w14,w90],[w253,w3,w113,w15,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 361 [13085839784255672568,16085452640420618067,17518785955231940259,7727604696361072689,17848855489581104632,12961308019671993149,12961266535105495545,16149850255655895547,16657475808411385921,12878076139005492721,1041103516574891506,16645410973540020449,16284228861023543793,16104507091676164327,4465334920698822579,8269698653173769996,7935209983574639583,4464109428040331488,15000147893152898876,3110821026834693624,2268454370068525752,17489776619562841012,3161800196109589565,3161793787810561527,12961232450462124831,18307088494048455556,17914261566549391933,3110711405504873277,16210751036682657638,1138352967209858015,17310671751542190590,4467346390612155197,14114031629145943020,4463181215900376703,4465154455436595131,2845346835058396139,954188193817378288,4464108603178872861,8880526913441176349,5565872805806680859,17920912650333967327,17418251692960345405,4465270510747196260,2674568442104651149,16096974338695105039,4463314986634990259,4464830706095299373,18068193574849428349,6544820025418638691,17559787310192718293,9502329483334892861,6164651600598547962,16092402839485562683,16113103150190408627,10147699762434799920,17560414123667702751,4173604860976445]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w386,w253,w3,w113,w6,w14,w90],[w253,w3,w113,w290,w6,w14,w90],[w345,w253,w3,w113,w6,w14,w90],[w266,w1,w113,w6,w14,w90],[w372,w3,w113,w6,w14,w90],[w52,w3,w398,w113,w6,w14,w90],[w399,w3,w1,w113,w6,w14,w90],[w3,w1,w398,w190,w14,w90],[w272,w3,w1,w113,w190,w14,w90],[w272,w3,w1,w190,w14,w90],[w3,w1,w262,w6,w190,w14,w90],[w194,w3,w1,w6,w190,w14,w90],[w3,w1,w113,w15,w190,w14,w90],[w3,w1,w113,w290,w190,w14,w90],[w3,w1,w113,w6,w240,w14,w90],[w3,w1,w262,w190,w14,w90],[w194,w3,w1,w113,w190,w14,w90],[w194,w3,w1,w190,w14,w90],[w3,w1,w113,w240,w190,w14,w90],[w3,w1,w113,w98,w190,w14,w90],[w265,w1,w113,w6,w14,w90],[w3,w387,w113,w6,w14,w90],[w3,w1,w113,w6,w388,w14,w90],[w3,w1,w113,w6,w388,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 348 [9631860340871651072,10749515836260302320,17355498964452857647,12875793423453375293,16419968870479005554,4465319146962758513,6044920570786294574,3197060893810876190,16419985395118302175,4269944469370205302,195202905665589847,7943772205991060447,1012663263606060800,6477266399401034871,13538910486268939813,16014232702733770498,17584603244205572368,2305348169845435965,2757292653437588148,15560815488393864159,5781342363683381006,10158940149925262008,9168060777452729311,16068862163679436587,1820544422546640819,3115156908849996027,2500109101175141343,6862908254830064312,13183126537004383019,14861307172514710450,18090902254389033745,13204817680799860987,13610967878834291971,13207074048724385279,317011815035121139,53266883157521328,44822633886322776,2826853243684040935,17487724766818343707,1982080673567687709,16080962780261429592,9223982619936424643,185693049093]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w393,w272,w3,w1,w14,w90],[w393,w194,w3,w1,w6,w14,w90],[w272,w268,w1,w113,w6,w14,w90],[w268,w1,w113,w6,w14,w90],[w272,w3,w189,w113,w6,w14,w90],[w3,w189,w113,w6,w14,w90],[w273,w3,w1,w113,w6,w14,w90],[w3,w1,w113,w274,w6,w14,w90],[w272,w3,w1,w113,w15,w14,w90],[w386,w272,w3,w1,w113,w14,w90],[w272,w3,w1,w113,w290,w14,w90],[w345,w272,w3,w1,w113,w14,w90],[w272,w268,w1,w113,w14,w90],[w272,w3,w189,w113,w14,w90],[w273,w272,w3,w1,w113,w14,w90],[w272,w3,w1,w113,w274,w14,w90],[w272,w3,w1,w113,w438,w14,w90],[w272,w194,w3,w1,w113,w14,w90],[w275,w1,w113,w6,w14,w90],[w276,w3,w113,w6,w14,w90],[w3,w1,w113,w389,w14,w90],[w277,w3,w1,w113,w6,w14,w90],[w277,w3,w1,w113,w14,w90],[w239,w194,w3,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 271 [16090807193933135344,4464623295315801731,16098161708533808031,16086277360369662963,7185039863144047583,17572944857074480054,16102404387386651582,21943072996589555,16092784833169657167,17906320914791660882,7302687830044057677,17511366492409043771,13276697450038412349,15212210521724829169,1093055630372041656,13317338828048977393,12889461498562555379,351122776061957905,268496200721645048,16097305375678783291,16419984669993203972,16070582865840299914,17875054896144681476,18087827817039351885,15843168691758812733,7420525245317567408,15009919982553242368,17573026220855922568,12133229120381619,14114047290329752824,17490308849928785397,12812990206682594877,8952578475896664290,1177691451625519872,9346013763573918478,17870650505659998001,5617027863462743869,4259889645514258465,17357635129500153135,16082721481273842514,9467147180499]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w3,w1,w243,w113,w6,w14,w90],[w194,w3,w1,w113,w15,w6,w90],[w63,w1,w113,w15,w6,w14,w90],[w63,w1,w113,w6,w14,w90],[w33,w3,w113,w15,w6,w14,w90],[w33,w3,w113,w6,w14,w90],[w3,w1,w113,w6,w118,w14,w90],[w3,w1,w15,w6,w118,w14,w90],[w3,w1,w6,w118,w14,w90],[w283,w3,w1,w15,w6,w14,w90],[w283,w3,w1,w6,w14,w90],[w135,w3,w1,w113,w15,w6,w14],[w135,w3,w1,w113,w6,w14],[w3,w1,w113,w394,w6,w14,w90],[w350,w1,w113,w290,w6,w14,w90],[w350,w1,w113,w6,w14,w90],[w330,w3,w113,w290,w6,w14,w90],[w330,w3,w113,w6,w14,w90],[w439,w3,w5,w6,w14,w90],[w440,w1,w5,w441,w14,w90],[w439,w3,w5,w441,w14,w90],[w288,w3,w1,w441,w14,w90],[w3,w1,w15,w6,w204,w14,w90],[w3,w1,w6,w204,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 325 [15293648280106415030,4463195040125280019,1503968651145853900,4465341980449042534,1504022246502752005,12949471480200094650,1025429024132155251,17876158773550127991,5617064663643570509,9499170615167322337,4467312304812097762,17376258708411310060,16139517045512068413,1503958518711584004,15081979166334275065,17672016166610162655,16096513753595466317,5617465740220151588,16139672145388429186,13554640787815248723,5616546235171994556,17929478811861072818,13970923475245417789,14448144898110202355,2657019661520265123,6142344832397561343,16071951941461161183,16078398363879207732,3684492189103944756,7011527789835908063,17321600749243981575,16435356829126432285,6655325445623389792,3809765697210344507,13320255907155889654,1953248907031064577,13599940347188852002,1969510215331396273,5434555534205714459,1953155373350696779,7717792534605679435,4281633565736577899,8308568790328372172,836373472638984016,521424924862177296,809555393437973584,194710573000220683]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w63,w310,w1,w15,w6,w14,w90],[w63,w310,w1,w6,w14,w90],[w33,w310,w3,w15,w6,w14,w90],[w33,w310,w3,w6,w14,w90],[w350,w310,w1,w290,w6,w14,w90],[w350,w310,w1,w6,w14,w90],[w330,w310,w3,w290,w6,w14,w90],[w330,w310,w3,w6,w14,w90],[w63,w33,w5,w6,w14,w90],[w63,w1,w6,w168,w14,w90],[w63,w65,w1,w6,w14,w90],[w63,w135,w1,w5,w6,w14,w90],[w63,w345,w1,w5,w15,w14,w90],[w1,w5,w6,w364,w14,w90],[w33,w3,w6,w168,w14,w90],[w33,w65,w3,w6,w14,w90],[w33,w135,w3,w5,w6,w14,w90],[w33,w345,w3,w5,w15,w14,w90],[w135,w3,w1,w6,w168,w14,w90],[w3,w1,w15,w6,w360,w14,w90],[w44,w1,w5,w15,w6,w14,w90],[w3,w287,w5,w15,w6,w14,w90],[w3,w287,w5,w6,w14,w90],[w3,w1,w5,w6,w285,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 309 [11767332725062950662,13527518539924657119,12747093255749321820,3810015539291807489,17570046631092543578,8625323433538094820,4284119546230868747,16072819420710067319,12804685778958283617,1968677029080576001,13793156544748788565,7196644792208948428,7467898335007828888,12819439968049654542,16102258416000910516,14716473856097287220,4268135573979085677,14895010030863332575,13952518854088291260,14680529261962026060,13131930040459250892,6682140476130966476,792733984253340651,14761661956337500171,16379017261527224914,17907837201734450693,14698848008856269645,5619476248073729417,7761362480414137313,18402516364254425195,879573431809436609,3169308448461742043,17873960844476604411,5911822993569854781,3155839511644202283,6575805346347092747,12997915473933885419,176306]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w65,w44,w1,w15,w6,w14,w90],[w65,w3,w287,w15,w6,w14,w90],[w65,w3,w1,w15,w6,w82,w90],[w3,w1,w15,w6,w285,w14,w90],[w65,w135,w3,w1,w6,w14,w90],[w65,w345,w3,w1,w15,w14,w90],[w65,w44,w1,w6,w14,w90],[w65,w3,w287,w6,w14,w90],[w65,w3,w1,w6,w285,w14,w90],[w3,w1,w6,w285,w14,w90],[w365,w3,w5,w6,w14,w90],[w442,w3,w1,w6,w14,w90],[w182,w135,w1,w5,w6,w14,w90],[w283,w135,w3,w1,w6,w14,w90],[w338,w135,w3,w1,w6,w14,w90],[w443,w3,w5,w6,w14,w90],[w350,w330,w5,w6,w14,w90],[w350,w1,w6,w340,w14,w90],[w350,w288,w1,w6,w14,w90],[w330,w3,w6,w340,w14,w90],[w330,w288,w3,w6,w14,w90],[w3,w5,w6,w444,w14,w90],[w289,w1,w5,w290,w6,w14,w90],[w3,w292,w5,w290,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 303 [6652906820855598599,8130472803350758623,17529381756593524795,16092573080024503117,5617045026253963060,13133868437379133796,4464540576598122355,8266201775899113461,523788833567666871,4764237173032350640,5617032527054449451,8380629655318167700,4263567744084690143,8295057882265964023,16085798920319223007,830980361576904497,12379211249050397451,7746406686033185867,3326820398544085983,4281633776912240139,14276388052408167372,12769076065699869628,17603994482626249200,17778808686806004447,12745504363854251821,6350800955324545722,13021793588943643150,17778266558963260916,49740167465882445,8391414793196215920,4282147008786429620,6103705105023951931,2185570390153539808,30680902061748959,5919614614631041899,13023600666185510389,13174947234463929300,5461682437007471792,3132113699665062731,3121288127222989279,21727]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w3,w292,w5,w6,w14,w90],[w3,w1,w5,w6,w415,w14,w90],[w288,w289,w1,w290,w6,w14,w90],[w288,w3,w292,w290,w6,w14,w90],[w288,w289,w1,w6,w14,w90],[w288,w3,w292,w6,w14,w90],[w288,w3,w1,w6,w415,w14,w90],[w445,w3,w5,w6,w14,w90],[w446,w1,w437,w6,w14,w90],[w445,w3,w437,w6,w14,w90],[w362,w1,w5,w346,w6,w14,w90],[w363,w3,w1,w346,w6,w14,w90],[w363,w3,w1,w6,w14,w90],[w293,w3,w5,w6,w14,w90],[w296,w3,w1,w5,w14,w90],[w416,w1,w295,w6,w14,w90],[w293,w3,w295,w6,w14,w90],[w3,w1,w295,w6,w417,w14,w90],[w3,w1,w295,w417,w14,w90],[w296,w3,w1,w295,w6,w14,w90],[w296,w3,w1,w295,w14,w90],[w447,w3,w5,w6,w14,w90],[w448,w3,w1,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 758) (nx := stop_x_5) (decHints stop_P 336 [804961032509567461,9664150105072053003,16111097688265858901,5615994515810858081,16070336560898111525,13262585742988915796,4465131348833777522,13138371757674791032,3123353953374655154,6115747587969465173,5617541666108165624,12324957019240602517,16174490161631877647,3148570805223469745,1953281011402615671,1953248507299166208,811693938891156309,195109946342194033,12683193055453556961,1232802996213514355,2157981521732325291,12921072638439918770,16191257261215232466,4256168540416041648,3110611826417536811,17909216889185104568,16208704353117088736,15604707842965835307,16115372546407445169,3158516414134074452,5617144507190160157,5616617552697298869,16523127777054506965,4319220509163303979,16523129456394210363,194424178797641771,4320445117190356607,12710529427970060559,12876121073484566771,12731974175079592882,9278746404828524976,1953272971155696491,7714963214744366635,21193547995429739]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 555 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w5,w6,w298,w14,w90],[w79,w35,w5,w6,w14,w90],[w79,w1,w113,w6,w14,w90],[w79,w1,w5,w6,w376,w14,w90],[w111,w79,w1,w5,w6,w14,w90],[w302,w128,w5,w6,w14,w90],[w306,w128,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 353 [1576867843176010720,4552577029243986014,14403051545498308106,6677813563132529356,12745990886752461484,5949059565184819431,17506074566003615077,6785604521673683170,2458490679538187093,16288947787316493179,1009157327157800796,5926489007602925798,76807889343173600,16632905810807897857,8897876579332152832,4674714819671891137,14250053526948380918,7209691325766106821,14285663605799237179,6635427083170092725,14249806332588620636,16078514849307206396,3403415160315162672,13238249490725541553,15403946548856863161,14251974568025387498,6675475892778880965,6583272525069593948,5696327536262994715,17578463096821727452,13565087582011727629,6617210576457224625,4306582497740541742,13491582738661478331,18136472577411627835,6889662042638700355,17415911377992790457,13478741225729910513,16984406028532996878,13742293065487856560,6583037762136334565,12746995324115014374,1672722019]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w128,w1,w5,w6,w131,w14,w90],[w128,w1,w5,w131,w14,w90],[w1,w5,w131,w14,w90],[w141,w128,w1,w5,w6,w14,w90],[w141,w128,w1,w5,w14,w90],[w134,w128,w1,w5,w6,w14,w90],[w69,w128,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 395 [6617187923280419675,14264126048871085488,5024556325660898395,1027300220644247927,17746002491073191707,17609343880245131237,13005124400443618424,16072884316983442094,13429468397861975136,16552434034790495669,5302834304716081392,16110608280394456980,7441714136882320480,17814966407078852411,5827453474212798412,17532338484579356494,1202766636395913312,17717475453711548593,17391571417148297057,4564712617732947827,13515036857594539255,17849933763595454707,16552799405777546200,15510246766598184768,4541300594542329664,13803325868640809911,3887555592951109371,11513186332260626783,4543415079550711216,18137039831194398935,8799457213105465885,16140042754841944543,14343397949961401696,1006244143336210011,17354409017312230230,4255202293378387253,13527302410912611259,17888161326234729395,2670067926267820853,16076473140790804287,16088057383378727504,13096110025975643553,9870429524617268725,13527541207331966555,16083006138705137887,12816975287924506529,2157474067193208305,7125903102430995259,5022040449244836964,1446859475808164635,4800787722620883700,16462656766626424686,9286170760467034546,15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w128,w35,w5,w6,w14,w90],[w128,w1,w13,w5,w6,w14,w90],[w128,w1,w6,w143,w14,w90],[w128,w1,w143,w14,w90],[w83,w128,w1,w5,w6,w14,w90],[w83,w128,w1,w6,w14,w90],[w128,w1,w433,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 373 [12817116025345662844,4596800784636332537,14654673041788041167,12932983940171617783,15789040746773995319,18094888942776050767,8010810772721549791,3328638807824289607,17915203832976307871,13239016505061389124,12948895323978944055,8120187721078210677,16653029063805612257,5674781176649638320,12050356858837329478,3356935873175283470,10322554091468440975,13475609794339452526,16615437724800823775,5435640543308128147,10092087854848028430,18099521186163844676,16603814954695966767,5647990982172670897,9286299839842255071,216093508031799184,5747120045166702476,2159828834437150132,16089025535809577997,4403951593676730833,12731876305128371129,4941546749747585347,4279464436229773679,2159726840600880054,4702058057473124685,16585382985252192143,4349991159430987328,11185634409459801565,13117643465772719003,13142545203816804528,16085587992926990771,8877570386005439953,16085528361291723702,12746940268796311505,26683838051]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w128,w1,w113,w5,w6,w14,w90],[w128,w1,w113,w6,w14,w90],[w310,w128,w1,w6,w14,w90],[w128,w1,w5,w15,w6,w14,w90],[w386,w128,w1,w5,w6,w14,w90],[w128,w1,w5,w290,w6,w14,w90],[w345,w128,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 410 [795851464553937691,4254506782891064299,17560346070543818811,3706939350225460198,2158267425919548266,7185039637515968445,1038658484094515982,12950047050459423327,689022102904987827,16404957515437293007,17501479217552625249,18405995204871134009,9164295226561000455,16872729536543202865,7954569019126756918,57693278919909818,1949603316718792455,16365695917190395678,18122730223226531489,16099838637467435148,17722842502437124065,8897770488621101281,1997361766622879607,13466290231015342303,4265936837745177665,7917854995464461046,4359729954377466079,16072961018153120567,3781751826410323681,1949572328348054963,3781752060531290548,6849434076143237795,3971685813203744689,42205523565837123,8718600635587619675,17501470956286570721,3682609557957189405,17703433963842026011,17638053585247166237,12906932251159120141,12800145940550006711,4747275313072958229,4862615714523399694,4656456018802569658,2180641293978005946,878115517266599]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w3,w5,w6,w76,w14,w90],[w69,w3,w113,w6,w14,w90],[w69,w3,w5,w6,w376,w14,w90],[w111,w69,w3,w5,w6,w14,w90],[w198,w35,w5,w6,w14,w90],[w3,w323,w35,w5,w6,w14,w90],[w324,w3,w35,w5,w6,w14,w90],[w3,w55,w35,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 414 [16454778609756672992,500426224892395025,2067453359504547851,15541760949679430833,716599273188480179,543512679995060110,33525325978855230,10235540520421556481,1953325954442664765,17933579170305873617,3408432723953425933,578854355013025101,16075233668307565885,1951147571228122720,13173392964825533211,18243830419421862673,16105348219027574557,12804808748129435121,16921114247964506545,13461736151140381105,15784132526633955553,875882011423464316,13890631204270209916,13455551360290123975,206884305344899979,3310993310719421937,5596582655564111680,8083383054686674859,1115621131240353272,12619358976392486786,17849941269123370490,5570313901072953101,16090709518189911215,12738355369315122690,926348079810730746,15784231715743141851,2773982876934015963,17526515435018603435,6537746385844546423,1117754569475709055,16116991083282495619,14415595282667272880,12369993840409521655,9857125641957876299,9836193600350683363,6482176083072375564,3311708934187430415,3528714412181128593,16085747336770171128,8911352265024861120,6537739827480079116,13452571001080377893,15072976944879435194,3723085085149186987,3392018843887866591,3310397173895652011,18]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w3,w35,w5,w6,w95,w14,w90],[w3,w35,w5,w95,w14,w90],[w3,w5,w95,w14,w90],[w325,w3,w35,w5,w6,w14,w90],[w34,w3,w35,w5,w6,w14,w90],[w34,w3,w35,w5,w14,w90],[w3,w419,w35,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 453 [6143194526111058249,8867068363870387753,3310897036249842143,5412185605829366513,5962515339356795106,2693766094759744482,1090559601649180430,2432649882594119164,16126136320530365618,11686276643707631906,6120607762756226987,2186578021646861023,5736477159322673817,9199540093683590901,2462898430695985240,3313154961062805727,18168329160988826802,3312494662289576493,18280357118742988258,16081985794447956749,12745117615058067506,16230423365975667150,135422735867129411,17422141202508209966,17951602867128179904,5702211179472106285,4840792571321175845,2689827851485137225,3076259970599712498,3313158227757445855,3312328115540730467,16117339692022319987,12902772573868271666,14639718843306443965,3696271719385500619,5428315492090262239,5472703320375030284,17447558461194420815,2254933779077573403,16090037598800764711,16480570216516681010,16090162224798895600,13897840493900116034,17447753252869948601,5439212688755740443,17632917861951614456,4818653402693864461,206897972270647989,13456967785473936053,14249916557318735028,9996232912147320304,12325883755712132895,2254979078448720829,16100923311189581703,18068687221112567874,13454427697149094925,12370116746579456199,13671435210119497740,13453013146346957709,13275118234451062260,13455386653982849722,3714698796066550202,61174112056]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w121,w3,w35,w5,w6,w14,w90],[w3,w35,w13,w5,w6,w14,w90],[w3,w35,w6,w143,w14,w90],[w83,w3,w35,w5,w6,w14,w90],[w83,w3,w35,w6,w14,w90],[w3,w35,w113,w5,w6,w14,w90],[w3,w35,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 391 [1287883631906210527,13320481679501408191,3521549424808735268,3314387501228801203,1287748147031957344,8426665154950399,3313843242725548767,17357905618815606627,2679065090121991469,9534928750619320115,13670589693569774776,22524233027023405,12889947607342451531,13056862589105257917,13784126859293953837,11160644003863404185,2387207840844980014,17429505742933275359,7935433665385583661,16108855054523628955,13834492476760401746,10749521805324724666,2678374776400771106,3193860624510520094,13068801360778157875,5814346721482910045,3293224795699153675,16091627711562599256,2206573460316892754,10997560027758723807,1019149564702155294,13046785327105016776,16738479234507297012,17905124613595826096,9444007946902035248,9994159235298702165,9275175574685573855,2471125459110727176,12998196906399839051,4446428531583416381,17442301595721003791,9840415699483169309,3310464443059401231,1305465613549697126,9835353676295774687,3312547484169364191,17330470249671352162,17573920095088923437,14695952115591292205,7124469420866138851,48700]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w310,w3,w35,w6,w14,w90],[w3,w35,w5,w15,w6,w90],[w3,w35,w5,w290,w6,w14,w90],[w345,w3,w35,w5,w6,w14,w90],[w111,w3,w35,w5,w6,w90],[w3,w1,w64,w5,w6,w14,w90],[w3,w1,w398,w5,w6,w14,w90],[w3,w1,w13,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 440 [1142556253255162843,16380395750337609139,1093285038414573810,13971609646141481202,5768867990212673074,17573920099383860208,16103566107723683373,17850864706358474176,17849093193568312333,8905796120019295245,4015644458916229346,16070257420764503931,2390480988417604114,17631910790413044683,5419288249355132779,1670255412998712821,14280339798463996501,16378200463619519795,2536497318503853553,8884288951477891807,2861319441636686667,16090067540888257330,16090102725160384370,13669747698781001762,16130652713992597748,12962286780473616417,3797425583662870760,8867063414769545951,3076722903418910642,2371340793683303182,2474106741957537267,3580435229540745267,2536778793061929442,14644775678884951011,12722403466118298083,10339103857473161463,8894642183085815728,8904443910386331791,8139432651463555891,3310465545239656207,17978214878643675042,8140748105293423499,8138113240420711103,16969200225903244259,13074989722766093147,16198294669299665756,698105568869176497,459086748643402416,3124349695958199070,14653786796066925403,6102906132683944629,13308903053048999979,16574003119283635384,4469087814456598530,1218807219903182107,12250547670213135120,12142594888160]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w3,w1,w13,w5,w6,w376,w14,w90],[w111,w3,w1,w13,w5,w6,w14,w90],[w3,w1,w15,w143,w14,w90],[w3,w1,w290,w143,w14,w90],[w449,w3,w1,w143,w14,w90],[w3,w1,w6,w98,w14,w90],[w3,w1,w6,w143,w376,w14,w90],[w111,w3,w1,w6,w143,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 364 [3142364932993195899,7715826708894425139,1115532659680912310,1128644054862590399,4928170425124902879,4747185605957485279,4048161991595618094,1087586453814543071,13317062196856561173,3321267146246191302,16328923720370233023,3312822895436500545,2183242163865871528,16078942633877960162,17776209303856621138,16090124980180441133,16450396321871699330,16350368975517271649,13314524563753609414,16288991763315997108,2441265770867727889,13568145139834216798,16575830424779351627,3325311489356569076,1576951659729359583,1785362705773857854,12939650952732421617,16365517790042370272,11231111609529667548,17072297344717208475,13747255372377094159,12749356099945023929,13576979317395423158,18153055292292514299,18089811864227462380,11208611811806711020,5273147509649604027,2290298920355439244,18183615508169957313,14308745241883970556,14971317319521386184,10662229003739189188,13382797367602597116,14974433416647119865,14686177704646655967,4461516343462095]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w3,w1,w143,w376,w14,w90],[w111,w3,w1,w143,w14,w90],[w77,w1,w5,w6,w14,w90],[w3,w81,w5,w6,w14,w90],[w3,w1,w5,w6,w82,w14,w90],[w3,w1,w5,w6,w82,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 322 [13384079955714638303,15905513688744836553,14830282919808449990,18428388524854066635,18243747545860600605,18153091924048518043,12734420234479974447,15622945032938435049,14535852475267869119,10123368236312284091,13558307455751086011,11172194264959678658,1052713719911251211,15896470682628643965,13608906646206782428,4610979700779351516,14685051805111007673,14977208510844103096,16937582887980624312,6584462815293828790,5971531081237816430,9884821628098338345,16095321800378807014,2160481933838908050,16081865954073633346,2362996383299813585,1577025069823101713,2160763409284915294,2162961601992515426,2157757395997776657,18343969565363274781,16091628423036980151,17294016091222060114,3310228387069759312,16086313304438911225,17483782006939230370,4468101142641041232,16149418782957126625,5626652117695610387,16095322873063666400,3312576606642239138,154]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w3,w1,w5,w6,w196,w14,w90],[w83,w3,w1,w433,w6,w14,w90],[w83,w3,w1,w113,w6,w14,w90],[w450,w83,w3,w1,w6,w14,w90],[w83,w3,w1,w5,w6,w376,w14,w90],[w111,w83,w3,w1,w5,w6,w14,w90],[w3,w1,w6,w196,w14,w90],[w83,w3,w1,w6,w376,w14,w90],[w111,w83,w3,w1,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 422 [6605142336753384964,16446334394021141483,16126032034033492001,11736100265828166994,49979169394655419,11736099411877617419,13405985586863025662,12889174087845146896,460126783248658704,13308154549862215158,39277857648708376,7184049732164887263,12889068291126344454,793390964790525988,3343274969975827211,5765084367643926368,63246866479448321,65866214767857200,17488294265220932319,13052880205094742829,1013315963513941490,16081029544847208491,7019467195333042,2691660399810635281,12745469224365140750,435454142023674626,7183362158125517582,3310632341071419392,16107979684657077193,14132086662055830178,13910259201045447166,804802249111035811,3310633440583035659,12889200578488146905,16514127915169870066,16490824987583832828,17501619361365695990,1202760928280638765,18099390499783892862,16131292484691280097,13973578738928173506,9293194376063992814,9293194582464640571,12820647247822661672,1084888109655770054,14034025665973763541,4313619882956627919,15470171175103218399,17280263321994706637,15987018142009130450,7124502139608452172,5833486144768004336]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w373,w1,w5,w6,w14,w90],[w380,w3,w5,w6,w14,w90],[w3,w1,w5,w381,w14,w90],[w422,w3,w1,w5,w6,w14,w90],[w422,w3,w1,w5,w14,w90],[w3,w1,w262,w5,w6,w14,w90],[w370,w3,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 413 [6582977012244553307,3310961228307436977,13382924313590752844,4495375471683487671,2190371058134266591,12823837408642169755,12881080774676691383,12879377652640494265,13668633474310953657,12883033515933874618,3214211267823845869,14101550888434478235,3311724194711690690,3160167783864195915,14042040799703280603,288760472211689303,2181661825991696718,12760354275173934304,43661609706523408,12819977792762987231,14651717410916068213,16190594163299150606,10055142699351717552,16172438093979872011,13059881468989398899,847485068723150937,13216664886228463723,11212654332998294393,11181042597470253099,6384815211997260544,17561676219020085109,13381634878323537849,12682899085774396249,13092502534587854850,12879931763484177086,12912862604035273650,14712682441532947634,3106982799121496267,3160451576090386731,3110723970084319923,11235174144409776611,12946665629420350443,7715065881592279224,16842832771080227595,17356607548649766337,17359603614739276286,17018525933777935149,483]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w3,w1,w433,w113,w6,w14,w90],[w3,w1,w433,w5,w290,w6,w14,w90],[w116,w1,w113,w5,w6,w14,w90],[w116,w1,w5,w6,w14,w90],[w253,w3,w113,w5,w6,w14,w90],[w253,w3,w5,w6,w14,w90],[w3,w1,w113,w5,w190,w14,w90],[w3,w1,w5,w190,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 443 [17488012111638606566,1957688336181558317,3462620169274241720,194415146342976270,12734986635075699423,3164955160557298480,3137754615211961840,1962268080393685771,12878521080804262623,3312597839632886550,819849428648814109,3110908769035365131,7111960972514528527,12877528361034263342,17641408068083441522,7867211022198332717,3126261626339470182,12746909171750973670,16551110233694858094,4498268510772136802,17494281989894446712,7723096006413437136,16606164799909130470,10173059678896729585,1089024553280543991,9273107009688940990,3182810382427237131,3183251032041004843,8285976471346559787,5958739164869121323,15194911072058158581,13199816805545000379,15788243548017701330,1948981309111203631,6537290607069219598,15231982818695180625,13672597377673722545,17360729085056250289,3179070414281235249,12807796690224098363,3311679534993109697,15788823275861957499,16101210557435682603,1953170453943902162,13206602622621688053,4251525456097783282,3137886016788124247,16149395834418673872,193702065930436784,5035094881544973070,16149941578187555809,797331616037986594,12745201436410818785,39421953536101903,17286317454817]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w272,w3,w1,w113,w5,w6,w14,w90],[w272,w3,w1,w113,w5,w14,w90],[w272,w3,w1,w5,w6,w14,w90],[w272,w3,w1,w5,w14,w90],[w194,w3,w1,w113,w5,w6,w14,w90],[w194,w3,w1,w5,w6,w14,w90],[w3,w1,w113,w5,w15,w6,w14,w90],[w3,w1,w113,w5,w290,w6,w14,w90],[w116,w1,w113,w6,w14,w90],[w253,w3,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 510 [16103195562198807478,3098666956528420050,13317303470295821056,13334924369534455283,15183652132580552880,266476938799002552,3138229573648399245,17488798840302777733,10444613960622681645,8482828488308134128,1066039587667381995,7714115350353016171,11580083645354879914,8922158025577332922,10444094190293746944,7712045531701370624,17561660812859999920,17786347763205361197,12685245492551704109,5434520300134724272,8205689730324458240,15509127864631211835,3123343462427328600,17946565997400621744,13441867769537579858,4620120178305114288,9582484489610985951,11183197512190012920,17707800472549796733,9582731344378297901,13448605055115316171,831911436391723286,17857900482328894333,5736349545665870832,3694691068404532472,3655156750492728731,17848015523065076542,18243503763300056365,11398033092806410672,3138496536564034347,18015355043243043595,17561224403339226669,12684418041109224229,17344119396572924688,4255453304029973090,4309432403246179039,4278620711371914767,17929103692870498127,17882666218907951056,3312627292446724048,15058015139419459430,2246716715044688120,17500776143562928863,16210410949085965812,17358719241342345003,18082761611274067757,18226875957330820909,9448426738808655793,17330096754649865019,3312429988065111853,13339410426220503039,16082903694965420530,17518786135628578530,4259625908266023729,17518750882197648159,3107551848247012145,2097880556341756895,16072910516789386539,279065113272636931,12806565602570383800,465]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w3,w1,w398,w113,w6,w14,w90],[w3,w1,w113,w6,w190,w14,w90],[w3,w1,w113,w190,w14,w90],[w3,w1,w190,w14,w90],[w393,w3,w1,w113,w6,w14,w90],[w272,w3,w1,w113,w6,w14,w90],[w272,w3,w1,w113,w14,w90],[w3,w1,w262,w113,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 466 [7639194769723405867,12879259053582199595,12806834222400647857,3102993354032415410,1012469748399312269,8390209064490889259,16173604036156776308,2702000763317544819,369862375982888229,13084696283499746606,1081953599841623810,13812843380768510943,12695996933590826495,5854099574806011663,17489541689291878451,16085537153090055437,13194991960289312464,16101414337561181043,2159516922800160464,6365935209611076915,16080948260136485855,8159959243051480595,18089011227044352991,10127745677059505648,16499485771419476731,10127746043562040849,49889201959076091,193867255824522011,1431864181500218864,11736356636986523133,19125863760295039,2523105593415325499,17383314204479477760,15253692091971877931,2467396113005481576,9449641694842392056,2584832175086248927,10163403949961245493,17310584661779739359,14775739537088810435,10146855156113998815,16081172354415137008,1431866161797992195,16092194002677133327,16073612119265638435,12843689653476506147,4465337708559929592,15050749845478563778,4464526639088525086,17455372777769471970,16085605779356498136,17562019537710396914,3136805027423423767,1222745956453716216,16793645100087717675,7112642936311862000,12877501341298308651,13133023656994321330,16081089498941928243,16394878415766925875,16080950415776199345,16083114217954997299,13120075404607143618,3483940827826]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w194,w3,w1,w113,w6,w14,w90],[w3,w1,w113,w15,w6,w14,w90],[w386,w3,w1,w113,w6,w14,w90],[w3,w1,w113,w290,w6,w14,w90],[w345,w3,w1,w113,w6,w14,w90],[w434,w1,w5,w6,w14,w90],[w3,w435,w5,w6,w14,w90],[w3,w1,w5,w451,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 395 [7124560692870080059,4463973344731263416,12252942973622222930,16104641305212215051,1023369620840380658,5729974022905854031,4463979547154390520,2584926814188330865,16084555367786429936,11470104346923776051,10609904264226403899,2440683408140678111,16133334170656104207,16105363001298355715,5899434156118375219,15221589167208324926,4890676044064764895,3548261615853125104,3495705851572646113,17520196555306315790,16174220883922203709,3099677068679315888,16190209725284167731,1167277210494907249,2158036773624864526,6945077719830028038,17295621636233617211,278972119549347357,13277701816766882232,1203221076450673073,17357226173149548555,11761715451546079805,1946030536470421518,16404971919080730881,8825542397260691969,1167306544233307931,3596690800221871886,6582977012244553307,16937596977327838641,2207857949355914214,3595742663123268582,13974021764585744926,1963184484649948082,1274815682057063195,2161091981808493339,13671717766042869542,13108322915758775869,282071134835180001,1202762273248239934,2167333261082157323,1514]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w3,w1,w5,w441,w6,w14,w90],[w3,w1,w5,w441,w14,w90],[w310,w3,w1,w15,w6,w14,w90],[w310,w3,w1,w290,w6,w14,w90],[w63,w1,w5,w15,w6,w14,w90],[w63,w1,w5,w6,w14,w90],[w33,w3,w5,w15,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 397 [13093852797360364288,2002724148969988222,125178590821817291,17775719826815392574,2207010532964174616,11665344140718684339,16102258857306102558,16869982432730002753,13493874297648578995,13127723545011043889,16869974789941228208,4890628476361121329,1157425860347969021,4467363982419063553,5887642132077741573,3819082330777146335,12264147186614100703,1202760214918660579,17827331586876571659,12081469381278643517,13138090095174410679,2175496022562381313,8897706188912341920,8632336118431448043,16099081565437868395,13718772929972705107,12950192947549615284,3311493787361295862,4890789614701687832,4464955945617176511,13498378160017224869,13741016485209355237,16662128116346764981,2368860478662134161,7142144001223145406,4911225922784826825,3737771601109957559,8897823159059168122,555569712548497076,13065306530920575520,4464963675695836054,16099012424000915829,10183728834524531169,9430307063156957035,1530655648584657699,6043667136489089899,1756979624889135]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w33,w3,w5,w6,w14,w90],[w3,w1,w15,w6,w168,w14,w90],[w65,w3,w1,w5,w15,w6,w14,w90],[w65,w3,w1,w5,w6,w14,w90],[w65,w3,w1,w15,w6,w14,w90],[w65,w3,w1,w6,w14,w90],[w3,w1,w5,w430,w6,w14,w90],[w135,w3,w1,w5,w15,w6,w14,w90],[w135,w3,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 484 [7857462716066994603,15758678300302291627,11033353365155064598,18338903512515908066,16721295766558715421,5715671021595283237,17691761382121584014,2788408933242053949,17777791747409922877,6276592944053388605,990039712135493083,12712348889004684574,17780130720997377721,7712044930276857405,3908552387555356896,6958469978930674,193781088312492983,12749329196609398256,16092118949249267122,12876038383503324515,12261913105108310200,6285618202612753375,16169594883483390944,193702063699264176,37785777264123852,10826073421857054475,17777796415816221663,14733899874961132301,7767630696311098864,6043667345045321397,13020314301073522782,4464953746522551988,13574939352591806646,13646996742249439090,3163283925239914322,5834044637451085296,17489063807982678240,4467399165529035837,5436890514768353287,12745032704024507319,1104707167980740688,7712045385639101829,4754891588521119984,16959266864329648987,13599380071867706219,7767327537230429366,7722278540433634155,16099038387372192735,3941611945109927298,17405181124983370623,16075895713675811085,3314460070244122337,9430456521896222503,3980608896122502646,13744618348571482971,3118529414094961333,795825682703795167,7717121034191276843,1007715334475424243,2446051855782769433,3402559537566317599,17523437943918674419,16387247968588377645,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w3,w1,w5,w15,w290,w14,w90],[w345,w3,w1,w5,w15,w14,w90],[w3,w1,w5,w6,w452,w14,w90],[w386,w3,w1,w5,w290,w14,w90],[w350,w1,w5,w290,w6,w14,w90],[w350,w1,w5,w6,w14,w90],[w330,w3,w5,w290,w6,w14,w90],[w330,w3,w5,w6,w14,w90],[w3,w1,w290,w6,w340,w14,w90],[w288,w3,w1,w5,w290,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 497 [8893337590735530752,7717880151934697523,17775764041318493547,218062152907385698,13448612203787356979,2168396227820620598,17582107420660014608,4463544534738122045,1009708409436642054,47869656832959455,1225036184597256977,14656751633481542834,13417079812447658291,3679784736467815336,766477463026799025,12826308343391537072,1781370672624042804,13360903690772561921,10913311974538747382,13021233308558554221,4464953685383801718,13013201650693568407,12747072968129265142,7736133811414808244,12746788614742205876,12758234935404180926,17753717023769697907,2159020684271507245,12118611257520933142,4464113190346405700,7730064082752223076,339393631899829940,5434452844695630256,14732996176499135819,13975196458370195307,16099113523240195772,3135313633662163827,1953248588025028459,12847480157042854763,5815742564424950193,17779282014136659211,15759423799594566429,16539137242703543798,2159840624472107409,6296559570885312374,13277701890006077922,12856412125792260529,7443072612963561910,12618530383868639079,12051059438843180404,1082752094161723611,339663016227178169,1226862426420416528,1206529152263863796,17294579604337160202,27490]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w288,w3,w1,w5,w6,w14,w90],[w288,w3,w1,w290,w6,w14,w90],[w288,w3,w1,w6,w14,w90],[w197,w3,w1,w5,w6,w14,w90],[w453,w1,w5,w6,w14,w90],[w3,w1,w454,w6,w14,w90],[w431,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 353 [13066549672962602843,721349394721583340,16108121511875513867,32616398442926211,17356969722316347195,3099233193974358114,4464986444910035632,1255112409594134568,16099026877619287915,7734576967286028659,492501211027001743,5408378173650567567,485773357162187627,4052663209794860843,194925679917724971,4890745415348041263,12686737173390865084,8205689730202480114,4284596561590400827,8277481004120546807,12712351508582452057,5466608243879996166,8277522980283345755,12732444416312392888,13308478548689527472,1025348145758841880,4328486231369383695,16090222503183151839,12746063453604855170,6560437386581052982,1058604210203244001,3485242859394949438,135589480929421854,16230414411153793342,13411209920941538867,4493289102590545568,16959407337402751755,2169586093802536539,5124713621804474807,2178536351344751803,25402684394]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w3,w432,w5,w6,w14,w90],[w3,w1,w437,w5,w6,w14,w90],[w3,w1,w437,w6,w14,w90],[w3,w1,w5,w346,w6,w14,w90],[w424,w1,w5,w6,w14,w90],[w3,w1,w295,w5,w6,w14,w90],[w3,w1,w295,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 383 [16398136865499651611,1948680998281232033,2207857950852893454,3553148996042182437,9130403836697242142,521863314249833451,17487966299617344160,3459243763917613117,12938000263212436131,10444093876574304440,8264634945454878944,16174528794201911519,9502346841138783089,2207857947948724664,17775901290716524587,3508561445403192877,6623474219227671070,230863488870351839,14352394911040588576,16116199367731359795,12156112802424077187,12912123096704555194,12759231766442587621,2011717802162805525,3584005344333642526,13527470908510812083,14042007554812580575,12915940532088978355,13741255100711188407,16713618747410461365,4316685622797347643,16080977453615094698,9345447183131655299,17776465160323181107,16769728466218375229,12877998959430251184,1980918300428613586,16734799789882551070,17379175354639268651,9502346841138783207,11809313292989686207,1232084076544863006,2176245631628996907,6818980949298946234]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w3,w1,w5,w199,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 555) (nx := stop_x_6) (decHints stop_P 60 [13096105696649220044,1004789417073620406,16098991852124576628,3580844049553994899,12733559277994472159,13204799347285161650,10030055592214212086,2994221611721611]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15))) ++ ((stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18)) ++ (stop_d_7_19 ++ (stop_d_7_20 ++ stop_d_7_21)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15))) (LevelN_append (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18)) (LevelN_append stop_l_7_19 (LevelN_append stop_l_7_20 stop_l_7_21)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 163 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w79,w1,w5,w6,w14,w90],[w128,w1,w5,w6,w14,w90],[w69,w3,w5,w6,w14,w90],[w3,w35,w5,w6,w14,w90],[w3,w1,w13,w5,w6,w14,w90],[w3,w1,w6,w143,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 163) (nx := stop_x_7) (decHints stop_P 367 [16217157765213938401,11813573011496249590,434041431550989794,1008576922602466111,14923622816677515234,13117690194809386419,2589873221677024240,3412380229598179675,4391486714085961402,4391485928107134747,1993435733631908943,5713096774239283039,7480202961605949037,10806896601167314794,12757358623638638506,135571926374337296,16221474578730574142,14264554913921969667,10734260303773024479,10734256455079776123,10734245116366114683,16769076519782403963,17964712917916947697,18401438907283738597,2076046116393832312,10511136324054127071,18126760877904163637,18270855796435988424,13803405215540392709,17431378548405760488,28969308338424630,6863029665311801014,12889525388892446311,5956279895616381116,2164842398463894866,5111832464816346608,17645298151348805792,16073364731261225737,1794204420694914465,2189663312308909665,16337073996575400225,15051445698665582773,2292066234312625695,11465614526606663857,1090017689553]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w3,w1,w143,w14,w90],[w83,w3,w1,w5,w6,w14,w90],[w83,w3,w1,w6,w14,w90],[w3,w1,w433,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 163) (nx := stop_x_7) (decHints stop_P 249 [2193041011995881958,2688894328903769611,6776551093580419295,12819211746184896991,16283360345495137982,801062466977840305,12793472127758020875,1014068437902553368,13117611753181485594,2190032816890078944,3210824509265326603,813777099544398686,818280677697195790,12817066490296770318,7016978723486257399,3004428227711120865,5712330444064036390,1576896427724137581,16596034485308661598,7832287085513633460,10043060587651795947,11172853096463791646,13380440353146653659,16090811488836197881,3712066419314151488,11169313189337435099,18424753409963874801,4194662333652077597,12817031282225445306,826112429631201460,2200856357511269150]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w3,w1,w113,w5,w6,w14,w90],[w3,w1,w113,w6,w14,w90],[w450,w3,w1,w5,w6,w14,w90],[w310,w3,w1,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 163) (nx := stop_x_7) (decHints stop_P 298 [17708680842927060198,208975427866113641,1986635756529316838,8032725324292235211,1972026408271917497,2241442246515432965,8010509147013030329,8049886411087191812,4085722479654312444,2164838468377763723,2164924230068646047,16193323627949635439,12262490277886631409,7444276145827326512,7444278462115018575,7162781054400788303,13339509223998682959,2241470030675939825,2241585321128096185,13448233505556465145,9015633410321620465,13627325807833627121,4512340792692653471,4225495730233538291,2159096601476248038,1993629727825455662,17374510363246113151,1055779510742542887,801184301921647243,16190975726986585662,801257979526382003,16370034498310741822,10517841033235750561,16163953717138556390,17416332971901579697,2160231393850552349,11781138688772086768,3842826]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w3,w1,w5,w15,w6,w14,w90],[w386,w3,w1,w5,w6,w14,w90],[w3,w1,w5,w290,w6,w14,w90],[w3,w1,w5,w6,w14,w90,w455]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 163) (nx := stop_x_7) (decHints stop_P 405 [7744799410499561401,13605006553964575579,5672207734978518517,13238244317876656049,8878768389951975912,2508341310710178015,17415187722841280459,12884670036558262826,7720070051663706360,2157432999317799263,17428665704468570094,1702887421299919617,17424953636860354305,12762791767798985705,6554056475084846776,17379777019296956043,16942173329140969245,2435263300807562673,12762791230611435745,12860915694385630744,10050730449252154119,1432223517702419486,10017660487438601022,16767335720665149470,12806300598258872082,16135066740993165121,12654866419206239120,16087766907890232136,376347388347282320,18208541690823383838,2160656756920533789,1274849311413362623,14059659357203476959,12257605344195457391,13686965980967693083,16068894020879719920,11664065951301304578,2157280455352582424,7714282977766702893,2318778457289077887,8858916226608836833,135587007346829850,18040099189572362558,1061419110492680237,14673205780085465406,354128713788207338,13405824799280737786,3740824336665353744,1007355340986]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w449,w3,w1,w5,w6,w14,w90],[w345,w3,w1,w5,w6,w14,w90],[w3,w1,w5,w6,w376,w14,w90],[w111,w3,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 163) (nx := stop_x_7) (decHints stop_P 388 [16094645622564368874,13451331571497739522,837863808878783985,16116835151404785578,1054872256885203856,6200877536822894107,16381296036528197105,2166708273269128865,14922975402176799515,3545434747197915423,2212077957381267726,14635767370990141105,11533912920231698721,10389225495130595598,4468163583679717137,309252279409787873,2428340076971155774,17294719795842492955,11808841872330238713,12805902867586326798,17848020613903687159,10672960753255552029,13093067456740048687,14931608299649941175,14923665778183827892,17517812830828294580,11762992980971795276,1871297884685721402,9436342470380986847,12731925783873796143,9165813649563136488,12946214954306777396,16942164359568591784,12748189667601332971,13405820941988711340,11605402060843776672,8870717476216549134,5120020705749990171,8133354967365087455,11886249420809697204,13245616141916605307,8037548244251505377,15552796342834358451,8037550887872896503,13437965728258447317,818837849022952]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 22 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w3,w1,w5,w6,w14,w90]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 22) (nx := stop_x_8) (decHints stop_P 55 [10317442229348277963,2218901238826921650,17509076963714583307,4590558562028052171,802749800280724208,13415954820057992075,4572834468981576432,17921388436989670387,35588]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 9155535515197112320
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 18) (p1 := 54) (p2 := 62) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130683__k12

theorem PEqualNP.Outside.V_meta_130683__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9155535515197112320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9155535515197112320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130683__k12.upper, PEqualNP.Outside.V_meta_130683__k12.lower⟩
