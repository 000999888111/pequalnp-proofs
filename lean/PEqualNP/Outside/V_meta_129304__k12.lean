import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129304__k12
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
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 281470681743360
def w7 : Nat := 18229723555195321596
def w8 : Nat := 3472328296227680304
def w9 : Nat := 6148820867675914240
def w10 : Nat := 18446650250148948650
def w11 : Nat := 13455272147882261178
def w12 : Nat := 17216961135462248174
def w13 : Nat := 18446687779573189836
def w14 : Nat := 18085043209519168250
def w15 : Nat := 18432388630850633676
def w16 : Nat := 18446742978492890880
def w17 : Nat := 18422818335611355050
def w18 : Nat := 18216212550151634124
def w19 : Nat := 18446744073709486080
def w20 : Nat := 280375465148160
def w21 : Nat := 18158790778715962368
def w22 : Nat := 3689292520605548544
def w23 : Nat := 12297923203170304000
def w24 : Nat := 57421771435671756
def w25 : Nat := 18446515585744318512
def w26 : Nat := 18446727516610621680
def w27 : Nat := 14757451549668016128
def w28 : Nat := 18374686483949813760
def w29 : Nat := 6124988953138320640
def w30 : Nat := 71776119077928960
def w31 : Nat := 12297917687000660730
def w32 : Nat := 17294086455919964160
def w33 : Nat := 3674993371882992384
def w34 : Nat := 264913582878960
def w35 : Nat := 12297904441321516782
def w36 : Nat := 225176545447116
def w37 : Nat := 5787213827046133840
def w38 : Nat := 14700029562624999168
def w39 : Nat := 70932776479359228
def w40 : Nat := 17197820544983690922
def w41 : Nat := 18389322083230547712
def w42 : Nat := 278159262022908
def w43 : Nat := 72057589742960640
def w44 : Nat := 4919131752989213764
def w45 : Nat := 67555025218437360
def w46 : Nat := 1085086035472220160
def w47 : Nat := 18062524867779689130
def w48 : Nat := 18374967950353367040
def w49 : Nat := 17361376567555522560
def w50 : Nat := 3689330050029789730
def w51 : Nat := 14757451334060670924
def w52 : Nat := 1080880403494997760
def w53 : Nat := 1085367505901322240
def w54 : Nat := 18374950366740541440
def w55 : Nat := 14757170082422194176
def w56 : Nat := 18350759642045021866
def w57 : Nat := 17361658034195005440
def w58 : Nat := 18446726485818470400
def w59 : Nat := 6076574518398440532
def w60 : Nat := 3689573990428311552
def w61 : Nat := 14699973487531969536
def w62 : Nat := 868082074056920076
def w63 : Nat := 14974187289516638208
def w64 : Nat := 3617008641903833650
def w65 : Nat := 18374967735588290508
def w66 : Nat := 18442521884633399280
def w67 : Nat := 18422537230001766400
def w68 : Nat := 71777149870080240
def w69 : Nat := 18229445395933298688
def w70 : Nat := 13889313184910721216
def w71 : Nat := 6148914326164296960
def w72 : Nat := 281251638476748
def w73 : Nat := 18446725308997431022
def w74 : Nat := 9982943851654580874
def w75 : Nat := 262705969688302
def w76 : Nat := 17361654726817545468
def w77 : Nat := 17361429550272098352
def w78 : Nat := 18374742559042843392
def w79 : Nat := 15982393049595305420
def w80 : Nat := 14771750482783227084
def w81 : Nat := 12297922102227042046
def w82 : Nat := 18432332555757604044
def w83 : Nat := 18172301783759649840
def w84 : Nat := 14757448241684217084
def w85 : Nat := 18374739260507959296
def w86 : Nat := 14916149568230969088
def w87 : Nat := 13527593556008217258
def w88 : Nat := 18229670572478745804
def w89 : Nat := 3689345503322124336
def w90 : Nat := 14974412466062085324
def w91 : Nat := 56294136348672
def w92 : Nat := 6148895926524396612
def w93 : Nat := 12297922840961417130
def w94 : Nat := 15987159432502824140
def w95 : Nat := 3684563667122271010
def w96 : Nat := 18422724877122972330
def w97 : Nat := 1095216660480
def w98 : Nat := 18374967954631622400
def w99 : Nat := 17361640450346250240
def w100 : Nat := 71776325236359216
def w101 : Nat := 17651002172490708212
def w102 : Nat := 12731870419501494448
def w103 : Nat := 15914838024376868060
def w104 : Nat := 18229710309516177648
def w105 : Nat := 217298677725659136
def w106 : Nat := 12297923206033615530
def w107 : Nat := 93823560581120
def w108 : Nat := 18374686483949879040
def w109 : Nat := 280375465082880
def w110 : Nat := 18446463633819894000
def w111 : Nat := 14757451553103989964
def w112 : Nat := 8463724059399893040
def w113 : Nat := 287948901242044416
def w114 : Nat := 18446739679958006784
def w115 : Nat := 18446667911054473914
def w116 : Nat := 17307597460963651632
def w117 : Nat := 3472540227093983472
def w118 : Nat := 18432107379212156928
def w119 : Nat := 16557098926080
def w120 : Nat := 12321754755499010730
def w121 : Nat := 17216698429492559872
def w122 : Nat := 18446518678120772352
def w123 : Nat := 3689348595698578176
def w124 : Nat := 281105609588650
def w125 : Nat := 14973571339666640844
def w126 : Nat := 6148909172203540560
def w127 : Nat := 57702146900819916
def w128 : Nat := 264913582817280
def w129 : Nat := 18226345803934399728
def w130 : Nat := 3526372316402430192
def w131 : Nat := 17365019232399323388
def w132 : Nat := 922126094231669964
def w133 : Nat := 12316969972951591662
def w134 : Nat := 11574515958619894000
def w135 : Nat := 14974339614826793610
def w136 : Nat := 18374950366740545280
def w137 : Nat := 225176545394688
def w138 : Nat := 275951648832250
def w139 : Nat := 12321567108377804800
def w140 : Nat := 14700029562624986112
def w141 : Nat := 57421990479003852
def w142 : Nat := 12297917687000640170
def w143 : Nat := 18446744070846218240
def w144 : Nat := 4991395763172212736
def w145 : Nat := 12320347724212513530
def w146 : Nat := 17361658038237327600
def w147 : Nat := 6144129543616877892
def w148 : Nat := 13522827173100698538
def w149 : Nat := 18084954904991541930
def w150 : Nat := 14770906264011328764
def w151 : Nat := 18446550907555369040
def w152 : Nat := 18446556061516125440
def w153 : Nat := 1152640029898506240
def w154 : Nat := 3689348813882916864
def w155 : Nat := 12297643942965019138
def w156 : Nat := 18374348710541708492
def w157 : Nat := 9838338564826909900
def w158 : Nat := 1230045643930599424
def w159 : Nat := 14757320200119158920
def w160 : Nat := 17361553176610775200
def w161 : Nat := 71776849222369450
def w162 : Nat := 12297904441321499306
def w163 : Nat := 16927600444109941482
def w164 : Nat := 12587190073825341102
def w165 : Nat := 18446479095702163200
def w166 : Nat := 205308026731194
def w167 : Nat := 3746713415867891712
def w168 : Nat := 1229764173535182848
def w169 : Nat := 17361376567555584240
def w170 : Nat := 3688504376926679856
def w171 : Nat := 47851476196393130
def w172 : Nat := 18229723349036891340
def w173 : Nat := 2459565876494606882
def w174 : Nat := 17723336826295808240
def w175 : Nat := 18398892232440938240
def w176 : Nat := 12250071364765024000
def w177 : Nat := 17678299799219466240
def w178 : Nat := 14757414023679757516
def w179 : Nat := 18229446478265057532
def w180 : Nat := 4991677232691806208
def w181 : Nat := 17216979896165728256
def w182 : Nat := 14954993707731570570
def w183 : Nat := 18369900232523579118
def w184 : Nat := 8444378152304670000
def w185 : Nat := 18229630835441313960
def w186 : Nat := 18446725016939654826
def w187 : Nat := 14636694493986816
def w188 : Nat := 18446738211079191210
def w189 : Nat := 3689347710935314994
def w190 : Nat := 18374966923839471360
def w191 : Nat := 17940367279069396220
def w192 : Nat := 8102028714242486320
def w193 : Nat := 18413248332429852620
def w194 : Nat := 8574909767602942720
def w195 : Nat := 17654374426193489920
def w196 : Nat := 68962400102318320
def w197 : Nat := 3472556783384395776
def w198 : Nat := 18388250265551646768
def w199 : Nat := 3472555895134682928
def w200 : Nat := 18446744070273564672
def w201 : Nat := 6148838528581439504
def w202 : Nat := 17289225145645247146
def w203 : Nat := 13455066839855529984
def w204 : Nat := 228487965179904
def w205 : Nat := 3689517697150995660
def w206 : Nat := 277953103592652
def w207 : Nat := 12658122850304700330
def w208 : Nat := 17216886076613765802
def w209 : Nat := 14757170082422246604
def w210 : Nat := 14771525306237779968
def w211 : Nat := 12659524727630441130
def w212 : Nat := 18388477864458649392
def w213 : Nat := 17578658688232845552
def w214 : Nat := 13889366167627297008
def w215 : Nat := 17339123139398922400
def w216 : Nat := 17361656943020670720
def w217 : Nat := 6148908828606156800
def w218 : Nat := 12297828652328593920
def w219 : Nat := 15987178124200500684
def w220 : Nat := 4972254365239803648
def w221 : Nat := 6072070850050544708
def w222 : Nat := 18206079296368868520
def w223 : Nat := 24206843702149120
def w224 : Nat := 6125176963905617920
def w225 : Nat := 12176793295623334140
def w226 : Nat := 17361570837516300464
def w227 : Nat := 18374967151472738116
def w228 : Nat := 71777192819753210
def w229 : Nat := 14757413950665317836
def w230 : Nat := 17361553520208158960
def w231 : Nat := 17361654726817542384
def w232 : Nat := 17361429550272147696
def w233 : Nat := 18374967735588290304
def w234 : Nat := 18374742559042895616
def w235 : Nat := 18229710309516180732
def w236 : Nat := 3472540227093934128
def w237 : Nat := 13455348307404521472
def w238 : Nat := 18158791861047721212
def w239 : Nat := 2464069544842502706
def w240 : Nat := 3689292726763978800
def w241 : Nat := 18433176980687932620
def w242 : Nat := 71209853409623292
def w243 : Nat := 3675218766616068096
def w244 : Nat := 12321473641299487486
def w245 : Nat := 191968863329059498
def w246 : Nat := 72056494543077120
def w247 : Nat := 52355144544288954
def w248 : Nat := 14974414888423640832
def w249 : Nat := 3530593616420352048
def w250 : Nat := 3472556784192860208
def w251 : Nat := 3746769490960921344
def w252 : Nat := 18389041707765399552
def w253 : Nat := 17149969068787297792
def w254 : Nat := 18374403900871474942
def w255 : Nat := 75058848482372
def w256 : Nat := 18446738554676574970
def w257 : Nat := 88304527626320
def w258 : Nat := 1085097073538173450
def w259 : Nat := 18374873400926579200
def w260 : Nat := 18446743708637331370
def w261 : Nat := 93458488382720
def w262 : Nat := 18378908608601456640
def w263 : Nat := 6147507294877799760
def w264 : Nat := 281406257299440
def w265 : Nat := 18446686903399861248
def w266 : Nat := 11574515615022510240
def w267 : Nat := 11574427654092267680
def w268 : Nat := 12297641735351828480
def w269 : Nat := 12153149036796881064
def w270 : Nat := 1085102528146640640
def w271 : Nat := 6149046044221308928
def w272 : Nat := 6148877161812262912
def w273 : Nat := 18197071959673076872
def w274 : Nat := 6149085781258731520
def w275 : Nat := 6149100130744467456
def w276 : Nat := 57702146900754636
def w277 : Nat := 18374739260508012288
def w278 : Nat := 18422593451123684130
def w279 : Nat := 1075813776603614958
def w280 : Nat := 17601461820663854148
def w281 : Nat := 4919326022949991668
def w282 : Nat := 18422553765625859850
def w283 : Nat := 361976815754936320
def w284 : Nat := 18446517793357509170
def w285 : Nat := 17289262675069488332
def w286 : Nat := 5787406991852830720
def w287 : Nat := 18441902704967994572
def w288 : Nat := 17221708680643202252
def w289 : Nat := 3746751529407685290
def w290 : Nat := 18229719139968940280
def w291 : Nat := 3472398939849781360
def w292 : Nat := 17361645896364782836
def w293 : Nat := 18374892092624255744
def w294 : Nat := 1152651755159227050
def w295 : Nat := 14757390843741259976
def w296 : Nat := 18374961361856821760
def w297 : Nat := 14757320492176935116
def w298 : Nat := 17361646978696541680
def w299 : Nat := 12297848147185150634
def w300 : Nat := 12297834901506009770
def w301 : Nat := 12297922840961395370
def w302 : Nat := 12297829747545254570
def w303 : Nat := 15948877959487933440
def w304 : Nat := 6149102338357657600
def w305 : Nat := 4919150517701329988
def w306 : Nat := 17216886076613783278
def w307 : Nat := 5787219346079109200
def w308 : Nat := 18084954904991562490
def w309 : Nat := 6124989318210540800
def w310 : Nat := 18422724877122994090
def w311 : Nat := 18229723550950883328
def w312 : Nat := 18389318784695663616
def w313 : Nat := 3746714498199650556
def w314 : Nat := 17294104039784448000
def w315 : Nat := 67835465092300800
def w316 : Nat := 18350760002822274814
def w317 : Nat := 287953294926544896
def w318 : Nat := 71777214277877760
def w319 : Nat := 18158795168239583232
def w320 : Nat := 71213164812828672
def w321 : Nat := 14757451334060657868
def w322 : Nat := 18432332555757617100
def w323 : Nat := 18427321205095333632
def w324 : Nat := 18374890993112627712
def w325 : Nat := 71776917941846202
def w326 : Nat := 4503595332403200
def w327 : Nat := 2531624570060940066
def w328 : Nat := 18230514997409074380
def w329 : Nat := 1081145381250662400
def w330 : Nat := 2531904945526088226
def w331 : Nat := 18446690201934745344
def w332 : Nat := 18302908165848628736
def w333 : Nat := 71495735022846206
def w334 : Nat := 3684544975424594466
def w335 : Nat := 3674993590926324480
def w336 : Nat := 1248904471955963904
def w337 : Nat := 6148895634466620416
def w338 : Nat := 13546733854428998314
def w339 : Nat := 384213343299502080
def w340 : Nat := 12297922033507565294
def w341 : Nat := 18215934597048041472
def w342 : Nat := 12682042725772536490
def w343 : Nat := 16204198715729174752
def w344 : Nat := 1012762419733073422
def w345 : Nat := 1157442765409226768
def w346 : Nat := 18441958926089912302
def w347 : Nat := 66992066674950382
def w348 : Nat := 1224997790627664128
def w349 : Nat := 17216978796367773438
def w350 : Nat := 18446537661876225092
def w351 : Nat := 13527405908887011328
def w352 : Nat := 18084767257870336000
def w353 : Nat := 12659337080509235200
def w354 : Nat := 92719754007636
def w355 : Nat := 12153241756550888700
def w356 : Nat := 18446674533894045888
def w357 : Nat := 18446555322781750356
def w358 : Nat := 18374311181117467306
def w359 : Nat := 18229722472863562752
def w360 : Nat := 18229445395933363452
def w361 : Nat := 18446463685359501564
def w362 : Nat := 18375530908880142336
def w363 : Nat := 18446475848706886668
def w364 : Nat := 13402917003337972224
def w365 : Nat := 18427322003959250874
def w366 : Nat := 4972049856076989696
def w367 : Nat := 18442240478376099840
def w368 : Nat := 17365598692207165440
def w369 : Nat := 262413911912106
def w370 : Nat := 18446463479201071308
def w371 : Nat := 18446740556131335372
def w372 : Nat := 17361588498421825728
def w373 : Nat := 18446740762289765628
def w374 : Nat := 52982716575792
def w375 : Nat := 1085099281151364108
def w376 : Nat := 18374910784321932288
def w377 : Nat := 18446743854666219468
def w378 : Nat := 56075093029632
def w379 : Nat := 71776995251257548
def w380 : Nat := 3612504973555937826
def w381 : Nat := 275608051448490
def w382 : Nat := 2459583537400132146
def w383 : Nat := 9838263505978427528
def w384 : Nat := 12297817657212313600
def w385 : Nat := 17072280789786094828
def w386 : Nat := 14902075604643794638
def w387 : Nat := 17207390840222969548
def w388 : Nat := 1083695196212432650
def w389 : Nat := 17216923606038006988
def w390 : Nat := 18422817605466914560
def w391 : Nat := 6125175870115086080
def w392 : Nat := 14757432788391882478
def w393 : Nat := 17361652519204354810
def w394 : Nat := 17361464872083148880
def w395 : Nat := 18442520853841248000
def w396 : Nat := 1081144286285725440
def w397 : Nat := 12297818344407081120
def w398 : Nat := 18379188984066604800
def w399 : Nat := 17294102948594384640
def w400 : Nat := 14757170958595522764
def w401 : Nat := 723401728380766730
def w402 : Nat := 12249977906276641280
def w403 : Nat := 187647121205930
def w404 : Nat := 18172024706829385776
def w405 : Nat := 70932780707282172
def w406 : Nat := 18446742978492825600
def w407 : Nat := 18446479160126668800
def w408 : Nat := 18446691090992922624
def w409 : Nat := 18374967748473126912
def w410 : Nat := 18446500132451983906
def w411 : Nat := 18446463698244403200
def w412 : Nat := 18350759934102798062
def w413 : Nat := 1157703263765724412
def w414 : Nat := 18374176516712837168
def w415 : Nat := 2170205185142300190
def w416 : Nat := 1291989857302614510
def w417 : Nat := 1230026879504871150
def w418 : Nat := 1152657617521213440
def w419 : Nat := 158191350719840818
def w420 : Nat := 3689405108878272102
def w421 : Nat := 3689330118749266482
def w422 : Nat := 1085185378065799770
def w423 : Nat := 71870307710752170
def w424 : Nat := 17149987759914535936
def w425 : Nat := 66992139687166156
def w426 : Nat := 17650997757399071996
def w427 : Nat := 12731941060967673904
def w428 : Nat := 12370262272184942592
def w429 : Nat := 4919281870686126080
def w430 : Nat := 1229820467671531520
def w431 : Nat := 5787390436101324800
def w432 : Nat := 361711902256332800
def w433 : Nat := 6125175870115020800
def w434 : Nat := 23926468242636800
def w435 : Nat := 6148837424774840320
def w436 : Nat := 6149101243140997120
def w437 : Nat := 6148821962892574720
def w438 : Nat := 6076763267911385088
def w439 : Nat := 18355263310392917690
def w440 : Nat := 182961526633267850
def w441 : Nat := 18374966855136706560
def w442 : Nat := 18446463693949501440
def w443 : Nat := 18172301577601219584
def w444 : Nat := 3529697291105206524
def w445 : Nat := 23644258826453076
def w446 : Nat := 12297922102227020458
def w447 : Nat := 17365863666171248640
def w448 : Nat := 18446727512315658240
def w449 : Nat := 3530594504656551936
def w450 : Nat := 18446462598732840960
def w451 : Nat := 18446515581449404416
def w452 : Nat := 3689067335470166834
def w453 : Nat := 58546790860849152
def w454 : Nat := 14916203436532826112
def w455 : Nat := 18374967748473192192
def w456 : Nat := 18373262547672035568
def w457 : Nat := 1175704416600256752
def w458 : Nat := 1249185942346924032
def w459 : Nat := 17197839597749403648
def w460 : Nat := 18379189044211875840
def w461 : Nat := 17197838480767123194
def w462 : Nat := 17197573567184244234
def w463 : Nat := 18446742974197923840
def w464 : Nat := 3746714446660042992
def w465 : Nat := 2497864993235153658
def w466 : Nat := 14699974582748630016
def w467 : Nat := 18389305590556127232
def w468 : Nat := 18389322959403876300
def w469 : Nat := 14699805262252880640
def w470 : Nat := 14757226376558542848
def w471 : Nat := 1085152263867939900
def w472 : Nat := 71833070344287180
def w473 : Nat := 3689517697150943232
def w474 : Nat := 18377781669312265998
def w475 : Nat := 17654375525705117952
def w476 : Nat := 17364456291035705598
def w477 : Nat := 17316604522781536272
def w478 : Nat := 18062529557883977454
def w479 : Nat := 768443101964013294
def w480 : Nat := 18062304381338530338
def w481 : Nat := 18374964437053406412
def w482 : Nat := 72001501781806332
def w483 : Nat := 12297696925681594930
def w484 : Nat := 18369845110913289420
def w485 : Nat := 307595851185048780
def w486 : Nat := 384494813891788800
def w487 : Nat := 18062530726204538880
def w488 : Nat := 230809476607770624
def w489 : Nat := 18216216063488557056
def w490 : Nat := 18158791654889290956
def w491 : Nat := 12297904510040993534
def w492 : Nat := 217070189811019824
def w493 : Nat := 14916202344738769920
def w494 : Nat := 58266415409135820
def w495 : Nat := 14974465448778661116
def w496 : Nat := 17361393124654448640
def w497 : Nat := 1085350949055037440
def w498 : Nat := 18413248315249983432
def w499 : Nat := 8574914165649454848
def w500 : Nat := 17149986660973346304
def w501 : Nat := 66992135394427134
def w502 : Nat := 18158794076445527040
def w503 : Nat := 70932789361115340
def w504 : Nat := 18226332609795652860
def w505 : Nat := 3526583422622380080
def w506 : Nat := 18374687579166474240
def w507 : Nat := 72056494543011840
def w508 : Nat := 17365019181061045500
def w509 : Nat := 17307598282376097840
def w510 : Nat := 18446725308997413546
def w511 : Nat := 18446738554676554410
def w512 : Nat := 17365582190942810366
def w513 : Nat := 17298590124267859984
def w514 : Nat := 18374388447579140336
def w515 : Nat := 1157690018086580464
def w516 : Nat := 18379751934020157184
def w517 : Nat := 17149987760484974336
def w518 : Nat := 17213020425657839328
def w519 : Nat := 1229501458975559952
def w520 : Nat := 17221464803810143998
def w521 : Nat := 17153909778591706638
def w522 : Nat := 17289019829028581358
def w523 : Nat := 16208139425533583598
def w524 : Nat := 18374386239965949678
def w525 : Nat := 1013009672410427118
def w526 : Nat := 17216945682169913568
def w527 : Nat := 1229781834440708112
def w528 : Nat := 17216713882784894478
def w529 : Nat := 17289300204493729518
def w530 : Nat := 16204214169021509358
def w531 : Nat := 18441940234392235758
def w532 : Nat := 67253750442421998
def w533 : Nat := 17216960113260031488
def w534 : Nat := 1229782865232859392
def w535 : Nat := 17216979827159924718
def w536 : Nat := 17216699451694776558
def w537 : Nat := 17221746210067443438
def w538 : Nat := 17149970090989514478
def w539 : Nat := 17216979900174364398
def w540 : Nat := 17216698429492621038
def w541 : Nat := 4919338163677167616
def w542 : Nat := 13527556026583976072
def w543 : Nat := 13524516048731159472
def w544 : Nat := 4968672104816067828
def w545 : Nat := 5711777382218878788
def w546 : Nat := 17650807902529930308
def w547 : Nat := 13527600178847789232
def w548 : Nat := 5714861512335508548
def w549 : Nat := 18393901841219077188
def w550 : Nat := 13527611517561453312
def w551 : Nat := 4919337361663655748
def w552 : Nat := 4971767573646361668
def w553 : Nat := 4919338164822492228
def w554 : Nat := 55190329766450
def w555 : Nat := 3673304496252531450
def w556 : Nat := 18070969245931993800
def w557 : Nat := 18028747355170470450
def w558 : Nat := 14482108531202509050
def w559 : Nat := 3617229403222899450
def w560 : Nat := 18084988019189401800
def w561 : Nat := 18084822448200102450
def w562 : Nat := 14468089757945101050
def w563 : Nat := 14757450449297407742
def w564 : Nat := 70644695842880250
def w565 : Nat := 18085042135777344000
def w566 : Nat := 18084768331612160250
def w567 : Nat := 18014674465325120250
def w568 : Nat := 18084767257870400250
def w569 : Nat := 18446705440478715100
def w570 : Nat := 242837450972380
def w571 : Nat := 3689310181511073808
def w572 : Nat := 15875430926332779600
def w573 : Nat := 12649678472152395660
def w574 : Nat := 5826620925090222300
def w575 : Nat := 8309268101867795280
def w576 : Nat := 15914683491453522000
def w577 : Nat := 12659491613432581260
def w578 : Nat := 5787368359969479900
def w579 : Nat := 8319081243147980880
def w580 : Nat := 18397292786619535440
def w581 : Nat := 12659529495044140800
def w582 : Nat := 5787406241581039440
def w583 : Nat := 5836471947981967440
def w584 : Nat := 5787406993200271440
def w585 : Nat := 4551519824092217130
def w586 : Nat := 17555862178641408930
def w587 : Nat := 18446518824149660450
def w588 : Nat := 56221121917730
def w589 : Nat := 3684788551609941930
def w590 : Nat := 18422762114489437320
def w591 : Nat := 14738310889611001770
def w592 : Nat := 1083959766197927850
def w593 : Nat := 18422801799987261600
def w594 : Nat := 17339139675023015850
def w595 : Nat := 14757451480089559022
def w596 : Nat := 18422537230001831850
def w597 : Nat := 18446706471270866380
def w598 : Nat := 243868243123660
def w599 : Nat := 3689311212303225088
def w600 : Nat := 15402545749803718080
def w601 : Nat := 6704836252929907980
def w602 : Nat := 15982242639840564480
def w603 : Nat := 12321717518132545740
def w604 : Nat := 6125139362893061580
def w605 : Nat := 8589302374813881600
def w606 : Nat := 17721757996317431040
def w607 : Nat := 12321744061030441200
def w608 : Nat := 6125165905790957040
def w609 : Nat := 6849787018337015040
def w610 : Nat := 6125176965331703040
def w611 : Nat := 18446720893771049706
def w612 : Nat := 4557407708860328490
def w613 : Nat := 18446654665375329966
def w614 : Nat := 17578572591318409890
def w615 : Nat := 18432294880304474760
def w616 : Nat := 93750546158916
def w617 : Nat := 18446650542206724846
def w618 : Nat := 18389228770771053090
def w619 : Nat := 18446668941846625194
def w620 : Nat := 14771675569963632810
def w621 : Nat := 18442428082547632800
def w622 : Nat := 93802085766480
def w623 : Nat := 18446650593746332410
def w624 : Nat := 18379095568527895050
def w625 : Nat := 18446655747707088810
def w626 : Nat := 17365775344212091050
def w627 : Nat := 17216979899601702092
def w628 : Nat := 4919056696431398092
def w629 : Nat := 18085048728383713520
def w630 : Nat := 5787125525213409520
def w631 : Nat := 18422818700672433920
def w632 : Nat := 6124895497502129920
def w633 : Nat := 15408433634571829440
def w634 : Nat := 6076481798644432896
def w635 : Nat := 6727546665606908940
def w636 : Nat := 12288352837779914700
def w637 : Nat := 6187102340690804940
def w638 : Nat := 8598835140628919040
def w639 : Nat := 12295108391841366000
def w640 : Nat := 6193857894752256240
def w641 : Nat := 6869413300897386240
def w642 : Nat := 258290743306986
def w643 : Nat := 6148891511298015296
def w644 : Nat := 13816949832134142634
def w645 : Nat := 13889382721492353024
def w646 : Nat := 18428941610357145792
def w647 : Nat := 4557430618215890688
def w648 : Nat := 13889382454143287232
def w649 : Nat := 13907046108447621312
def w650 : Nat := 13889382724726210752
def w651 : Nat := 12369980804383309824
def w652 : Nat := 278159261958144
def w653 : Nat := 192062347587246
def w654 : Nat := 6148825282902295556
def w655 : Nat := 18157293974023023274
def w656 : Nat := 868350298857406464
def w657 : Nat := 18378077429350272012
def w658 : Nat := 17578660955975578368
def w659 : Nat := 868349255382531852
def w660 : Nat := 936480493413534732
def w661 : Nat := 868350299059522572
def w662 : Nat := 6129492621486216464
def w663 : Nat := 18388197282835070976
def w664 : Nat := 280581623578416
def w665 : Nat := 17269879238550024106
def w666 : Nat := 3530540633703776256
def w667 : Nat := 16186184042337591456
def w668 : Nat := 18373277983784500986
def w669 : Nat := 1011636502646099466
def w670 : Nat := 1175457438800810064
def w671 : Nat := 17197558131071778816
def w672 : Nat := 14700030654419042304
def w673 : Nat := 18226291996584102912
def w674 : Nat := 3746767223218188528
def w675 : Nat := 14700027294882266352
def w676 : Nat := 14920368394347727872
def w677 : Nat := 14700030657841646592
def w678 : Nat := 18446556353573901636
def w679 : Nat := 1084522862180368332
def w680 : Nat := 18432372086636605632
def w681 : Nat := 18432123923426184972
def w682 : Nat := 17348147020308742092
def w683 : Nat := 18441865175543753386
def w684 : Nat := 12297923133019193326
def w685 : Nat := 18432107379212222412
def w686 : Nat := 187939178982126
def w687 : Nat := 6148821159733690436
def w688 : Nat := 18427509951728167594
def w689 : Nat := 57702365930717184
def w690 : Nat := 17364755143450165452
def w691 : Nat := 18389305796714557488
def w692 : Nat := 57685860384829692
def w693 : Nat := 1139130107186577612
def w694 : Nat := 57702365944086732
def w695 : Nat := 206338818882474
def w696 : Nat := 6148839559373590784
def w697 : Nat := 17221671151218961066
def w698 : Nat := 17577605424812667648
def w699 : Nat := 14771737443262513392
def w700 : Nat := 3675205508907725808
def w701 : Nat := 4543906625191097088
def w702 : Nat := 3675218767471719168
def w703 : Nat := 13527687379282471594
def w704 : Nat := 17578675245281243376
def w705 : Nat := 13889101254852931824
def w706 : Nat := 18389323178443865856
def w707 : Nat := 14699749188015554304
def w708 : Nat := 18216198479838769152
def w709 : Nat := 3688729501932519408
def w710 : Nat := 14770681912099602672
def w711 : Nat := 14973359357260730112
def w712 : Nat := 3689557434188427504
def w713 : Nat := 14757434996005073136
def w714 : Nat := 3689572896070696704
def w715 : Nat := 14757450457887342336
def w716 : Nat := 1152654100211371212
def w717 : Nat := 18442465603381939392
def w718 : Nat := 56281251459888
def w719 : Nat := 18446687985731620092
def w720 : Nat := 18379132960513182732
def w721 : Nat := 18446691078108073932
def w722 : Nat := 17365810674613076172
def w723 : Nat := 1085311212017667276
def w724 : Nat := 17361601744100969676
def w725 : Nat := 18374963560880077824
def w726 : Nat := 71777201409687804
def w727 : Nat := 12297847043378559674
def w728 : Nat := 72001295623376076
def w729 : Nat := 18374911660495260876
def w730 : Nat := 11574498297714368736
def w731 : Nat := 18085047624745549566
def w732 : Nat := 723406143607148046
def w733 : Nat := 5787143183424032784
def w734 : Nat := 12250052673067347456
def w735 : Nat := 18422818627669131246
def w736 : Nat := 47851768254169326
def w737 : Nat := 6124914186347614464
def w738 : Nat := 17294100526232829132
def w739 : Nat := 18442296759627559728
def w740 : Nat := 67779377130163452
def w741 : Nat := 1081092385900908492
def w742 : Nat := 17216979899029039786
def w743 : Nat := 18229726866412990704
def w744 : Nat := 3472275316744974576
def w745 : Nat := 18432388849880596224
def w746 : Nat := 3674937300212580096
def w747 : Nat := 17524614461899665408
def w748 : Nat := 14754073788958179312
def w749 : Nat := 3743336746938728688
def w750 : Nat := 4554000141936430848
def w751 : Nat := 14450019894223751304
def w752 : Nat := 307375364743889988
def w753 : Nat := 18062249259728240640
def w754 : Nat := 230528005979701248
def w755 : Nat := 3689345297163694080
def w756 : Nat := 14987923264947342540
def w757 : Nat := 17294104043811041280
def w758 : Nat := 15986896717943201244
def w759 : Nat := 18446556405113509200
def w760 : Nat := 13527330841448594362
def w761 : Nat := 18446518884279202608
def w762 : Nat := 18445242875265067690
def w763 : Nat := 18445843354642861260
def w764 : Nat := 12297923184558800890
def w765 : Nat := 14757451540219101180
def w766 : Nat := 18442240478376165360
def w767 : Nat := 187990718589690
def w768 : Nat := 4923635421337109588
def w769 : Nat := 225382703877372
def w770 : Nat := 6148821211273298000
def w771 : Nat := 18424132252006853290
def w772 : Nat := 67835465108029680
def w773 : Nat := 193144679346090
def w774 : Nat := 4991190446555546948
def w775 : Nat := 228475080331212
def w776 : Nat := 6148826365234054400
def w777 : Nat := 3689295819140432640
def w778 : Nat := 18086362279875422890
def w779 : Nat := 1081145381502324480
def w780 : Nat := 3616990980998308386
def w781 : Nat := 6076556857492915268
def w782 : Nat := 12659618551106808490
def w783 : Nat := 14974468760147905740
def w784 : Nat := 13889101254246583500
def w785 : Nat := 18379190079282282240
def w786 : Nat := 17293822573380960000
def w787 : Nat := 1085350949055099120
def w788 : Nat := 1085366410937368320
def w789 : Nat := 15987177093408349404
def w790 : Nat := 13527611216913742522
def w791 : Nat := 72041032660807920
def w792 : Nat := 18374951397532692720
def w793 : Nat := 9838334149600528584
def w794 : Nat := 4919061109367112708
def w795 : Nat := 12250065867206883840
def w796 : Nat := 18422818679208738810
def w797 : Nat := 47851819793776890
def w798 : Nat := 6124900992208078080
def w799 : Nat := 4919149413894739028
def w800 : Nat := 14700026264090115072
def w801 : Nat := 57421977594102012
def w802 : Nat := 4991470822020695108
def w803 : Nat := 18085048727204702890
def w804 : Nat := 18229726865806642380
def w805 : Nat := 868068831611636940
def w806 : Nat := 18442521949042179840
def w807 : Nat := 1080863914847174400
def w808 : Nat := 6144110851919201348
def w809 : Nat := 12321848579054021290
def w810 : Nat := 14771806776916233420
def w811 : Nat := 14699749187173272780
def w812 : Nat := 17365880162887987440
def w813 : Nat := 17293822573145026800
def w814 : Nat := 13527612247705893802
def w815 : Nat := 2459584568192283426
def w816 : Nat := 4919150444686890308
def w817 : Nat := 2464350951099802146
def w818 : Nat := 4923916827594409028
def w819 : Nat := 18422818699257490090
def w820 : Nat := 18432388849038314700
def w821 : Nat := 57420898684947660
def w822 : Nat := 18442521948806246640
def w823 : Nat := 67553998452879600
def w824 : Nat := 2459584641206723106
def w825 : Nat := 14757448241684204748
def w826 : Nat := 3472331607647465520
def w827 : Nat := 14757398570387426508
def w828 : Nat := 18229670572478758140
def w829 : Nat := 14757395478010973388
def w830 : Nat := 4557361348983324672
def w831 : Nat := 17578393774649966592

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w2,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 255020220199601034
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,128,256,512]
def s2_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_3 : List (List Nat) := [[w171,w0,w4,w3],[w2,w0,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 4 [12816]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 4363454845517962
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,7,15,16,19],[0,5,6,9,11,13,14,20,23,24,27,31])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,128,32768,65536,524288]
def s3_QM : List Nat := [1,32,64,512,2048,8192,16384,1048576,8388608,16777216,134217728,2147483648]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 4095 5 12 4096 281543712968705 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [2016]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 1029873028278442
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,11,13,16],[0,9,10,12,18,20,24,27,29])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,2048,8192,65536]
def s4_QM : List Nat := [1,512,1024,4096,262144,1048576,16777216,134217728,536870912]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 511 4 9 512 134480385 68719476735 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2272]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 776882790012029640
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,64,128,512,2048]
def s5_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3]]
def s5_d_3 : List (List Nat) := [[w24,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 3035511086827720
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,6,11,14,17,19],[1,2,4,9,10,16,21,22,25,27])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,2048,16384,131072,524288]
def s6_QM : List Nat := [2,4,16,512,1024,65536,2097152,4194304,33554432,134217728]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2016]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 17883187262752938
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,18,22),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,5,11,16,18,19,20],[0,4,9,10,22,23,26,27,28])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,32,2048,65536,262144,524288,1048576]
def s7_QM : List Nat := [1,16,512,1024,4194304,8388608,67108864,134217728,268435456]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1504]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 9849522676848167088
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,2048,32768]
def s8_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,0,1,3]]
def s8_d_3 : List (List Nat) := [[w383,w0,w4,w3],[w45,w2,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 646839366466537722
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,2048]
def s9_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 182961526633267850
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,128,512]
def s10_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 264027556895392682
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256,512]
def s11_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 264251719828557706
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,5,[3,4,2,1],true) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,4,3,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,5,[3,4,2,1],true),(17361641481138401520,5,[0,1,3,4],false),(3689348814741910323,4,[0,4,3,2],false),(868082074056920076,3,[0,3,4],false),(6148914691236517205,4,[3,1,2,4],false),(6124988953138320640,3,[4,2,1],true),(18446462603027742720,4,[0,1,2,3],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(0,[(2,2,3)]),(2,[]),(3,[]),(4,[]),(0,[(0,0,1)]),(5,[]),(6,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,7,8,10,14,21,24,25],[0,5,6,12,16,20,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,128,256,1024,16384,2097152,16777216,33554432]
def s12_QM : List Nat := [1,32,64,4096,65536,1048576,67108864,134217728,268435456,536870912]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,4,5,10,9,8,1,3,6,7,11,12]]
def s12_d_4 : List (List Nat) := [[w171,w8,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w171,w0,w4,w3,w1],[w8,w2,w0,w3,w1],[w2,w0,w4,w28,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 15 [761163528564459264]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 3 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 3) (nx := s12_x_5) (decHints s12_P 22 [3630476542127131104,111401618190930]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 623758066183571624
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048]
def s13_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9870352142957185274
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s14_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 38473612671889292
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,4,[1,0,3,4],false),(14757395258967641292,4,[4,3,2,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,7,8,13,19],[0,5,6,12,17,18,24,27,29])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,128,256,8192,524288]
def s15_QM : List Nat := [1,32,64,4096,131072,262144,16777216,134217728,536870912]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 511 5 9 512 68853957121 35184372088831 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_4 : List (List Nat) := [[w24,w2,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 6 [1061392]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 12465028069888666876
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s16_QM : List Nat := [1,2,256,512,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 17220338886723170042
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s17_QM : List Nat := [1,4,256,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 12 4 16 18764998447377 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12948046500200494
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32]
def s18_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 211109453807616750
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,512]
def s19_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12163282290579646668
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12298392341016521388
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w2,w0,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12153156887997099980
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(67555025218437360,3,[0,1,4],false),(281470681808895,4,[0,1,3,2],false),(12297829382473034410,4,[1,2,3,4],false),(6148914691236517205,4,[1,3,2,4],false),(93823560602965,3,[1,3,2],false),(18374966859414961920,4,[4,2,1,0],true),(2459565876494606882,3,[2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(1085102592571150095,4,[1,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(3674993371882992384,3,[4,2,0],true),(264913582878960,3,[0,1,3],false),(3689348814741910323,5,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(12,[(2,2,3)]),(12,[(0,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,8,9,10,13,15,19,21,23,27,29],[0,1,4,5,12,14,17,18,20,22,24,25,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,256,512,1024,8192,32768,524288,2097152,8388608,134217728,536870912]
def s22_QM : List Nat := [1,2,16,32,4096,16384,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 15 15 16383 14 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,8,7,2,12,5,9,1,4,0,11,10,6,13,24,16],[17,18,20,21,15,19,32,33,23,28,34,35,22,27,29,31],[41,85,86,25,26,30,36,37,38,39,40,42,48,43,44,45],[46,47,49,50,51,52,53,54,56,57,65,74,78,80,99,14],[55,58,59,60,61,62,63,64,66,67,68,69,70,71,72,73],[75,76,77,79,81,82,83,84,87,88,89,90,91,92,93,94],[95,96,97,98]]
def s22_d_3 : List (List Nat) := [[w2,w51,w215,w1],[w2,w172,w26,w16],[w71,w0,w4,w216],[w71,w51,w4,w1],[w2,w51,w99,w1],[w2,w172,w58,w16],[w266,w2,w51,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 7 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w75,w20,w2,w0,w4],[w2,w0,w4,w151,w16],[w20,w2,w0,w215,w1],[w2,w51,w4,w17,w1],[w2,w79,w4,w1,w16],[w2,w0,w4,w25,w16],[w8,w2,w0,w26,w16],[w2,w0,w4,w15,w58],[w2,w4,w18,w1,w16],[w2,w0,w4,w58,w16],[w384,w0,w4,w3,w58],[w217,w0,w4,w3,w58],[w218,w0,w4,w26,w16],[w71,w0,w4,w26,w16],[w2,w0,w99,w26,w16],[w2,w0,w4,w216,w16],[w46,w71,w0,w4,w16],[w46,w2,w0,w99,w16],[w20,w71,w0,w4,w1],[w20,w2,w0,w99,w1],[w2,w51,w4,w1,w16],[w2,w219,w4,w1,w16],[w71,w219,w4,w1,w16],[w2,w4,w172,w1,w16],[w2,w99,w172,w1,w16],[w2,w0,w99,w58,w16],[w2,w93,w51,w4,w1],[w20,w266,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 7) (nx := s22_x_3) (decHints s22_P 18 [13165632887449033627,10055297408301708986]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 28 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w75,w2,w0,w4,w3,w1],[w2,w0,w12,w4,w1,w16],[w20,w2,w0,w12,w4,w1],[w173,w2,w4,w3,w15,w1],[w2,w0,w385,w4,w3,w1],[w52,w267,w2,w0,w3,w1],[w2,w0,w386,w4,w3,w1],[w2,w0,w4,w3,w1,w151],[w37,w2,w0,w4,w1,w16],[w20,w37,w2,w0,w4,w1],[w2,w0,w387,w4,w3,w1],[w2,w0,w215,w3,w1],[w388,w2,w0,w3,w1],[w20,w2,w0,w4,w17,w1],[w124,w2,w0,w4,w3,w1],[w2,w79,w4,w3,w1],[w2,w0,w4,w3,w1,w152],[w29,w268,w0,w4,w3,w1],[w29,w2,w0,w4,w1,w16],[w2,w0,w389,w4,w3,w1],[w2,w0,w4,w390,w1],[w391,w2,w0,w4,w1],[w2,w0,w392,w4,w3,w1],[w2,w0,w393,w3,w1],[w2,w0,w394,w3,w1],[w2,w94,w4,w3,w1],[w2,w0,w174,w3,w1],[w134,w2,w0,w3,w1],[w2,w0,w4,w175,w1],[w176,w2,w0,w4,w1],[w269,w0,w4,w3,w1],[w59,w0,w4,w3,w1],[w2,w0,w4,w3,w1,w25],[w52,w8,w2,w0,w3,w1],[w8,w2,w0,w3,w1,w26],[w8,w2,w0,w4,w1,w16],[w20,w8,w2,w0,w4,w1],[w22,w2,w4,w3,w15,w1],[w2,w0,w32,w4,w15,w1],[w20,w2,w0,w4,w15,w1],[w72,w2,w0,w4,w3,w1],[w2,w0,w4,w1,w13,w16],[w20,w2,w0,w4,w1,w13],[w2,w0,w4,w41,w1],[w2,w38,w0,w4,w1],[w2,w0,w4,w18,w3,w1],[w2,w4,w18,w3,w1],[w2,w0,w4,w3,w1,w58],[w2,w0,w4,w3,w58],[w153,w2,w0,w4,w3],[w2,w0,w32,w4,w1,w16],[w2,w0,w125,w4,w3,w1],[w2,w0,w4,w88,w3,w1],[w2,w4,w88,w3,w1],[w2,w0,w4,w395,w1],[w396,w2,w0,w4,w1],[w397,w0,w4,w3,w1],[w126,w0,w4,w3,w1],[w89,w2,w0,w4,w3,w1],[w2,w0,w4,w26,w16],[w2,w0,w90,w4,w3,w1],[w2,w0,w4,w398,w1],[w2,w0,w399,w4,w1],[w46,w2,w0,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 28) (nx := s22_x_4) (decHints s22_P 181 [6373918041452427163,12345094140601939227,2184246621180682546,8315747762616554018,7604496196717327646,13221314081230325894,5918326198460257320,10128967450712092082,2820301274633476508,8581504741160979419,9346714736485798225,8614153202999789990,8225013440421542204,171200760818809]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w2,w0,w4,w3,w82,w1],[w20,w2,w0,w4,w1],[w218,w0,w4,w3,w1],[w71,w0,w4,w3,w1],[w2,w0,w99,w3,w1],[w270,w2,w0,w3,w1],[w20,w2,w0,w4,w1,w16],[w20,w2,w0,w4,w16],[w218,w0,w4,w1,w16],[w71,w2,w0,w4,w1,w16],[w71,w0,w4,w1,w16],[w2,w0,w99,w4,w1,w16],[w2,w0,w99,w1,w16],[w270,w2,w0,w1,w16],[w2,w0,w51,w4,w3,w1],[w2,w51,w4,w3,w1],[w20,w2,w93,w0,w4,w1],[w20,w2,w0,w51,w4,w1],[w20,w2,w51,w4,w1],[w20,w2,w400,w4,w1],[w2,w0,w4,w1,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 28) (nx := s22_x_4) (decHints s22_P 125 [13050114382866960930,10765568288362287388,5920301254616550156,9276225034000291886,13066295677260663756,6173225382511893596,6896607244447976428,12837143687118281369,2720940591916566818,13333789269864030898,9216431442]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 85 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := [[w2,w0,w12,w4,w3,w1],[w173,w2,w0,w4,w3,w1],[w267,w2,w0,w4,w3,w1],[w2,w0,w4,w14,w3,w1],[w401,w2,w0,w4,w3,w1],[w37,w2,w0,w4,w3,w1],[w402,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w17,w1],[w171,w2,w0,w4,w3,w1],[w29,w2,w0,w4,w3,w1],[w268,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w1,w10],[w403,w2,w0,w4,w3,w1],[w9,w2,w0,w4,w3,w1],[w2,w0,w4,w7,w3,w1],[w8,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w15,w1],[w33,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w1,w13],[w22,w2,w0,w4,w3,w1],[w2,w0,w32,w4,w3,w1],[w2,w0,w4,w3,w66,w1],[w45,w2,w0,w4,w3,w1],[w52,w2,w0,w4,w3,w1],[w2,w0,w49,w4,w3,w1],[w2,w0,w4,w3,w1,w26],[w34,w2,w0,w4,w3,w1],[w46,w2,w0,w4,w3,w1],[w2,w0,w4,w28,w3,w1],[w2,w0,w4,w3,w1,w16],[w2,w0,w4,w1,w16],[w20,w2,w0,w4,w3,w1],[w20,w2,w0,w4,w1],[w30,w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 85) (nx := s22_x_5) (decHints s22_P 999 [8310024645807849540,1180013764704680371,5094767752178049104,361136839135889480,1729383373853886466,4735028339755456635,4194880068528380739,145525878820176026,4843771373337708296,13200546539283432219,13670695477519069233,9236900841322725379,3688483453134708848,3905637036585075125,12970423841564459052,1979133832070144,3765918317022492754,13483830556104851766,6935819678493909427,11542932690588467216,12912672285127019440,3641269361290985905,992481046186549331,9831358193250397200,14281833833385636915,4405420751764394805,7455457876794423296,1460394859013431323,7305584516595861780,5855876897444620903,15079199518661988641,3466459671929100241,1566598745483528496,3482706756622370326,13195742913698546179,1982745679227003937,1591819188718022683,8084810451083255254,1091936058546939412,537132615857189959,4704307881775272707,18018639742730228113,18271403999887823280,7377213996916736770,1203590506893251857,2382698146566639892,1253767409530253461,7647500421153126054,17361905377472426026,1293114743114830868,2260921873543045473,2253567648832303154,7104710963418765076,5841522364360167766,3677935793436975393,7377447175491755840,8750882656806334962,1317337263679959311,6350764121611445782,13411529490131389621,11121073079709644112,2822665521062868249,9275246454913727596,2257941653300435850,854972342140137982,1115204933360373943,17780826665890284273,4824251457562770464,10282371205598102562,14322047806090235170,8283860414063650599,1115886184460120754,8684975868196969347,8833655358097299755,17677022249845261104,491009942064]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 34 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 34) (nx := s22_x_6) (decHints s22_P 42 [10050815470988474804,14189484101840132892,18108046918155545667,962922514597329932,32355553983789]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 2791728743050
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s23_B s17_B s17_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,7,9],[0,5,6,11,13,15,17,23])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,128,512]
def s23_QM : List Nat := [1,32,64,2048,8192,32768,131072,8388608]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 3 8 256 65793 16777215 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12144141846129977514
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,5,11,13,19,29],[0,2,9,10,17,21])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [2,32,2048,8192,524288,536870912]
def s24_QM : List Nat := [1,4,512,1024,131072,2097152]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 63 6 6 64 1090785345 68719476735 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_4 : List (List Nat) := [[w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 91758424362385408
def s25_R : List Nat := [0,1,2,3,4,5]
def s25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,20,22),(2,16,20),(3,18,26),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,6,[5,3,2,0,4],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (18374966859414961920,6,[5,1,2,0,4],false) := mkSlice (w := 8) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,6,[1,5,3,0,4],false) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (1085102592571150095,6,[5,1,3,0,4],false) := mkSlice (w := 0) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (6148914691236517205,7,[5,1,2,4,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (71777214294589695,6,[1,5,2,4,0],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (18446744069414584320,8,[4,0,3,2,1],true) := mkSlice (w := 32) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (4294967295,5,[4,1,2,3,0],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (281470681808895,5,[5,1,3,2,0],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,6,[5,3,2,0,4],false),(18374966859414961920,6,[5,1,2,0,4],false),(17361641481138401520,6,[1,5,3,0,4],false),(1085102592571150095,6,[5,1,3,0,4],false),(6148914691236517205,7,[5,1,2,4,3],false),(71777214294589695,6,[1,5,2,4,0],false),(18446744069414584320,8,[4,0,3,2,1],true),(4294967295,5,[4,1,2,3,0],false),(281470681808895,5,[5,1,3,2,0],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,2,3)]),(1,[(1,1,2),(3,5,3)]),(2,[(1,0,2),(1,2,3)]),(3,[]),(4,[(1,1,2),(0,5,4)]),(1,[(1,2,3),(1,1,2)]),(4,[(1,2,3),(0,5,4)]),(2,[(2,1,4),(3,3,4)]),(5,[(1,2,4),(2,5,0)]),(2,[]),(2,[(1,0,2)]),(1,[(1,1,2)]),(1,[(1,1,2),(1,0,4)]),(5,[]),(5,[(1,0,2)]),(4,[(3,1,2)]),(6,[(1,3,4)]),(5,[(3,0,2),(1,5,4)]),(6,[(2,3,4)]),(6,[(3,0,4),(1,5,1)]),(6,[(3,0,3),(1,5,1)]),(2,[(2,0,3)]),(3,[(0,1,2)]),(1,[(2,0,4),(1,1,2)]),(2,[(2,1,4)]),(3,[(0,1,2),(1,5,3)]),(1,[(1,1,2),(1,5,3)]),(5,[(3,0,2)]),(6,[(0,0,4),(3,5,3)]),(3,[(1,2,3)]),(3,[(2,1,2)]),(3,[(3,2,4)]),(3,[(0,2,4)]),(3,[(2,0,4)]),(6,[(2,0,4),(3,5,2)]),(5,[(2,1,3)]),(5,[(1,1,3)]),(1,[(1,1,3),(1,1,2)]),(0,[]),(2,[(1,2,3)]),(4,[]),(0,[(2,0,4)]),(4,[(2,0,3)]),(4,[(2,1,3)]),(4,[(1,1,3)]),(4,[(1,0,3)]),(6,[(1,1,4),(0,0,1)]),(7,[(2,0,4)]),(6,[]),(4,[(1,1,2)]),(4,[(3,1,2),(3,1,3)]),(1,[(3,1,2)]),(8,[]),(1,[(1,1,3)]),(4,[(0,1,3),(3,5,0)]),(1,[(1,2,3)]),(1,[]),(7,[]),(6,[(1,1,4),(1,0,4)]),(6,[(1,1,4),(3,0,4)]),(1,[(2,0,4)]),(6,[(3,1,4),(1,5,3)]),(4,[(2,0,3),(1,1,2)]),(6,[(3,1,4),(3,5,3)]),(4,[(2,0,3),(3,1,2)]),(4,[(3,1,3),(3,5,0)]),(2,[(3,3,4)]),(6,[(3,1,4),(3,0,4)]),(5,[(1,2,4)]),(0,[(1,2,3)]),(4,[(2,2,4)]),(4,[(3,2,4)]),(4,[(1,2,3)]),(6,[(1,1,3),(0,0,1)]),(4,[(2,1,3),(3,5,2)]),(2,[(2,0,2)]),(0,[(2,1,4)]),(4,[(0,2,4),(1,5,1)]),(4,[(0,2,3),(3,5,0)]),(6,[(1,1,3),(1,0,3)]),(4,[(3,2,3),(3,5,0)]),(4,[(2,1,3),(1,5,2)]),(5,[(2,2,4)]),(6,[(3,1,3),(3,0,3)]),(4,[(3,1,2),(3,1,4)]),(4,[(2,1,3),(3,5,4)]),(0,[(0,1,2)]),(4,[(3,3,4),(1,5,1)]),(4,[(0,3,4),(3,5,0)]),(6,[(1,1,2),(2,5,0)]),(6,[(1,1,2),(1,0,2)]),(6,[(1,1,2),(0,5,0)]),(4,[(2,3,4),(3,5,0)]),(4,[(2,1,3),(1,5,4)]),(4,[(1,2,3),(2,5,4)]),(0,[(3,1,2)]),(0,[(1,1,4)]),(3,[(2,2,3)]),(6,[(3,1,2),(3,0,2)]),(6,[(1,0,1),(0,0,1)]),(6,[(1,0,1)]),(6,[(2,3,4),(1,0,1)]),(6,[(1,3,4),(2,0,1)]),(6,[(1,3,4),(1,0,1)]),(6,[(2,3,4),(2,0,1)]),(6,[(1,0,1),(1,5,4)]),(6,[(3,0,4),(2,5,1)]),(6,[(1,0,1),(1,5,3)]),(6,[(1,0,1),(3,5,3)]),(6,[(1,0,1),(1,5,2)]),(6,[(1,0,1),(3,5,2)]),(4,[(3,3,4),(1,0,3)]),(6,[(2,0,1)]),(6,[(1,3,4),(2,3,4)]),(6,[(1,3,4),(0,5,2)]),(6,[(1,3,4),(2,5,2)]),(6,[(1,3,4),(2,5,0)]),(6,[(1,3,4),(1,2,4)]),(6,[(3,2,4),(1,3,4)]),(6,[(1,3,4),(0,5,0)]),(6,[(1,3,4),(0,0,1)]),(4,[(1,1,2),(1,0,3)]),(6,[(2,3,4),(1,5,1)]),(6,[(2,3,4),(0,0,1)]),(4,[(3,1,2),(1,0,3)]),(6,[(0,2,4),(1,5,1)]),(6,[(0,2,4),(1,5,3)]),(6,[(0,2,4),(3,5,3)]),(6,[(1,2,4),(2,5,0)]),(6,[(3,2,4),(1,5,3)]),(6,[(3,2,4),(3,5,3)]),(6,[(3,0,4),(1,5,3)]),(6,[(3,0,4),(3,5,3)]),(6,[(3,0,4),(1,5,2)]),(6,[(3,0,4),(3,5,2)]),(6,[(0,2,3),(1,5,1)]),(6,[(0,2,3),(1,5,4)]),(6,[(0,2,3),(3,5,4)]),(6,[(1,0,3),(0,5,2)]),(6,[(1,0,3),(2,5,2)]),(6,[(2,0,1),(3,0,1)]),(6,[(3,0,2),(0,0,1)]),(6,[(0,0,2),(0,0,1)]),(4,[(1,1,2),(1,1,4)]),(4,[(2,1,4),(1,1,2)]),(2,[(1,1,4)]),(6,[(1,3,4),(1,0,3)]),(0,[(1,0,4)]),(2,[(3,2,3)]),(4,[(1,1,2),(2,5,4)]),(6,[(1,3,4),(2,0,2)]),(6,[(1,3,4),(0,0,2)]),(6,[(1,3,4),(3,0,1)]),(6,[(1,3,4),(3,0,4)]),(6,[(1,3,4),(1,5,0)]),(6,[(1,3,4),(1,0,2)]),(6,[(1,3,4),(3,0,2)]),(6,[(2,0,4),(0,5,3)]),(4,[(3,1,3),(1,5,4)]),(4,[(3,1,3),(3,5,4)]),(3,[(1,0,4)]),(6,[(2,3,4),(3,0,3)]),(6,[(2,3,4),(3,5,1)]),(0,[(3,2,3)]),(6,[(2,3,4),(0,5,0)]),(6,[(2,3,4),(2,0,2)]),(6,[(2,3,4),(0,0,2)]),(6,[(2,3,4),(2,5,0)]),(6,[(2,3,4),(3,0,1)]),(6,[(2,3,4),(3,0,4)]),(6,[(2,3,4),(1,0,2)]),(6,[(2,3,4),(3,0,2)]),(4,[(0,1,4)]),(6,[(0,0,4),(0,5,2)]),(6,[(0,2,4),(3,0,2)]),(1,[(1,0,4)]),(6,[(1,2,4),(0,5,0)]),(6,[(3,2,4),(1,0,2)]),(6,[(0,0,4),(1,5,3)]),(6,[(0,0,4),(3,0,4)]),(6,[(2,0,4),(1,0,4)]),(2,[(0,3,4)]),(4,[(1,2,4),(2,5,1)]),(4,[(1,2,3),(2,5,1)]),(6,[(3,0,4),(0,0,3)]),(6,[(2,0,4),(1,5,2)]),(6,[(2,0,4)]),(6,[(2,0,4),(3,0,4)]),(6,[(0,0,4),(1,0,4)]),(4,[(0,2,4)]),(6,[(0,2,3),(0,5,0)]),(6,[(0,0,3)]),(6,[(0,0,3),(3,0,3)]),(4,[(2,2,3)]),(6,[(2,0,3)]),(6,[(2,0,3),(1,0,3)]),(6,[(0,0,2)]),(6,[(0,0,2),(3,0,2)]),(6,[(2,0,2)]),(6,[(2,0,2),(1,0,2)]),(6,[(3,0,4)]),(6,[(1,1,4),(1,1,2)]),(6,[(1,1,4),(2,0,1)]),(6,[(1,1,4),(1,3,4)]),(6,[(2,3,4),(1,1,4)]),(4,[(0,1,3)]),(6,[(1,1,4)]),(4,[(3,1,4)]),(4,[(1,1,4)]),(6,[(1,1,4),(0,5,0)]),(4,[(3,1,3)]),(6,[(1,1,4),(2,5,0)]),(6,[(2,0,4),(2,5,1)]),(6,[(3,1,4)]),(6,[(3,1,4),(1,5,0)]),(6,[(3,1,4),(3,5,0)]),(6,[(3,1,4),(1,1,3)]),(6,[(3,1,4),(1,0,4)]),(6,[(1,1,3),(1,1,2)]),(6,[(1,1,3),(2,0,1)]),(6,[(1,1,3),(2,3,4)]),(6,[(1,1,3),(2,5,4)]),(6,[(1,1,3)]),(6,[(1,1,3),(0,2,3)]),(6,[(1,1,3),(3,0,3)]),(4,[(0,2,3)]),(6,[(1,1,3),(0,5,0)]),(6,[(1,1,3),(2,5,0)]),(6,[(3,1,3)]),(6,[(3,1,3),(1,5,4)]),(6,[(3,1,3),(1,5,0)]),(4,[(3,2,3)]),(6,[(3,1,3),(3,5,0)]),(6,[(1,3,4),(3,1,3)]),(6,[(3,1,3),(2,2,3)]),(6,[(3,1,3),(1,0,3)]),(6,[(1,3,4),(1,1,2)]),(1,[(2,1,2)]),(6,[(2,3,4),(1,1,2)]),(6,[(1,1,2),(2,2,4)]),(6,[(1,1,2),(2,5,4)]),(6,[(1,1,2)]),(6,[(1,1,2),(0,2,3)]),(6,[(1,1,2),(3,0,2)]),(4,[(3,3,4)]),(4,[(0,3,4)]),(6,[(3,1,2)]),(6,[(3,1,2),(1,5,4)]),(4,[(1,3,4)]),(6,[(3,1,2),(1,5,0)]),(4,[(2,3,4)]),(6,[(3,1,2),(3,5,0)]),(6,[(1,3,4),(3,1,2)]),(6,[(2,3,4),(3,1,2)]),(6,[(3,1,2),(1,2,4)]),(6,[(3,1,2),(3,2,3)]),(6,[(3,1,2),(1,0,2)]),(6,[(2,0,1),(1,0,1)]),(6,[(1,0,1),(2,5,4)]),(6,[(2,0,1),(1,5,4)]),(6,[(2,0,1),(3,5,4)]),(6,[(2,0,1),(1,5,3)]),(6,[(2,0,1),(3,5,3)]),(6,[(2,0,1),(1,5,2)]),(6,[(2,0,1),(3,5,2)]),(6,[(0,3,4)]),(6,[(3,3,4)]),(6,[(0,2,4)]),(6,[(1,2,4)]),(6,[(3,2,4)]),(6,[(2,2,4)]),(6,[(1,0,4)]),(6,[(0,2,3)]),(6,[(1,2,3)]),(6,[(3,2,3)]),(6,[(2,2,3)]),(6,[(1,0,3)]),(6,[(3,0,3)]),(6,[(1,0,2)]),(6,[(3,0,2)]),(6,[(0,0,1)]),(4,[(0,1,2)]),(6,[(0,3,4),(1,5,1)]),(6,[(0,3,4),(1,5,0)]),(6,[(1,3,4),(2,5,1)]),(4,[(3,1,2),(1,1,2)]),(6,[(1,3,4),(0,2,3)]),(6,[(1,3,4),(3,2,3)]),(6,[(1,3,4),(0,0,3)]),(6,[(1,3,4),(3,0,3)]),(6,[(1,3,4),(2,2,4)]),(6,[(1,3,4),(1,0,4)]),(6,[(1,3,4),(2,0,4)]),(4,[(2,1,2)]),(6,[(3,3,4),(1,5,1)]),(6,[(3,3,4),(1,5,0)]),(6,[(3,3,4),(1,2,4)]),(6,[(2,3,4),(1,5,0)]),(6,[(2,3,4),(3,5,0)]),(6,[(2,3,4),(1,2,3)]),(6,[(2,3,4),(2,2,3)]),(6,[(2,3,4),(1,0,3)]),(6,[(2,3,4),(2,0,3)]),(6,[(2,3,4),(1,5,2)]),(6,[(2,3,4),(3,5,2)]),(6,[(2,3,4),(1,2,4)]),(6,[(2,3,4),(2,2,4)]),(6,[(2,3,4),(1,0,4)]),(6,[(2,3,4),(2,0,4)]),(4,[(0,1,4),(1,5,2)]),(4,[(0,1,4),(3,5,2)]),(6,[(0,2,4),(1,5,0)]),(6,[(0,2,4),(3,5,0)]),(6,[(0,2,4),(3,2,3)]),(6,[(0,2,4),(1,0,2)]),(6,[(1,2,4),(2,5,1)]),(6,[(0,0,2),(1,2,4)]),(4,[(2,1,4)]),(6,[(3,2,4),(1,5,1)]),(4,[(2,1,4),(1,5,2)]),(4,[(2,1,4),(3,5,2)]),(6,[(3,2,4),(1,5,0)]),(6,[(3,2,4),(3,5,0)]),(6,[(3,2,4),(0,2,3)]),(6,[(3,2,4),(3,0,2)]),(6,[(2,2,4),(1,5,1)]),(6,[(2,2,4),(1,5,0)]),(6,[(2,0,2),(2,2,4)]),(6,[(0,0,4),(1,5,1)]),(4,[(0,1,3),(1,5,2)]),(4,[(0,1,3),(3,5,2)]),(6,[(0,0,4)]),(6,[(3,0,3),(0,0,4)]),(6,[(3,0,2),(0,0,4)]),(6,[(1,0,4),(2,5,1)]),(4,[(1,2,4)]),(6,[(3,0,4),(3,0,3)]),(6,[(3,0,4),(0,0,2)]),(6,[(3,0,4),(3,0,2)]),(6,[(2,0,4),(1,5,1)]),(6,[(2,0,4),(1,5,3)]),(6,[(2,0,4),(3,5,3)]),(4,[(0,2,4),(3,5,1)]),(6,[(0,2,3),(1,5,0)]),(6,[(0,2,3),(3,5,0)]),(6,[(2,0,2),(0,2,3)]),(6,[(1,2,3),(2,5,1)]),(6,[(1,2,3),(2,5,4)]),(6,[(1,2,3),(2,5,0)]),(6,[(3,2,3),(1,5,1)]),(6,[(3,2,3),(1,5,4)]),(6,[(3,2,3),(1,5,0)]),(6,[(0,0,2),(3,2,3)]),(6,[(2,2,3),(1,5,1)]),(6,[(2,2,3),(1,5,4)]),(6,[(2,2,3),(1,5,0)]),(6,[(0,0,3),(1,5,1)]),(6,[(0,0,3),(1,5,4)]),(6,[(0,0,3),(1,0,3)]),(6,[(1,0,3),(2,5,1)]),(6,[(1,0,3),(2,5,4)]),(6,[(3,0,3),(1,5,4)]),(6,[(2,0,3),(3,0,3)]),(6,[(2,0,3),(1,5,1)]),(6,[(2,0,3),(1,5,4)]),(6,[(0,0,2),(1,5,1)]),(6,[(0,0,2),(1,5,4)]),(6,[(0,0,2),(1,0,2)]),(6,[(1,0,2),(2,5,1)]),(6,[(1,0,2),(2,5,4)]),(6,[(3,0,2),(1,5,1)]),(6,[(3,0,2),(1,5,4)]),(6,[(2,0,2),(3,0,2)]),(6,[(2,0,2),(1,5,1)]),(6,[(2,0,2),(1,5,4)]),(6,[(3,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[16,18,22,24,32,34,35,38,39,40,42,43,44,45,46,48,50,54,56],[0,2,4,6,7,8,9,11,12,13,14,17,19,20,21,23,25,26,28,30,33,36,37,41,49,51,52,55,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [65536,262144,4194304,16777216,4294967296,17179869184,34359738368,274877906944,549755813888,1099511627776,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,281474976710656,1125899906842624,18014398509481984,72057594037927936]
def s25_QM : List Nat := [1,4,16,64,128,256,512,2048,4096,8192,16384,131072,524288,1048576,2097152,8388608,33554432,67108864,268435456,1073741824,8589934592,68719476736,137438953472,2199023255552,562949953421312,2251799813685248,4503599627370496,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 376 376 34359738367 19 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,31]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[38,3,9,56,13,52,40,48,57,11,42,14,41,33,15,24],[18,16,35,49,27,51,60,66,44,122,69,100,21,112,39,186],[76,271,95,114,115,7,206,96,200,75,10,53,277,279,19,20],[43,64,68,193,276,278,4,55,86,117,189,194,198,23,32,62],[125,210,31,113,191,196,270,34,135,136,331,185,213,222,228,241],[246,268,269,266,274,275,267,72,118,244,248,265,272,273,382,119],[17,77,116,131,132,133,134,138,139,162,172,245,384,388,0,376],[383,29,30,426,102,104,207,208,385,387,28,61,63,149,205,225],[380,381,386,389,390,391,392,401,405,406,410,432,65,82,178,377],[378,6,393,22,403,414,416,421,428,431,143,745,398,399,400,404],[407,408,409,412,415,424,425,429,430,433,88,92,97,497,502,645],[126,127,129,130,137,250,379,394,395,396,402,413,417,419,420,427],[47,54,78,80,81,85,93,94,499,500,506,518,565,746,758,822],[823,231,298,397,422,423,434,435,436,437,50,70,74,444,450,452],[453,463,485,490,101,103,514,519,521,522,524,526,529,539,558,559],[560,563,574,575,600,621,646,647,650,661,128,672,691,714,716,723],[726,727,728,729,730,734,736,741,144,776,780]]
def s25_d_3 : List (List Nat) := [[w14,w18,w67,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w6,w271,w12,w4,w3],[w6,w272,w12,w4,w3],[w64,w18,w17,w1,w5],[w14,w273,w18,w1,w5],[w14,w18,w67,w1,w5],[w14,w18,w17,w1,w19],[w6,w14,w18,w17,w1],[w6,w0,w14,w17,w58],[w0,w32,w14,w67,w19],[w6,w112,w0,w14,w3],[w6,w0,w177,w14,w3],[w6,w9,w14,w18,w3],[w6,w274,w0,w14,w3],[w2,w4,w18,w67,w19],[w6,w8,w50,w9,w3],[w6,w11,w0,w135,w3],[w6,w112,w11,w0,w3],[w6,w8,w9,w178,w3],[w11,w21,w1,w13,w5],[w154,w11,w21,w1,w5],[w11,w0,w21,w1,w19],[w6,w11,w0,w21,w1],[w42,w11,w0,w3,w19],[w42,w275,w0,w4,w3],[w59,w18,w56,w1,w5],[w7,w56,w15,w1,w19],[w6,w7,w56,w15,w1],[w6,w113,w2,w7,w15],[w2,w404,w7,w1,w5],[w127,w2,w7,w1,w19],[w6,w127,w2,w7,w1],[w6,w276,w2,w7,w1],[w155,w83,w3,w1,w5],[w42,w2,w83,w3,w19],[w2,w83,w179,w1,w5],[w405,w2,w83,w1,w5],[w6,w24,w2,w7,w114],[w6,w24,w2,w7,w406],[w18,w7,w56,w1,w19],[w6,w18,w7,w56,w1],[w6,w0,w7,w56,w114],[w6,w113,w2,w18,w7],[w42,w275,w0,w7,w3],[w11,w0,w54,w1,w19],[w6,w11,w0,w54,w1],[w6,w11,w0,w136,w1],[w6,w11,w0,w3,w407],[w11,w156,w3,w25,w5],[w220,w11,w0,w25,w5],[w180,w11,w0,w3,w25],[w11,w38,w0,w25,w5],[w11,w0,w27,w3,w25],[w43,w11,w0,w3,w25],[w6,w11,w0,w85,w25],[w11,w0,w85,w1,w19],[w6,w11,w0,w85,w1],[w6,w100,w11,w0,w25],[w6,w11,w0,w277,w1],[w6,w11,w0,w3,w408],[w8,w2,w0,w409,w1],[w8,w2,w38,w410,w5],[w6,w0,w40,w4,w411],[w4,w18,w412,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 4 [532434480132927]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 63 = s25_d_4.length := by decide +kernel
def s25_d_5_0 : List (List Nat) := [[w12,w4,w3,w278,w1,w5],[w12,w4,w18,w17,w1,w5],[w279,w0,w4,w17,w1,w5],[w0,w12,w4,w3,w67,w19],[w6,w9,w94,w12,w4,w3],[w6,w9,w157,w12,w4,w3],[w6,w9,w0,w4,w3,w73],[w35,w23,w0,w4,w3,w1],[w6,w9,w35,w0,w4,w3],[w6,w9,w0,w12,w7,w3],[w6,w8,w9,w0,w12,w3],[w6,w9,w12,w4,w3,w13],[w36,w6,w9,w12,w4,w3],[w158,w9,w0,w12,w4,w3],[w75,w6,w9,w0,w4,w3],[w137,w6,w9,w12,w4,w3],[w91,w6,w9,w12,w4,w3],[w59,w0,w12,w21,w1,w5],[w413,w2,w0,w3,w1,w5],[w158,w2,w0,w7,w3,w1],[w2,w0,w181,w7,w3,w1],[w2,w0,w414,w3,w1,w5],[w158,w8,w2,w0,w3,w1],[w8,w2,w0,w181,w3,w1],[w415,w2,w0,w3,w1,w5],[w416,w2,w0,w4,w1,w5],[w417,w2,w0,w4,w3,w5],[w2,w101,w3,w82,w1,w5],[w43,w2,w0,w101,w3,w1],[w2,w0,w101,w3,w48,w1],[w43,w2,w102,w0,w3,w1],[w2,w102,w80,w3,w1,w5],[w2,w102,w0,w3,w48,w1],[w0,w280,w14,w3,w1,w5],[w44,w14,w18,w3,w1,w5],[w281,w0,w14,w3,w1,w5],[w0,w182,w14,w3,w1,w5],[w64,w33,w4,w17,w1,w5],[w64,w0,w32,w17,w1,w5],[w0,w14,w18,w17,w1,w5],[w14,w18,w17,w1,w5],[w0,w14,w17,w1,w58,w5],[w418,w0,w14,w17,w1,w5],[w0,w32,w14,w67,w1,w5],[w0,w32,w14,w17,w1,w19],[w6,w0,w32,w14,w17,w1],[w0,w14,w3,w282,w1,w5],[w0,w4,w14,w3,w67,w19],[w6,w9,w134,w0,w14,w3],[w31,w23,w0,w4,w3,w1],[w6,w9,w31,w0,w4,w3],[w112,w0,w14,w3,w1,w5],[w6,w8,w9,w0,w14,w3],[w6,w64,w9,w0,w4,w3],[w0,w177,w14,w3,w1,w5],[w9,w14,w18,w3,w1,w5],[w6,w9,w0,w32,w14,w3],[w34,w6,w9,w0,w14,w3],[w138,w6,w9,w0,w4,w3],[w128,w6,w9,w0,w14,w3],[w6,w2,w0,w14,w3,w25],[w8,w2,w156,w3,w1,w5],[w283,w8,w2,w0,w3,w1],[w6,w2,w0,w4,w3,w284]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 38 [17527750674143641823,3744003256506072917,18122221077642928061,3672209751417376563,17383725190945699423,4545246100733378404,4562161778371122173,154589426942]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w64,w40,w4,w3,w1,w5],[w64,w2,w38,w4,w1,w5],[w64,w2,w18,w3,w1,w5],[w64,w2,w84,w3,w1,w5],[w24,w2,w14,w18,w1,w5],[w221,w14,w18,w3,w1,w5],[w419,w2,w18,w3,w1,w5],[w30,w2,w14,w18,w1,w5],[w2,w14,w18,w3,w1,w19],[w6,w2,w14,w18,w3,w1],[w6,w2,w0,w14,w3,w58],[w2,w125,w103,w3,w1,w5],[w89,w2,w103,w3,w1,w5],[w2,w0,w103,w54,w1,w5],[w2,w285,w7,w3,w1,w5],[w286,w2,w0,w7,w3,w1],[w37,w2,w0,w21,w1,w19],[w6,w37,w2,w0,w21,w1],[w42,w37,w2,w0,w3,w19],[w37,w2,w0,w54,w1,w19],[w6,w37,w2,w0,w54,w1],[w6,w37,w2,w0,w136,w1],[w8,w2,w222,w3,w1,w5],[w2,w51,w7,w17,w1,w5],[w2,w7,w3,w287,w1,w5],[w223,w2,w0,w7,w3,w1],[w2,w0,w7,w3,w67,w19],[w124,w2,w0,w7,w3,w19],[w11,w0,w182,w3,w1,w5],[w8,w95,w11,w3,w1,w5],[w8,w95,w2,w3,w1,w19],[w6,w8,w95,w2,w3,w1],[w223,w8,w2,w0,w3,w1],[w8,w2,w0,w3,w67,w19],[w124,w8,w2,w0,w3,w19],[w33,w2,w0,w4,w67,w19],[w4,w18,w183,w17,w1,w5],[w2,w4,w273,w18,w1,w5],[w2,w4,w18,w67,w1,w5],[w2,w4,w18,w17,w1,w19],[w6,w2,w4,w18,w17,w1],[w6,w2,w0,w4,w17,w58],[w2,w0,w32,w4,w67,w19],[w39,w2,w79,w7,w1,w5],[w2,w79,w7,w3,w1,w19],[w6,w2,w79,w7,w3,w1],[w2,w79,w104,w3,w1,w5],[w8,w2,w288,w3,w1,w5],[w224,w2,w0,w7,w3,w1],[w8,w224,w2,w0,w3,w1],[w2,w139,w7,w15,w1,w5],[w184,w2,w7,w3,w1,w5],[w225,w2,w7,w15,w1,w5],[w29,w2,w7,w15,w1,w19],[w6,w29,w2,w7,w15,w1],[w184,w11,w0,w3,w1,w5],[w72,w29,w2,w0,w4,w19],[w6,w9,w0,w7,w3,w10],[w8,w50,w9,w3,w1,w5],[w6,w8,w9,w0,w3,w10],[w6,w50,w9,w0,w4,w3],[w8,w2,w185,w3,w1,w5],[w6,w8,w2,w7,w3,w10],[w6,w2,w0,w4,w21,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 35 [17870528673008320735,16139792816656347443,10754565068795737344,10716302256862134495,17523370868552824143,16811720854658432851,0]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_2 : List (List Nat) := [[w6,w39,w2,w0,w4,w10],[w105,w2,w0,w4,w3,w10],[w6,w2,w7,w3,w15,w10],[w6,w24,w2,w7,w3,w10],[w6,w2,w0,w21,w7,w10],[w39,w2,w0,w185,w1,w5],[w6,w39,w2,w0,w7,w10],[w105,w2,w0,w7,w3,w10],[w6,w106,w0,w7,w3,w10],[w6,w11,w0,w4,w3,w10],[w6,w2,w0,w4,w3,w115],[w6,w2,w0,w135,w4,w3],[w11,w0,w135,w3,w1,w5],[w8,w50,w11,w3,w1,w5],[w6,w8,w11,w0,w3,w10],[w6,w8,w2,w0,w3,w115],[w6,w8,w2,w0,w135,w3],[w6,w8,w2,w159,w3,w10],[w6,w8,w50,w2,w3,w10],[w8,w50,w2,w3,w1,w19],[w6,w8,w50,w2,w3,w1],[w6,w8,w106,w0,w3,w10],[w6,w0,w40,w4,w3,w10],[w6,w2,w0,w129,w3,w10],[w6,w130,w2,w0,w3,w10],[w6,w2,w0,w4,w3,w186],[w6,w289,w2,w0,w4,w3],[w187,w2,w0,w4,w3,w10],[w6,w2,w0,w131,w3,w10],[w50,w2,w116,w3,w1,w5],[w6,w2,w0,w116,w3,w10],[w6,w2,w0,w104,w3,w10],[w6,w117,w2,w0,w3,w10],[w6,w92,w0,w4,w3,w10],[w50,w35,w4,w3,w1,w5],[w6,w35,w0,w4,w3,w10],[w6,w2,w0,w76,w3,w10],[w50,w2,w77,w3,w1,w5],[w6,w2,w0,w77,w3,w10],[w50,w2,w4,w65,w1,w5],[w6,w2,w0,w4,w65,w10],[w6,w2,w0,w4,w78,w10],[w6,w2,w0,w4,w41,w10],[w6,w2,w38,w0,w4,w10],[w6,w2,w0,w290,w3,w10],[w6,w291,w2,w0,w3,w10],[w420,w2,w4,w3,w1,w5],[w6,w2,w0,w292,w3,w10],[w50,w2,w226,w3,w1,w5],[w6,w2,w0,w226,w3,w10],[w50,w2,w4,w227,w1,w5],[w6,w2,w0,w4,w227,w10],[w6,w2,w0,w4,w293,w10],[w6,w0,w4,w47,w3,w10],[w6,w2,w4,w18,w3,w10],[w6,w132,w2,w4,w3,w10],[w6,w2,w0,w4,w3,w188],[w6,w294,w2,w0,w4,w3],[w421,w2,w4,w3,w1,w5],[w6,w126,w0,w4,w3,w10],[w6,w2,w0,w4,w54,w10],[w6,w68,w2,w0,w4,w10],[w6,w31,w0,w4,w3,w10],[w189,w2,w160,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_2 : LevelN true s25_T 5 s25_d_5_2 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 4 [10237405882959]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_3 : List (List Nat) := [[w422,w2,w0,w3,w1,w5],[w228,w2,w0,w160,w1,w5],[w6,w2,w295,w4,w3,w10],[w6,w189,w2,w4,w3,w10],[w6,w2,w0,w4,w296,w10],[w6,w228,w2,w0,w4,w10],[w6,w71,w0,w4,w3,w10],[w6,w93,w0,w4,w3,w10],[w423,w2,w0,w4,w1,w5],[w161,w2,w229,w4,w1,w5],[w6,w2,w229,w4,w3,w10],[w6,w2,w297,w4,w3,w10],[w6,w2,w0,w298,w3,w10],[w161,w2,w0,w230,w1,w5],[w6,w2,w0,w230,w3,w10],[w6,w162,w0,w4,w3,w10],[w6,w2,w0,w231,w3,w10],[w6,w2,w0,w232,w3,w10],[w6,w2,w0,w4,w233,w10],[w6,w2,w0,w4,w234,w10],[w6,w2,w140,w0,w4,w10],[w6,w141,w2,w0,w4,w10],[w6,w299,w0,w4,w3,w10],[w6,w2,w0,w235,w3,w10],[w6,w236,w2,w0,w3,w10],[w6,w142,w0,w4,w3,w10],[w6,w300,w0,w4,w3,w10],[w6,w2,w0,w4,w190,w10],[w6,w2,w0,w4,w136,w10],[w6,w301,w0,w4,w3,w10],[w6,w302,w0,w4,w3,w10],[w2,w23,w0,w191,w3,w1],[w192,w2,w23,w0,w3,w1],[w2,w23,w0,w4,w193,w1],[w194,w2,w23,w0,w4,w1],[w2,w0,w191,w3,w1,w143],[w6,w9,w2,w0,w191,w3],[w192,w2,w0,w3,w1,w143],[w6,w9,w192,w2,w0,w3],[w2,w0,w4,w193,w1,w143],[w6,w9,w2,w0,w4,w193],[w194,w2,w0,w4,w1,w143],[w6,w9,w194,w2,w0,w4],[w2,w23,w0,w4,w195,w1],[w196,w2,w23,w0,w4,w1],[w2,w0,w4,w195,w1,w143],[w6,w9,w2,w0,w4,w195],[w196,w2,w0,w4,w1,w143],[w6,w196,w9,w2,w0,w4],[w2,w23,w0,w424,w4,w1],[w425,w2,w23,w0,w4,w1],[w2,w23,w0,w426,w3,w1],[w2,w23,w427,w0,w3,w1],[w8,w2,w23,w7,w3,w1],[w2,w23,w0,w4,w21,w1],[w39,w2,w23,w0,w4,w1],[w2,w23,w7,w3,w15,w1],[w24,w2,w23,w7,w3,w1],[w2,w23,w0,w21,w7,w1],[w39,w2,w23,w0,w7,w1],[w23,w11,w0,w4,w3,w1],[w8,w23,w11,w0,w3,w1],[w23,w0,w40,w4,w3,w1],[w2,w23,w0,w129,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_3 : LevelN true s25_T 5 s25_d_5_3 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 2 [44204]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_4 : List (List Nat) := [[w130,w2,w23,w0,w3,w1],[w2,w23,w0,w131,w3,w1],[w2,w23,w0,w116,w3,w1],[w2,w23,w0,w76,w3,w1],[w2,w23,w0,w77,w3,w1],[w2,w23,w0,w4,w65,w1],[w2,w23,w0,w4,w78,w1],[w23,w0,w4,w47,w3,w1],[w2,w23,w4,w18,w3,w1],[w132,w2,w23,w4,w3,w1],[w2,w23,w0,w4,w54,w1],[w68,w2,w23,w0,w4,w1],[w6,w9,w0,w163,w4,w3],[w6,w8,w9,w2,w7,w3],[w6,w9,w2,w0,w4,w21],[w6,w39,w9,w2,w0,w4],[w2,w428,w0,w7,w3,w1],[w6,w9,w2,w7,w3,w15],[w6,w24,w9,w2,w7,w3],[w6,w9,w2,w0,w21,w7],[w6,w39,w9,w2,w0,w7],[w105,w9,w2,w0,w7,w3],[w107,w6,w9,w0,w7,w3],[w6,w9,w164,w0,w4,w3],[w6,w112,w2,w0,w4,w3],[w6,w9,w11,w0,w4,w3],[w112,w11,w0,w3,w1,w5],[w6,w8,w112,w2,w0,w3],[w8,w2,w237,w0,w3,w1],[w6,w8,w144,w2,w0,w3],[w6,w8,w9,w11,w0,w3],[w107,w6,w8,w9,w0,w3],[w6,w2,w0,w303,w4,w3],[w6,w9,w0,w40,w4,w3],[w6,w9,w2,w0,w129,w3],[w6,w130,w9,w2,w0,w3],[w6,w9,w133,w0,w4,w3],[w6,w9,w2,w0,w131,w3],[w6,w9,w2,w0,w116,w3],[w6,w9,w2,w0,w76,w3],[w6,w9,w2,w0,w77,w3],[w6,w9,w2,w0,w4,w65],[w6,w9,w2,w0,w4,w78],[w6,w2,w0,w4,w177,w3],[w6,w9,w0,w4,w47,w3],[w6,w9,w2,w4,w18,w3],[w6,w132,w9,w2,w4,w3],[w6,w9,w145,w0,w4,w3],[w6,w9,w2,w0,w4,w54],[w6,w68,w9,w2,w0,w4],[w107,w9,w304,w0,w4,w3],[w6,w429,w9,w2,w4,w3],[w6,w430,w9,w2,w4,w3],[w6,w431,w9,w2,w0,w3],[w6,w432,w9,w2,w0,w3],[w6,w433,w9,w2,w0,w4],[w6,w434,w9,w2,w0,w4],[w6,w9,w0,w178,w4,w3],[w6,w271,w2,w0,w4,w3],[w6,w9,w162,w0,w4,w3],[w6,w9,w2,w0,w231,w3],[w6,w9,w2,w0,w232,w3],[w6,w9,w2,w0,w4,w233],[w6,w9,w2,w0,w4,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_4 : LevelN true s25_T 5 s25_d_5_4 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 14 [16955862369717431468,6894135780926944688,17399]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_5 : List (List Nat) := [[w6,w305,w9,w0,w4,w3],[w6,w9,w2,w140,w0,w4],[w6,w141,w9,w2,w0,w4],[w6,w272,w2,w0,w4,w3],[w6,w9,w0,w306,w4,w3],[w6,w9,w2,w0,w235,w3],[w6,w236,w9,w2,w0,w3],[w6,w274,w2,w0,w4,w3],[w6,w9,w142,w0,w4,w3],[w6,w307,w9,w0,w4,w3],[w6,w435,w2,w0,w4,w3],[w6,w9,w2,w0,w4,w190],[w6,w9,w2,w0,w4,w136],[w6,w9,w0,w4,w308,w3],[w6,w436,w2,w0,w4,w3],[w6,w309,w9,w0,w4,w3],[w6,w437,w2,w0,w4,w3],[w6,w9,w0,w4,w3,w310],[w59,w2,w18,w3,w1,w5],[w2,w11,w0,w21,w1,w5],[w11,w7,w3,w15,w1,w5],[w11,w7,w3,w1,w13,w5],[w154,w11,w7,w3,w1,w5],[w11,w0,w21,w1,w5],[w42,w11,w0,w3,w1,w5],[w11,w0,w311,w3,w1,w5],[w11,w0,w7,w3,w1,w19],[w6,w11,w0,w7,w3,w1],[w6,w2,w0,w7,w3,w25],[w197,w2,w0,w7,w3,w1],[w6,w2,w0,w63,w7,w3],[w8,w2,w21,w1,w13,w5],[w8,w2,w7,w41,w1,w5],[w8,w2,w38,w7,w1,w5],[w8,w2,w27,w7,w3,w1],[w173,w8,w2,w21,w1,w5],[w8,w154,w2,w21,w1,w5],[w8,w2,w0,w21,w1,w19],[w6,w8,w2,w0,w21,w1],[w39,w8,w2,w0,w1,w19],[w6,w39,w8,w2,w0,w1],[w105,w8,w2,w0,w3,w1],[w8,w2,w0,w69,w3,w19],[w8,w81,w0,w3,w1,w5],[w42,w8,w2,w0,w3,w19],[w2,w7,w3,w198,w1,w5],[w43,w8,w2,w7,w3,w1],[w199,w2,w7,w3,w1,w5],[w8,w2,w238,w3,w1,w5],[w8,w2,w7,w3,w48,w1],[w53,w2,w7,w3,w15,w1],[w31,w7,w3,w15,w1,w5],[w127,w2,w4,w7,w1,w5],[w24,w53,w2,w7,w3,w1],[w24,w31,w7,w3,w1,w5],[w2,w0,w27,w4,w21,w1],[w39,w2,w0,w27,w4,w1],[w2,w0,w4,w312,w1,w5],[w313,w2,w0,w4,w1,w5],[w0,w47,w7,w3,w1,w19],[w6,w0,w47,w7,w3,w1],[w2,w18,w7,w3,w1,w19],[w6,w2,w18,w7,w3,w1],[w6,w2,w0,w7,w3,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_5 : LevelN true s25_T 5 s25_d_5_5 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 37 [17990944058753965885,17420837980485915187,4595909398910807859,1655248681797891059,15560719533153386111,18158759513292406399,32]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_6 : List (List Nat) := [[w2,w0,w314,w7,w3,w1],[w6,w153,w2,w0,w7,w3],[w239,w2,w7,w3,w1,w5],[w240,w2,w7,w3,w1,w5],[w2,w7,w3,w241,w1,w5],[w315,w2,w0,w7,w3,w1],[w42,w2,w0,w49,w3,w19],[w31,w0,w7,w3,w1,w19],[w6,w31,w0,w7,w3,w1],[w42,w81,w0,w4,w3,w19],[w81,w0,w4,w3,w1,w19],[w6,w81,w0,w4,w3,w1],[w42,w155,w0,w4,w3,w19],[w0,w4,w316,w3,w1,w5],[w6,w142,w0,w7,w3,w1],[w438,w2,w0,w7,w3,w1],[w24,w59,w2,w21,w1,w5],[w59,w0,w21,w56,w1,w5],[w59,w2,w21,w18,w1,w5],[w59,w2,w0,w21,w1,w19],[w6,w59,w2,w0,w21,w1],[w42,w59,w2,w0,w3,w19],[w2,w27,w7,w3,w15,w1],[w0,w7,w56,w15,w1,w5],[w187,w2,w0,w7,w3,w1],[w2,w0,w7,w3,w118,w19],[w72,w2,w0,w7,w3,w19],[w2,w7,w56,w15,w1,w5],[w7,w56,w15,w1,w5],[w113,w2,w7,w15,w1,w5],[w2,w21,w7,w15,w1,w19],[w6,w2,w21,w7,w15,w1],[w105,w2,w7,w3,w15,w1],[w2,w69,w7,w3,w15,w19],[w81,w7,w3,w15,w1,w5],[w42,w2,w7,w3,w15,w19],[w2,w7,w96,w15,w1,w5],[w242,w2,w7,w15,w1,w5],[w127,w2,w7,w1,w5],[w2,w7,w28,w15,w1,w19],[w6,w2,w7,w28,w15,w1],[w6,w2,w7,w108,w15,w1],[w83,w7,w439,w3,w1,w5],[w440,w83,w7,w3,w1,w5],[w269,w2,w83,w3,w1,w5],[w42,w2,w83,w3,w1,w5],[w2,w83,w311,w3,w1,w5],[w20,w2,w83,w7,w1,w5],[w2,w83,w7,w441,w1,w5],[w2,w83,w7,w3,w1,w19],[w6,w2,w83,w7,w3,w1],[w24,w2,w7,w1,w114,w5],[w24,w317,w2,w7,w1,w5],[w24,w2,w21,w7,w1,w19],[w6,w24,w2,w21,w7,w1],[w24,w105,w2,w7,w3,w1],[w24,w2,w69,w7,w3,w19],[w24,w81,w7,w3,w1,w5],[w42,w24,w2,w7,w3,w19],[w24,w2,w179,w7,w1,w5],[w24,w2,w7,w1,w442,w5],[w20,w24,w2,w7,w1,w19],[w20,w6,w24,w2,w7,w1],[w109,w6,w24,w2,w7,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_6 : LevelN true s25_T 5 s25_d_5_6 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 48 [10623918021002395871,17947089756631200623,6915273171599851460,5757004740620771513,17685606032704741629,8002911905513443597,10511389385987420054,17901563290924879355,5752503340017086342,9393918]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_7 : List (List Nat) := [[w243,w2,w0,w7,w3,w1],[w2,w7,w41,w1,w13,w5],[w2,w0,w7,w41,w1,w200],[w2,w0,w27,w7,w41,w1],[w154,w2,w7,w41,w1,w5],[w2,w0,w443,w7,w1,w5],[w2,w0,w7,w41,w1,w19],[w6,w2,w0,w7,w41,w1],[w2,w38,w0,w7,w1,w200],[w2,w38,w0,w27,w7,w1],[w444,w2,w0,w7,w1,w5],[w2,w38,w0,w7,w1,w19],[w6,w2,w38,w0,w7,w1],[w2,w0,w27,w21,w7,w1],[w39,w2,w0,w27,w7,w1],[w2,w0,w7,w312,w1,w5],[w313,w2,w0,w7,w1,w5],[w0,w7,w56,w1,w16,w5],[w318,w0,w7,w56,w1,w5],[w0,w7,w56,w3,w1,w19],[w6,w0,w7,w56,w3,w1],[w6,w2,w0,w7,w3,w114],[w2,w0,w319,w7,w3,w1],[w6,w113,w2,w0,w7,w3],[w2,w244,w0,w21,w1,w5],[w39,w2,w0,w21,w1,w19],[w6,w39,w2,w0,w21,w1],[w2,w0,w21,w7,w48,w1],[w2,w18,w7,w56,w1,w5],[w0,w18,w7,w56,w1,w5],[w18,w7,w56,w1,w5],[w0,w7,w56,w1,w114,w5],[w317,w0,w7,w56,w1,w5],[w445,w0,w21,w56,w1,w5],[w0,w21,w7,w56,w1,w19],[w6,w0,w21,w7,w56,w1],[w245,w0,w21,w7,w1,w19],[w6,w245,w0,w21,w7,w1],[w113,w2,w18,w7,w1,w5],[w2,w21,w18,w7,w1,w19],[w6,w2,w21,w18,w7,w1],[w6,w2,w0,w21,w7,w114],[w2,w0,w21,w319,w7,w1],[w6,w113,w2,w0,w21,w7],[w320,w2,w0,w7,w3,w1],[w39,w2,w7,w82,w1,w5],[w39,w43,w2,w0,w7,w1],[w39,w2,w51,w7,w1,w5],[w39,w239,w2,w7,w1,w5],[w39,w240,w2,w7,w1,w5],[w39,w2,w7,w241,w1,w5],[w39,w320,w2,w0,w7,w1],[w42,w2,w0,w69,w3,w19],[w42,w81,w0,w7,w3,w19],[w81,w0,w7,w3,w1,w19],[w6,w81,w0,w7,w3,w1],[w42,w155,w0,w7,w3,w19],[w2,w7,w3,w82,w1,w19],[w6,w2,w7,w3,w82,w1],[w246,w2,w0,w7,w1,w5],[w30,w2,w51,w7,w1,w5],[w2,w51,w7,w3,w1,w19],[w6,w2,w51,w7,w3,w1],[w0,w7,w316,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_7 : LevelN true s25_T 5 s25_d_5_7 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 37 [62933814069427279,17438183089938423704,62928409016777014,15807519219184111090,18113362228397805051,2376053149073563416,62796375111627151,2833300437464248]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_8 : List (List Nat) := [[w6,w2,w140,w0,w7,w1],[w6,w141,w2,w0,w7,w1],[w6,w446,w0,w7,w3,w1],[w6,w2,w321,w7,w3,w1],[w6,w2,w7,w3,w322,w1],[w2,w11,w0,w54,w1,w5],[w11,w4,w156,w3,w1,w5],[w11,w0,w4,w323,w1,w5],[w220,w11,w0,w4,w1,w5],[w180,w11,w0,w4,w3,w1],[w11,w0,w4,w324,w1,w5],[w325,w11,w0,w4,w1,w5],[w6,w11,w0,w4,w3,w115],[w11,w237,w0,w4,w3,w1],[w6,w144,w11,w0,w4,w3],[w11,w0,w4,w41,w1,w5],[w11,w38,w0,w4,w1,w5],[w11,w0,w27,w4,w3,w1],[w11,w0,w125,w3,w1,w5],[w11,w0,w3,w1,w165,w5],[w11,w0,w447,w3,w1,w5],[w52,w11,w0,w3,w1,w19],[w6,w52,w11,w0,w3,w1],[w89,w11,w0,w3,w1,w5],[w11,w0,w54,w1,w5],[w11,w0,w3,w1,w26,w19],[w6,w11,w0,w3,w1,w26],[w11,w0,w3,w1,w448,w5],[w43,w11,w0,w4,w3,w1],[w11,w80,w4,w3,w1,w5],[w11,w0,w4,w3,w48,w1],[w119,w6,w11,w0,w3,w1],[w6,w201,w2,w0,w4,w3],[w2,w38,w0,w4,w25,w5],[w2,w0,w27,w4,w3,w25],[w6,w46,w2,w0,w3,w25],[w43,w2,w0,w4,w3,w25],[w6,w2,w0,w4,w85,w25],[w6,w100,w2,w0,w4,w25],[w6,w2,w0,w146,w3,w25],[w6,w2,w0,w202,w4,w3],[w119,w6,w2,w0,w63,w3],[w326,w8,w2,w0,w3,w1],[w327,w8,w2,w3,w1,w5],[w8,w2,w328,w3,w1,w5],[w329,w8,w2,w0,w3,w1],[w8,w2,w0,w54,w1,w19],[w6,w8,w2,w0,w54,w1],[w68,w8,w2,w0,w1,w19],[w6,w68,w8,w2,w0,w1],[w330,w8,w2,w3,w1,w5],[w6,w8,w2,w0,w190,w1],[w6,w8,w2,w0,w136,w1],[w2,w11,w0,w85,w1,w5],[w6,w2,w11,w0,w3,w25],[w8,w180,w2,w0,w3,w1],[w247,w11,w0,w86,w1,w5],[w11,w0,w86,w15,w1,w5],[w11,w0,w3,w1,w331,w5],[w449,w11,w0,w3,w1,w5],[w11,w0,w86,w1,w16,w5],[w318,w11,w0,w86,w1,w5],[w11,w0,w86,w3,w1,w19],[w6,w11,w0,w86,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_8 : LevelN true s25_T 5 s25_d_5_8 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 13 [18185316434781467279,4595346790995148697,118453238]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_9 : List (List Nat) := [[w203,w11,w0,w3,w25,w5],[w166,w11,w0,w3,w25,w5],[w11,w0,w3,w25,w13,w5],[w22,w11,w0,w3,w25,w5],[w11,w0,w28,w3,w25,w5],[w20,w11,w0,w3,w25,w5],[w11,w0,w85,w1,w25,w5],[w11,w0,w85,w1,w5],[w100,w11,w0,w1,w25,w5],[w11,w0,w3,w450,w25,w5],[w11,w0,w3,w1,w25,w19],[w6,w11,w0,w3,w1,w25],[w6,w11,w0,w3,w25,w5],[w6,w11,w0,w3,w25],[w11,w0,w3,w1,w451,w5],[w204,w11,w0,w3,w1,w5],[w8,w11,w0,w332,w1,w5],[w333,w8,w11,w0,w1,w5],[w8,w452,w11,w3,w1,w5],[w8,w11,w156,w3,w1,w5],[w8,w11,w0,w323,w1,w5],[w8,w220,w11,w0,w1,w5],[w8,w180,w11,w0,w3,w1],[w8,w189,w11,w3,w1,w5],[w8,w11,w0,w324,w1,w5],[w325,w8,w11,w0,w1,w5],[w6,w8,w11,w0,w3,w115],[w8,w11,w237,w0,w3,w1],[w6,w8,w144,w11,w0,w3],[w8,w11,w0,w41,w1,w5],[w8,w11,w38,w0,w1,w5],[w8,w11,w0,w27,w3,w1],[w11,w0,w3,w198,w1,w5],[w43,w8,w11,w0,w3,w1],[w11,w0,w248,w3,w1,w5],[w249,w11,w0,w3,w1,w5],[w8,w11,w80,w3,w1,w5],[w8,w11,w0,w3,w48,w1],[w204,w6,w11,w0,w3,w1],[w8,w74,w0,w41,w1,w5],[w8,w74,w38,w0,w1,w5],[w8,w74,w0,w27,w3,w1],[w43,w8,w74,w0,w3,w1],[w199,w74,w0,w3,w1,w5],[w8,w74,w80,w3,w1,w5],[w8,w74,w0,w3,w48,w1],[w453,w8,w2,w0,w3,w1],[w8,w2,w0,w454,w3,w1],[w6,w2,w0,w63,w3,w25],[w6,w8,w201,w2,w0,w3],[w8,w2,w38,w0,w25,w5],[w8,w2,w0,w27,w3,w25],[w43,w8,w2,w0,w3,w25],[w6,w8,w2,w0,w85,w25],[w8,w2,w0,w85,w1,w19],[w6,w8,w2,w0,w85,w1],[w6,w100,w8,w2,w0,w25],[w100,w8,w2,w0,w1,w19],[w6,w100,w8,w2,w0,w1],[w6,w250,w2,w0,w3,w25],[w6,w8,w2,w0,w202,w3],[w8,w2,w38,w0,w63,w5],[w8,w2,w0,w27,w63,w3],[w43,w8,w2,w0,w63,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_9 : LevelN true s25_T 5 s25_d_5_9 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 37 [17622448982857284255,6859261920067481557,6901483163702719152,11888218404334555888,18257365241321225039,8058616005481177062,3552547811874556]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_10 : List (List Nat) := [[w204,w6,w2,w0,w63,w3],[w187,w8,w2,w0,w3,w1],[w8,w2,w0,w3,w118,w19],[w72,w8,w2,w0,w3,w19],[w8,w243,w2,w0,w3,w1],[w8,w2,w38,w1,w13,w5],[w8,w2,w0,w41,w1,w200],[w8,w2,w0,w27,w41,w1],[w8,w2,w0,w41,w1,w19],[w6,w8,w2,w0,w41,w1],[w8,w2,w38,w0,w1,w200],[w8,w2,w38,w0,w27,w1],[w173,w8,w2,w38,w1,w5],[w8,w154,w2,w38,w1,w5],[w8,w2,w38,w0,w1,w19],[w6,w8,w2,w38,w0,w1],[w8,w334,w2,w3,w1,w5],[w246,w8,w2,w0,w1,w5],[w8,w2,w80,w3,w1,w19],[w6,w8,w2,w80,w3,w1],[w6,w8,w2,w0,w455,w1],[w6,w8,w2,w0,w277,w1],[w6,w8,w2,w178,w3,w1],[w6,w8,w2,w140,w0,w1],[w6,w141,w8,w2,w0,w1],[w6,w8,w335,w2,w3,w1],[w0,w40,w456,w3,w1,w5],[w457,w0,w40,w3,w1,w5],[w458,w0,w40,w4,w3,w1],[w6,w0,w40,w4,w3,w186],[w0,w40,w459,w4,w3,w1],[w6,w336,w0,w40,w4,w3],[w0,w40,w4,w1,w110,w5],[w0,w40,w4,w460,w1,w5],[w45,w0,w40,w4,w1,w19],[w6,w45,w0,w40,w4,w1],[w53,w0,w40,w4,w3,w1],[w0,w461,w4,w3,w1,w5],[w0,w462,w4,w3,w1,w5],[w90,w40,w4,w3,w1,w5],[w0,w40,w4,w57,w3,w1],[w0,w40,w4,w1,w16,w19],[w6,w0,w40,w4,w1,w16],[w0,w40,w4,w1,w463,w5],[w97,w6,w0,w40,w4,w1],[w6,w337,w2,w0,w4,w3],[w6,w2,w338,w0,w4,w3],[w464,w2,w0,w4,w1,w5],[w6,w45,w167,w2,w0,w4],[w97,w6,w167,w2,w0,w4],[w465,w0,w4,w3,w1,w5],[w251,w2,w0,w4,w1,w19],[w6,w251,w2,w0,w4,w1],[w6,w2,w466,w0,w4,w1],[w127,w2,w0,w4,w1,w19],[w6,w127,w2,w0,w4,w1],[w72,w2,w0,w4,w28,w19],[w6,w276,w2,w0,w4,w1],[w2,w133,w4,w18,w1,w5],[w2,w4,w18,w252,w1,w5],[w2,w0,w4,w467,w1,w5],[w24,w2,w4,w18,w1,w19],[w6,w24,w2,w4,w18,w1],[w6,w24,w2,w0,w4,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_10 : LevelN true s25_T 5 s25_d_5_10 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 9 [1146719571411836763,373633832188]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_11 : List (List Nat) := [[w60,w0,w4,w47,w3,w1],[w60,w2,w4,w18,w3,w1],[w60,w2,w0,w4,w54,w1],[w68,w60,w2,w0,w4,w1],[w60,w31,w0,w4,w3,w1],[w205,w2,w4,w468,w1,w5],[w205,w2,w469,w4,w1,w5],[w6,w2,w470,w4,w3,w1],[w471,w2,w0,w3,w1,w5],[w472,w2,w0,w4,w1,w5],[w6,w473,w2,w4,w3,w1],[w35,w0,w4,w474,w1,w5],[w35,w0,w4,w475,w1,w5],[w35,w0,w476,w3,w1,w5],[w35,w0,w477,w3,w1,w5],[w6,w35,w0,w4,w3,w73],[w0,w4,w478,w3,w1,w5],[w479,w0,w4,w3,w1,w5],[w35,w4,w18,w3,w1,w5],[w53,w35,w0,w4,w3,w1],[w35,w0,w4,w54,w1,w5],[w68,w35,w0,w4,w1,w5],[w6,w35,w0,w4,w3,w26],[w35,w0,w4,w57,w3,w1],[w6,w46,w35,w0,w4,w3],[w43,w35,w0,w4,w3,w1],[w35,w0,w4,w3,w48,w1],[w43,w2,w0,w76,w3,w1],[w2,w51,w76,w3,w1,w5],[w2,w0,w76,w3,w48,w1],[w43,w2,w0,w77,w3,w1],[w2,w0,w77,w3,w48,w1],[w53,w2,w0,w4,w65,w1],[w6,w2,w0,w4,w65,w26],[w31,w0,w4,w65,w1,w5],[w2,w84,w4,w65,w1,w5],[w2,w0,w4,w57,w65,w1],[w6,w46,w2,w0,w4,w65],[w53,w2,w0,w4,w78,w1],[w31,w0,w4,w78,w1,w5],[w2,w0,w4,w57,w78,w1],[w0,w4,w480,w3,w1,w5],[w2,w0,w4,w481,w1,w5],[w482,w2,w0,w4,w1,w5],[w483,w0,w4,w3,w1,w5],[w31,w0,w4,w41,w1,w5],[w31,w38,w0,w4,w1,w5],[w0,w27,w4,w47,w3,w1],[w2,w27,w4,w18,w3,w1],[w2,w0,w27,w4,w54,w1],[w68,w2,w0,w27,w4,w1],[w31,w0,w27,w4,w3,w1],[w4,w47,w484,w3,w1,w5],[w485,w4,w47,w3,w1,w5],[w486,w0,w4,w47,w3,w1],[w6,w0,w4,w47,w3,w188],[w0,w4,w47,w487,w3,w1],[w6,w339,w0,w4,w47,w3],[w340,w0,w4,w3,w1,w5],[w206,w2,w0,w4,w3,w19],[w488,w2,w4,w18,w3,w1],[w2,w4,w341,w18,w3,w19],[w340,w4,w18,w3,w1,w5],[w206,w2,w4,w18,w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_11 : LevelN true s25_T 5 s25_d_5_11 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 0 []) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_12 : List (List Nat) := [[w2,w4,w18,w489,w3,w1],[w2,w120,w4,w18,w1,w5],[w2,w4,w490,w18,w1,w5],[w30,w2,w4,w18,w1,w19],[w6,w30,w2,w4,w18,w1],[w6,w2,w4,w18,w98,w1],[w6,w217,w2,w0,w4,w3],[w6,w30,w2,w0,w4,w58],[w6,w2,w0,w4,w98,w58],[w6,w2,w342,w0,w4,w3],[w491,w0,w4,w3,w1,w5],[w89,w2,w88,w3,w1,w5],[w492,w2,w0,w3,w1,w5],[w53,w2,w0,w493,w4,w1],[w494,w53,w2,w0,w4,w1],[w2,w0,w495,w3,w1,w5],[w6,w2,w0,w496,w3,w1],[w6,w497,w2,w0,w3,w1],[w31,w0,w4,w498,w1,w5],[w499,w31,w0,w4,w1,w5],[w31,w0,w500,w4,w1,w5],[w501,w31,w0,w4,w1,w5],[w43,w31,w0,w4,w3,w1],[w31,w0,w4,w3,w48,w1],[w2,w84,w90,w3,w1,w5],[w2,w0,w4,w57,w502,w1],[w503,w2,w0,w4,w57,w1],[w43,w2,w0,w504,w3,w1],[w43,w505,w2,w0,w3,w1],[w6,w2,w0,w4,w506,w1],[w6,w507,w2,w0,w4,w1],[w2,w0,w508,w3,w48,w1],[w2,w0,w509,w3,w48,w1],[w6,w162,w0,w4,w3,w510],[w6,w142,w0,w4,w3,w511]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_12 : LevelN true s25_T 5 s25_d_5_12 := levelStep_fast (nl := 63) (nx := s25_x_4) (decHints s25_P 4 [1162044130111967]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (((s25_d_5_0 ++ (s25_d_5_1 ++ s25_d_5_2)) ++ (s25_d_5_3 ++ (s25_d_5_4 ++ s25_d_5_5))) ++ ((s25_d_5_6 ++ (s25_d_5_7 ++ s25_d_5_8)) ++ ((s25_d_5_9 ++ s25_d_5_10) ++ (s25_d_5_11 ++ s25_d_5_12))))
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append (LevelN_append (LevelN_append s25_l_5_0 (LevelN_append s25_l_5_1 s25_l_5_2)) (LevelN_append s25_l_5_3 (LevelN_append s25_l_5_4 s25_l_5_5))) (LevelN_append (LevelN_append s25_l_5_6 (LevelN_append s25_l_5_7 s25_l_5_8)) (LevelN_append (LevelN_append s25_l_5_9 s25_l_5_10) (LevelN_append s25_l_5_11 s25_l_5_12))))
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 803 = s25_d_5.length := by decide +kernel
def s25_d_6_0 : List (List Nat) := [[w0,w12,w7,w3,w17,w1,w5],[w8,w0,w12,w3,w17,w1,w5],[w33,w0,w12,w4,w17,w1,w5],[w12,w4,w3,w17,w1,w13,w5],[w36,w12,w4,w3,w17,w1,w5],[w0,w253,w12,w4,w17,w1,w5],[w0,w12,w32,w4,w17,w1,w5],[w20,w0,w12,w4,w17,w1,w5],[w0,w12,w4,w3,w67,w1,w5],[w6,w0,w12,w4,w3,w17,w1],[w9,w94,w12,w4,w3,w1,w5],[w9,w157,w12,w4,w3,w1,w5],[w9,w0,w4,w3,w1,w73,w5],[w9,w35,w0,w4,w3,w1,w5],[w9,w23,w0,w12,w4,w3,w1],[w9,w0,w12,w7,w3,w1,w5],[w8,w9,w0,w12,w3,w1,w5],[w9,w12,w4,w3,w1,w13,w5],[w36,w9,w12,w4,w3,w1,w5],[w9,w0,w121,w12,w4,w3,w5],[w75,w9,w0,w12,w4,w3,w5],[w75,w9,w0,w4,w3,w1,w5],[w6,w9,w0,w12,w4,w3,w1],[w6,w9,w0,w12,w4,w3],[w59,w0,w12,w4,w3,w1,w5],[w8,w2,w12,w7,w3,w1,w5],[w2,w0,w12,w4,w21,w1,w5],[w39,w2,w0,w12,w4,w1,w5],[w59,w0,w12,w7,w3,w1,w5],[w2,w12,w7,w3,w15,w1,w5],[w2,w12,w7,w3,w1,w13,w5],[w2,w0,w121,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w73,w5],[w75,w2,w0,w7,w3,w1,w5],[w168,w2,w0,w7,w3,w1,w5],[w2,w0,w12,w21,w7,w1,w5],[w39,w2,w0,w12,w7,w1,w5],[w6,w2,w0,w12,w7,w3,w1],[w11,w0,w12,w4,w3,w1,w5],[w8,w11,w0,w12,w3,w1,w5],[w8,w2,w12,w3,w1,w13,w5],[w8,w2,w0,w121,w3,w1,w5],[w8,w2,w0,w3,w1,w73,w5],[w75,w8,w2,w0,w3,w1,w5],[w168,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w12,w3,w1],[w147,w0,w12,w4,w3,w1,w5],[w148,w0,w12,w4,w3,w1,w5],[w92,w0,w12,w4,w3,w1,w5],[w2,w0,w121,w4,w3,w13,w5],[w75,w2,w0,w4,w3,w13,w5],[w92,w12,w4,w3,w1,w13,w5],[w2,w121,w12,w4,w3,w13,w5],[w75,w2,w12,w4,w3,w13,w5],[w6,w2,w12,w4,w3,w1,w13],[w36,w6,w2,w12,w4,w3,w1],[w87,w0,w12,w4,w3,w1,w5],[w2,w0,w12,w4,w41,w1,w5],[w2,w38,w0,w12,w4,w1,w5],[w2,w0,w27,w12,w4,w3,w1],[w75,w22,w2,w0,w4,w3,w5],[w2,w0,w343,w254,w3,w1,w5],[w2,w0,w12,w4,w332,w1,w5],[w333,w2,w0,w12,w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 105 [6865161758416642271,17676377539372925893,4545246100905455716,13708778547577090213,2368775746460001277,17964633454639575485,18108874033765278221,4553972993813221208,1331599597227997857,10057981486930363890,12734224262287061518,14399125521199785974,8024072138027369393,5703516156161227249,3960673955525631607]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w344,w345,w2,w0,w3,w1,w5],[w2,w0,w253,w4,w346,w1,w5],[w2,w0,w12,w512,w3,w1,w5],[w2,w0,w12,w513,w3,w1,w5],[w347,w348,w2,w0,w4,w1,w5],[w2,w0,w12,w514,w3,w1,w5],[w515,w2,w0,w12,w3,w1,w5],[w158,w2,w0,w12,w4,w3,w1],[w2,w0,w121,w4,w3,w73,w5],[w158,w2,w0,w4,w3,w1],[w75,w2,w0,w4,w3,w73,w5],[w92,w0,w4,w3,w1,w73,w5],[w50,w2,w4,w3,w1,w73,w5],[w6,w2,w0,w4,w3,w1,w73],[w75,w168,w2,w0,w4,w3,w5],[w75,w35,w0,w4,w3,w1,w5],[w75,w6,w2,w0,w4,w3,w1],[w2,w0,w12,w4,w516,w1,w5],[w2,w0,w517,w12,w4,w1,w5],[w2,w0,w12,w181,w4,w3,w1],[w2,w0,w181,w4,w3,w1],[w0,w12,w4,w47,w3,w1,w5],[w2,w12,w4,w18,w3,w1,w5],[w2,w0,w4,w183,w3,w1,w5],[w279,w2,w0,w4,w3,w1,w5],[w2,w0,w518,w4,w3,w1,w5],[w519,w2,w0,w4,w3,w1,w5],[w2,w0,w520,w4,w3,w1,w5],[w2,w0,w521,w4,w3,w1,w5],[w207,w0,w12,w4,w3,w1,w5],[w2,w0,w522,w4,w3,w1,w5],[w2,w0,w523,w4,w3,w1,w5],[w2,w12,w4,w88,w3,w1,w5],[w2,w0,w4,w524,w3,w1,w5],[w525,w2,w0,w4,w3,w1,w5],[w53,w2,w0,w12,w4,w3,w1],[w126,w0,w12,w4,w3,w1,w5],[w2,w0,w526,w4,w3,w1,w5],[w527,w2,w0,w4,w3,w1,w5],[w2,w0,w12,w4,w54,w1,w5],[w68,w2,w0,w12,w4,w1,w5],[w31,w0,w12,w4,w3,w1,w5],[w2,w0,w349,w4,w3,w1,w5],[w2,w0,w528,w4,w3,w1,w5],[w2,w90,w12,w4,w3,w1,w5],[w2,w0,w529,w4,w3,w1,w5],[w2,w0,w530,w4,w3,w1,w5],[w2,w0,w12,w4,w57,w3,w1],[w0,w12,w4,w3,w96,w1,w5],[w2,w12,w4,w3,w82,w1,w5],[w2,w0,w4,w3,w531,w1,w5],[w532,w2,w0,w4,w3,w1,w5],[w43,w2,w0,w12,w4,w3,w1],[w71,w0,w12,w4,w3,w1,w5],[w2,w0,w533,w4,w3,w1,w5],[w534,w2,w0,w4,w3,w1,w5],[w93,w0,w12,w4,w3,w1,w5],[w2,w0,w535,w4,w3,w1,w5],[w2,w0,w536,w4,w3,w1,w5],[w2,w80,w12,w4,w3,w1,w5],[w2,w0,w537,w4,w3,w1,w5],[w2,w0,w538,w4,w3,w1,w5],[w2,w0,w12,w4,w3,w48,w1],[w6,w106,w0,w12,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 63 [18180903111972995951,8059179889380523908,17964608190355044209,2289059844808929255,2451682392030601878,2594924433507615503,688225]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_2 : List (List Nat) := [[w137,w6,w2,w12,w4,w3,w1],[w91,w6,w2,w12,w4,w3,w1],[w6,w2,w0,w539,w4,w3,w1],[w6,w2,w0,w540,w4,w3,w1],[w2,w0,w101,w28,w3,w1,w5],[w2,w0,w101,w3,w1,w16,w5],[w20,w2,w0,w101,w3,w1,w5],[w30,w2,w0,w101,w3,w1,w5],[w6,w2,w0,w101,w3,w1],[w2,w102,w0,w28,w3,w1,w5],[w2,w102,w0,w3,w1,w16,w5],[w20,w2,w102,w0,w3,w1,w5],[w30,w2,w102,w0,w3,w1,w5],[w6,w2,w102,w0,w3,w1],[w6,w2,w0,w4,w3,w1,w350],[w351,w0,w4,w14,w3,w1,w5],[w541,w2,w0,w4,w3,w1],[w44,w4,w14,w3,w1,w13,w5],[w44,w0,w32,w14,w3,w1,w5],[w34,w44,w0,w14,w3,w1,w5],[w6,w44,w0,w4,w14,w3,w1],[w2,w542,w4,w3,w1,w13,w5],[w6,w44,w2,w4,w3,w1,w13],[w2,w0,w4,w280,w3,w1,w5],[w44,w0,w4,w47,w3,w1,w5],[w44,w2,w4,w18,w3,w1,w5],[w2,w543,w0,w4,w3,w1,w5],[w544,w2,w0,w4,w3,w1,w5],[w44,w145,w0,w4,w3,w1,w5],[w545,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w546,w3,w1,w5],[w44,w0,w4,w149,w3,w1,w5],[w44,w2,w4,w88,w3,w1,w5],[w53,w44,w2,w0,w4,w3,w1],[w2,w547,w0,w4,w3,w1,w5],[w44,w2,w0,w4,w54,w1,w5],[w68,w44,w2,w0,w4,w1,w5],[w281,w2,w0,w4,w3,w1,w5],[w44,w31,w0,w4,w3,w1,w5],[w548,w2,w0,w4,w3,w1,w5],[w44,w2,w90,w4,w3,w1,w5],[w44,w2,w0,w4,w57,w3,w1],[w2,w0,w4,w3,w549,w1,w5],[w44,w2,w4,w3,w82,w1,w5],[w43,w44,w2,w0,w4,w3,w1],[w2,w550,w0,w4,w3,w1,w5],[w551,w2,w0,w4,w3,w1,w5],[w552,w2,w0,w4,w3,w1,w5],[w44,w2,w80,w4,w3,w1,w5],[w44,w2,w0,w4,w3,w48,w1],[w6,w553,w2,w0,w4,w3,w1],[w91,w6,w44,w2,w4,w3,w1],[w8,w0,w14,w3,w17,w1,w5],[w64,w0,w4,w3,w17,w1,w5],[w33,w0,w4,w14,w17,w1,w5],[w0,w32,w14,w17,w1,w5],[w34,w0,w14,w3,w17,w1,w5],[w20,w0,w4,w14,w17,w1,w5],[w0,w4,w14,w3,w67,w1,w5],[w6,w0,w4,w14,w3,w17,w1],[w9,w134,w0,w14,w3,w1,w5],[w9,w31,w0,w4,w3,w1,w5],[w9,w23,w0,w4,w14,w3,w1],[w8,w9,w0,w14,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_2 : LevelN true s25_T 6 s25_d_6_2 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 159 [18100212824975543802,17336029198673476532,5693954344730521348,17632918237371908336,17757434878229368596,13165946761093664532,13048607610836791989,10511389421989196209,13912676985163688731,1225471757179484447,8138598473156116811,2450462991538140166,6265701491793289003,3750930831194389839,11961473264554372989,15554130731062038397,790343059490862023,16104165388727672701,9062917624100876961,14265890009297443231,13184357964151680811,3589359866]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_3 : List (List Nat) := [[w64,w9,w0,w4,w3,w1,w5],[w9,w0,w32,w14,w3,w1,w5],[w34,w9,w0,w14,w3,w1,w5],[w138,w9,w0,w4,w3,w1,w5],[w6,w9,w0,w4,w14,w3,w1],[w6,w9,w0,w4,w14,w3],[w2,w0,w14,w3,w1,w25,w5],[w8,w2,w0,w352,w3,w1,w5],[w138,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w14,w3,w1],[w64,w11,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w284,w5],[w554,w2,w0,w4,w3,w1,w5],[w64,w2,w61,w4,w3,w1,w5],[w64,w33,w2,w4,w3,w1,w5],[w64,w2,w55,w4,w3,w1,w5],[w64,w22,w2,w4,w3,w1,w5],[w64,w2,w0,w32,w3,w1,w5],[w34,w64,w2,w0,w3,w1,w5],[w6,w64,w2,w0,w4,w3,w1],[w0,w40,w4,w14,w3,w1,w5],[w555,w2,w0,w4,w3,w1,w5],[w147,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w556,w3,w1,w5],[w2,w0,w4,w557,w3,w1,w5],[w24,w2,w0,w32,w14,w1,w5],[w148,w0,w4,w14,w3,w1,w5],[w2,w558,w0,w4,w3,w1,w5],[w559,w2,w0,w4,w3,w1,w5],[w60,w2,w0,w4,w14,w3,w1],[w92,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w560,w3,w1,w5],[w35,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w561,w3,w1,w5],[w2,w0,w4,w14,w65,w1,w5],[w2,w0,w4,w14,w78,w1,w5],[w87,w0,w4,w14,w3,w1,w5],[w2,w562,w0,w4,w3,w1,w5],[w2,w0,w4,w14,w41,w1,w5],[w2,w38,w0,w4,w14,w1,w5],[w2,w0,w27,w4,w14,w3,w1],[w2,w0,w14,w18,w3,w1,w5],[w2,w14,w18,w3,w1,w5],[w2,w0,w14,w3,w1,w58,w5],[w30,w2,w0,w32,w14,w1,w5],[w6,w2,w0,w32,w14,w3,w1],[w2,w0,w84,w14,w3,w1,w5],[w34,w6,w2,w0,w14,w3,w1],[w2,w0,w4,w156,w3,w1,w5],[w283,w2,w0,w4,w3,w1],[w138,w31,w0,w4,w3,w1,w5],[w2,w0,w563,w4,w3,w1,w5],[w138,w6,w2,w0,w4,w3,w1],[w0,w4,w14,w3,w96,w1,w5],[w564,w2,w0,w4,w3,w1,w5],[w43,w2,w0,w4,w14,w3,w1],[w71,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w565,w3,w1,w5],[w93,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w566,w3,w1,w5],[w2,w0,w4,w567,w3,w1,w5],[w2,w0,w4,w14,w3,w48,w1],[w6,w106,w0,w4,w14,w3,w1],[w128,w6,w2,w0,w14,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_3 : LevelN true s25_T 6 s25_d_6_3 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 170 [431887951953948619,2368816421538298911,1007574506605822653,17694551444497162132,6894030242758765656,1944077706283383501,2158841186955927421,7044669774778835307,2932370125256340482,12817000486337511647,62957065049422617,2158828072812278712,9009646627161830779,3094761357209264340,16094757240201871713,16139941187881728433,12817071852051167921,7131405872164332285,12645432563825888863,2157437389245380562,18094896863951032092,17559284387053291002,8587977353835952925,17488399507779180431,4674642410889903545,51711]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_4 : List (List Nat) := [[w6,w2,w0,w4,w568,w3,w1],[w2,w103,w4,w3,w15,w1,w5],[w24,w2,w103,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w569,w5],[w570,w2,w0,w4,w3,w1,w5],[w52,w2,w0,w103,w3,w1,w5],[w2,w0,w103,w3,w1,w26,w5],[w6,w2,w0,w103,w4,w3,w1],[w2,w0,w7,w3,w1,w151,w5],[w571,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w151],[w2,w0,w285,w4,w3,w1,w5],[w286,w2,w0,w4,w3,w1],[w2,w353,w0,w7,w3,w1,w5],[w37,w2,w7,w3,w15,w1,w5],[w24,w37,w2,w7,w3,w1,w5],[w37,w2,w0,w21,w1,w5],[w42,w37,w2,w0,w3,w1,w5],[w6,w37,w2,w0,w7,w3,w1],[w2,w0,w572,w4,w3,w1,w5],[w37,w0,w40,w4,w3,w1,w5],[w2,w573,w0,w4,w3,w1,w5],[w574,w2,w0,w4,w3,w1,w5],[w575,w2,w0,w4,w3,w1,w5],[w2,w0,w576,w4,w3,w1,w5],[w60,w37,w2,w0,w4,w3,w1],[w2,w577,w0,w4,w3,w1,w5],[w578,w2,w0,w4,w3,w1,w5],[w37,w35,w0,w4,w3,w1,w5],[w37,w2,w0,w4,w65,w1,w5],[w37,w2,w0,w4,w78,w1,w5],[w579,w2,w0,w4,w3,w1,w5],[w37,w2,w0,w4,w41,w1,w5],[w37,w2,w38,w0,w4,w1,w5],[w37,w2,w0,w27,w4,w3,w1],[w37,w2,w0,w125,w3,w1,w5],[w37,w2,w0,w3,w1,w165,w5],[w6,w52,w37,w2,w0,w3,w1],[w89,w37,w2,w0,w3,w1,w5],[w37,w2,w0,w54,w1,w5],[w6,w37,w2,w0,w3,w1,w26],[w2,w0,w4,w3,w580,w1,w5],[w43,w37,w2,w0,w4,w3,w1],[w2,w581,w0,w4,w3,w1,w5],[w582,w2,w0,w4,w3,w1,w5],[w583,w2,w0,w4,w3,w1,w5],[w37,w2,w0,w4,w3,w48,w1],[w6,w584,w2,w0,w4,w3,w1],[w119,w6,w37,w2,w0,w3,w1],[w0,w163,w4,w3,w17,w1,w5],[w585,w2,w0,w4,w3,w1,w5],[w95,w2,w70,w4,w3,w1,w5],[w8,w2,w7,w3,w17,w1,w5],[w2,w0,w32,w7,w17,w1,w5],[w2,w0,w4,w222,w3,w1,w5],[w33,w2,w0,w7,w17,w1,w5],[w95,w2,w0,w7,w3,w1,w5],[w2,w0,w21,w7,w17,w1,w5],[w2,w0,w222,w7,w3,w1,w5],[w20,w2,w0,w7,w17,w1,w5],[w2,w0,w7,w3,w67,w1,w5],[w124,w2,w0,w7,w3,w1,w5],[w6,w2,w0,w7,w3,w17,w1],[w164,w0,w4,w3,w17,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_4 : LevelN true s25_T 6 s25_d_6_4 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 104 [12627000373692862730,8581259305320930036,7790649801466402959,2460638286808791439,16077329471773368253,12402343344043063489,7439667716491428319,17448263529075312224,18213084367112310618,3822990667830184989,4124324391701945008,13454830484338897980,3020822382857786312,17778153099428981497,1098066812888620317,2]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_5 : List (List Nat) := [[w2,w0,w4,w586,w3,w1,w5],[w11,w0,w4,w3,w17,w1,w5],[w2,w0,w182,w4,w3,w1,w5],[w8,w95,w2,w4,w3,w1,w5],[w8,w11,w0,w3,w17,w1,w5],[w8,w2,w0,w182,w3,w1,w5],[w8,w33,w2,w0,w17,w1,w5],[w8,w95,w2,w0,w3,w1,w5],[w8,w95,w2,w3,w1,w5],[w20,w8,w2,w0,w17,w1,w5],[w8,w2,w0,w3,w67,w1,w5],[w124,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w3,w17,w1],[w2,w0,w4,w17,w1,w122,w5],[w33,w2,w0,w4,w67,w1,w5],[w6,w33,w2,w0,w4,w17,w1],[w2,w0,w4,w3,w1,w587,w5],[w588,w2,w0,w4,w3,w1,w5],[w6,w95,w2,w0,w4,w3,w1],[w0,w208,w4,w3,w17,w1,w5],[w2,w0,w104,w3,w17,w1,w5],[w117,w2,w0,w3,w17,w1,w5],[w589,w2,w0,w4,w3,w1,w5],[w60,w2,w0,w4,w3,w17,w1],[w2,w0,w4,w3,w590,w1,w5],[w35,w0,w4,w3,w17,w1,w5],[w2,w0,w76,w3,w17,w1,w5],[w2,w0,w77,w3,w17,w1,w5],[w2,w0,w4,w3,w278,w1,w5],[w2,w591,w0,w4,w3,w1,w5],[w2,w0,w27,w4,w3,w17,w1],[w2,w0,w4,w18,w17,w1,w5],[w2,w4,w18,w17,w1,w5],[w2,w0,w4,w17,w1,w58,w5],[w2,w0,w32,w4,w67,w1,w5],[w6,w2,w0,w32,w4,w17,w1],[w0,w4,w149,w3,w17,w1,w5],[w592,w2,w0,w4,w3,w1,w5],[w53,w2,w0,w4,w3,w17,w1],[w2,w0,w4,w3,w593,w1,w5],[w31,w0,w4,w3,w17,w1,w5],[w2,w0,w4,w3,w282,w1,w5],[w2,w0,w594,w4,w3,w1,w5],[w2,w0,w4,w57,w3,w17,w1],[w2,w0,w51,w4,w17,w1,w5],[w20,w6,w2,w0,w4,w17,w1],[w2,w0,w4,w3,w287,w1,w5],[w223,w2,w0,w4,w3,w1],[w2,w0,w595,w4,w3,w1,w5],[w124,w6,w2,w0,w4,w3,w1],[w109,w6,w2,w0,w4,w17,w1],[w6,w2,w0,w4,w3,w596,w1],[w2,w0,w79,w7,w3,w1,w5],[w2,w79,w4,w7,w3,w1,w5],[w2,w79,w7,w3,w1,w5],[w62,w2,w79,w4,w3,w1,w5],[w8,w2,w0,w79,w3,w1,w5],[w2,w55,w79,w4,w3,w1,w5],[w22,w2,w79,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w597,w5],[w598,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w79,w4,w3,w1],[w2,w0,w7,w3,w1,w152,w5],[w8,w2,w0,w3,w1,w152,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_5 : LevelN true s25_T 6 s25_d_6_5 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 135 [2740562838902013873,2161641290934084594,5827441451815001949,16088280593290174980,16094522961760745169,17418465267152713937,7769236749042023709,17583816494804704752,15967019444899032901,17744010988151371311,15122839695914945821,2161677104533594013,2950387580508671758,6891318729435435487,1313944853092900348,14251270988140800415,16095706014712405493,16110798585978548689,795801342123571792,5628923260718219281,2622341957907691439,503553]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_6 : List (List Nat) := [[w599,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w152],[w2,w0,w288,w4,w3,w1,w5],[w224,w2,w0,w4,w3,w1],[w2,w139,w0,w7,w3,w1,w5],[w8,w2,w139,w0,w3,w1,w5],[w2,w139,w0,w4,w15,w1,w5],[w45,w2,w139,w0,w4,w1,w5],[w2,w0,w600,w4,w3,w1,w5],[w225,w2,w0,w4,w3,w1,w5],[w8,w29,w2,w7,w3,w1,w5],[w29,w2,w4,w7,w15,w1,w5],[w45,w29,w2,w0,w7,w1,w5],[w225,w2,w0,w7,w3,w1,w5],[w29,w2,w0,w7,w15,w1,w5],[w29,w2,w7,w15,w1,w5],[w39,w29,w2,w0,w7,w1,w5],[w29,w2,w0,w7,w1,w16,w5],[w6,w29,w2,w0,w7,w3,w1],[w601,w2,w0,w4,w3,w1,w5],[w62,w29,w2,w4,w15,w1,w5],[w184,w2,w0,w4,w3,w1,w5],[w29,w11,w0,w4,w3,w1,w5],[w8,w184,w2,w0,w3,w1,w5],[w8,w29,w11,w0,w3,w1,w5],[w8,w29,w2,w0,w15,w1,w5],[w8,w29,w2,w0,w1,w16,w5],[w6,w8,w29,w2,w0,w3,w1],[w72,w29,w2,w0,w4,w1,w5],[w6,w29,w2,w0,w4,w15,w1],[w2,w0,w602,w4,w3,w1,w5],[w29,w2,w0,w104,w3,w1,w5],[w117,w29,w2,w0,w3,w1,w5],[w60,w29,w2,w0,w4,w3,w1],[w2,w603,w0,w4,w3,w1,w5],[w604,w2,w0,w4,w3,w1,w5],[w29,w35,w0,w4,w3,w1,w5],[w29,w2,w0,w76,w3,w1,w5],[w29,w2,w0,w77,w3,w1,w5],[w605,w2,w0,w4,w3,w1,w5],[w29,w2,w0,w27,w4,w3,w1],[w29,w2,w0,w150,w4,w1,w5],[w29,w2,w0,w4,w1,w110,w5],[w6,w45,w29,w2,w0,w4,w1],[w2,w0,w4,w606,w3,w1,w5],[w53,w29,w2,w0,w4,w3,w1],[w2,w607,w0,w4,w3,w1,w5],[w608,w2,w0,w4,w3,w1,w5],[w29,w31,w0,w4,w3,w1,w5],[w609,w2,w0,w4,w3,w1,w5],[w29,w2,w0,w4,w57,w3,w1],[w123,w29,w2,w0,w4,w1,w5],[w6,w29,w2,w0,w4,w1,w16],[w6,w610,w2,w0,w4,w3,w1],[w97,w6,w29,w2,w0,w4,w1],[w9,w0,w7,w3,w1,w10,w5],[w8,w9,w0,w3,w1,w10,w5],[w50,w9,w0,w4,w3,w1,w5],[w6,w9,w0,w4,w3,w10],[w2,w0,w4,w3,w1,w611,w5],[w612,w2,w0,w4,w3,w1,w5],[w50,w2,w70,w4,w3,w1,w5],[w6,w2,w70,w0,w4,w3,w10],[w8,w2,w7,w3,w1,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_6 : LevelN true s25_T 6 s25_d_6_6 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 116 [16275816086736084467,17933860844162915832,16275827887433703306,16071975742739560697,2157805298718940129,13610404789655440334,18294148974022429584,12667636458119097885,2158919719680078263,2161694694456803774,797559338422219198,2161413219331996559,14479494448331251822,2877842003373856354,10317498246195256816,17473698662679186942,18010084768497217496,61514117413295]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_7 : List (List Nat) := [[w2,w0,w4,w21,w1,w10,w5],[w39,w2,w0,w4,w1,w10,w5],[w2,w0,w4,w69,w3,w10,w5],[w42,w2,w0,w4,w3,w10,w5],[w2,w0,w4,w185,w3,w1,w5],[w354,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w7,w3,w10],[w2,w7,w3,w15,w1,w10,w5],[w24,w2,w7,w3,w1,w10,w5],[w50,w2,w0,w7,w3,w1,w5],[w2,w0,w21,w7,w1,w10,w5],[w39,w2,w0,w7,w1,w10,w5],[w2,w0,w69,w7,w3,w10,w5],[w42,w2,w0,w7,w3,w10,w5],[w2,w0,w185,w7,w3,w1,w5],[w354,w2,w0,w7,w3,w1,w5],[w6,w2,w0,w7,w3,w1,w10],[w6,w2,w0,w7,w3,w10],[w2,w0,w4,w3,w1,w613,w5],[w2,w0,w4,w614,w3,w1,w5],[w6,w62,w2,w0,w4,w3,w10],[w11,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w115,w5],[w2,w0,w135,w4,w3,w1,w5],[w8,w50,w2,w4,w3,w1,w5],[w6,w8,w2,w0,w4,w3,w10],[w8,w11,w0,w3,w1,w10,w5],[w8,w2,w0,w3,w1,w115,w5],[w8,w2,w0,w135,w3,w1,w5],[w8,w2,w159,w3,w1,w10,w5],[w8,w50,w2,w0,w3,w1,w5],[w8,w50,w2,w3,w1,w10,w5],[w8,w50,w2,w3,w1,w5],[w6,w8,w2,w0,w3,w1,w10],[w6,w8,w2,w0,w3,w10],[w0,w40,w4,w3,w1,w10,w5],[w2,w0,w129,w3,w1,w10,w5],[w130,w2,w0,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w186,w5],[w289,w2,w0,w4,w3,w1,w5],[w6,w2,w61,w0,w4,w3,w10],[w50,w2,w4,w3,w15,w1,w5],[w2,w0,w4,w3,w118,w10,w5],[w72,w2,w0,w4,w3,w10,w5],[w2,w0,w4,w3,w615,w1,w5],[w616,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w15,w10],[w2,w0,w131,w3,w1,w10,w5],[w2,w0,w116,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w617,w5],[w2,w0,w4,w3,w618,w1,w5],[w24,w50,w2,w4,w3,w1,w5],[w6,w24,w2,w0,w4,w3,w10],[w2,w0,w4,w3,w1,w619,w5],[w2,w0,w620,w4,w3,w1,w5],[w6,w33,w2,w0,w4,w3,w10],[w2,w0,w104,w3,w1,w10,w5],[w117,w2,w0,w3,w1,w10,w5],[w60,w2,w0,w4,w3,w1,w10],[w6,w2,w55,w0,w4,w3,w10],[w92,w0,w4,w3,w1,w10,w5],[w50,w2,w4,w3,w1,w13,w5],[w6,w2,w0,w4,w3,w10,w13],[w35,w0,w4,w3,w1,w10,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_7 : LevelN true s25_T 6 s25_d_6_7 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 149 [16109127319292473823,4030944892889819633,17940383299918098911,2160867865505034719,16082338738455048927,3310849189669107185,17473847767057305344,2160586390510993306,17424340831299559375,3310264126353313837,3313435056933904944,3314562739974930224,16125977091215761232,12680438917055386626,206922500375961357,206935913771563509,207160024056724219,17545862562803201757,15634878876129996714,18375494672004611503,860771229408100653,16076707258686254586,10304557430337389074,1359894870235360767,1359877278130167558,1359930054615703030,16102641218549051592,11614211319596546322,703]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_8 : List (List Nat) := [[w2,w0,w76,w3,w1,w10,w5],[w2,w0,w77,w3,w1,w10,w5],[w2,w0,w4,w65,w1,w10,w5],[w2,w0,w4,w78,w1,w10,w5],[w36,w50,w2,w4,w3,w1,w5],[w36,w6,w2,w0,w4,w3,w10],[w2,w0,w4,w41,w1,w10,w5],[w2,w38,w0,w4,w1,w10,w5],[w2,w0,w27,w4,w3,w1,w10],[w6,w22,w2,w0,w4,w3,w10],[w2,w0,w290,w3,w1,w10,w5],[w291,w2,w0,w3,w1,w10,w5],[w2,w159,w4,w3,w1,w73,w5],[w6,w2,w159,w0,w4,w3,w10],[w6,w2,w0,w4,w3,w10,w73],[w2,w0,w292,w3,w1,w10,w5],[w2,w0,w226,w3,w1,w10,w5],[w2,w0,w4,w227,w1,w10,w5],[w2,w0,w4,w293,w1,w10,w5],[w255,w50,w2,w4,w3,w1,w5],[w255,w6,w2,w0,w4,w3,w10],[w6,w50,w2,w0,w4,w3,w10],[w6,w50,w2,w0,w4,w3,w1],[w0,w4,w47,w3,w1,w10,w5],[w2,w4,w18,w3,w1,w10,w5],[w132,w2,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w188,w5],[w294,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w32,w4,w3,w10],[w2,w0,w4,w3,w621,w1,w5],[w622,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w66,w10],[w2,w0,w4,w3,w1,w623,w5],[w2,w0,w4,w3,w624,w1,w5],[w6,w45,w2,w0,w4,w3,w10],[w2,w0,w4,w3,w1,w625,w5],[w2,w0,w4,w626,w3,w1,w5],[w6,w52,w2,w0,w4,w3,w10],[w53,w2,w0,w4,w3,w1,w10],[w6,w2,w0,w49,w4,w3,w10],[w126,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w54,w1,w10,w5],[w68,w2,w0,w4,w1,w10,w5],[w6,w2,w0,w4,w3,w10,w26],[w31,w0,w4,w3,w1,w10,w5],[w34,w6,w2,w0,w4,w3,w10],[w2,w0,w4,w57,w3,w1,w10],[w6,w46,w2,w0,w4,w3,w10],[w2,w0,w160,w3,w1,w256,w5],[w6,w2,w0,w160,w4,w3,w10],[w2,w295,w4,w3,w1,w10,w5],[w189,w2,w4,w3,w1,w10,w5],[w2,w0,w4,w296,w1,w10,w5],[w228,w2,w0,w4,w1,w10,w5],[w6,w2,w0,w4,w3,w10,w256],[w257,w258,w2,w0,w3,w1,w5],[w257,w6,w2,w0,w4,w3,w10],[w6,w258,w2,w0,w4,w3,w10],[w43,w2,w0,w4,w3,w1,w10],[w6,w2,w0,w4,w28,w3,w10],[w71,w0,w4,w3,w1,w10,w5],[w6,w2,w0,w4,w3,w10,w16],[w93,w0,w4,w3,w1,w10,w5],[w20,w6,w2,w0,w4,w3,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_8 : LevelN true s25_T 6 s25_d_6_8 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 122 [16225903289979114207,1309967099211361776,18379999118764937951,2512974704714899243,2512764697960394224,3311028492793934019,2512835066621779778,1359861677638692340,2512870250915180025,2512923027635887881,9380428557846719996,3312154392865153759,18343093310046003090,2512952653074987754,16097482607653812557,17635880614260240690,2387802736808877915,17469731453904090892,13232032291073998617,16072403907604852220,3312734936467633970,18100775211805690787,14786125894650938157,16119278043907714042,18210361030174702642,12087516225885463341,2831125495]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_9 : List (List Nat) := [[w2,w0,w4,w3,w48,w1,w10],[w6,w30,w2,w0,w4,w3,w10],[w2,w0,w4,w259,w1,w260,w5],[w6,w2,w0,w4,w259,w3,w10],[w6,w2,w0,w4,w3,w10,w260],[w2,w229,w4,w3,w1,w10,w5],[w2,w297,w4,w3,w1,w10,w5],[w2,w0,w298,w3,w1,w10,w5],[w2,w0,w230,w3,w1,w10,w5],[w261,w161,w2,w0,w4,w1,w5],[w261,w6,w2,w0,w4,w3,w10],[w6,w161,w2,w0,w4,w3,w10],[w6,w106,w0,w4,w3,w1,w10],[w6,w106,w0,w4,w3,w10],[w137,w6,w2,w0,w4,w3,w10],[w6,w2,w0,w111,w4,w3,w10],[w91,w6,w2,w0,w4,w3,w10],[w6,w2,w209,w0,w4,w3,w10],[w128,w6,w2,w0,w4,w3,w10],[w6,w2,w0,w4,w146,w3,w10],[w119,w6,w2,w0,w4,w3,w10],[w6,w2,w0,w169,w4,w3,w10],[w109,w6,w2,w0,w4,w3,w10],[w6,w2,w0,w4,w3,w98,w10],[w97,w6,w2,w0,w4,w3,w10],[w6,w2,w0,w4,w108,w3,w10],[w2,w23,w0,w94,w4,w3,w1],[w6,w9,w2,w0,w94,w4,w3],[w2,w0,w94,w7,w3,w1,w5],[w8,w2,w0,w94,w3,w1,w5],[w6,w2,w0,w94,w4,w3,w1],[w157,w2,w23,w0,w4,w3,w1],[w9,w2,w0,w191,w3,w1,w5],[w9,w192,w2,w0,w3,w1,w5],[w9,w2,w0,w4,w193,w1,w5],[w9,w194,w2,w0,w4,w1,w5],[w6,w9,w157,w2,w0,w4,w3],[w2,w23,w0,w4,w174,w3,w1],[w9,w2,w0,w4,w195,w1,w5],[w196,w9,w2,w0,w4,w1,w5],[w6,w9,w2,w0,w4,w174,w3],[w134,w2,w23,w0,w4,w3,w1],[w6,w9,w134,w2,w0,w4,w3],[w2,w23,w0,w4,w3,w175,w1],[w6,w9,w2,w0,w4,w3,w175],[w176,w2,w23,w0,w4,w3,w1],[w6,w9,w176,w2,w0,w4,w3],[w107,w9,w23,w0,w4,w3,w1],[w9,w2,w23,w0,w7,w3,w1],[w8,w9,w2,w23,w0,w3,w1],[w2,w23,w0,w627,w4,w3,w1],[w628,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w4,w629,w3,w1],[w630,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w4,w3,w631,w1],[w632,w2,w23,w0,w4,w3,w1],[w2,w23,w70,w0,w4,w3,w1],[w2,w23,w0,w4,w7,w3,w1],[w2,w23,w0,w7,w3,w1],[w62,w2,w23,w0,w4,w3,w1],[w8,w2,w23,w0,w4,w3,w1],[w8,w2,w23,w0,w3,w1],[w2,w23,w61,w0,w4,w3,w1],[w2,w23,w0,w4,w3,w15,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_9 : LevelN true s25_T 6 s25_d_6_9 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 145 [1454087067859607308,4918739158244147935,17312645538926379743,4818724011814884397,7218694345794530802,3310148884273162869,3312471054282317776,6980496057012772756,4818803420280577961,3314441379171590062,16117082205075988229,16088315766941655634,12493231267478744160,17676538793544798943,17996231476244339250,16119840994398016813,11240231366025934674,17965668107665953503,16115337356384339501,5971708432176378466,16097257474591436286,3311661812095513442,16102108053953825590,3313150332869932130,8045750789381218150,6598889158506581498,3313069188321245759,3313171186919333814,13809152147203481574,2823178017101524474,13809288662010262239,6598893579108036090,3312242355850108763,7528327]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_10 : List (List Nat) := [[w24,w2,w23,w0,w4,w3,w1],[w33,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w4,w3,w1,w13],[w36,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w32,w4,w3,w1],[w2,w23,w0,w4,w3,w66,w1],[w45,w2,w23,w0,w4,w3,w1],[w52,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w4,w3,w1,w26],[w34,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w4,w3,w1,w16],[w20,w2,w23,w0,w4,w3,w1],[w2,w0,w633,w4,w3,w1,w5],[w9,w0,w163,w4,w3,w1,w5],[w6,w9,w2,w70,w0,w4,w3],[w355,w2,w0,w4,w3,w1,w5],[w8,w9,w2,w7,w3,w1,w5],[w9,w2,w0,w4,w21,w1,w5],[w39,w9,w2,w0,w4,w1,w5],[w42,w9,w2,w0,w4,w3,w5],[w6,w9,w2,w0,w4,w7,w3],[w634,w2,w0,w7,w3,w1,w5],[w355,w2,w0,w7,w3,w1,w5],[w9,w2,w7,w3,w15,w1,w5],[w24,w9,w2,w7,w3,w1,w5],[w9,w2,w0,w21,w7,w1,w5],[w39,w9,w2,w0,w7,w1,w5],[w9,w2,w0,w69,w7,w3,w5],[w42,w9,w2,w0,w7,w3,w5],[w6,w9,w2,w0,w7,w3,w1],[w6,w9,w2,w0,w7,w3],[w635,w2,w0,w4,w3,w1,w5],[w9,w164,w0,w4,w3,w1,w5],[w6,w62,w9,w2,w0,w4,w3],[w112,w2,w0,w4,w3,w1,w5],[w9,w11,w0,w4,w3,w1,w5],[w6,w8,w9,w2,w0,w4,w3],[w8,w112,w2,w0,w3,w1,w5],[w8,w144,w2,w0,w3,w1,w5],[w8,w9,w11,w0,w3,w1,w5],[w6,w8,w9,w2,w0,w3,w1],[w6,w8,w9,w2,w0,w3],[w2,w0,w303,w4,w3,w1,w5],[w9,w0,w40,w4,w3,w1,w5],[w9,w2,w0,w129,w3,w1,w5],[w130,w9,w2,w0,w3,w1,w5],[w6,w9,w2,w61,w0,w4,w3],[w636,w2,w0,w4,w3,w1,w5],[w72,w9,w2,w0,w4,w3,w5],[w6,w9,w2,w0,w4,w3,w15],[w637,w2,w0,w4,w3,w1,w5],[w9,w133,w0,w4,w3,w1,w5],[w9,w2,w0,w131,w3,w1,w5],[w9,w2,w0,w116,w3,w1,w5],[w6,w24,w9,w2,w0,w4,w3],[w638,w2,w0,w4,w3,w1,w5],[w6,w33,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w4,w3,w13],[w9,w2,w0,w76,w3,w1,w5],[w9,w2,w0,w77,w3,w1,w5],[w9,w2,w0,w4,w65,w1,w5],[w9,w2,w0,w4,w78,w1,w5],[w36,w6,w9,w2,w0,w4,w3],[w2,w0,w4,w177,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_10 : LevelN true s25_T 6 s25_d_6_10 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 209 [17398214219609502431,3313649731014359635,3313232252798951383,9430300322527633160,5201081987607738099,18068302052819969018,11293898385194454087,12451171999105901279,13600796058470499343,18363721925500874230,18239309769827354413,14638719660418078509,9430316815341028063,13199922793446387500,8133290862320225788,9216667163670547960,17586464465031768818,3314015561141485475,3314511745267195832,3311429079635589880,3311397932071239945,6890950392680734489,12365497623896389341,18356471067929973471,3311679407047911725,8133340230753247081,3312277539271413243,17617920565807333177,16097790654985113491,17758501819460159634,10583308688619968813,16120966886251784186,18055739775488317586,16071520643764500781,15649438551953112210,3314247865071433855,15852269228509756105,13199478966377767920,935749127155716831,12894266290409962031,16114230392101171935,3039351005374119826,1023504243159615]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_11 : List (List Nat) := [[w9,w0,w4,w47,w3,w1,w5],[w9,w2,w4,w18,w3,w1,w5],[w132,w9,w2,w4,w3,w1,w5],[w6,w9,w2,w0,w32,w4,w3],[w639,w2,w0,w4,w3,w1,w5],[w6,w9,w2,w0,w4,w3,w66],[w640,w2,w0,w4,w3,w1,w5],[w9,w145,w0,w4,w3,w1,w5],[w6,w45,w9,w2,w0,w4,w3],[w641,w2,w0,w4,w3,w1,w5],[w6,w52,w9,w2,w0,w4,w3],[w9,w2,w0,w4,w54,w1,w5],[w68,w9,w2,w0,w4,w1,w5],[w6,w9,w2,w0,w4,w3,w26],[w34,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w4,w3,w16],[w20,w6,w9,w2,w0,w4,w3],[w107,w6,w9,w0,w4,w3,w1],[w6,w9,w304,w2,w0,w4,w3],[w107,w6,w9,w0,w4,w3],[w137,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w111,w4,w3],[w91,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w209,w0,w4,w3],[w128,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w4,w146,w3],[w119,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w169,w4,w3],[w109,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w4,w3,w98],[w97,w6,w9,w2,w0,w4,w3],[w6,w9,w2,w0,w4,w108,w3],[w642,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w163,w4,w3,w1],[w643,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w356],[w2,w644,w0,w4,w3,w1,w5],[w2,w645,w0,w4,w3,w1],[w2,w0,w4,w3,w646,w1,w5],[w43,w2,w70,w0,w4,w3,w1],[w647,w2,w0,w4,w3,w1,w5],[w2,w648,w0,w4,w3,w1,w5],[w2,w649,w0,w4,w3,w1,w5],[w2,w70,w80,w4,w3,w1,w5],[w2,w70,w0,w4,w3,w48,w1],[w6,w2,w650,w0,w4,w3,w1],[w2,w0,w4,w3,w1,w357,w5],[w8,w59,w2,w0,w3,w1,w5],[w59,w2,w0,w32,w3,w1,w5],[w34,w59,w2,w0,w3,w1,w5],[w6,w59,w2,w0,w4,w3,w1],[w2,w11,w0,w7,w3,w1,w5],[w11,w0,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w25,w5],[w2,w0,w63,w7,w3,w1,w5],[w8,w2,w7,w3,w15,w1,w5],[w8,w33,w2,w7,w3,w1,w5],[w8,w2,w7,w3,w1,w13,w5],[w8,w22,w2,w7,w3,w1,w5],[w8,w2,w0,w21,w1,w5],[w39,w8,w2,w0,w1,w5],[w8,w2,w0,w69,w3,w1,w5],[w42,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w7,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_11 : LevelN true s25_T 6 s25_d_6_11 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 230 [10685403641057104113,6498129521478073871,3312013655044651391,11736105726495290682,3312295129924644341,12863089514247928442,16084656634601287164,3312576607457823138,17867483958085173146,16127968554520659981,13415645815310776994,18348473960028218079,8268831707396831789,6410187615021150943,17839567262264763103,3311468299586317101,12272162946950553435,18064746912920679135,14640634281865165613,18099402521685208570,17420732241127981791,3311204415573732397,17781020181844175948,17925135191328348173,5201077756592384013,10020697924429355895,16069472370096286963,4391312774166199234,17018539765890473979,16072815989560258332,17497292814129426642,7710810371858825804,1870669292185703135,2408566928213873170,9653975429082479857,9653571337976529631,2205564447758064418,15195089265187739343,17816147402024529149,6561952464019333747,4480501285433500383,5545306488826622267,14964605932547208207,11]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_12 : List (List Nat) := [[w8,w2,w7,w28,w3,w1,w5],[w8,w2,w7,w3,w1,w16,w5],[w20,w8,w2,w7,w3,w1,w5],[w30,w8,w2,w7,w3,w1,w5],[w6,w8,w2,w7,w3,w1],[w2,w49,w7,w3,w15,w1,w5],[w34,w2,w7,w3,w15,w1,w5],[w2,w4,w7,w28,w15,w1,w5],[w6,w2,w4,w7,w3,w15,w1],[w24,w2,w49,w7,w3,w1,w5],[w34,w24,w2,w7,w3,w1,w5],[w20,w24,w2,w4,w7,w1,w5],[w6,w24,w2,w4,w7,w3,w1],[w2,w0,w4,w21,w1,w13,w5],[w39,w2,w0,w4,w1,w13,w5],[w2,w0,w4,w69,w3,w13,w5],[w42,w2,w0,w4,w3,w13,w5],[w2,w0,w4,w7,w41,w1,w5],[w2,w38,w0,w4,w7,w1,w5],[w2,w0,w27,w4,w7,w3,w1],[w22,w2,w0,w4,w21,w1,w5],[w39,w22,w2,w0,w4,w1,w5],[w42,w22,w2,w0,w4,w3,w5],[w2,w0,w47,w7,w3,w1,w5],[w0,w47,w7,w3,w1,w5],[w2,w0,w18,w7,w3,w1,w5],[w2,w18,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w58,w5],[w153,w2,w0,w7,w3,w1,w5],[w30,w2,w0,w32,w7,w1,w5],[w6,w2,w0,w32,w7,w3,w1],[w2,w145,w0,w7,w3,w1,w5],[w2,w0,w150,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w110,w5],[w2,w0,w7,w3,w262,w1,w5],[w45,w2,w0,w7,w28,w1,w5],[w6,w45,w2,w0,w7,w3,w1],[w2,w0,w149,w7,w3,w1,w5],[w2,w0,w88,w7,w3,w1,w5],[w53,w2,w0,w7,w3,w1],[w42,w2,w0,w49,w3,w1,w5],[w6,w2,w0,w49,w7,w3,w1],[w2,w31,w0,w7,w3,w1,w5],[w31,w0,w7,w3,w1,w5],[w2,w0,w84,w7,w3,w1,w5],[w34,w6,w2,w0,w7,w3,w1],[w6,w2,w0,w4,w21,w1],[w6,w39,w2,w0,w4,w1],[w2,w0,w4,w358,w3,w1,w5],[w105,w2,w0,w4,w3,w1],[w42,w81,w0,w4,w3,w1,w5],[w2,w81,w0,w4,w3,w1,w5],[w81,w0,w4,w3,w1,w5],[w42,w155,w0,w4,w3,w1,w5],[w42,w6,w2,w0,w4,w3,w1],[w2,w4,w7,w3,w82,w1,w5],[w242,w2,w0,w4,w3,w1,w5],[w43,w2,w0,w4,w7,w3,w1],[w2,w0,w4,w359,w3,w1,w5],[w2,w51,w4,w7,w3,w1,w5],[w2,w0,w4,w179,w3,w1,w5],[w2,w0,w4,w238,w3,w1,w5],[w2,w0,w4,w7,w3,w48,w1],[w128,w6,w2,w0,w7,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_12 : LevelN true s25_T 6 s25_d_6_12 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 231 [16111314166533921999,8034695388519274466,7735824250786287504,13021172300876263951,13399893218136030932,17345942906936882320,11371569465434234833,17848344952526660319,14948560111130179436,16073116172154805496,3399654643612795378,12731983112438675907,1509514287569421248,49839458387740969,3312691717115415305,3312036829731200863,4680632954919247759,13399017578705302431,16109571655297084923,16081781135798905842,1636690656987625417,16070168098012867057,18150314712784305906,4467556398385589805,10106341463245762816,2159396554796911500,5439076957750542207,17428855016371523195,2158763038756031480,4466645171180975519,16077918787405335312,4464197389510292227,12826605006034680368,2310663936936914416,17478638254002865119,1005445522841107206,41]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_13 : List (List Nat) := [[w6,w2,w0,w169,w7,w3,w1],[w6,w2,w0,w4,w360,w3,w1],[w2,w0,w7,w3,w1,w357,w5],[w2,w651,w0,w7,w3,w1,w5],[w59,w2,w7,w3,w15,w1,w5],[w24,w59,w2,w7,w3,w1,w5],[w59,w2,w0,w21,w3,w1,w5],[w59,w2,w0,w21,w1,w5],[w42,w59,w2,w0,w3,w1,w5],[w6,w59,w2,w0,w7,w3,w1],[w147,w2,w0,w7,w3,w1,w5],[w2,w7,w3,w15,w1,w13,w5],[w22,w2,w7,w3,w15,w1,w5],[w2,w0,w21,w7,w15,w1,w5],[w2,w0,w7,w28,w15,w1,w5],[w2,w0,w7,w3,w118,w1,w5],[w72,w2,w0,w7,w3,w1,w5],[w6,w2,w0,w7,w3,w15,w1],[w2,w21,w7,w15,w1,w5],[w2,w69,w7,w3,w15,w1,w5],[w42,w2,w7,w3,w15,w1,w5],[w2,w7,w28,w15,w1,w5],[w6,w2,w7,w3,w15,w1],[w2,w83,w7,w3,w1,w5],[w24,w2,w21,w7,w1,w5],[w24,w2,w69,w7,w3,w1,w5],[w42,w24,w2,w7,w3,w1,w5],[w20,w24,w2,w7,w1,w5],[w6,w24,w2,w7,w3,w1],[w2,w148,w0,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w122,w5],[w2,w0,w210,w7,w3,w1,w5],[w39,w33,w2,w0,w7,w1,w5],[w30,w33,w2,w0,w7,w1,w5],[w6,w33,w2,w0,w7,w3,w1],[w92,w2,w0,w7,w3,w1,w5],[w22,w2,w7,w3,w1,w13,w5],[w2,w0,w21,w7,w1,w13,w5],[w39,w2,w0,w7,w1,w13,w5],[w2,w0,w69,w7,w3,w13,w5],[w42,w2,w0,w7,w3,w13,w5],[w6,w2,w0,w7,w3,w1,w13],[w2,w87,w0,w7,w3,w1,w5],[w22,w2,w0,w7,w41,w1,w5],[w2,w0,w7,w41,w1,w5],[w22,w2,w38,w0,w7,w1,w5],[w2,w38,w0,w7,w1,w5],[w22,w2,w0,w27,w7,w3,w1],[w2,w0,w27,w7,w3,w1],[w22,w2,w0,w21,w7,w1,w5],[w39,w22,w2,w0,w7,w1,w5],[w22,w2,w0,w69,w7,w3,w5],[w42,w22,w2,w0,w7,w3,w5],[w6,w22,w2,w0,w7,w3,w1],[w2,w0,w7,w56,w3,w1,w5],[w0,w7,w56,w3,w1,w5],[w2,w0,w7,w3,w1,w114,w5],[w113,w2,w0,w7,w3,w1,w5],[w39,w2,w0,w21,w1,w5],[w2,w0,w21,w7,w1,w16,w5],[w30,w2,w0,w21,w7,w1,w5],[w6,w2,w0,w21,w7,w3,w1],[w2,w0,w21,w7,w56,w1,w5],[w0,w21,w7,w56,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_13 : LevelN true s25_T 6 s25_d_6_13 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 335 [835611709282563119,17073937357767696235,9654541324684949899,18147540432957340093,13821459561737855037,833360268935314936,1081954489704829113,4463089081018702857,4463544504125754129,833412995095661361,7007030422261330105,17875877557391791071,17346165894218223933,4463261552557928765,10429795637963328465,1081495026281679627,2157804686022950386,17803819596625448942,161550907164827424,4463951096913457679,2206413699932023874,18008877028193066988,17952438384158798397,17008701528363082301,17343567927752834767,13394336399191163453,16069756061415887344,16091992558403383603,4463276223288619571,4465674438825282355,2374979518503051122,15112430940746546463,1144545415358520830,10967355168309321970,7849936044984749067,18028998974102172080,10609910727574270781,18001800288941362380,17312927267405423421,17992518086590927933,16099036325830975372,4465828220725230387,4464549232466664416,6070281379357384548,3388470397326869471,16137310006115529460,17566767746098385987,13884795648622719037,16071952426524725475,4466519558525418051,16446572662152360626,10399902204633093087,10428378554606095115,16079326151299762955,4890789708789750083,16100718251136205052,4467363983992421923,4989417757221895461,821130611108601746,16122054593570708235,16085878470138181459,3188444758931795]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_14 : List (List Nat) := [[w245,w0,w21,w7,w1,w5],[w2,w0,w21,w18,w7,w1,w5],[w2,w21,w18,w7,w1,w5],[w2,w0,w21,w7,w1,w114,w5],[w113,w2,w0,w21,w7,w1,w5],[w6,w2,w0,w21,w7,w1],[w2,w244,w0,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w361,w5],[w2,w0,w7,w3,w362,w1,w5],[w39,w2,w0,w7,w28,w1,w5],[w20,w39,w2,w0,w7,w1,w5],[w6,w39,w2,w0,w7,w3,w1],[w39,w2,w244,w0,w7,w1,w5],[w39,w2,w0,w150,w7,w1,w5],[w39,w2,w0,w7,w1,w361,w5],[w39,w2,w0,w7,w362,w1,w5],[w6,w39,w2,w0,w7,w1],[w2,w0,w7,w358,w3,w1,w5],[w42,w2,w0,w69,w3,w1,w5],[w105,w2,w0,w69,w7,w3,w1],[w105,w2,w0,w7,w3,w1],[w6,w2,w0,w69,w7,w3,w1],[w42,w81,w0,w7,w3,w1,w5],[w2,w81,w0,w7,w3,w1,w5],[w81,w0,w7,w3,w1,w5],[w42,w155,w0,w7,w3,w1,w5],[w42,w6,w2,w0,w7,w3,w1],[w2,w0,w7,w3,w96,w1,w5],[w2,w0,w7,w3,w82,w1,w5],[w2,w7,w3,w82,w1,w5],[w242,w2,w0,w7,w3,w1,w5],[w43,w2,w0,w7,w3,w1],[w2,w0,w7,w28,w1,w16,w5],[w6,w2,w0,w7,w28,w3,w1],[w71,w2,w0,w7,w3,w1,w5],[w123,w2,w0,w7,w3,w1,w5],[w2,w0,w359,w7,w3,w1,w5],[w6,w2,w0,w7,w3,w1,w16],[w2,w93,w0,w7,w3,w1,w5],[w2,w0,w51,w7,w3,w1,w5],[w2,w51,w7,w3,w1,w5],[w2,w0,w179,w7,w3,w1,w5],[w20,w30,w2,w0,w7,w1,w5],[w20,w6,w2,w0,w7,w3,w1],[w2,w120,w0,w7,w3,w1,w5],[w2,w0,w80,w7,w3,w1,w5],[w2,w0,w238,w7,w3,w1,w5],[w2,w0,w7,w3,w48,w1],[w6,w30,w2,w0,w7,w3,w1],[w6,w2,w106,w0,w7,w3,w1],[w107,w6,w2,w0,w7,w3,w1],[w6,w2,w0,w111,w7,w3,w1],[w91,w6,w2,w0,w7,w3,w1],[w652,w6,w2,w0,w7,w3,w1],[w6,w2,w0,w360,w7,w3,w1],[w109,w6,w2,w0,w7,w3,w1],[w6,w2,w0,w7,w3,w98,w1],[w97,w6,w2,w0,w7,w3,w1],[w6,w2,w0,w7,w108,w3,w1],[w653,w2,w0,w4,w3,w1,w5],[w6,w2,w164,w0,w4,w3,w1],[w654,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w363],[w2,w0,w4,w655,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_14 : LevelN true s25_T 6 s25_d_6_14 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 248 [16112484236903922877,4466537148307256464,6043718118458777557,16139787308160118964,6043561976906430979,4463177044267497886,16108274422659669877,14466516241319064163,18227401759808372216,17321934573935587807,5414802248298390077,12623009446347498463,10574220961326030738,17962112293572244191,4464865892638676541,2373976631389420662,4465249022026863583,7196607690611166086,13131926724971585433,12849859494411213980,5457514487499136500,7729008395029986800,16129692642725284715,13773097831612330466,4465517144914654388,16114229097267388374,7196723883468960051,4683571947038964927,7196483654157383471,176730101313962261,17993770231408090913,18214355552611036717,1956600692317566781,6632431130749445087,12708033009022316299,4464320532438203888,12840675067968085847,7439370937989283312,17921920646637723419,16111916815812759085,2375526617715544915,17911061544644379359,16111414329246476333,12181660915174603152,1004790298221672239,2376933991349854137,3310165783375279071,248]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_15 : List (List Nat) := [[w656,w2,w0,w4,w3,w1],[w62,w2,w4,w28,w15,w1,w5],[w6,w62,w2,w4,w3,w15,w1],[w2,w0,w4,w3,w657,w1,w5],[w62,w2,w4,w3,w82,w1,w5],[w43,w62,w2,w0,w4,w3,w1],[w2,w0,w4,w658,w3,w1,w5],[w659,w2,w0,w4,w3,w1,w5],[w62,w2,w51,w4,w3,w1,w5],[w660,w2,w0,w4,w3,w1,w5],[w62,w2,w0,w4,w3,w48,w1],[w6,w661,w2,w0,w4,w3,w1],[w166,w2,w0,w4,w3,w1,w5],[w52,w2,w11,w0,w3,w1,w5],[w2,w11,w0,w3,w1,w26,w5],[w6,w2,w11,w0,w4,w3,w1],[w364,w11,w0,w4,w3,w1,w5],[w11,w0,w4,w3,w365,w1,w5],[w247,w11,w0,w4,w3,w1,w5],[w366,w11,w0,w4,w3,w1,w5],[w203,w11,w0,w4,w3,w1,w5],[w11,w0,w4,w3,w1,w115,w5],[w166,w11,w0,w4,w3,w1,w5],[w144,w11,w0,w4,w3,w1,w5],[w11,w0,w4,w3,w15,w1,w5],[w33,w11,w0,w4,w3,w1,w5],[w11,w0,w4,w3,w1,w13,w5],[w22,w11,w0,w4,w3,w1,w5],[w52,w11,w0,w3,w1,w5],[w11,w0,w3,w1,w26,w5],[w11,w0,w4,w28,w3,w1,w5],[w11,w0,w4,w3,w1,w16,w5],[w20,w11,w0,w4,w3,w1,w5],[w30,w11,w0,w4,w3,w1,w5],[w6,w11,w0,w4,w3,w1],[w201,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w25,w13,w5],[w22,w2,w0,w4,w3,w25,w5],[w46,w2,w0,w3,w1,w25,w5],[w2,w0,w4,w28,w3,w25,w5],[w20,w2,w0,w4,w3,w25,w5],[w2,w0,w4,w85,w1,w25,w5],[w100,w2,w0,w4,w1,w25,w5],[w6,w2,w0,w4,w3,w1,w25],[w6,w2,w0,w4,w3,w25],[w2,w0,w202,w4,w3,w1,w5],[w2,w0,w63,w4,w3,w13,w5],[w197,w2,w0,w4,w3,w1],[w20,w2,w0,w63,w4,w3,w5],[w6,w2,w0,w63,w4,w3],[w8,w2,w0,w4,w41,w1,w5],[w8,w2,w38,w0,w4,w1,w5],[w8,w2,w0,w27,w4,w3,w1],[w8,w263,w2,w0,w3,w1,w5],[w8,w170,w2,w0,w3,w1,w5],[w8,w2,w0,w3,w367,w1,w5],[w264,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w3,w66,w1],[w8,w2,w207,w0,w3,w1,w5],[w8,w2,w0,w125,w3,w1,w5],[w8,w2,w0,w3,w1,w165,w5],[w8,w2,w0,w368,w3,w1,w5],[w6,w52,w8,w2,w0,w3,w1],[w8,w126,w2,w0,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_15 : LevelN true s25_T 6 s25_d_6_15 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 197 [1012163520853908343,3312078065711856409,4257514569977749264,1279368760968289531,4463413834169577855,18093279667053387767,17547113937096524060,9502572200305182781,17420235705055460853,17835344216664628269,17560583348096305213,13964400063680391229,16734810533215616497,2040974523001223995,1818874883094909919,17373792494666552287,17420235708351638320,7583497384210684221,3164882069120792335,13028746862310711149,17488202892916421298,762198611218368829,3679181175634236383,16134495271354471391,3168631964159818643,17911906137012019063,4466326042179226925,16102350254066884569,4463830124524123602,17677391389398392602,9502451171569137725,17928647133237939704,11310132122718541885,4464091834536031666,17704956216364364456,62341995069]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_16 : List (List Nat) := [[w8,w89,w2,w0,w3,w1,w5],[w8,w2,w0,w54,w1,w5],[w68,w8,w2,w0,w1,w5],[w6,w8,w2,w0,w3,w1,w26],[w8,w2,w211,w0,w3,w1,w5],[w8,w2,w0,w90,w3,w1,w5],[w8,w2,w0,w57,w3,w1],[w6,w46,w8,w2,w0,w3,w1],[w2,w0,w4,w3,w198,w1,w5],[w43,w8,w2,w0,w4,w3,w1],[w2,w0,w248,w4,w3,w1,w5],[w199,w2,w0,w4,w3,w1,w5],[w249,w2,w0,w4,w3,w1,w5],[w8,w2,w80,w4,w3,w1,w5],[w8,w2,w0,w4,w3,w48,w1],[w6,w250,w2,w0,w4,w3,w1],[w6,w8,w2,w0,w146,w3,w1],[w119,w6,w8,w2,w0,w3,w1],[w2,w11,w0,w86,w3,w1,w5],[w2,w11,w0,w3,w1,w25,w5],[w8,w2,w203,w0,w3,w1,w5],[w166,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w11,w0,w3,w1],[w11,w0,w86,w3,w1,w5],[w11,w0,w3,w1,w25,w5],[w8,w11,w0,w254,w3,w1,w5],[w8,w64,w11,w0,w3,w1,w5],[w8,w364,w11,w0,w3,w1,w5],[w8,w11,w0,w3,w365,w1,w5],[w247,w8,w11,w0,w3,w1,w5],[w8,w366,w11,w0,w3,w1,w5],[w8,w203,w11,w0,w3,w1,w5],[w8,w11,w0,w3,w1,w115,w5],[w166,w8,w11,w0,w3,w1,w5],[w8,w144,w11,w0,w3,w1,w5],[w8,w11,w0,w3,w15,w1,w5],[w8,w33,w11,w0,w3,w1,w5],[w8,w11,w0,w3,w1,w13,w5],[w8,w22,w11,w0,w3,w1,w5],[w8,w11,w0,w28,w3,w1,w5],[w8,w11,w0,w3,w1,w16,w5],[w20,w8,w11,w0,w3,w1,w5],[w30,w8,w11,w0,w3,w1,w5],[w6,w8,w11,w0,w3,w1],[w8,w74,w0,w3,w15,w1,w5],[w8,w33,w74,w0,w3,w1,w5],[w8,w74,w0,w3,w1,w13,w5],[w8,w22,w74,w0,w3,w1,w5],[w8,w74,w0,w28,w3,w1,w5],[w8,w74,w0,w3,w1,w16,w5],[w20,w8,w74,w0,w3,w1,w5],[w30,w8,w74,w0,w3,w1,w5],[w6,w8,w74,w0,w3,w1],[w8,w662,w2,w0,w3,w1,w5],[w8,w33,w2,w0,w212,w1,w5],[w20,w8,w2,w0,w212,w1,w5],[w8,w2,w0,w3,w663,w1,w5],[w664,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w3,w212,w1],[w8,w2,w0,w665,w3,w1,w5],[w8,w2,w0,w86,w15,w1,w5],[w8,w2,w0,w3,w1,w331,w5],[w8,w666,w2,w0,w3,w1,w5],[w8,w2,w0,w86,w1,w16,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_16 : LevelN true s25_T 6 s25_d_6_16 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 262 [16129428704591840223,7655541173992353939,2814592514306581471,2971805811359759858,12267235442251415029,724505275803022002,17623675236240823263,17295760867921747958,4463671497712500269,10655331016974040937,1877434400446758399,16077352703654073311,12747985459884195235,4464986953295968698,17004659159321321450,9502326099509459771,4463371997765562826,4464109427405172523,4464672377358593867,12961231350860603243,14678321537102361529,15798060917372501489,5980696604477093167,14114030809565414367,6646737747169787378,16085603859815646175,12762140571271559363,16139578480693039859,18311056315290729155,13564271104135246207,16135232248776744763,18429820370336743107,12766928627516247357,4467204224284573171,1275608572374540093,15865606644979893215,16077714188835402719,18354090287690546099,4463928254962564413,17387058929604750283,15798052651489406269,18356598224352695263,17000312281056140605,4463828982557387755,3124440358660811643,18401511530921451307,16420092290659253565,17383399725111173873,16420092302420037181,4680003979041563381,12795587992050543403,17556120972362137077,11808204293129837373,17632682699384008964,112]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_17 : List (List Nat) := [[w6,w8,w2,w0,w86,w3,w1],[w2,w0,w63,w3,w1,w25,w5],[w8,w201,w2,w0,w3,w1,w5],[w8,w2,w0,w3,w25,w13,w5],[w8,w22,w2,w0,w3,w25,w5],[w8,w2,w0,w28,w3,w25,w5],[w20,w8,w2,w0,w3,w25,w5],[w8,w2,w0,w85,w1,w25,w5],[w8,w2,w0,w85,w1,w5],[w100,w8,w2,w0,w1,w25,w5],[w100,w8,w2,w0,w1,w5],[w6,w8,w2,w0,w3,w1,w25],[w6,w8,w2,w0,w3,w25],[w8,w2,w0,w202,w3,w1,w5],[w8,w2,w0,w63,w3,w13,w5],[w8,w22,w2,w0,w63,w3,w5],[w8,w197,w2,w0,w63,w3,w1],[w8,w197,w2,w0,w3,w1],[w8,w2,w0,w63,w28,w3,w5],[w20,w8,w2,w0,w63,w3,w5],[w6,w8,w2,w0,w63,w3,w1],[w6,w8,w2,w0,w63,w3],[w8,w147,w2,w0,w3,w1,w5],[w8,w2,w0,w28,w15,w1,w5],[w8,w2,w0,w3,w118,w1,w5],[w72,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w3,w15,w1],[w8,w2,w148,w0,w3,w1,w5],[w8,w2,w0,w3,w1,w122,w5],[w8,w2,w0,w210,w3,w1,w5],[w8,w33,w2,w3,w1,w13,w5],[w30,w8,w33,w2,w0,w1,w5],[w6,w8,w33,w2,w0,w3,w1],[w8,w92,w2,w0,w3,w1,w5],[w8,w22,w2,w3,w1,w13,w5],[w6,w8,w2,w0,w3,w1,w13],[w8,w2,w87,w0,w3,w1,w5],[w8,w22,w2,w0,w41,w1,w5],[w8,w2,w0,w41,w1,w5],[w8,w22,w2,w38,w0,w1,w5],[w8,w2,w38,w0,w1,w5],[w8,w22,w2,w0,w27,w3,w1],[w8,w2,w0,w27,w3,w1],[w6,w8,w22,w2,w0,w3,w1],[w8,w2,w0,w3,w198,w1,w5],[w8,w2,w0,w3,w96,w1,w5],[w8,w2,w0,w3,w82,w1,w5],[w43,w8,w2,w0,w3,w1],[w8,w2,w0,w28,w1,w16,w5],[w6,w8,w2,w0,w28,w3,w1],[w8,w2,w0,w248,w3,w1,w5],[w8,w71,w2,w0,w3,w1,w5],[w8,w123,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w3,w1,w16],[w8,w199,w2,w0,w3,w1,w5],[w8,w2,w93,w0,w3,w1,w5],[w8,w2,w0,w51,w3,w1,w5],[w20,w30,w8,w2,w0,w1,w5],[w20,w6,w8,w2,w0,w3,w1],[w8,w249,w2,w0,w3,w1,w5],[w8,w2,w120,w0,w3,w1,w5],[w8,w2,w0,w80,w3,w1,w5],[w8,w2,w80,w3,w1,w5],[w8,w2,w0,w3,w48,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_17 : LevelN true s25_T 6 s25_d_6_17 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 183 [11402543489155052511,12555468086138549215,13610968562855044063,16117234342957408026,18103904957365288419,16420104716214657807,16911284740084857279,17572798622054904051,18320072516799577586,6582902830954378207,1021011161864462123,18207928215198290655,17298112854412467773,17722754170997418557,13101779586643619645,16071673578824603061,11592141462102522083,17489112387721760244,6632654313529249341,4463259911445536603,14933362121607212479,11239279186687347883,17713748046728066015,5615994093702217021,16077936422826257168,10155867708470457092,16094843888122191627,351100849910313988,4464675837163097589,16419980471439777791,8015839867908627697,16073432778588248923,16071584344862226180,16113103167326042116,18222653757457298147,16094191581541662525,13250398512098228947,3158113352367864240,17448321406700747440,16131117588638834765,6278051460579]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_18 : List (List Nat) := [[w6,w30,w8,w2,w0,w3,w1],[w6,w8,w250,w2,w0,w3,w1],[w204,w6,w8,w2,w0,w3,w1],[w6,w8,w2,w106,w0,w3,w1],[w107,w6,w8,w2,w0,w3,w1],[w6,w8,w2,w0,w111,w3,w1],[w91,w6,w8,w2,w0,w3,w1],[w109,w6,w8,w2,w0,w3,w1],[w6,w8,w2,w0,w3,w98,w1],[w97,w6,w8,w2,w0,w3,w1],[w6,w8,w2,w0,w108,w3,w1],[w369,w2,w0,w4,w3,w1,w5],[w45,w2,w0,w40,w4,w1,w5],[w2,w0,w40,w4,w1,w16,w5],[w6,w2,w0,w40,w4,w3,w1],[w0,w667,w40,w4,w3,w1,w5],[w0,w40,w4,w668,w3,w1,w5],[w669,w0,w40,w4,w3,w1,w5],[w670,w0,w40,w4,w3,w1,w5],[w0,w671,w40,w4,w3,w1,w5],[w0,w40,w4,w3,w1,w186,w5],[w369,w0,w40,w4,w3,w1,w5],[w336,w0,w40,w4,w3,w1,w5],[w45,w0,w40,w4,w1,w5],[w0,w40,w49,w4,w3,w1,w5],[w0,w40,w4,w3,w1,w26,w5],[w34,w0,w40,w4,w3,w1,w5],[w46,w0,w40,w4,w3,w1,w5],[w0,w40,w4,w1,w16,w5],[w6,w0,w40,w4,w3,w1],[w6,w2,w0,w129,w3,w1],[w6,w130,w2,w0,w3,w1],[w337,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w265],[w6,w2,w0,w4,w3,w265],[w2,w338,w0,w4,w3,w1,w5],[w2,w672,w0,w4,w3,w1],[w45,w167,w2,w0,w4,w1,w5],[w6,w167,w2,w0,w4,w3],[w2,w61,w0,w4,w1,w110,w5],[w6,w45,w2,w61,w0,w4,w1],[w2,w0,w4,w673,w3,w1,w5],[w53,w2,w61,w0,w4,w3,w1],[w674,w2,w0,w4,w3,w1,w5],[w31,w61,w0,w4,w3,w1,w5],[w2,w675,w0,w4,w3,w1,w5],[w2,w0,w676,w4,w3,w1,w5],[w2,w61,w90,w4,w3,w1,w5],[w2,w61,w0,w4,w57,w3,w1],[w251,w2,w0,w4,w1,w5],[w6,w2,w61,w0,w4,w1,w16],[w6,w2,w677,w0,w4,w3,w1],[w97,w6,w2,w61,w0,w4,w1],[w2,w0,w4,w3,w1,w678,w5],[w6,w147,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w118,w13,w5],[w72,w2,w0,w4,w3,w13,w5],[w2,w0,w27,w4,w3,w15,w1],[w72,w22,w2,w0,w4,w3,w5],[w2,w4,w88,w3,w15,w1,w5],[w679,w2,w0,w4,w3,w1,w5],[w53,w2,w0,w4,w3,w15,w1],[w2,w0,w4,w3,w118,w26,w5],[w72,w2,w0,w4,w3,w26,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_18 : LevelN true s25_T 6 s25_d_6_18 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 196 [17572794715059167455,18231943208537077171,16109162556813179405,17419365767290666242,16136483190584871437,17418411391031570452,3310355782781833549,15311547268831756185,1503937495739724528,5617412942983155186,5617412881341800257,5617185930740031329,17854460339212324225,17658403973635219789,1504150933248196941,5833301775777467726,1007892471184631007,2471896911163166097,1099526985250710751,5617419058729930997,8872739956655618929,12190680154163901823,17761998241328225131,13343585234816035687,13052802931235300575,16076473494393450929,8889438121323525924,16263999510021743839,5618263485341104049,17330500029581156210,1503956073916121421,491259535258963453,9867427324554960644,2657038353195385522,6303845743516077564,17592432240766035167,1223839868199080525,78495]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_19 : List (List Nat) := [[w2,w0,w4,w3,w680,w1,w5],[w31,w0,w4,w3,w15,w1,w5],[w2,w84,w4,w3,w15,w1,w5],[w2,w0,w4,w3,w681,w1,w5],[w2,w0,w682,w4,w3,w1,w5],[w2,w0,w4,w57,w3,w15,w1],[w72,w46,w2,w0,w4,w3,w5],[w2,w0,w4,w96,w15,w1,w5],[w127,w2,w0,w4,w1,w5],[w72,w2,w0,w4,w28,w1,w5],[w6,w2,w0,w4,w28,w15,w1],[w2,w0,w4,w3,w683,w1,w5],[w187,w2,w0,w4,w3,w1],[w2,w684,w0,w4,w3,w1,w5],[w72,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w4,w108,w15,w1],[w6,w2,w0,w4,w3,w685,w1],[w686,w2,w0,w4,w3,w1,w5],[w2,w133,w0,w32,w4,w1,w5],[w20,w2,w133,w0,w4,w1,w5],[w6,w2,w133,w0,w4,w3,w1],[w6,w2,w0,w131,w3,w1],[w6,w2,w0,w116,w3,w1],[w687,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w370],[w2,w0,w4,w3,w688,w1,w5],[w2,w0,w32,w4,w252,w1,w5],[w689,w2,w0,w4,w3,w1],[w24,w2,w4,w18,w1,w5],[w24,w2,w0,w4,w1,w58,w5],[w6,w24,w2,w0,w32,w4,w1],[w2,w0,w4,w690,w3,w1,w5],[w24,w2,w4,w88,w3,w1,w5],[w24,w53,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w691,w1,w5],[w692,w2,w0,w4,w3,w1,w5],[w24,w31,w0,w4,w3,w1,w5],[w24,w2,w84,w4,w3,w1,w5],[w693,w2,w0,w4,w3,w1,w5],[w24,w2,w0,w4,w57,w3,w1],[w20,w6,w24,w2,w0,w4,w1],[w6,w694,w2,w0,w4,w3,w1],[w109,w6,w24,w2,w0,w4,w1],[w695,w2,w0,w4,w3,w1,w5],[w6,w2,w148,w0,w4,w3,w1],[w696,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w122,w13,w5],[w22,w2,w0,w4,w3,w122,w5],[w30,w2,w0,w4,w1,w122,w5],[w6,w2,w0,w4,w3,w1,w122],[w2,w0,w697,w4,w3,w1,w5],[w2,w0,w210,w4,w3,w13,w5],[w243,w2,w0,w4,w3,w1],[w33,w2,w0,w27,w4,w3,w1],[w2,w0,w4,w698,w3,w1,w5],[w53,w33,w2,w0,w4,w3,w1],[w2,w0,w699,w4,w3,w1,w5],[w700,w2,w0,w4,w3,w1,w5],[w33,w31,w0,w4,w3,w1,w5],[w701,w2,w0,w4,w3,w1,w5],[w33,w2,w90,w4,w3,w1,w5],[w33,w2,w0,w4,w57,w3,w1],[w33,w2,w120,w0,w4,w1,w5],[w6,w30,w33,w2,w0,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_19 : LevelN true s25_T 6 s25_d_6_19 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 121 [4467500444708384242,6692698677596609729,5616255152121241436,2656844770476875523,89497159190542223,17375978060510786527,2543955449315529549,4696682113263243999,9796653781985628895,10583284499317176447,5616748178724533950,5616465611794472755,3094875503803865379,17741050381002708799,7155644450664825677,16009717554814072031,139099155014361324,11525360152978058244,6481155810910927796,17572908573190631495,3418241025045036]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_20 : List (List Nat) := [[w6,w702,w2,w0,w4,w3,w1],[w6,w33,w2,w0,w4,w98,w1],[w2,w208,w4,w3,w1,w13,w5],[w6,w2,w0,w208,w4,w3,w1],[w2,w0,w104,w3,w1,w16,w5],[w20,w2,w0,w104,w3,w1,w5],[w6,w2,w0,w104,w3,w1],[w117,w2,w0,w3,w1,w16,w5],[w20,w117,w2,w0,w3,w1,w5],[w6,w117,w2,w0,w3,w1],[w60,w2,w703,w0,w4,w3,w1],[w60,w2,w0,w4,w704,w3,w1],[w60,w2,w705,w0,w4,w3,w1],[w60,w2,w0,w4,w3,w706,w1],[w60,w2,w707,w0,w4,w3,w1],[w60,w2,w0,w32,w4,w3,w1],[w60,w2,w0,w4,w3,w66,w1],[w45,w60,w2,w0,w4,w3,w1],[w52,w60,w2,w0,w4,w3,w1],[w60,w2,w0,w4,w3,w1,w26],[w34,w60,w2,w0,w4,w3,w1],[w60,w2,w0,w4,w3,w1,w16],[w20,w60,w2,w0,w4,w3,w1],[w205,w2,w4,w3,w1,w13,w5],[w205,w2,w4,w3,w1,w5],[w55,w0,w4,w47,w3,w1,w5],[w2,w0,w4,w708,w3,w1,w5],[w2,w55,w4,w18,w3,w1,w5],[w709,w2,w0,w4,w3,w1,w5],[w2,w0,w710,w4,w3,w1,w5],[w2,w55,w0,w4,w3,w110,w5],[w2,w0,w711,w4,w3,w1,w5],[w712,w2,w0,w4,w3,w1,w5],[w2,w55,w0,w4,w54,w1,w5],[w68,w2,w55,w0,w4,w1,w5],[w6,w2,w55,w0,w4,w3,w26],[w31,w55,w0,w4,w3,w1,w5],[w2,w0,w713,w4,w3,w1,w5],[w714,w2,w0,w4,w3,w1,w5],[w2,w0,w715,w4,w3,w1,w5],[w91,w6,w2,w55,w4,w3,w1],[w6,w92,w2,w0,w4,w3,w1],[w2,w0,w4,w41,w1,w13,w5],[w2,w38,w0,w4,w1,w13,w5],[w2,w0,w27,w4,w3,w1,w13],[w2,w87,w4,w3,w1,w13,w5],[w0,w4,w47,w3,w1,w13,w5],[w2,w4,w18,w3,w1,w13,w5],[w2,w0,w4,w3,w1,w371,w5],[w716,w2,w0,w4,w3,w1,w5],[w170,w2,w4,w3,w1,w13,w5],[w2,w0,w4,w3,w717,w1,w5],[w718,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w719,w5],[w2,w0,w4,w3,w720,w1,w5],[w2,w0,w4,w3,w1,w721,w5],[w2,w0,w4,w722,w3,w1,w5],[w723,w2,w0,w4,w3,w1,w5],[w53,w2,w0,w4,w3,w1,w13],[w89,w2,w4,w3,w1,w13,w5],[w2,w0,w4,w54,w1,w13,w5],[w68,w2,w0,w4,w1,w13,w5],[w31,w0,w4,w3,w1,w13,w5],[w2,w84,w4,w3,w1,w13,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_20 : LevelN true s25_T 6 s25_d_6_20 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 86 [1359897280183608543,3125286259037793111,17690471342305667883,5616150698389373773,17766633794694340515,1086428943531103053,16211023251806309885,17514252665071678687,16128224860071845826,879573349531040564,16085465883838726964,16110288432007173296,2093616211434995]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_21 : List (List Nat) := [[w2,w0,w724,w4,w3,w1,w5],[w2,w0,w4,w57,w3,w1,w13],[w2,w0,w372,w3,w1,w373,w5],[w2,w0,w4,w725,w1,w13,w5],[w726,w2,w0,w4,w1,w13,w5],[w727,w0,w4,w3,w1,w13,w5],[w374,w375,w2,w0,w3,w1,w5],[w728,w2,w0,w4,w3,w1,w5],[w43,w2,w0,w4,w3,w1,w13],[w123,w2,w4,w3,w1,w13,w5],[w6,w2,w0,w4,w3,w13,w16],[w2,w51,w4,w3,w1,w13,w5],[w2,w0,w4,w729,w3,w1,w5],[w2,w0,w4,w3,w48,w1,w13],[w6,w30,w2,w0,w4,w3,w13],[w2,w0,w4,w376,w1,w377,w5],[w378,w379,w2,w0,w4,w1,w5],[w6,w2,w111,w4,w3,w1,w13],[w6,w2,w209,w4,w3,w1,w13],[w6,w2,w35,w0,w4,w3,w1],[w730,w35,w0,w4,w3,w1,w5],[w35,w0,w4,w731,w3,w1,w5],[w732,w35,w0,w4,w3,w1,w5],[w733,w35,w0,w4,w3,w1,w5],[w734,w35,w0,w4,w3,w1,w5],[w35,w0,w4,w3,w735,w1,w5],[w736,w35,w0,w4,w3,w1,w5],[w737,w35,w0,w4,w3,w1,w5],[w35,w0,w4,w3,w1,w73,w5],[w35,w0,w32,w4,w3,w1,w5],[w35,w0,w4,w3,w66,w1,w5],[w45,w35,w0,w4,w3,w1,w5],[w52,w35,w0,w4,w3,w1,w5],[w35,w0,w49,w4,w3,w1,w5],[w35,w0,w4,w3,w1,w26,w5],[w34,w35,w0,w4,w3,w1,w5],[w46,w35,w0,w4,w3,w1,w5],[w35,w0,w4,w28,w3,w1,w5],[w35,w0,w4,w3,w1,w16,w5],[w20,w35,w0,w4,w3,w1,w5],[w30,w35,w0,w4,w3,w1,w5],[w6,w35,w0,w4,w3,w1],[w2,w0,w76,w28,w3,w1,w5],[w2,w0,w76,w3,w1,w16,w5],[w20,w2,w0,w76,w3,w1,w5],[w30,w2,w0,w76,w3,w1,w5],[w6,w2,w0,w76,w3,w1],[w2,w0,w77,w28,w3,w1,w5],[w2,w0,w77,w3,w1,w16,w5],[w20,w2,w0,w77,w3,w1,w5],[w30,w2,w0,w77,w3,w1,w5],[w6,w2,w0,w77,w3,w1],[w2,w0,w49,w4,w65,w1,w5],[w2,w0,w4,w65,w1,w26,w5],[w34,w2,w0,w4,w65,w1,w5],[w46,w2,w0,w4,w65,w1,w5],[w6,w2,w0,w4,w65,w1],[w2,w0,w49,w4,w78,w1,w5],[w2,w0,w4,w78,w1,w26,w5],[w34,w2,w0,w4,w78,w1,w5],[w46,w2,w0,w4,w78,w1,w5],[w6,w2,w0,w4,w78,w1],[w36,w2,w87,w4,w3,w1,w5],[w2,w0,w738,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_21 : LevelN true s25_T 6 s25_d_6_21 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 110 [8194018342823284208,4962809854999940592,5616908886192630770,1359915898479370052,10686470465510460922,5619160685667304671,16126233914342956996,15011869698305545648,15263355404891278835,5616518361697766899,17533885002731020260,9436541913175967053,13168405325170997295,6115768405675971317,12740649458424845047,17894173110399317430,13329059366415758128,16124379777796363487,16069456972975635796,6115770980995543458,5617975889273795325,12893916645104979957,12804475769534151471,377769457]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_22 : List (List Nat) := [[w36,w0,w4,w47,w3,w1,w5],[w36,w2,w4,w18,w3,w1,w5],[w2,w0,w4,w3,w739,w1,w5],[w36,w170,w2,w4,w3,w1,w5],[w740,w2,w0,w4,w3,w1,w5],[w36,w2,w0,w4,w3,w110,w5],[w36,w2,w0,w4,w3,w262,w5],[w741,w2,w0,w4,w3,w1,w5],[w36,w53,w2,w0,w4,w3,w1],[w36,w89,w2,w4,w3,w1,w5],[w36,w2,w0,w4,w54,w1,w5],[w36,w68,w2,w0,w4,w1,w5],[w36,w6,w2,w0,w4,w3,w26],[w36,w31,w0,w4,w3,w1,w5],[w36,w2,w84,w4,w3,w1,w5],[w36,w2,w0,w4,w57,w3,w1],[w36,w6,w46,w2,w0,w4,w3],[w36,w43,w2,w0,w4,w3,w1],[w36,w123,w2,w4,w3,w1,w5],[w36,w2,w51,w4,w3,w1,w5],[w36,w2,w0,w4,w3,w48,w1],[w36,w6,w2,w111,w4,w3,w1],[w2,w87,w0,w4,w41,w1,w5],[w2,w87,w38,w0,w4,w1,w5],[w2,w87,w0,w27,w4,w3,w1],[w6,w2,w87,w0,w4,w3,w1],[w2,w0,w4,w213,w41,w1,w5],[w2,w38,w0,w4,w213,w1,w5],[w2,w0,w27,w4,w213,w3,w1],[w2,w214,w0,w4,w41,w1,w5],[w2,w214,w38,w0,w4,w1,w5],[w2,w214,w0,w27,w4,w3,w1],[w2,w38,w0,w4,w41,w1,w5],[w2,w0,w27,w4,w3,w41,w1],[w2,w0,w27,w4,w41,w1],[w2,w0,w4,w41,w1,w26,w5],[w34,w2,w0,w4,w41,w1,w5],[w6,w2,w0,w4,w41,w1],[w2,w38,w0,w27,w4,w3,w1],[w2,w38,w0,w27,w4,w1],[w2,w38,w0,w4,w1,w26,w5],[w34,w2,w38,w0,w4,w1,w5],[w6,w2,w38,w0,w4,w1],[w91,w22,w2,w27,w4,w3,w1],[w2,w0,w27,w742,w4,w3,w1],[w2,w0,w27,w4,w743,w3,w1],[w744,w2,w0,w27,w4,w3,w1],[w2,w0,w27,w4,w3,w745,w1],[w746,w2,w0,w27,w4,w3,w1],[w2,w0,w27,w32,w4,w3,w1],[w2,w0,w27,w4,w3,w66,w1],[w45,w2,w0,w27,w4,w3,w1],[w52,w2,w0,w27,w4,w3,w1],[w2,w0,w27,w4,w3,w1,w26],[w34,w2,w0,w27,w4,w3,w1],[w2,w0,w27,w4,w3,w1,w16],[w20,w2,w0,w27,w4,w3,w1],[w2,w0,w4,w747,w3,w1,w5],[w22,w0,w4,w47,w3,w1,w5],[w22,w2,w4,w18,w3,w1,w5],[w2,w748,w0,w4,w3,w1,w5],[w749,w2,w0,w4,w3,w1,w5],[w750,w2,w0,w4,w3,w1,w5],[w22,w2,w0,w4,w54,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_22 : LevelN true s25_T 6 s25_d_6_22 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 140 [5535316328175235388,17295108982187902175,5615992106883640077,5618333852246708148,7348824417196105701,3703330269858574578,4962809502442013919,12998760488200654334,5616539925568872220,5616747986752430005,16080952726760251333,17794096921804930388,16083686213020767455,9161814728485238608,16103525730257030640,18392132653455007540,1005821001603538773,3737796525469736937,3480703360834751999,1006102477622080597,17688823370669101049,8524738805299627069,17970733722425487711,14785341746130691661,16132167744113070324,18171818015336974436,38477]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_23 : List (List Nat) := [[w68,w22,w2,w0,w4,w1,w5],[w22,w31,w0,w4,w3,w1,w5],[w6,w22,w2,w0,w4,w3,w16],[w137,w6,w22,w2,w4,w3,w1],[w91,w6,w22,w2,w4,w3,w1],[w380,w2,w0,w4,w3,w1,w5],[w381,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w47,w3,w1],[w751,w0,w4,w47,w3,w1,w5],[w0,w4,w47,w183,w3,w1,w5],[w752,w0,w4,w47,w3,w1,w5],[w380,w0,w4,w47,w3,w1,w5],[w0,w4,w753,w47,w3,w1,w5],[w0,w4,w47,w3,w1,w188,w5],[w381,w0,w4,w47,w3,w1,w5],[w339,w0,w4,w47,w3,w1,w5],[w6,w0,w4,w47,w3,w1],[w221,w2,w0,w4,w3,w1,w5],[w206,w2,w0,w4,w3,w1,w5],[w30,w2,w0,w4,w18,w1,w5],[w6,w2,w0,w4,w18,w3,w1],[w2,w4,w18,w183,w3,w1,w5],[w221,w2,w4,w18,w3,w1,w5],[w2,w4,w341,w18,w3,w1,w5],[w2,w4,w18,w3,w1,w371,w5],[w206,w2,w4,w18,w3,w1,w5],[w754,w2,w4,w18,w3,w1,w5],[w30,w2,w4,w18,w1,w5],[w6,w2,w4,w18,w3,w1],[w6,w132,w2,w4,w3,w1],[w217,w2,w0,w4,w3,w1,w5],[w755,w2,w0,w4,w3,w1,w5],[w30,w2,w0,w4,w1,w58,w5],[w6,w2,w0,w4,w3,w1,w58],[w6,w2,w0,w4,w3,w58],[w2,w342,w0,w4,w3,w1,w5],[w2,w0,w756,w4,w3,w1,w5],[w2,w0,w314,w4,w3,w1],[w6,w153,w2,w0,w4,w3],[w2,w120,w0,w32,w4,w1,w5],[w6,w30,w2,w0,w32,w4,w1],[w6,w2,w0,w757,w4,w3,w1],[w6,w2,w0,w32,w4,w98,w1],[w2,w0,w758,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w759,w5],[w6,w263,w2,w0,w4,w3,w1],[w2,w760,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w761,w5],[w6,w170,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w762,w1,w5],[w2,w0,w4,w3,w763,w1,w5],[w326,w2,w0,w4,w3,w1],[w2,w764,w0,w4,w3,w1,w5],[w2,w0,w765,w4,w3,w1,w5],[w264,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w4,w3,w766,w1],[w239,w2,w0,w4,w3,w1,w5],[w767,w2,w0,w4,w3,w1,w5],[w6,w2,w145,w0,w4,w3,w1],[w768,w2,w0,w4,w3,w1,w5],[w769,w2,w0,w4,w3,w1,w5],[w2,w0,w150,w4,w28,w1,w5],[w6,w2,w0,w150,w4,w3,w1],[w770,w2,w0,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_23 : LevelN true s25_T 6 s25_d_6_23 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 203 [16115654066406106335,13503163106285450596,4111211075354250743,3310458747087425015,18239531606796853202,7268746361661345092,5648885921185865693,17326719755132133325,13038729959882823501,5616007929002348018,18004709015463925287,5434546561788125040,17960914502049124831,8421697189364685597,7131015563603037684,18306931787042165244,12055566215026804557,16112033385397852484,17851553002436819828,16275774978102530016,3114790697182164912,5618159398371928955,17635844471133929415,17820165650637613613,8609484243560527071,17708007629125759919,5618155563291502413,16075684629471787891,5617654555433154802,17975237391189669144,6338620747235148301,12898311567480550623,17380563307516622005,2904241742271328045,5434485189012156422]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_24 : List (List Nat) := [[w240,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w28,w1,w110,w5],[w6,w2,w0,w4,w3,w1,w110],[w2,w0,w4,w3,w771,w1,w5],[w2,w0,w4,w3,w241,w1,w5],[w315,w2,w0,w4,w3,w1],[w45,w2,w0,w4,w96,w1,w5],[w6,w45,w2,w0,w4,w28,w1],[w6,w772,w2,w0,w4,w3,w1],[w6,w45,w2,w0,w4,w108,w1],[w327,w2,w0,w4,w3,w1,w5],[w773,w2,w0,w4,w3,w1,w5],[w6,w2,w207,w0,w4,w3,w1],[w774,w2,w0,w4,w3,w1,w5],[w775,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w125,w4,w3,w1],[w776,w2,w0,w4,w3,w1,w5],[w777,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w165],[w2,w0,w4,w778,w3,w1,w5],[w2,w0,w4,w328,w3,w1,w5],[w329,w2,w0,w4,w3,w1],[w6,w779,w2,w0,w4,w3,w1],[w780,w2,w0,w4,w3,w1,w5],[w2,w0,w149,w3,w1,w26,w5],[w6,w2,w0,w4,w149,w3,w1],[w781,w2,w0,w4,w3,w1,w5],[w2,w0,w88,w3,w1,w26,w5],[w6,w2,w0,w4,w88,w3,w1],[w53,w2,w782,w0,w4,w3,w1],[w53,w2,w0,w783,w4,w3,w1],[w53,w2,w784,w0,w4,w3,w1],[w53,w2,w0,w4,w3,w785,w1],[w53,w2,w0,w786,w4,w3,w1],[w53,w2,w0,w4,w3,w1,w16],[w20,w53,w2,w0,w4,w3,w1],[w89,w2,w0,w49,w3,w1,w5],[w787,w2,w0,w3,w1,w5],[w788,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w216,w3,w1,w5],[w119,w6,w2,w0,w49,w3,w1],[w2,w0,w789,w4,w3,w1,w5],[w6,w126,w2,w0,w4,w3,w1],[w2,w790,w0,w4,w3,w1,w5],[w6,w89,w2,w0,w4,w3,w1],[w791,w2,w0,w4,w3,w1,w5],[w43,w2,w0,w4,w3,w1,w26],[w6,w2,w0,w4,w3,w26,w16],[w2,w0,w4,w792,w3,w1,w5],[w2,w0,w4,w3,w48,w1,w26],[w6,w30,w2,w0,w4,w3,w26],[w6,w2,w0,w4,w54,w1],[w6,w68,w2,w0,w4,w1],[w6,w2,w0,w169,w3,w1,w26],[w382,w2,w0,w4,w3,w1,w5],[w6,w2,w31,w0,w4,w3,w1],[w793,w31,w0,w4,w3,w1,w5],[w31,w0,w349,w4,w3,w1,w5],[w382,w31,w0,w4,w3,w1,w5],[w794,w31,w0,w4,w3,w1,w5],[w795,w31,w0,w4,w3,w1,w5],[w31,w0,w4,w3,w796,w1,w5],[w797,w31,w0,w4,w3,w1,w5],[w798,w31,w0,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_24 : LevelN true s25_T 6 s25_d_6_24 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 96 [16090159891143952148,1005074517685902578,3869915891972169722,1559335411217219060,3118828450255667397,1805776659639754603,17835625857213039839,868623552718653517,12877392390000840927,14048894904050627620,17596372761858849839,17849937562560072237,17634304895043317714,17740487182862228029,13280546324771034499,1788434656924566751]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_25 : List (List Nat) := [[w31,w0,w4,w28,w3,w1,w5],[w31,w0,w4,w3,w1,w16,w5],[w20,w31,w0,w4,w3,w1,w5],[w30,w31,w0,w4,w3,w1,w5],[w6,w31,w0,w4,w3,w1],[w799,w2,w0,w4,w3,w1,w5],[w2,w800,w0,w84,w4,w1,w5],[w801,w2,w0,w84,w4,w1,w5],[w46,w2,w0,w84,w3,w1,w5],[w6,w2,w0,w84,w4,w3,w1],[w34,w2,w211,w0,w3,w1,w5],[w34,w2,w0,w90,w3,w1,w5],[w34,w43,w2,w0,w4,w3,w1],[w34,w2,w0,w4,w3,w48,w1],[w34,w6,w2,w0,w146,w3,w1],[w330,w2,w0,w4,w3,w1,w5],[w6,w2,w211,w0,w4,w3,w1],[w802,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w90,w4,w3,w1],[w2,w0,w4,w57,w803,w3,w1],[w2,w0,w4,w57,w804,w3,w1],[w805,w2,w0,w4,w57,w3,w1],[w2,w0,w4,w57,w3,w806,w1],[w807,w2,w0,w4,w57,w3,w1],[w2,w0,w4,w57,w3,w1,w16],[w20,w2,w0,w4,w57,w3,w1],[w6,w46,w2,w0,w4,w3,w16],[w128,w6,w46,w2,w0,w3,w1],[w334,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w96,w1,w16,w5],[w6,w2,w0,w4,w3,w96,w1],[w808,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w82,w1],[w43,w2,w809,w0,w4,w3,w1],[w43,w2,w0,w810,w4,w3,w1],[w43,w2,w811,w0,w4,w3,w1],[w43,w2,w0,w4,w812,w3,w1],[w43,w2,w0,w813,w4,w3,w1],[w123,w2,w0,w4,w28,w1,w5],[w246,w2,w0,w4,w1,w5],[w97,w6,w2,w0,w4,w28,w1],[w2,w0,w219,w4,w3,w1,w5],[w6,w71,w2,w0,w4,w3,w1],[w2,w814,w0,w4,w3,w1,w5],[w6,w123,w2,w0,w4,w3,w1],[w6,w2,w0,w4,w108,w1,w16],[w815,w2,w0,w4,w3,w1,w5],[w6,w2,w93,w0,w4,w3,w1],[w816,w2,w0,w4,w3,w1,w5],[w30,w2,w0,w51,w4,w1,w5],[w6,w2,w0,w51,w4,w3,w1],[w20,w2,w120,w0,w4,w1,w5],[w20,w6,w2,w0,w4,w98,w1],[w817,w2,w0,w4,w3,w1,w5],[w6,w2,w120,w0,w4,w3,w1],[w818,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w80,w4,w3,w1],[w2,w0,w4,w3,w48,w819,w1],[w2,w0,w4,w3,w48,w820,w1],[w821,w2,w0,w4,w3,w48,w1],[w2,w0,w4,w3,w48,w822,w1],[w823,w2,w0,w4,w3,w48,w1],[w109,w6,w30,w2,w0,w4,w1],[w6,w824,w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_25 : LevelN true s25_T 6 s25_d_6_25 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 91 [9574456867598688077,12683226733546362079,17974978868094894306,13237964655980120397,16739307540055674363,9821770794782293871,16092967511692846047,9574372372888023444,9245310183792184825,10727469807910645957,17542611044231892467,6633227845937500237,17768071997849313503,17614668155350828427,5616205722681698109,9893836175174602672,14132541354591818975,93]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_26 : List (List Nat) := [[w6,w2,w0,w178,w4,w3,w1],[w6,w2,w162,w0,w4,w3,w1],[w6,w162,w0,w4,w3,w1],[w6,w2,w0,w231,w3,w1],[w6,w2,w0,w232,w3,w1],[w6,w2,w0,w4,w233,w1],[w6,w2,w0,w4,w234,w1],[w6,w305,w2,w0,w4,w3,w1],[w6,w2,w140,w0,w111,w4,w1],[w6,w2,w140,w0,w4,w1],[w6,w141,w2,w0,w111,w4,w1],[w6,w141,w2,w0,w4,w1],[w6,w2,w299,w0,w4,w3,w1],[w6,w2,w0,w306,w4,w3,w1],[w6,w2,w0,w235,w3,w1],[w6,w236,w2,w0,w3,w1],[w6,w2,w142,w0,w4,w3,w1],[w6,w142,w0,w4,w3,w1],[w6,w2,w0,w825,w4,w3,w1],[w6,w307,w2,w0,w4,w3,w1],[w6,w826,w2,w0,w4,w3,w1],[w6,w2,w300,w0,w4,w3,w1],[w6,w2,w0,w827,w4,w3,w1],[w6,w2,w0,w4,w190,w1],[w6,w2,w0,w4,w136,w1],[w6,w2,w0,w4,w308,w3,w1],[w6,w2,w0,w4,w828,w3,w1],[w6,w2,w301,w0,w4,w3,w1],[w6,w2,w0,w321,w4,w3,w1],[w6,w309,w2,w0,w4,w3,w1],[w6,w335,w2,w0,w4,w3,w1],[w6,w2,w302,w0,w4,w3,w1],[w6,w2,w0,w829,w4,w3,w1],[w6,w2,w0,w4,w3,w310,w1],[w6,w2,w0,w4,w3,w322,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_26 : LevelN true s25_T 6 s25_d_6_26 := levelStep_fast (nl := 803) (nx := s25_x_5) (decHints s25_P 129 [17817049230304457439,11046753571547701020,9524541669881524687,3312731252250161887,18027774853166325652,3423212590021452845,17415903212903607803,4818782315137960749,17902898665175592444,4818572257141715021,94005443313741309,14640628057199493855,15793560130935976799,3167155610282842987,17317148893696977707,16072271684679232301,14042128315449891680,13509509340383428080,5971574497037370079,18243947626691431922,13420151517539677485,4984919371685806840,14042164530611798751,6728623400227877557,1504057337436664799,16121583061260643825,3342727618]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := ((((s25_d_6_0 ++ (s25_d_6_1 ++ s25_d_6_2)) ++ (s25_d_6_3 ++ (s25_d_6_4 ++ s25_d_6_5))) ++ ((s25_d_6_6 ++ (s25_d_6_7 ++ s25_d_6_8)) ++ ((s25_d_6_9 ++ s25_d_6_10) ++ (s25_d_6_11 ++ s25_d_6_12)))) ++ (((s25_d_6_13 ++ (s25_d_6_14 ++ s25_d_6_15)) ++ ((s25_d_6_16 ++ s25_d_6_17) ++ (s25_d_6_18 ++ s25_d_6_19))) ++ ((s25_d_6_20 ++ (s25_d_6_21 ++ s25_d_6_22)) ++ ((s25_d_6_23 ++ s25_d_6_24) ++ (s25_d_6_25 ++ s25_d_6_26)))))
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s25_l_6_0 (LevelN_append s25_l_6_1 s25_l_6_2)) (LevelN_append s25_l_6_3 (LevelN_append s25_l_6_4 s25_l_6_5))) (LevelN_append (LevelN_append s25_l_6_6 (LevelN_append s25_l_6_7 s25_l_6_8)) (LevelN_append (LevelN_append s25_l_6_9 s25_l_6_10) (LevelN_append s25_l_6_11 s25_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append s25_l_6_13 (LevelN_append s25_l_6_14 s25_l_6_15)) (LevelN_append (LevelN_append s25_l_6_16 s25_l_6_17) (LevelN_append s25_l_6_18 s25_l_6_19))) (LevelN_append (LevelN_append s25_l_6_20 (LevelN_append s25_l_6_21 s25_l_6_22)) (LevelN_append (LevelN_append s25_l_6_23 s25_l_6_24) (LevelN_append s25_l_6_25 s25_l_6_26)))))
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 1699 = s25_d_6.length := by decide +kernel
def s25_d_7_0 : List (List Nat) := [[w0,w12,w4,w3,w17,w1,w5],[w9,w0,w12,w4,w3,w1,w5],[w2,w0,w12,w4,w7,w3,w1,w5],[w2,w0,w12,w7,w3,w1,w5],[w8,w2,w0,w12,w4,w3,w1,w5],[w8,w2,w0,w12,w3,w1,w5],[w2,w0,w12,w4,w3,w15,w1,w5],[w33,w2,w0,w12,w4,w3,w1,w5],[w2,w0,w12,w4,w3,w1,w13,w5],[w2,w12,w4,w3,w1,w13,w5],[w36,w2,w12,w4,w3,w1,w5],[w22,w2,w0,w12,w4,w3,w1,w5],[w2,w0,w343,w12,w4,w3,w1,w5],[w2,w0,w12,w4,w254,w3,w1,w5],[w344,w2,w0,w12,w4,w3,w1,w5],[w345,w2,w0,w12,w4,w3,w1,w5],[w2,w0,w253,w12,w4,w3,w1,w5],[w2,w0,w12,w4,w3,w346,w1,w5],[w347,w2,w0,w12,w4,w3,w1,w5],[w348,w2,w0,w12,w4,w3,w1,w5],[w2,w0,w121,w12,w4,w3,w1,w5],[w2,w0,w121,w4,w3,w1,w5],[w2,w0,w12,w4,w3,w1,w73,w5],[w2,w0,w4,w3,w1,w73,w5],[w75,w2,w0,w12,w4,w3,w1,w5],[w75,w2,w0,w4,w3,w1,w5],[w168,w2,w0,w12,w4,w3,w1,w5],[w168,w2,w0,w4,w3,w1,w5],[w2,w0,w12,w32,w4,w3,w1,w5],[w2,w0,w12,w4,w3,w66,w1,w5],[w45,w2,w0,w12,w4,w3,w1,w5],[w52,w2,w0,w12,w4,w3,w1,w5],[w2,w0,w12,w49,w4,w3,w1,w5],[w2,w0,w12,w4,w3,w1,w26,w5],[w34,w2,w0,w12,w4,w3,w1,w5],[w46,w2,w0,w12,w4,w3,w1,w5],[w2,w0,w12,w4,w28,w3,w1,w5],[w2,w0,w12,w4,w3,w1,w16,w5],[w20,w2,w0,w12,w4,w3,w1,w5],[w30,w2,w0,w12,w4,w3,w1,w5],[w6,w2,w0,w12,w4,w3,w1],[w2,w0,w101,w3,w1,w5],[w2,w102,w0,w3,w1,w5],[w2,w0,w4,w3,w1,w350,w5],[w2,w351,w0,w4,w3,w1,w5],[w44,w0,w4,w14,w3,w1,w5],[w44,w2,w4,w3,w1,w13,w5],[w44,w2,w0,w32,w4,w3,w1,w5],[w44,w2,w0,w4,w3,w66,w1,w5],[w45,w44,w2,w0,w4,w3,w1,w5],[w52,w44,w2,w0,w4,w3,w1,w5],[w44,w2,w0,w49,w4,w3,w1,w5],[w44,w2,w0,w4,w3,w1,w26,w5],[w34,w44,w2,w0,w4,w3,w1,w5],[w46,w44,w2,w0,w4,w3,w1,w5],[w44,w2,w0,w4,w28,w3,w1,w5],[w44,w2,w0,w4,w3,w1,w16,w5],[w20,w44,w2,w0,w4,w3,w1,w5],[w30,w44,w2,w0,w4,w3,w1,w5],[w6,w44,w2,w0,w4,w3,w1],[w0,w4,w14,w3,w17,w1,w5],[w9,w0,w4,w14,w3,w1,w5],[w8,w2,w0,w14,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_0 : LevelN true s25_T 7 s25_d_7_0 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1062 [938260607989464934,16112768914080395472,4629933946988382656,17671858194784384000,11244908626110684173,17455671659818061119,18068687334409044100,14409090763693450900,9208677802918461663,16915765984176841725,3960395780738455281,6915261157689400399,4896661337650278409,5747983504395701131,2489289987100397325,8572161359942881457,13897945085549346639,10357168603722751483,1306541928063870448,16626886859012463,814935183339814971,12365701562109747003,17478234986943323051,14703678519339179832,5735886139449721055,17745139836905546573,819625421466252373,13254099672123046767,6866009054118927323,16068938499668864861,11749322090700274224,17355516180747935750,14408657694971966221,15807740133436874581,14554450508413033910,4266878836579424757,1707391384906968735,10062722385265795295,2158179654311206674,4871520386872374427,3520603107926864902,444436052852732591,18280637956587810175,873135042207738653,7279600428053979237,15050842330889778543,3751870271919558129,5891235551904916803,6030051748894189301,17757477955253190619,3756320170043189789,9633083114635877684,12666090824883636343,14988116028019187187,12628995032545124453,8037219879989251507,17568788273638090999,11249426435391065117,2158838433358463455,3837385868488799596,2159572190445716787,17640845297531703244,17523345354564914445,2381592723285142557,1356110300425614145,17528243747581841887,15122848756567268637,18001414447756603687,2159121007846206749,17086078839922037453,7053163743164748255,16073978318360026609,13577822853850596577,11393533722565796319,2160536767079952192,16275785706930310606,17609340487362016062,964690882863166503,13573600735340465551,16109127353839252351,14685096952460184049,16921133967994497707,18185263692905387761,13236840942981242838,399727407975087035,16285295571083846174,17230206964673224187,1153730118183547359,711918428296962110,17510804295170318238,15803181630808342573,1180050720753039067,11487853548990054930,14623193925975308160,2406611074051798543,8598779356987479058,17293910532183423063,12763130637638270221,18143595247787122623,10164061133031283758,16118433582720921446,15785028239316076752,7907669829391241216,11316966144416280582,4693048791703081183,1297529183529938419,85900377268809760,5849595597461656287,1301647142239867394,17374614764569170655,2062980613665886509,130936376226869951,16071942852311913183,16073892437213327122,72866624644915490,17307946844806062815,5453822993511931665,5053846945015988995,16069761575014047216,16073892986969143074,9526242272876558626,18096271560247223007,12804220462442815249,206931503299440116,5886379911966077365,17415906477536354746,3311214601193659147,15260007256536632786,4340375825862642684,4883094127275537855,16074242058967322945,15050974030674582224,4840803015860120570,17756810221316983569,8299567547781463309,14669118947609206731,2219075109139963851,15050972492539310815,13622821743297891835,15069362550421140191,2284377041288657911,518722352599674353,16080312659632405250,1004965914898014274,21159885]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_1 : List (List Nat) := [[w64,w2,w0,w4,w3,w1,w5],[w2,w61,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w14,w3,w15,w1,w5],[w24,w2,w0,w4,w14,w3,w1,w5],[w33,w2,w0,w4,w14,w3,w1,w5],[w2,w55,w0,w4,w14,w3,w1,w5],[w2,w0,w4,w14,w3,w1,w13,w5],[w36,w2,w0,w4,w14,w3,w1,w5],[w22,w2,w0,w4,w14,w3,w1,w5],[w2,w0,w32,w14,w3,w1,w5],[w34,w2,w0,w14,w3,w1,w5],[w2,w0,w4,w352,w3,w1,w5],[w138,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w14,w28,w3,w1,w5],[w2,w0,w4,w14,w3,w1,w16,w5],[w20,w2,w0,w4,w14,w3,w1,w5],[w30,w2,w0,w4,w14,w3,w1,w5],[w6,w2,w0,w4,w14,w3,w1],[w2,w0,w103,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w151,w5],[w2,w353,w0,w4,w3,w1,w5],[w37,w2,w0,w7,w3,w1,w5],[w37,w2,w61,w0,w4,w3,w1,w5],[w37,w2,w0,w4,w3,w15,w1,w5],[w24,w37,w2,w0,w4,w3,w1,w5],[w33,w37,w2,w0,w4,w3,w1,w5],[w37,w2,w55,w0,w4,w3,w1,w5],[w37,w2,w0,w4,w3,w1,w13,w5],[w36,w37,w2,w0,w4,w3,w1,w5],[w22,w37,w2,w0,w4,w3,w1,w5],[w52,w37,w2,w0,w3,w1,w5],[w37,w2,w0,w3,w1,w26,w5],[w37,w2,w0,w4,w28,w3,w1,w5],[w37,w2,w0,w4,w3,w1,w16,w5],[w20,w37,w2,w0,w4,w3,w1,w5],[w30,w37,w2,w0,w4,w3,w1,w5],[w6,w37,w2,w0,w4,w3,w1],[w2,w70,w0,w4,w3,w17,w1,w5],[w2,w0,w4,w7,w3,w17,w1,w5],[w2,w0,w7,w3,w17,w1,w5],[w62,w2,w0,w4,w3,w17,w1,w5],[w8,w2,w0,w4,w3,w17,w1,w5],[w8,w2,w0,w3,w17,w1,w5],[w33,w2,w0,w4,w17,w1,w5],[w95,w2,w0,w4,w3,w1,w5],[w2,w55,w0,w4,w3,w17,w1,w5],[w2,w0,w4,w3,w17,w1,w13,w5],[w36,w2,w0,w4,w3,w17,w1,w5],[w22,w2,w0,w4,w3,w17,w1,w5],[w2,w0,w32,w4,w17,w1,w5],[w2,w0,w49,w4,w3,w17,w1,w5],[w2,w0,w4,w3,w17,w1,w26,w5],[w34,w2,w0,w4,w3,w17,w1,w5],[w46,w2,w0,w4,w3,w17,w1,w5],[w20,w2,w0,w4,w17,w1,w5],[w2,w0,w4,w3,w67,w1,w5],[w124,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w17,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_1 : LevelN true s25_T 7 s25_d_7_1 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1164 [4261077809593855478,3759930932908664320,18090462206219272927,3665713749818208827,7218695445306613288,2973184462817805023,15050798854824013298,2311028593271254525,3782271818351783408,4818607496353412813,5971493835035255599,7084970578593840832,16069898130513077281,4984904383117092418,12642780564180300319,17470920843207040877,16069407685748081709,18427413420818954578,18253897578169419053,7124450516014196013,1591717902887870208,16073062622938779926,1235725661242259762,1301912887124831730,3616338682286845426,3314597508141676498,1301934114879903318,207039199385297277,3040738497483501851,7124428588586779359,16071305437062979943,2675812274414094434,8598816735566684383,11974497831700265047,4818770434732904721,9761589864357585156,2324665734306664077,2786598296041164274,2446372578973075409,17442567660735783647,4762036734281258797,3230790870763757346,8277371973913223729,16115694619572186613,2271835081473832818,3599144295740350962,3313579359711182635,17416741033837808595,17632917877326263341,17633083183836395053,10021180322767816237,3312805303297814801,17673026953949001383,17404011623456159533,6777338127341049645,13978082489939648735,13199470036598597158,3761655872793095664,9761596370206121745,4048155894902498854,5842350993975629317,1245232664924223349,10016591992699425045,1189758514370781441,1253863328991351935,2919140862569741247,1005039449714908962,3310175975019233182,3533481685388699336,9430258462943096305,4597032445482705166,10583179922715631383,16073790032375259152,10583178897348565874,16135255236723732739,3310463861103990418,3067759701926272905,14496507838293997153,3591389745707540258,3310741192725892593,18343969588180750823,16203688826209432101,1886428989696707835,1342881044522537537,4945760609538072339,3598694091495248401,13292987795207791327,3112536134277526194,12257439151446667807,3109786075056028459,16080995118112975781,4281132000176045458,13415643478712397891,3312901299661212476,3668795369255475674,10019135379380847602,11736132812047072011,17949991251631606031,17424313402357066541,6570181532692631053,14847797786275876345,304193615015883487,12889264810146062083,2512915330904437865,4592314757241762748,16085673892279098038,16076357169527176354,11185704653650525618,16071852468957536171,12338520527608659890,14042131202089009887,13754239188531542706,4954768753590711733,6642232508475979334,4322117905989820228,1059155127991225151,14042221499036478960,5793319216521561191,17903925749467366111,17344171105685553075,3678365554715917101,14946254052146606303,17018522656990572019,3311337046901912607,17734381431975441165,15194866984372088109,2260013110603764980,18258829220714077428,17612719767122394940,3737253206797796476,3684772286860948291,18145811241819675890,18289926309741514029,2521221889235013441,17429738780898016499,17590829444404233051,7202457445273583149,16281989567877493556,3310655027129955039,18216848346886396956,7232850421884141331,3657731361364837364,11309953610685006559,3833518991334314515,17894902852195406047,6580005024304561709,11253924697156764773,17903923100415762960,3729789024122839009,13486574919182781939,17590851219631344568,8886155883292916435,16121563051398979498,15194913084519069634,18138991536630840251,21591995852]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_2 : List (List Nat) := [[w2,w0,w79,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w152,w5],[w2,w139,w0,w4,w3,w1,w5],[w29,w2,w70,w0,w4,w3,w1,w5],[w29,w2,w0,w4,w7,w3,w1,w5],[w29,w2,w0,w7,w3,w1,w5],[w62,w29,w2,w0,w4,w3,w1,w5],[w8,w29,w2,w0,w4,w3,w1,w5],[w8,w29,w2,w0,w3,w1,w5],[w29,w2,w0,w4,w15,w1,w5],[w29,w2,w55,w0,w4,w3,w1,w5],[w29,w2,w0,w4,w3,w1,w13,w5],[w36,w29,w2,w0,w4,w3,w1,w5],[w22,w29,w2,w0,w4,w3,w1,w5],[w45,w29,w2,w0,w4,w1,w5],[w29,w2,w0,w49,w4,w3,w1,w5],[w29,w2,w0,w4,w3,w1,w26,w5],[w34,w29,w2,w0,w4,w3,w1,w5],[w46,w29,w2,w0,w4,w3,w1,w5],[w29,w2,w0,w4,w1,w16,w5],[w6,w29,w2,w0,w4,w3,w1],[w9,w0,w4,w3,w1,w10,w5],[w2,w70,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w7,w3,w1,w10,w5],[w2,w0,w7,w3,w1,w10,w5],[w62,w2,w0,w4,w3,w1,w10,w5],[w8,w2,w0,w4,w3,w1,w10,w5],[w8,w2,w0,w3,w1,w10,w5],[w2,w61,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w15,w1,w10,w5],[w24,w2,w0,w4,w3,w1,w10,w5],[w33,w2,w0,w4,w3,w1,w10,w5],[w2,w55,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w10,w13,w5],[w36,w2,w0,w4,w3,w1,w10,w5],[w22,w2,w0,w4,w3,w1,w10,w5],[w2,w159,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w10,w73,w5],[w255,w2,w0,w4,w3,w1,w10,w5],[w50,w2,w0,w4,w3,w1,w10,w5],[w50,w2,w0,w4,w3,w1,w5],[w2,w0,w32,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w66,w1,w10,w5],[w45,w2,w0,w4,w3,w1,w10,w5],[w52,w2,w0,w4,w3,w1,w10,w5],[w2,w0,w49,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w10,w26,w5],[w34,w2,w0,w4,w3,w1,w10,w5],[w46,w2,w0,w4,w3,w1,w10,w5],[w2,w0,w160,w4,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w10,w256,w5],[w257,w2,w0,w4,w3,w1,w10,w5],[w258,w2,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w28,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w10,w16,w5],[w20,w2,w0,w4,w3,w1,w10,w5],[w30,w2,w0,w4,w3,w1,w10,w5],[w2,w0,w4,w259,w3,w1,w10,w5],[w2,w0,w4,w3,w1,w10,w260,w5],[w261,w2,w0,w4,w3,w1,w10,w5],[w161,w2,w0,w4,w3,w1,w10,w5],[w6,w2,w0,w4,w3,w1,w10],[w6,w2,w0,w4,w3,w10],[w9,w2,w0,w94,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_2 : LevelN true s25_T 7 s25_d_7_2 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 931 [3310678122592205887,16348047053678632910,3310694241827499519,4552564591108956463,17866025494711169759,11472417513768181549,3310215192658259443,16088043375573410191,3906458678926899696,1306331616862296703,9617284534091658070,18298934316882457311,4919426072518651693,12700155205587300575,2468291526618117171,12899399087290385375,17343515045241306608,12682330884571909677,11460407107237311008,16099078991430676659,4464114759032683760,824226835863953184,16071952409345052430,16071662480011427056,17365367740133804803,7927425242861793788,1727607661770449204,4251747665855921649,4295053030940869599,17992922507372342768,13094706242387672877,16085516031994301941,16112642658924081427,230549858166898160,6934969957601985344,4467517436357444575,16087207458660889617,17316690207388417776,1431865349162426685,10465790623704235511,17312858680005176820,1431982039132844349,5039877577324445181,212477333162237763,2584858589468255811,4766994458196439858,1004724105775149791,2397080342673743871,16078489640038954033,4464218573464880675,17596734878087595650,6110332672874372945,17519352165169063476,17294349459341161021,15149537606617776701,5905661542928988088,1980281112092745595,11470093937202121515,16113947575962019195,2584920480708162323,16092894078211079667,1386530612751236899,16073380009622293451,265995910551302707,3737710836572173279,9456980952034003445,18101057219544560607,16374510809280332605,17455381230582173323,19105059249168187,16079044676054615663,4464549231809393475,13333910217889280612,12647301800461531320,12319234743644470778,16119577070022815883,2180831933720558659,2379376080646521823,11473805423628508961,12993974623998515381,14600668362698979,6043552119209153503,13454988032116866550,4465793585563024057,13094690515800666005,18182121772686482165,17671545380249064765,1602701969920648159,7196530369248878388,4464865890909019956,16071486554817945462,16120140017291885155,5648603881133788259,1674759016921054707,7166316791712499215,7439372037497582559,9745216160700329398,7742778093772305375,18263186960748142811,16072279441943815997,4463775174885240963,325349155305557816,4464320532849198047,4463181846050811720,9502463538502033271,13276032103631830521,8448173681104683999,1111689679922394287,4842515435952469590,4463320185095849568,6043571481293872915,1602710081521401334,18191128885674599391,17887733137321893917,10655254570181672438,2398516391571611410,10655277659927712735,4763000667320344343,4463833856392904179,10655248892747309001,16078143405942193662,7089690417293029795,4463654448958946801,11808273562253676378,18210766746835738407,16121265962826533437,10221550459561126051,1351630347848033247,16081423031276119007,4463289877990866851,17529333421664624427,3920018297209641789,16072225532588012644,17630253282762815667,17558195693433109309,4464953852230361057,14114276000887201755,3187969934814867952,14114065993949241140,17702060758789786788,10754024455624008509,18263186548431483871,16734797553007794237,17700236401737438175,12961160901912394301,11186369401376685555,6646734615538809723,16103814497627515404,4466097345657698499,14114241915994234812,2107104993465875966,16081420401918111946,10681973389935637043,18038006214876218335,16124643644293449277,4464901075865829219,10655315773976993736,11114318266974682615,17416509423349572575,16081296524992035645,3260028894648292291,67336331851599]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_3 : List (List Nat) := [[w2,w0,w94,w4,w3,w1,w5],[w9,w157,w2,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w174,w3,w1,w5],[w9,w134,w2,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w3,w175,w1,w5],[w9,w176,w2,w0,w4,w3,w1,w5],[w9,w2,w23,w0,w4,w3,w1],[w2,w23,w0,w4,w3,w1],[w9,w2,w70,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w7,w3,w1,w5],[w9,w2,w0,w7,w3,w1,w5],[w62,w9,w2,w0,w4,w3,w1,w5],[w8,w9,w2,w0,w4,w3,w1,w5],[w8,w9,w2,w0,w3,w1,w5],[w9,w2,w61,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w3,w15,w1,w5],[w24,w9,w2,w0,w4,w3,w1,w5],[w33,w9,w2,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w3,w1,w13,w5],[w36,w9,w2,w0,w4,w3,w1,w5],[w9,w2,w0,w32,w4,w3,w1,w5],[w9,w2,w0,w4,w3,w66,w1,w5],[w45,w9,w2,w0,w4,w3,w1,w5],[w52,w9,w2,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w3,w1,w26,w5],[w34,w9,w2,w0,w4,w3,w1,w5],[w9,w2,w0,w4,w3,w1,w16,w5],[w20,w9,w2,w0,w4,w3,w1,w5],[w6,w9,w2,w0,w4,w3,w1],[w6,w9,w2,w0,w4,w3],[w2,w0,w163,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w356,w5],[w830,w2,w0,w4,w3,w1,w5],[w2,w70,w0,w4,w28,w3,w1,w5],[w2,w70,w0,w4,w3,w1,w16,w5],[w20,w2,w70,w0,w4,w3,w1,w5],[w30,w2,w70,w0,w4,w3,w1,w5],[w6,w2,w70,w0,w4,w3,w1],[w59,w2,w0,w4,w3,w1,w5],[w8,w2,w0,w7,w3,w1,w5],[w8,w2,w7,w3,w1,w5],[w2,w0,w4,w7,w3,w15,w1,w5],[w2,w4,w7,w3,w15,w1,w5],[w24,w2,w4,w7,w3,w1,w5],[w33,w2,w0,w4,w7,w3,w1,w5],[w2,w0,w4,w7,w3,w1,w13,w5],[w22,w2,w0,w4,w7,w3,w1,w5],[w2,w0,w32,w7,w3,w1,w5],[w45,w2,w0,w7,w3,w1,w5],[w2,w0,w49,w7,w3,w1,w5],[w34,w2,w0,w7,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_3 : LevelN true s25_T 7 s25_d_7_3 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1113 [15267015662736169947,4842515433705520628,4463913715216441350,9024637517199104877,16113103180717320271,14789256301065927379,13600259405804073253,16420121209126248300,11465669828134523168,17597021962644938593,4849881966434021405,7943775676807519733,4464524349741909413,17662622914781771133,16081322232687967805,11914944813290813411,4465569578198680917,9631609616836249758,16419996577240376287,16109063466448576396,17362466555466375139,16086644507673567037,4465024221285577971,4464649694126268287,4466713071090655151,5617676751950045151,16077936385734270720,17307057666751746820,351064601017651005,17777683410468282902,9245316964145635133,12704080192733775071,4463221103262434527,5616601184229871437,17960227268288121824,16110493949617925011,16108122198558175987,351064802546204451,1246916644298575352,17587927847642731743,5618591628554485651,7499864816070029409,1807314813198016395,2456345595159909599,17561561206643094961,2095545038336393293,351065203539842271,6718790355354777784,4268176233484452751,18006480987917384255,16085516142490410915,2656858402455793715,5919101006278271984,3624824802393584688,7083587327636950518,4464790656378942772,5618281076935155583,7720541198633267346,17807026022176793823,17645751983528709949,11474603468330955341,12627520259759289567,5754214174458902367,3809820219647778664,18155100660194037236,4708290068194058183,17763127104097948403,16114809624391029549,16078690923678161716,5900645637813042675,17239208861063132383,11670270589085435103,10169449350950810591,4962804872048336797,11511751798688075251,11758319205359624545,351190481918903519,5616784022068022770,2158773562113318704,17657581888967932545,13498050368280816957,6540121636022343605,17659985941310463834,6211835060056031821,5617490964019170805,2160114697326878580,4962864305757282177,4962918745795518379,1535147295328456190,17605942263332099295,18047416802138346829,4464541941921227581,17667126510936257997,11704761347021819453,17727539562243350318,16109743061388476493,5617718125694680084,3809767443289923474,2616011137175735803,17947371843336868320,1154616973093474589,5616890194544509286,6115783969087128965,6776321907751116649,16118697458019812321,458334580592053076,8607874241758617886,11192871269669592965,5616040701229092336,5615995667142978549,16069730011579089942,4876068322114732900,11542447607176908280,6939471565048861919,13524790947945651995,3106166233026746289,12682178749100333851,3737818700754138216,2173189901016070237,7268566283828290783,7268740657970224633,12762186356060188954,17426201505825364152,18180759081616270925,17327122318730776861,1679262150242137677,12862544972345724400,2626970408770293241,2886568169569613023,17477239289475675,18235601686827733264,16077918826848569901,9245323863264984337,5618369039461115919,16721785486992269207,2382233636855827958,18433179807335396385,835711301291211195,16140011894480640401,5751042709819215476,15706107918733623625,10442722816545017342,859062505074249167,9574630921943953897,5678701717161639618,15130355266964395156,16073946381795230943,16078168528665133172,5618105155230496132,16073946381787668872,18123856453923895684,17714994881218160461,670457968309954637,11736246823283110283,186018751234113725,1301748996325314817,7715955747419643666,5616185763245923825,5616385994003701593,76993636475646329,12199672606356480289,1442242179981317809,13352594707765434305,10727324263157669369,16073647139283015869,1202902146812345716,16069439341716746514,152542553309327252,5616289610121485810,16071298340949909290,12763495021249828004,17373027947054751510,2157877479675520845,94691090]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_4 : List (List Nat) := [[w2,w0,w4,w21,w1,w5],[w39,w2,w0,w4,w1,w5],[w2,w0,w4,w69,w3,w1,w5],[w42,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w7,w28,w3,w1,w5],[w2,w0,w4,w7,w3,w1,w16,w5],[w20,w2,w0,w4,w7,w3,w1,w5],[w30,w2,w0,w4,w7,w3,w1,w5],[w6,w2,w0,w4,w7,w3,w1],[w59,w2,w0,w7,w3,w1,w5],[w2,w0,w7,w3,w15,w1,w5],[w2,w7,w3,w15,w1,w5],[w24,w2,w7,w3,w1,w5],[w33,w2,w0,w7,w3,w1,w5],[w2,w0,w7,w3,w1,w13,w5],[w22,w2,w0,w7,w3,w1,w5],[w2,w0,w21,w7,w3,w1,w5],[w2,w0,w21,w7,w1,w5],[w39,w2,w0,w7,w3,w1,w5],[w39,w2,w0,w7,w1,w5],[w2,w0,w69,w7,w3,w1,w5],[w42,w2,w0,w7,w3,w1,w5],[w2,w0,w7,w28,w3,w1,w5],[w2,w0,w7,w3,w1,w16,w5],[w20,w2,w0,w7,w3,w1,w5],[w30,w2,w0,w7,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_4 : LevelN true s25_T 7 s25_d_7_4 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1037 [9430306919234371549,5619322677383478856,5616800779387846032,16131146532305232951,2602562499237502084,16386995899823678574,14001574657944399397,17460336174606261799,16328967004064030797,17854103868154531314,14259131429223716941,6235882355057095401,1157521096524313567,5917818979419129055,8607876578220851954,6143741325891395461,14577584254413852150,76674281462641631,2608500121690701857,12915753646853486466,9821777344185697503,8282720092341306591,11880363111081107230,5616184526237916943,16099018608044090553,17528592600801341876,2454527002878815053,16115935504970490433,13033173441053934468,16112600594774881973,17632920428529096084,13166753857691749197,18035700169848865014,1999683988739827277,14361401656508095275,2254137308915641179,13588731490665886136,13021495176556334580,16121562078380947380,2476598124048856996,16072107968408066224,5618033688098766084,13915549688344469435,2838639002955330671,16955475195839952095,2157440684140770527,5693047869269734081,10058989895483979261,805598309258544351,343644678867845296,1823387598995771629,8957089477469143570,17120071964305411577,13033414010022249695,2204234799128350908,17315776929877327711,14186070467902627679,12797305231017482650,16126480832003853808,14186069446133473230,17108771158865021853,1136278463632957230,13033396348697043088,17312927532566810813,15923918891233107932,17346063722215423263,15131746017557093709,5616192766658551788,15130283550893455677,818896437832376110,38647774149872523,827903602760933131,863052796568497003,5616182252330765808,16078446578521541517,16108081710526429908,16157875262541728724,15339204590483361265,1030761179492732413,40735854098814175,12907843328270344671,17502359840802862774,5616588024279174132,10728946038596373322,16068964751487919327,16491916214287594529,8421459607297334775,3611753968324082,18078820675177685471,16087453790929665613,16491913478592314852,13741853694644762815,1823377357362900464,12869897999615319819,13680463280338652656,17343962545782607344,13164217376076140365,802472922427041990,10091246586223129823,2161118643906972683,5617946824005238201,16081827298140994943,1504128763921424308,11479095701721893841,17441048610545005791,16131292767351617357,17644866729631668708,14937860229115611938,17503457528578280459,687818142663827277,10529990978096942576,7740438739467367647,10935491879496732572,2518883330629623614,11282086474285440802,423218543431817673,8978295696689090452,16111071174752947698,5730540021918504709,5707254738704017346,11251392382024895986,9001936956695203314,6785173983064679647,10402744183551897244,1503995833593683851,17462511777879482115,16140142340619615309,2358074976774257636,12708578597165548274,11555658175094846511,13620537969117119218,98515167567961592,17333100497572676575,11027954317251398221,17470297169141375499,16087225059745139789,16081595592439965300,3028071665059623140,16108005179594845986,17331907425765733141,12685238366913642845,16194316297342569968,12755846758573399840,16071955548111343840,13264753517729281936,6771039854257893600,6771366048823114129,10384910179826117537,1576141074537209328,11065546688525183276,16127775075639167755,13697099632339237776,170572830311385264,12764854056157973259,18199291746654589152,13884802662313691932,12827904353000878261,6772447227687071968,6769063708344683314,835807361488193874,16098413706352498955,5616527183804282661,6769113699332710301,6770758379776302882,130]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_5 : List (List Nat) := [[w6,w2,w0,w7,w3,w1],[w2,w164,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w363,w5],[w2,w0,w4,w831,w3,w1,w5],[w62,w2,w4,w3,w15,w1,w5],[w62,w2,w0,w4,w28,w3,w1,w5],[w62,w2,w0,w4,w3,w1,w16,w5],[w20,w62,w2,w0,w4,w3,w1,w5],[w30,w62,w2,w0,w4,w3,w1,w5],[w6,w62,w2,w0,w4,w3,w1],[w2,w11,w0,w4,w3,w1,w5],[w11,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w25,w5],[w2,w0,w63,w4,w3,w1,w5],[w8,w2,w0,w4,w3,w15,w1,w5],[w8,w33,w2,w0,w4,w3,w1,w5],[w8,w2,w0,w4,w3,w1,w13,w5],[w8,w22,w2,w0,w4,w3,w1,w5],[w8,w2,w0,w3,w66,w1,w5],[w52,w8,w2,w0,w3,w1,w5],[w8,w2,w0,w3,w1,w26,w5],[w46,w8,w2,w0,w3,w1,w5],[w8,w2,w0,w4,w28,w3,w1,w5],[w8,w2,w0,w4,w3,w1,w16,w5],[w20,w8,w2,w0,w4,w3,w1,w5],[w30,w8,w2,w0,w4,w3,w1,w5],[w6,w8,w2,w0,w4,w3,w1],[w8,w2,w11,w0,w3,w1,w5],[w8,w11,w0,w3,w1,w5],[w8,w74,w0,w3,w1,w5],[w8,w2,w0,w3,w212,w1,w5],[w8,w2,w0,w86,w3,w1,w5],[w8,w2,w0,w3,w1,w25,w5],[w8,w2,w0,w63,w3,w1,w5],[w8,w2,w0,w3,w15,w1,w5],[w8,w33,w2,w0,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_5 : LevelN true s25_T 7 s25_d_7_5 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1105 [4682096404768617487,16076657003730427675,2729148792375131429,2548458177838669311,1088535136877350507,3311288240265540788,4464210311539593067,17659985508979433348,14361404955042996557,16076703114476183323,12818615749367952596,16090787475741363697,16090095234708791115,1576061001285287173,9393931741759102457,17663644933668610528,2477091979949724189,3701389638185005894,3881929284537317253,6774880448125591396,2440669747270983970,8313071548896599543,302658314063700054,385117002273355088,18293867831188537497,16000719060887147004,6768923036221972959,3881834829335183539,6768963691709694457,17316118324389666787,3550489097052095581,16203744279818895856,9365269628143918989,1946383770601086458,6770452973854878571,13336530430496938851,4256213511311634657,1418980302330772063,4314516560022789947,16950336570898858975,449058146911447867,6072505843964003124,6079280171978819448,8385138176201999839,4259877148025625659,11843896673552326129,18250239099472135647,17370927743023178845,18087966831172240973,16139534775264302559,16081825128274441045,18353823613182874709,16106382959239456093,1711268206417459541,7268727738778009078,2315084808110595869,16073364734838960401,16086969881536101973,17371270372653220197,16084146443796845085,6770748040444508449,16077398629238724182,1455577477900424805,1519795409952142673,11481180019612950289,4162434732234530295,2387226619236454932,1306399807041298209,6187905366566663391,1257875529330482684,17730448935590433298,16115671606832256349,1329933833054042981,15446768532076106257,3415381160402743328,17463599404536591839,8493543849839276573,17442725268605123362,16079454132904281949,1244504180058430497,17394975423223239457,1518294807709967453,6768945936987202482,17486108011707669383,13212995203693127517,8493543853686333919,3076524619464719148,2440707298824425883,2185898527285534206,17824682321645805041,4686098702013978079,1303920594849750836,6769338909268703666,17475619202118131573,1457017769678706509,16087950750606365217,16076290323233239141,12763782265640662149,3794275358298627573,8673361872604067039,13368336845703918264,6770957389587133874,3394424579436522405,7340633573297992368,10835085844281712115,1530646315384626987,16081078071108310239,3105053765056707700,16081148508588373471,16074386362968448885,1276873824928734052,17563954680784687595,4464105255050398509,12951987211634424613,16112660845376549390,5619795103745703045,9646688322933484513,17501487664997839134,16960011482602535005,16139539173074132795,6770482401062548373,10799501468136497001,10799626541679074809,13661071317206433723,16135267080947195391,6769374092284788629,1418936960737536810,11591985057796855985,6511628508514115059,17555276995425968351,11592233501878876765,16112293939387556595,6770860978555714213,13380646465640141258,11952460890432060083,6771919733821211150,12325048136759369722,6583121490906035679,6769239397626929067,1851273089997201320,699099960888201627,1268690586899281375,11199148225463705499,11203651784224496475,13105196867790167963,17370675537001176856,6769362542693307981,12348293704851602331,6768946297765082591,16112730880769122183,16117146850424651701,17951874854527300037,16109971749891707421,2440769971909686469,1852632143367180569,6769956558682568159,969926546340920156,13454987422230928882,17358482234342971834,14258286872678599773,14258249049722084858,16121019685677267452,13105382079767377061,1242424720907768340,11168943318895405883,15411225550281247152,12768232344597166768,1357236135922415029,11952493341395805663,4295284358807768565,11168937743398196703,6600972337044313567,3311360544768909147,30784057997564907,3593728870239580639,9264626]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_6 : List (List Nat) := [[w8,w2,w0,w3,w1,w13,w5],[w8,w22,w2,w0,w3,w1,w5],[w8,w2,w0,w28,w3,w1,w5],[w8,w2,w0,w3,w1,w16,w5],[w20,w8,w2,w0,w3,w1,w5],[w30,w8,w2,w0,w3,w1,w5],[w6,w8,w2,w0,w3,w1],[w2,w0,w40,w4,w3,w1,w5],[w0,w40,w4,w3,w1,w5],[w2,w0,w129,w3,w1,w5],[w130,w2,w0,w3,w1,w5],[w2,w0,w4,w3,w1,w265,w5],[w167,w2,w0,w4,w3,w1,w5],[w45,w2,w61,w0,w4,w1,w5],[w2,w61,w0,w49,w4,w3,w1,w5],[w2,w61,w0,w4,w3,w1,w26,w5],[w34,w2,w61,w0,w4,w3,w1,w5],[w46,w2,w61,w0,w4,w3,w1,w5],[w2,w61,w0,w4,w1,w16,w5],[w6,w2,w61,w0,w4,w3,w1],[w147,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w15,w1,w13,w5],[w22,w2,w0,w4,w3,w15,w1,w5],[w2,w0,w49,w4,w3,w15,w1,w5],[w2,w0,w4,w3,w15,w1,w26,w5],[w34,w2,w0,w4,w3,w15,w1,w5],[w46,w2,w0,w4,w3,w15,w1,w5],[w2,w0,w4,w28,w15,w1,w5],[w2,w0,w4,w3,w118,w1,w5],[w72,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w15,w1],[w2,w133,w0,w4,w3,w1,w5],[w2,w0,w131,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_6 : LevelN true s25_T 7 s25_d_7_6 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 938 [104954339272791519,6769228464231527903,17560275877211365335,6768910709665340765,12365665886992724141,3593799238874685184,9754217569802630579,8421584372327898913,16085587237197438722,11171976980393950421,16117236679369938399,3593591089371135957,17430583185561034228,16073240429903954717,4836290069897677525,17916972954679502303,13380562133277443917,4299915088491393273,497048566657050079,13383204860187762587,16564074562748212665,11592000027146189239,747027878904466934,6771929049204368863,4466087476944613755,13604219846344260385,16564129265133595402,12253724737077426616,12347563589303657951,18329074002618637809,16839129497041124251,16121213165093108400,17346305418755699109,13573284909058619997,17359606116684776159,17379212822363184989,12344188404885045085,13183689084888592443,13454989573393222330,17716978475185792442,13208489971979804151,13382399974389281017,18065522360431016378,11483601501077592589,16122708505688471007,17717125053679066357,7921839303676522942,6769667690472070928,14582082553313091560,16081065398207214815,14258162822854914741,6772505501953187315,3312065159289052124,10754022871662554444,2656844839049122783,13318796780836352433,6770007411273850353,17716931539836985246,18388131505410883080,18110064761120278573,17506916662608453618,7210862366207378703,8670281266311853382,17601482274575873159,17325312996283846480,16109496779138887789,13866014834675304966,4748218838724445919,7921856892904070942,16505465507618938641,4490359189187458113,16077360159181313759,5617450947371201841,17668148382020001602,17718495916753018967,1432177761725656663,4464810914939527326,3593681522461368277,5323369066648266742,4464880797624991582,4760891810072360677,3593717600082936644,11632225206144167415,1288141306156451704,8598779356719169826,1648110621237835863,16092865814700770637,17596544800053393457,4642640783482286445,4909526346405801460,16110253242080630495,2800962230620647462,17448879761692631297,2800959697306194285,2800974188900119363,17299044293401591829,2252652102147007085,1326858844802018811,4842570364355938015,14108876661926872388,2801136842278405628,1984722802214903290,16117010540775530363,1991077369174144518,13195295542247187423,3106106473272619441,7922312991095592671,1648125812414013329,7923997446230827454,1604516458248199938,4466769146083828002,3313593356368971094,14258163658583195620,4345408658397666814,3761635359728262964,16074312398869312579,17308298679985067204,17734967997085374285,7923580926699524973,17957785970702475123,7922167383525351363,18173958688496476083,18318074136933883745,18407583233227420525,71035019063188557,4841447523890695988,2158283179810021172,17682054487227162563,60199895016220221,7922414579969029124,6302599791674144099,12744917625059175928,456620535890011472,5106800516170649668,16087207460103271217,6771378503994438499,17453382611743497245,3680687734078272365,7925128384795835379,2261361471198574708,2801146309963021238,11262932179885637118,18029562889260532959,13479127567702895965,16076568590613263031,16165185839227974214,7353011360350729009,17970452499460596240,5106833524175246445,16086349755888563002,16365555345162894897,17518430133872172529,2159335228504286431,6790269357080936435,912377702271]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_7 : List (List Nat) := [[w2,w0,w116,w3,w1,w5],[w2,w0,w4,w3,w1,w370,w5],[w2,w0,w4,w3,w252,w1,w5],[w24,w2,w0,w32,w4,w1,w5],[w24,w2,w0,w49,w4,w3,w1,w5],[w24,w2,w0,w4,w3,w1,w26,w5],[w34,w24,w2,w0,w4,w3,w1,w5],[w24,w46,w2,w0,w4,w3,w1,w5],[w20,w24,w2,w0,w4,w1,w5],[w6,w24,w2,w0,w4,w3,w1],[w2,w148,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w122,w5],[w2,w0,w210,w4,w3,w1,w5],[w33,w2,w0,w4,w3,w1,w13,w5],[w33,w22,w2,w0,w4,w3,w1,w5],[w33,w2,w0,w49,w4,w3,w1,w5],[w33,w2,w0,w4,w3,w1,w26,w5],[w34,w33,w2,w0,w4,w3,w1,w5],[w46,w33,w2,w0,w4,w3,w1,w5],[w30,w33,w2,w0,w4,w1,w5],[w6,w33,w2,w0,w4,w3,w1],[w2,w0,w208,w4,w3,w1,w5],[w2,w0,w104,w3,w1,w5],[w117,w2,w0,w3,w1,w5],[w60,w2,w0,w4,w3,w1],[w2,w55,w4,w3,w1,w13,w5],[w2,w55,w0,w32,w4,w3,w1,w5],[w2,w55,w0,w4,w3,w66,w1,w5],[w45,w2,w55,w0,w4,w3,w1,w5],[w52,w2,w55,w0,w4,w3,w1,w5],[w2,w55,w0,w4,w3,w1,w26,w5],[w34,w2,w55,w0,w4,w3,w1,w5],[w2,w55,w0,w4,w3,w1,w16,w5],[w20,w2,w55,w0,w4,w3,w1,w5],[w6,w2,w55,w0,w4,w3,w1],[w2,w0,w4,w3,w1,w13,w73,w5],[w92,w2,w0,w4,w3,w1,w13,w5],[w92,w2,w0,w4,w3,w1,w5],[w22,w2,w0,w4,w3,w1,w13,w5],[w22,w2,w4,w3,w1,w13,w5],[w2,w0,w32,w4,w3,w1,w13,w5],[w2,w0,w4,w3,w66,w1,w13,w5],[w45,w2,w0,w4,w3,w1,w13,w5],[w52,w2,w0,w4,w3,w1,w13,w5],[w2,w0,w49,w4,w3,w1,w13,w5],[w2,w0,w4,w3,w1,w13,w26,w5],[w34,w2,w0,w4,w3,w1,w13,w5],[w46,w2,w0,w4,w3,w1,w13,w5],[w2,w0,w372,w4,w3,w1,w13,w5],[w2,w0,w4,w3,w1,w13,w373,w5],[w374,w2,w0,w4,w3,w1,w13,w5],[w375,w2,w0,w4,w3,w1,w13,w5],[w2,w0,w4,w28,w3,w1,w13,w5],[w2,w0,w4,w3,w1,w13,w16,w5],[w20,w2,w0,w4,w3,w1,w13,w5],[w30,w2,w0,w4,w3,w1,w13,w5],[w2,w0,w4,w376,w3,w1,w13,w5],[w2,w0,w4,w3,w1,w13,w377,w5],[w378,w2,w0,w4,w3,w1,w13,w5],[w379,w2,w0,w4,w3,w1,w13,w5],[w6,w2,w0,w4,w3,w1,w13],[w2,w35,w0,w4,w3,w1,w5],[w35,w0,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_7 : LevelN true s25_T 7 s25_d_7_7 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1009 [16070002295101592032,2160923936473086051,2391455473106692,17503379994450189825,17613004842860995693,4746512799399810528,1544161308952587761,3607967302956867670,14146175761593646,16092827589912524629,16083236229117852230,5609021221111087702,8358345341871085279,16083513104219430707,1185974956143276865,17595991312565722898,6259724211080060785,7921861804467375818,2540264858213015493,1306296152280813041,16083740708102938435,2158406694529777734,6652717438406680388,16094840586685875423,13264910664493560897,18046476897506192881,1953350515162858605,7922590071440990027,5886300230195813348,9574401991597908959,6259857445025041908,18059227825184684982,7148976998152593331,16129147238057251361,6770551671337014118,14042019601244610365,16093171225378813509,7380833284371904212,4918513615906498271,9686665567821915871,9761717591352663876,15339031840017509878,1306425864306384375,7924179714401633072,13145433809058350278,17528928146171049012,2118626625828779629,5721506327676479199,1258438419675537186,8565604853163191796,8565759562319000611,15330351348839477,4937754949338653507,17858425764118479327,9833292609317991453,12326265283151323003,12877514800467568351,10839590022763689140,18402798223823336827,1985346342634849101,2163828848196262779,27127516841624287,1306470631030290143,4746661483187094324,4746545663124663800,17685985352421948665,17960882363380467517,2310311656284086069,6871779309932901822,16084031256288776675,17429104366127554166,16115038342371845149,17700305358341232659,1098777282845058077,4562294719013320094,16137512318106817007,2163574461769417094,7924163181511470584,6307274739965360216,16098386604320158176,16098398080472773010,13692465632625252627,17980304339376768735,6667262281580390509,8565668949656104437,679480073535168010,18208299356664451552,2378629437782432109,4138235791263593281,16078682548489814304,7596992121960073350,16071525040032792869,3064382483100346262,7925076264267378161,10871611907502432153,7922343213256357116,8565784291479510984,18268534876513629007,3749367625174481261,14216971348991205165,7923343637632381364,13068818655916022455,5874628141169208820,16092857773818623419,6286448668889013142,12952879507757361215,2456253686720765437,12031497821936169793,15800665977547579355,15411244592560988123,3057365421077569017,5617298113757947615,6171865530632626125,12744998930403680341,7925691747069005300,5307174507874553978,7922599676017565443,5667462499539030730,7922032814238129955,13177252283317971995,145723633118867987,2308014406625881585,11199879190262259969,16085571378814513682,16126103818602490550,8894043830385318020,16078391002119558623,3514742218377002678,3471270304343842564,16083484773515190080,14330246603577148614,7922331881805635382,16085852863857554300,14330230317060994662,9711672601974959608,16097903497279108999,5616453689795387700,13066379931743018782,14330221390084617394,4468060987986786230,16095101105039064925,8349495318717780434,6934801519363814871,7340223367436443910,2165042707985106808,18358607068853487327,16077127125947120749,17642534181826065110,71496722182798365,17858707033473537759,16117659561248132461,15483127294711430102,1039768387337416189,8168369725]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_8 : List (List Nat) := [[w2,w0,w76,w3,w1,w5],[w2,w0,w77,w3,w1,w5],[w2,w0,w4,w65,w1,w5],[w2,w0,w4,w78,w1,w5],[w36,w22,w2,w4,w3,w1,w5],[w36,w2,w0,w32,w4,w3,w1,w5],[w36,w2,w0,w4,w3,w66,w1,w5],[w36,w45,w2,w0,w4,w3,w1,w5],[w36,w52,w2,w0,w4,w3,w1,w5],[w36,w2,w0,w49,w4,w3,w1,w5],[w36,w2,w0,w4,w3,w1,w26,w5],[w36,w34,w2,w0,w4,w3,w1,w5],[w36,w46,w2,w0,w4,w3,w1,w5],[w36,w2,w0,w4,w28,w3,w1,w5],[w36,w2,w0,w4,w3,w1,w16,w5],[w36,w20,w2,w0,w4,w3,w1,w5],[w36,w30,w2,w0,w4,w3,w1,w5],[w36,w6,w2,w0,w4,w3,w1],[w22,w2,w87,w0,w4,w3,w1,w5],[w2,w87,w0,w4,w3,w1,w5],[w22,w2,w0,w4,w213,w3,w1,w5],[w22,w2,w214,w0,w4,w3,w1,w5],[w22,w2,w0,w4,w3,w41,w1,w5],[w22,w2,w0,w4,w41,w1,w5],[w2,w0,w4,w41,w1,w5],[w22,w2,w38,w0,w4,w3,w1,w5],[w22,w2,w38,w0,w4,w1,w5],[w2,w38,w0,w4,w1,w5],[w22,w2,w0,w27,w4,w3,w1],[w2,w0,w27,w4,w3,w1],[w22,w2,w0,w32,w4,w3,w1,w5],[w22,w2,w0,w4,w3,w66,w1,w5],[w45,w22,w2,w0,w4,w3,w1,w5],[w52,w22,w2,w0,w4,w3,w1,w5],[w22,w2,w0,w4,w3,w1,w26,w5],[w34,w22,w2,w0,w4,w3,w1,w5],[w22,w2,w0,w4,w3,w1,w16,w5],[w20,w22,w2,w0,w4,w3,w1,w5],[w6,w22,w2,w0,w4,w3,w1],[w2,w0,w4,w47,w3,w1,w5],[w0,w4,w47,w3,w1,w5],[w2,w0,w4,w18,w3,w1,w5],[w2,w4,w18,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_8 : LevelN true s25_T 7 s25_d_7_8 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 926 [10316952871246897632,10342303211348639225,17982735845473603065,17502922872057749634,3413286466206252653,12618542861561755368,17415385940229049585,17415194693925312317,11389620914832387986,18007325962910820063,16194502217312480877,4521535936174995697,5619242908537032478,16186776605056274243,16027744717397438479,3596740022222382815,17428947522825105246,5085372846118723496,5618961502279733022,16191279105440386899,3417653734851624975,4749942250185946847,16091466394426355550,7925122441201713302,15408748496379270511,7923011662388846351,17786649012235885967,12641023750453785629,16073575141182762480,18300059615025100758,15483130325356310381,18002822039625534968,16126948198197944132,17920068110513979894,16131451797882514797,9075043378504270582,1161999613554056992,16135955397455107807,434561480939926518,18218994651475497439,15875028157361754729,18291052679573997535,14330311550007959299,17388925447936263220,16636084190682541421,218996186307298360,16090919456867184116,2674558394546010598,7924786194263553759,13870521446614622046,16636222728922892152,17632069408599945649,13539754705967345261,8870713644119994801,2004240332945225439,16129428698941086940,9076190428183770676,17701081011787915072,16083794625409572989,14208282943808688151,1306437585205548559,16492049310026842932,8029343807739616754,17376313969888940511,16088298173765722493,7025040476647531543,1720152344239624671,16176355441816641352,9076207275800595957,6089286663769290017,9074787699116744478,14723917952351264673,16133860639484346869,18325956025779015312,4464507833938864397,18213084793398157287,11988015705713776717,14711692032300996063,17662607701718465733,3593906983039644029,9074787678129616222,9078147819904123857,17724213158446233057,1720185558855287165,13906006372381089619,17718533062276157269,6633732936188689757,6699401295051890245,18415465120449663199,6886250083238910253,18051798796366638095,1035259904322727501,6683612075022511605,17659315559287708687,18162837044940054208,17660290900560257661,17672544905958083181,11636730893121712509,5500568043339112277,5901368620305557471,1951743773823553973,3310532210347638264,6697239301101543174,6847791355930734943,18123856109730318417,3341104013043797581,17714467069136133915,16106323483324795501,6352291571011913255,11708788555879253836,15167549335739770847,4026203214693935071,17379183244846428496,4026043185328263805,17451241289296462595,2252733657652503165,4851049141225291257,18093175364074207775,15167553850167984765,17912750323759790047,16123306619668763517,10871482665550336295,7924707929297386207,17721928656461054953,6146502537306955760,3122319918650955743,9076922985425648469,18294993127483594018,15394286442961518173,4472095183224970751,3810043052412621284,17892235139737518040,2744413148731059969,9647693307574178406,5616304535146395767,17386110096872902921,10871441299813115005,2557473902610247153,4935366731948485903,17818456073417607135,5178909571512803024,17419750730006225656,17962571270912546349,1338940255840965740,16088079285957706814,9077557963634111382,1160044072512917299,7923275253024035841,9076028100038877066,7124432671148478388,17739631094701953298,17739472532446438525,17739559420287715645,1338940257117548512,17601595604336514094,16074892916188771453,3854503917683536471,1222515982660068]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_9 : List (List Nat) := [[w132,w2,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w58,w5],[w153,w2,w0,w4,w3,w1,w5],[w30,w2,w0,w32,w4,w1,w5],[w6,w2,w0,w32,w4,w3,w1],[w263,w2,w0,w4,w3,w1,w5],[w170,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w367,w1,w5],[w264,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w66,w1],[w2,w145,w0,w4,w3,w1,w5],[w2,w0,w150,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w110,w5],[w2,w0,w4,w3,w262,w1,w5],[w45,w2,w0,w4,w28,w1,w5],[w6,w45,w2,w0,w4,w3,w1],[w2,w207,w0,w4,w3,w1,w5],[w2,w0,w125,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w165,w5],[w2,w0,w4,w368,w3,w1,w5],[w6,w52,w2,w0,w4,w3,w1],[w2,w0,w4,w149,w3,w1,w5],[w2,w0,w4,w88,w3,w1,w5],[w53,w2,w0,w4,w3,w1],[w2,w0,w49,w3,w1,w26,w5],[w2,w0,w49,w4,w3,w1,w16,w5],[w20,w2,w0,w49,w4,w3,w1,w5],[w6,w2,w0,w49,w4,w3,w1],[w126,w2,w0,w4,w3,w1,w5],[w89,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w28,w3,w1,w26,w5],[w2,w0,w4,w3,w1,w26,w16,w5],[w20,w2,w0,w4,w3,w1,w26,w5],[w30,w2,w0,w4,w3,w1,w26,w5],[w2,w0,w4,w54,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_9 : LevelN true s25_T 7 s25_d_7_9 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1047 [7286245734214553568,18029280833658000351,1837298352404784413,17678844253477135518,7103266660247746093,6259793721445210079,4474141370250354437,16082972480582317124,17821270894588270679,8693493156892611965,14230794717187929735,8607875401397690629,4688609286381100933,16133439745603622228,4842550630567591767,17632856941128986100,3706732513075672445,5899597992763611103,17489753883181219321,9077588826011674237,17490340104607050739,4465244069922821677,3153784116247584585,3122540397968250847,3127026426901337311,10772032745660135711,13715676736459003871,2451785549958264754,7072343365248253424,6238575402692206870,3663218641733846904,9076537198082383650,1037480627958570854,17827463184944996896,16098976653774277229,7922744776730748592,5899633177264578474,16098231078549844539,7484718035922938215,3544669503630746890,6586478744380461603,16070648035266781029,1238808828014624103,3612016502468215331,17891550521446440435,16115210025893361277,17635309850269185383,13287834533897115485,13339463780261869490,17343099787194354514,17531933559689920813,1612570656421780976,5870406419843736102,5899488014230325112,9076509297904942589,9893829012025635639,38647770151108881,12024417637900992784,9075624575697911293,16084174922705662807,17831966889847251491,7596996364701112653,8637637620677867231,8637655842492988952,9079065392309281577,16093252070089914535,7923327937169857172,8453559081862685167,6304464835180463479,7052412267231720499,4832284669664263664,9074860860701352572,9078045977381566711,3109592582866935576,3398840217015022010,13054712104288973489,310179462370180603,3151115035522929887,2157835272813771534,15122810755906330461,5865399901594615286,2915945761423987679,9790568432798954975,16079407438168711012,2451158270732020626,7923256715912895986,16087569769838403578,17782795123075969633,5142533017569769789,2387638419141062128,17537543761904616481,6248882980764821629,2400639044617199090,6302599808367537697,16752819233999060472,13008611970451109048,17632072716483763108,6105341638063631138,4962924174656069451,8875270140453582002,14784739102295979087,15122808106560869455,683973293308894985,9396237475164315409,2157672681697048695,16098629100466528141,3953929706736128663,1050709809906937331,4999522326429954065,6205389053752255539,9768173004126459871,17878753511765088223,9768577631358847357,3312274093368643415,16102896236657500561,17371924172449469731,3953916853445851469,13177355930151775733,12213187548926737906,10943483864007022559,10943502048531706387,17466681144267383069,17977800817732610429,3098745928200740653,11644020920186611679,5887497598355979765,8888897427091858655,17413131684560579413,1253182972633345309,17450357621985408902,2837795264471697981,7108896235229509087,6769515989742888927,76635084318441607,17472574536789493624,13177399872269248813,9664153474644868595,5367719430135257055,2392654391335561183,2454780732995264308,5307456553605788481,6916717546715119091,17430330433574415350,17529381278571552613,16081839901472730981,5435274751689771381,2444380870836094943,839885247460271262]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_10 : List (List Nat) := [[w68,w2,w0,w4,w1,w5],[w6,w2,w0,w4,w3,w1,w26],[w2,w31,w0,w4,w3,w1,w5],[w31,w0,w4,w3,w1,w5],[w2,w0,w84,w4,w3,w1,w5],[w34,w46,w2,w0,w3,w1,w5],[w34,w2,w0,w4,w28,w3,w1,w5],[w34,w2,w0,w4,w3,w1,w16,w5],[w34,w20,w2,w0,w4,w3,w1,w5],[w34,w30,w2,w0,w4,w3,w1,w5],[w34,w6,w2,w0,w4,w3,w1],[w2,w211,w0,w4,w3,w1,w5],[w2,w0,w90,w4,w3,w1,w5],[w2,w0,w4,w57,w3,w1],[w46,w2,w0,w4,w3,w1,w16,w5],[w20,w46,w2,w0,w4,w3,w1,w5],[w6,w46,w2,w0,w4,w3,w1],[w2,w0,w4,w3,w96,w1,w5],[w2,w0,w4,w3,w82,w1,w5],[w43,w2,w0,w4,w3,w1],[w2,w0,w4,w28,w1,w16,w5],[w6,w2,w0,w4,w28,w3,w1],[w71,w2,w0,w4,w3,w1,w5],[w123,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1,w16],[w2,w93,w0,w4,w3,w1,w5],[w2,w0,w51,w4,w3,w1,w5],[w20,w30,w2,w0,w4,w1,w5],[w20,w6,w2,w0,w4,w3,w1],[w2,w120,w0,w4,w3,w1,w5],[w2,w0,w80,w4,w3,w1,w5],[w2,w0,w4,w3,w48,w1],[w6,w30,w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_10 : LevelN true s25_T 7 s25_d_7_10 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 1062 [16275948536743208419,18198797793871513840,18198839720967875133,12060062433184354258,17512211259833620191,17090982610700567421,15698888453574524402,17556121019158595465,17632340070092133453,1963707957055043421,6137089853086440267,17633768096164118005,12096470391934663293,10168597963145916892,17932154546308387551,1871479445467791933,16081824237317082509,7072414155824762535,12096471866611304312,3133926687743114751,9076081317968590815,14667515342355947355,16073661861559165663,10623415543825240996,18200980304506410719,5589950053849459565,17994096626389082398,9076693731345673085,16130624986646705867,16073651243412493922,9076924646463240758,5616435265789878112,17529394575780610122,1763018662726597501,1281238454850602975,2382623963770093042,14402268375200177649,286180746171912483,16090374046273284063,2387225704240642487,16073984657891778337,17425353295693477287,18049849764521467005,9075239932074440671,8875393285449526044,17424940115752361259,7227703061172155949,2172189860347356383,7072348819861205077,6769622139732575028,16081054505608540871,3311519976275180385,17573780760773195266,6145001124846884701,1455577531127112224,2158288407711154432,9870421297251349190,2171054838840287711,3312555342620818936,7655545018772918078,9077259439658129551,7924126285956636620,7923335249375190995,14402381738569883547,6158795701762908046,17977794794548680671,10943515638468435885,17946660961548890846,10123517261601521021,13086705932933395877,16090050455049435995,16092123808242032501,18068164597510001367,16564012234109477891,15555161185756343797,17745944027288035140,9468322757159968125,2159150427740698743,15555266740452777886,5863123373491576311,1536260110584395231,17903922880467452434,9932653282019239453,10076768478685007727,17662640378157520863,8056409766334269344,8067686357587340799,17488567320823082495,6769390588900799990,16563984746451165041,6415341438689943111,4993504585178894820,6771186088445206302,3688728297933161614,16092826314393645891,9076918253331103585,16094296606116548366,17698686910007825331,13077085997682625917,6137666835631002292,2157760641504728443,9674970270357655806,517350044553050231,17437690690224209695,18151159757345419743,17575261686726592285,13971011714896297501,12843689475490201612,17524575761740797407,16075350354633366637,16075350328420987249,8695797076874474727,16094525846481517432,1576029513215354692,7925132645415935485,9075241096136089388,5416472995892289358,8875844275812387627,17470272066026594116,18311603059607684321,2379844398745659165,16106974959821546514,9075441405964189205,2879617714594307966,16088059510078209526,6768951880640757525,14330249248521969412,3971598116820385267,229754344948634145,17542047895395796856,11420565532709269117,9076004352777719620,17448597742583296958,9114716680614125405,3106212357369608827,16708263887789312843,12961214372773025724,3413151436606033399,2176781764463615867,1306340656459346005,2729048849856619318,6331893323037367796,16083886850011165503,9380432393505994097,7268585491727313142,6367515884534259187,3675256245896803807,16097868346053361728,2512735859485700343,11736107904726403065,17690279109545434678,5617225545528871741,9646468912847904619,17507707825386642934,13870512661870428029,9653429858800770613,6188884629875490293,16114149538393518351,6838680115635533559,3122319570601762650,9393934444872948437,14330303853574551007,6172884759214546774,22453]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7_11 : List (List Nat) := [[w6,w2,w106,w0,w4,w3,w1],[w107,w6,w2,w0,w4,w3,w1],[w137,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w111,w4,w3,w1],[w91,w6,w2,w0,w4,w3,w1],[w6,w2,w209,w0,w4,w3,w1],[w128,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w4,w146,w3,w1],[w119,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w169,w4,w3,w1],[w109,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w4,w3,w98,w1],[w97,w6,w2,w0,w4,w3,w1],[w6,w2,w0,w4,w108,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7_11 : LevelN true s25_T 7 s25_d_7_11 := levelStep_fast (nl := 1699) (nx := s25_x_6) (decHints s25_P 498 [17428798806256429224,16090303715431604135,9186779805006996931,13527541331614444315,6769689984664520059,9077054013940555666,13311376851676018831,12144087365793734535,4962848377014100168,16077442707406085627,17363815867363490295,9075519110403541896,17850173218833008847,14449829670092861309,5617892948198759933,13266350199431633860,18084479509307584753,9859591210759356285,17998319111280207327,639277274493603965,12828749533094475696,17908660080328347131,9419361654319628429,9347371508781529275,14114195667739074412,17248219387499138552,13266281529865184991,5804571407728712577,13298923951838065082,3106106469514523057,8599537433185814751,17431212785130385845,16107872323756851341,8902412021205273096,3310665280451631576,16070336584764828535,9419346231797397428,5449372045864931115,1535159866693291514,10228154904133099339,13022077817126095040,10162618336609260731,9800105586388950922,112017937799897019,17634363497431290328,5414819874996193837,12686441183761237471,16116429856743893890,3841005074921529624,10037945989489811227,6302078681328879659,9446545995811629023,3135833668876558218,15602856745332416760,4993927679045216754,7412779848399005151,1115634558918588338,10230695803942401978,3881915197308526417,12806397718691868144,13524986840059081147,14879325513820845234,17917695972067530613,1117658291979714957,13523614482691861889,17750057279341601759,13529497112544219997,9779701903707400159,13443682470259724155,2548464908054117879,8870861522053760735,13020668152360945375,16708169304873926135,1973]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_d_7 : List (List Nat) := (((s25_d_7_0 ++ (s25_d_7_1 ++ s25_d_7_2)) ++ (s25_d_7_3 ++ (s25_d_7_4 ++ s25_d_7_5))) ++ ((s25_d_7_6 ++ (s25_d_7_7 ++ s25_d_7_8)) ++ (s25_d_7_9 ++ (s25_d_7_10 ++ s25_d_7_11))))
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := (LevelN_append (LevelN_append (LevelN_append s25_l_7_0 (LevelN_append s25_l_7_1 s25_l_7_2)) (LevelN_append s25_l_7_3 (LevelN_append s25_l_7_4 s25_l_7_5))) (LevelN_append (LevelN_append s25_l_7_6 (LevelN_append s25_l_7_7 s25_l_7_8)) (LevelN_append s25_l_7_9 (LevelN_append s25_l_7_10 s25_l_7_11))))
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 519 = s25_d_7.length := by decide +kernel
def s25_d_8_0 : List (List Nat) := [[w2,w0,w12,w4,w3,w1,w5],[w44,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w14,w3,w1,w5],[w37,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w17,w1,w5],[w29,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w10,w5],[w9,w2,w0,w4,w3,w1,w5],[w2,w70,w0,w4,w3,w1,w5],[w2,w0,w4,w7,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_0 : LevelN true s25_T 8 s25_d_8_0 := levelStep_fast (nl := 519) (nx := s25_x_7) (decHints s25_P 840 [6801630874374112230,5695786160820741215,1436740572243059957,849985040028732735,2976642198788881596,4359263846742825551,2806146681299488127,1061888536745407343,5752491384803982279,2161533718520354558,18041148495378693305,16149451328076037270,11854870449590049,17293867580364161072,461075736228266040,693446645886874342,4591132227650264926,1296315168197658872,2286138038662618910,1434051178408834785,16639100670145093990,2459007941937865233,12817116025345662752,16080942160860093945,2449872297593273777,1306361383957718558,2387504915101380898,2460002382627611682,2821261208683004383,13970003445058325234,99475848665375223,1231283702908853745,1232510611847647507,7142452921871614431,1233073561813279054,2159106500021043679,15122855680367779597,16081810986567015923,3600031335922603473,18001414982762746335,7403106308676627741,3919097517843571775,2161114155356911078,16275743100349046765,3473172732728782385,2159387296392274399,2158101915121082222,16275766143440053134,2291802228041681657,3737457665503551972,16083267834103084063,17525537171936853985,17583288113187204673,7355543828776109095,5588760716906546246,10260200941047727940,9159744945523654287,4579937204066382303,17428876810635042628,17524704502344523261,17366688304958078749,16083513506565119930,4490637773697729538,17753364557711344351,15778364454698345993,15000927063881154223,2013129786451161279,17587364897152439007,3310831139243970861,16197498285968978033,16123218661583433201,3314388603532868882,3310464781808492290,14002304705668969010,3312154393774518752,3311449944361197442,14110391111758246834,17348920462778196448,17729559511566257227,6868326841618290185,17461137389444607481,3311081521985700653,14364073655798228067,17755497465013022194,16576052474653369925,3313016411712778949,17852219642378117043,4818592313846718347,16340541787129175890,8371618049426730481,11830385861782422239,14136231070018953925,3310925340734513861,4818576784630951124,16109690266784237071,10456793802392599761,2159813432094620847,3314701626063728529,16068847868554773937,504404613705760850,16113349364956540679,3311362744647545426,6192560735724253013,3225104076082188427,2159677587883172390,9236311871137483741,484337864456462219,1266969385901293584,3310344935195205377,16072875238086598597,3310427229823635282,3310464679749427718,2788047260413403686,2171969631322008338,2478719162895445491,2821266238095109618,11974501187300240882,55782583844954847]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_1 : List (List Nat) := [[w2,w0,w7,w3,w1,w5],[w62,w2,w0,w4,w3,w1,w5],[w8,w2,w0,w4,w3,w1,w5],[w8,w2,w0,w3,w1,w5],[w2,w61,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w15,w1,w5],[w24,w2,w0,w4,w3,w1,w5],[w33,w2,w0,w4,w3,w1,w5],[w2,w55,w0,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w13,w5],[w36,w2,w0,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_1 : LevelN true s25_T 8 s25_d_8_1 := levelStep_fast (nl := 519) (nx := s25_x_7) (decHints s25_P 926 [10064404048864065520,13668296466605461983,13793271577773813240,16133633226419598777,17300347004309671778,7712045162958956333,7434865016105628383,8277379113965548255,3313086778636921641,7956689759189000119,4348426855543519,288233674798935558,108894532111884032,1306358387143280384,17663645491746120159,2440927861614280477,89511139070914037,1302123140312739312,17618890124608803346,1593358849530380103,7358346891056655857,1243293874567250449,8147495708347456497,17370669314994450801,1017237032720755485,4300988168941985595,1855219171835327199,17350168073529283295,17883214575351945261,1227562886836716976,1236570086087142897,6562049982297878001,3311996066411614943,10583204668436798329,13815123856616664569,17422507148374781433,17955273273196534061,17559600251832833457,18083001377306123805,16069071077513871163,262016930756362658,17699954995211120731,3312087152851905069,12262721905386086538,17920350626850562144,16137228916006969330,18095448977984126210,16193305928878727154,3310146001207222033,8101976735432573146,17524713277330862576,17416227948103793197,16083513918861814573,4517659371461952690,14119000281039876831,3332313941110534623,17776516103065190287,14118858360638980035,18037724674967991839,17363115970823972397,216187060780738605,3310281163351012144,2527332350692552843,16117026241946526483,534499203873714,3741134453869325811,8319100633860484595,17320857558355156787,14041982709266390061,844683398946306,1621637917360863,18244608885516076807,17429892618549963549,16128267671645967133,14208276282725232962,3311093520139317983,17925135191327761260,17429808457607781421,16654063169134902317,7225141792140967154,4899917778670142259,4970898615861784052,810458751176045684,945187747958487871,3313311513005121332,138220861629611777,15577370668490904287,3310198516365763295,12749885090414063629,15194948273574986548,3761704066592091636,490662221937067471,3094904496741404422,5628922630399456079,6003047570595509071,2657388707957502799,13511472942287055,17295801079615455296,924046743460569072,3313189024750833518,3327581656408903677,16347853539485085941,17721944974967115604,17355698622100721648,3251033497206250393,16130714218075238363,3312075593133961746,3312365500200284014,16514119758965955470,3039365161585636063,16068857961417223664,5478332761572904146,16122374253846463135,3314335826924403938,17500740959161475070,3310795734810308082,9164246790172176735,18082761328610046687,16081777915564703533,7782222246737554932,14369984647665999662,278941967940191942,145204962482593281,278996540872061214,30399642121543172,14988108134260699248,17713732516661894645,3311797131905166877,15997328778588020017,17075120769014825951,18087546407777534943,2223898872856698876,17371473384126219231,866275288686909]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_2 : List (List Nat) := [[w22,w2,w0,w4,w3,w1,w5],[w2,w0,w32,w4,w3,w1,w5],[w2,w0,w4,w3,w66,w1,w5],[w45,w2,w0,w4,w3,w1,w5],[w52,w2,w0,w4,w3,w1,w5],[w2,w0,w49,w4,w3,w1,w5],[w2,w0,w4,w3,w1,w26,w5],[w34,w2,w0,w4,w3,w1,w5],[w46,w2,w0,w4,w3,w1,w5],[w2,w0,w4,w28,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_2 : LevelN true s25_T 8 s25_d_8_2 := levelStep_fast (nl := 519) (nx := s25_x_7) (decHints s25_P 946 [10805632207475171173,16074873372352144911,16088290617966536211,3864438071583701011,15077476238312018911,16090364722889379840,1145023649199476243,2158930642584604422,2158930105713692493,2183214542885877231,9430259936655650288,3310298755537448447,278941882047725597,161554287532198918,5990877267493987295,5901058368779592671,5901058506218677215,8069749309928983628,17407043616675332052,873119853083468349,18434433452401180945,1369047294946418989,16076482735783358461,16077319759662685219,5098883139415117922,17799316160206721759,1230096302552842813,1233744263894672351,3767790164130076439,3319983345490976564,2160971306100667359,2477575941381582836,3170325089316893282,18393227974519243231,17375486746543906594,16077888191115495725,16135549616307106611,3323958964217114915,17464450354629386529,17447599431907164989,5328570001201984034,4463350222115434849,4463367547202376067,8174334191470711187,13182229507138884081,16071939634521584097,2202813559342824466,18027332138065649425,4466975857074631139,3738302777875750800,16798248743481587169,2509417528623840754,2450559506635162210,17447775353767596306,16114427515063370813,2415045683197704000,4674528830413467938,9524540644963462647,4725084228039076383,11546665270017586227,1234568071116694495,4846791575030862355,8017798510435803635,1316140802049524982,17604463319904632342,5716281655597269037,4463350427786645748,17370707216518152500,16103796918041119533,17703718304425661138,1301893309427424912,4917360211270924062,17694914383580099553,5902265654121030717,17889387958533945615,1306639139004182465,16123441574720229855,16123448597491609858,17961445093758347586,16073947514501307841,3313157147187868306,17362184834179714956,16077888191153299452,4463368574520121923,12987803059846517076,3333754251850302431,6043587906222939940,6043600477085624784,16073735345638907169,1159221573983269459,1230395361929221087,17929341876697112852,1232893319394070004,17932119364620646609,1288550949157929517,16080997407855619569,3311503483863956402,2585013675604762414,2167731015006675413,17893891439116833759,2750102741553354045,6043584573108605919,1230646132940481068,6043550264993477090,2121030478719838717,16098676390058651938,69077853687206658,17424208352801595678,3311655552929483565,1302068123893227311,67929193913131282,6869080032350118418,68962400343285775,6846589014224430047,5175162654908417022,6067268191533653830,18018624985000977119,17898113219901918979,16089441667653805869,4918003789803308194,17866588224740863475,1451307101702189117,4464557291767809060,4918469619659038644,18018695901138010931,4842570695067252285,17699421479408448564,90431392]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8_3 : List (List Nat) := [[w2,w0,w4,w3,w1,w16,w5],[w20,w2,w0,w4,w3,w1,w5],[w30,w2,w0,w4,w3,w1,w5],[w6,w2,w0,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8_3 : LevelN true s25_T 8 s25_d_8_3 := levelStep_fast (nl := 519) (nx := s25_x_7) (decHints s25_P 337 [18383418797245136671,3310958871303888730,3314402426026401600,2262563978350912436,3311081271696947935,18356469968514768790,3310677113127000621,2584786076815253310,16922103935105445942,16124080693803163185,2527402384242374483,3791525539843612333,8319183394388782765,316453285897987123,2604228493091159540,15308988869604819988,16284576318977204722,17530773784015323615,17880099632173014557,4984906319229280225,3311412119470760671,13559761458931359593,1242423893747969524,4464249488702645215,6043695726243078004,5432430896357696223,17538079343281099587,16590683798177568317,4819717067849794355,7196489366350819811,12104443967281539071,2178284128313000415,17429228914262289909,13823568138955871533,14928930987453263355,1221919423987900245,4890717755801465630,17573923229118316030,17370192323475125821,8349568653692302608,8349452973497597425,8592294641621482996,18047013972476457951,16129428744935814973,18071250639298985587,1089302375052250141,16115215630962011642,3311925697536982338,17911624735246180294,14919350198862842413,1432143779507170547,16089656348853288435,4465393655934221363,7196477592823914261,521850637726924277]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_d_8 : List (List Nat) := ((s25_d_8_0 ++ s25_d_8_1) ++ (s25_d_8_2 ++ s25_d_8_3))
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := (LevelN_append (LevelN_append s25_l_8_0 s25_l_8_1) (LevelN_append s25_l_8_2 s25_l_8_3))
def s25_x_8 := toC16 s25_d_8
theorem s25_n_8 : 35 = s25_d_8.length := rfl
def s25_d_9 : List (List Nat) := [[w2,w0,w4,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_9 : LevelN true s25_T 9 s25_d_9 := levelStep_fast (nl := 35) (nx := s25_x_8) (decHints s25_P 51 [13255877069435716598,6050079183256048886,18320490440200286695,6896412149119733539,2195680637082388471,18410650351534797167,8062835210912558997,4309460519446261]) s25_cfg s25_l_8 s25_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 10 := lowSearch s25_B s25_l_9 (by decide +kernel)

def T_raw : Nat := 18354985649347166207
def wit : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s25_T) (V := 12) (p0 := 0) (p1 := 16) (p2 := 20) (p3 := 22) (by decide +kernel) (by decide +kernel) s25_B (by change LowN true s25_R s25_T 10; exact s25_L) h hlt

end PEqualNP.Outside.V_meta_129304__k12

theorem PEqualNP.Outside.V_meta_129304__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18354985649347166207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18354985649347166207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129304__k12.upper, PEqualNP.Outside.V_meta_129304__k12.lower⟩
