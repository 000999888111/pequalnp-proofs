import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128704__k12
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 18446744069414584320
def w2 : Nat := 17361641481138401520
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18422818335611355050
def w6 : Nat := 12297829382473034410
def w7 : Nat := 71777214277877760
def w8 : Nat := 14738254668489084040
def w9 : Nat := 1083695196212432650
def w10 : Nat := 1085102592318504960
def w11 : Nat := 71776119077928960
def w12 : Nat := 17339123139398922400
def w13 : Nat := 18446462598732840960
def w14 : Nat := 14699974363705298124
def w15 : Nat := 17365863605790044400
def w16 : Nat := 3684563667122271010
def w17 : Nat := 57421771435671756
def w18 : Nat := 18442521884633399280
def w19 : Nat := 18446744073692839680
def w20 : Nat := 18446687779573189836
def w21 : Nat := 18446744073456906480
def w22 : Nat := 14754017507706719424
def w23 : Nat := 14757395255531667456
def w24 : Nat := 264913582878960
def w25 : Nat := 4289396650
def w26 : Nat := 17339123139651239850
def w27 : Nat := 3472328296227680304
def w28 : Nat := 18446479155831767040
def w29 : Nat := 18374967950353367040
def w30 : Nat := 12659530246579202730
def w31 : Nat := 18446650248717314730
def w32 : Nat := 14699973487545339084
def w33 : Nat := 17365863670213570800
def w34 : Nat := 13889313184910721216
def w35 : Nat := 71776119061217280
def w36 : Nat := 1107620934052741120
def w37 : Nat := 18374686483966525440
def w38 : Nat := 4294901760
def w39 : Nat := 3689292520605548544
def w40 : Nat := 18229723555195321596
def w41 : Nat := 18389322302270537472
def w42 : Nat := 18422818331321958400
def w43 : Nat := 17294086455919964160
def w44 : Nat := 225176545447116
def w45 : Nat := 18389322297992282112
def w46 : Nat := 18446727516610621680
def w47 : Nat := 18446742978476179200
def w48 : Nat := 868082074056920076
def w49 : Nat := 3689345503322124336
def w50 : Nat := 18446462602775101440
def w51 : Nat := 18446462599591821312
def w52 : Nat := 18442521880339415040
def w53 : Nat := 3435973836
def w54 : Nat := 281109898919850
def w55 : Nat := 17361376567555522560
def w56 : Nat := 4557430888546185264
def w57 : Nat := 3746713415854522368
def w58 : Nat := 57421771422302208
def w59 : Nat := 17361641481391042800
def w60 : Nat := 17361641481340517628
def w61 : Nat := 18422537230001766400
def w62 : Nat := 14757395255531719884
def w63 : Nat := 14757395258765525184
def w64 : Nat := 281105609588650
def w65 : Nat := 18379189048490131200
def w66 : Nat := 14757170082422194176
def w67 : Nat := 18446744073451663520
def w68 : Nat := 17294087486712115440
def w69 : Nat := 18374966859431673600
def w70 : Nat := 14771750482783227084
def w71 : Nat := 281470681743360
def w72 : Nat := 13889366167627297008
def w73 : Nat := 18442240478376099840
def w74 : Nat := 4222189075169280
def w75 : Nat := 3689348813882916864
def w76 : Nat := 18229670572478745804
def w77 : Nat := 17361641477096079360
def w78 : Nat := 18446744069431296000
def w79 : Nat := 5787213827046133840
def w80 : Nat := 17365863605789061360
def w81 : Nat := 13889313185719185648
def w82 : Nat := 14738254669346963370
def w83 : Nat := 14754017507707505868
def w84 : Nat := 14699974363718667468
def w85 : Nat := 1085086035472220160
def w86 : Nat := 14699973487531969536
def w87 : Nat := 18422762114489437320
def w88 : Nat := 3746769709131890688
def w89 : Nat := 4557430887737720832
def w90 : Nat := 18389041707765399552
def w91 : Nat := 18427603483229880234
def w92 : Nat := 17578658688232845552
def w93 : Nat := 18374966859428331468
def w94 : Nat := 18374967890207113200
def w95 : Nat := 71777214293606640
def w96 : Nat := 18374967954631622400
def w97 : Nat := 3688504376926679856
def w98 : Nat := 868294004923223244
def w99 : Nat := 14757382013288497344
def w100 : Nat := 17294086455935693040
def w101 : Nat := 18446727516357980400
def w102 : Nat := 6148820867675914240
def w103 : Nat := 14699974312165690560
def w104 : Nat := 70932776479359228
def w105 : Nat := 18388477864458649392
def w106 : Nat := 14974415773995368448
def w107 : Nat := 17365019232399323388
def w108 : Nat := 71776995251257548
def w109 : Nat := 18389322083230547712
def w110 : Nat := 17578661999602102512
def w111 : Nat := 18442520853841248000
def w112 : Nat := 71777149870080240
def w113 : Nat := 18442521884617670400
def w114 : Nat := 14757451549668016128
def w115 : Nat := 4293984240
def w116 : Nat := 1085367505901322240
def w117 : Nat := 18446462603011031040
def w118 : Nat := 71776849216798890
def w119 : Nat := 17361376567808163840
def w120 : Nat := 18216212550151634124
def w121 : Nat := 1152640029898506240
def w122 : Nat := 922126094231669964
def w123 : Nat := 3746713415867891712
def w124 : Nat := 3708432819026329600
def w125 : Nat := 17365863670208327840
def w126 : Nat := 17365863262192660640
def w127 : Nat := 18422818335359037600
def w128 : Nat := 72041097068605680
def w129 : Nat := 18429010879589711808
def w130 : Nat := 18374967735588290508
def w131 : Nat := 71777214291247308
def w132 : Nat := 18446462603027795148
def w133 : Nat := 18446744069414646000
def w134 : Nat := 281470681805040
def w135 : Nat := 18374966859430690800
def w136 : Nat := 71777214294589440
def w137 : Nat := 3692726565143052288
def w138 : Nat := 1083695195960115200
def w139 : Nat := 71776183485726720
def w140 : Nat := 868294004721110220
def w141 : Nat := 17365863601746739200
def w142 : Nat := 14757382013086384320
def w143 : Nat := 18446744072850558156
def w144 : Nat := 4042322160
def w145 : Nat := 18446744073709486080
def w146 : Nat := 13889313185112837324
def w147 : Nat := 225179981368524
def w148 : Nat := 11574427654092267680
def w149 : Nat := 3746770586163098402
def w150 : Nat := 18446687487515413640
def w151 : Nat := 18422553765625859850
def w152 : Nat := 3746769636989809442
def w153 : Nat := 3684563667324124970
def w154 : Nat := 57420895262343168
def w155 : Nat := 3684563670553788330
def w156 : Nat := 17361641477904543792
def w157 : Nat := 3708489404357017600
def w158 : Nat := 4222124651642880
def w159 : Nat := 17361641477096141040
def w160 : Nat := 17578658688434958576
def w161 : Nat := 3689348814691381296
def w162 : Nat := 14757395259826621644
def w163 : Nat := 18424225731969744810
def w164 : Nat := 17348130476097859824
def w165 : Nat := 18427603481803795114
def w166 : Nat := 49258872554782890
def w167 : Nat := 866956156969946120
def w168 : Nat := 18446518892869189632
def w169 : Nat := 18229723554993205488
def w170 : Nat := 3689292524041469952
def w171 : Nat := 14771750701823216844
def w172 : Nat := 14355442855575552
def w173 : Nat := 67555025202708480
def w174 : Nat := 18446463698244403200
def w175 : Nat := 1095216660480
def w176 : Nat := 14757395258954271744
def w177 : Nat := 1085102592570167040
def w178 : Nat := 18432388630837264128
def w179 : Nat := 17216961135462248174
def w180 : Nat := 723401728380766730
def w181 : Nat := 12682042725772536490
def w182 : Nat := 11574515958619894000
def w183 : Nat := 12659337080509235200
def w184 : Nat := 18374686483949813760
def w185 : Nat := 18446650250148948650
def w186 : Nat := 67555025218437360
def w187 : Nat := 18085043209519168250
def w188 : Nat := 6124988953138320640
def w189 : Nat := 1080880403494997760
def w190 : Nat := 4551466910095118090
def w191 : Nat := 1128731192496623370
def w192 : Nat := 1083695200249450250
def w193 : Nat := 17339123139600776360
def w194 : Nat := 17365863602555400240
def w195 : Nat := 14754017508566486208
def w196 : Nat := 14736002834320116940
def w197 : Nat := 18206026382371769480
def w198 : Nat := 14747824817699474568
def w199 : Nat := 14738254669346950280
def w200 : Nat := 14699974312179059916
def w201 : Nat := 3746769709952938032
def w202 : Nat := 17582039699322630384
def w203 : Nat := 18429010875298873344
def w204 : Nat := 17733194115710976
def w205 : Nat := 4551519824092217130
def w206 : Nat := 13907046379026432192
def w207 : Nat := 18206079296368868520
def w208 : Nat := 70932776462843904
def w209 : Nat := 18375811292951740416
def w210 : Nat := 18158790778732477692
def w211 : Nat := 18443366318154448896
def w212 : Nat := 18388477860177248256
def w213 : Nat := 58266209237336064
def w214 : Nat := 3530594505465016368
def w215 : Nat := 17365019228356214784
def w216 : Nat := 17365019180859715824
def w217 : Nat := 18389323174165610496
def w218 : Nat := 57702365930717184
def w219 : Nat := 18389322302022021168
def w220 : Nat := 57421775717204172
def w221 : Nat := 17579784588139950320
def w222 : Nat := 17579787916688814320
def w223 : Nat := 18422593451123684130
def w224 : Nat := 18422818332179837730
def w225 : Nat := 1083695200249511850
def w226 : Nat := 18422537230001831850
def w227 : Nat := 14758521176054615248
def w228 : Nat := 71776995234545664
def w229 : Nat := 18374967074180038656
def w230 : Nat := 18374910784338644172
def w231 : Nat := 18374967731310034944
def w232 : Nat := 71776338104549376
def w233 : Nat := 72001514649996492
def w234 : Nat := 18389322078948950016
def w235 : Nat := 57421990465634304
def w236 : Nat := 14738310889611001770
def w237 : Nat := 3746714511071182848
def w238 : Nat := 70932776478572784
def w239 : Nat := 18389322083243917056
def w240 : Nat := 18442521881198211888
def w241 : Nat := 71776122500533452
def w242 : Nat := 866956157020409610
def w243 : Nat := 3692670220326862848
def w244 : Nat := 18446744072849771712
def w245 : Nat := 4503595332403200
def w246 : Nat := 14754017559246326988
def w247 : Nat := 18442521944763924480
def w248 : Nat := 18442521880339480560
def w249 : Nat := 26740530809405440
def w250 : Nat := 14757395258761330816
def w251 : Nat := 18446462602769858560
def w252 : Nat := 867168105016118476
def w253 : Nat := 18422801799987261600
def w254 : Nat := 252317450
def w255 : Nat := 18442520849547264000
def w256 : Nat := 4223219867320320
def w257 : Nat := 17365599787422842880
def w258 : Nat := 71777149853368320
def w259 : Nat := 18374966919561216000
def w260 : Nat := 18374950366757253360
def w261 : Nat := 18374967885928857600
def w262 : Nat := 264574274830250
def w263 : Nat := 18374967954379960560
def w264 : Nat := 18429010879590498252
def w265 : Nat := 18442520853842231040
def w266 : Nat := 18226345855474007292
def w267 : Nat := 18446744072837188812
def w268 : Nat := 13892690884632035520
def w269 : Nat := 4043305200
def w270 : Nat := 17362485918953435376
def w271 : Nat := 18446686903399861452
def w272 : Nat := 14758239696782675148
def w273 : Nat := 14771750482779884748
def w274 : Nat := 17294087486727844080
def w275 : Nat := 18445336677098516720
def w276 : Nat := 17361641481390718970
def w277 : Nat := 18374967735601659852
def w278 : Nat := 71777149869097200
def w279 : Nat := 18392700053530672896
def w280 : Nat := 1085367505901383920
def w281 : Nat := 18446727512315719920
def w282 : Nat := 18446743197519511296
def w283 : Nat := 18229723550950883328
def w284 : Nat := 3377751260921868
def w285 : Nat := 868082073854803968
def w286 : Nat := 18446744069427953868
def w287 : Nat := 18228597638108347640
def w288 : Nat := 14738029784001413120
def w289 : Nat := 14738254665057566720
def w290 : Nat := 14762180403150192640
def w291 : Nat := 14757170078986272768
def w292 : Nat := 18446687775278235648
def w293 : Nat := 13890439101997695172
def w294 : Nat := 1083678660588339200
def w295 : Nat := 17362783942439403520
def w296 : Nat := 17363048873454469120
def w297 : Nat := 18446727512315658240
def w298 : Nat := 1085086035219578880
def w299 : Nat := 18446743708631760810
def w300 : Nat := 67555025219223804
def w301 : Nat := 18446742978479521536
def w302 : Nat := 13527612320434006698
def w303 : Nat := 18379189044211875840
def w304 : Nat := 18446655767750290090
def w305 : Nat := 18446743042900688640
def w306 : Nat := 18432388630849847232
def w307 : Nat := 18446742978491907840
def w308 : Nat := 18446742974197923840
def w309 : Nat := 18432388630837264332
def w310 : Nat := 67555025219420400
def w311 : Nat := 16204198715729174752
def w312 : Nat := 15914838024376868060
def w313 : Nat := 2459565876494606882
def w314 : Nat := 5497853135693827148
def w315 : Nat := 9838263505978427528
def w316 : Nat := 4919131752989213764
def w317 : Nat := 47851476196393130
def w318 : Nat := 11719107999768421026
def w319 : Nat := 12610271374108307200
def w320 : Nat := 14757320200119158920
def w321 : Nat := 18374873400926579200
def w322 : Nat := 4557361348983324672
def w323 : Nat := 12297904441321516782
def w324 : Nat := 18374742559042843392
def w325 : Nat := 12297922840961417130
def w326 : Nat := 14757170958595522764
def w327 : Nat := 280375465148160
def w328 : Nat := 17506321826814554866
def w329 : Nat := 18062524867779689130
def w330 : Nat := 12658122850304700330
def w331 : Nat := 13892690936171643084
def w332 : Nat := 3746770585305219072
def w333 : Nat := 18408462892744638208
def w334 : Nat := 14699974071647521928
def w335 : Nat := 3688222897654084386
def w336 : Nat := 3746769636975325986
def w337 : Nat := 3746713415853408256
def w338 : Nat := 17365863262186434720
def w339 : Nat := 1080880446444670730
def w340 : Nat := 13871298512578871210
def w341 : Nat := 17555862178843262890
def w342 : Nat := 38281185237598122
def w343 : Nat := 57421775716155374
def w344 : Nat := 18446674259016138880
def w345 : Nat := 4575375747497000960
def w346 : Nat := 18446744072644247680
def w347 : Nat := 4575445561125109760
def w348 : Nat := 13871351769113620720
def w349 : Nat := 17361641481340255480
def w350 : Nat := 17361641477908738160
def w351 : Nat := 18446462603027795080
def w352 : Nat := 18446462599596277760
def w353 : Nat := 13871298512331796720
def w354 : Nat := 18228544380513864840
def w355 : Nat := 867167812958342280
def w356 : Nat := 14738241439989809280
def w357 : Nat := 3708486076620812400
def w358 : Nat := 14738254668287230080
def w359 : Nat := 3708489405169676400
def w360 : Nat := 14738254669352520840
def w361 : Nat := 14738254665057619080
def w362 : Nat := 1085102592368968450
def w363 : Nat := 18446462599590707200
def w364 : Nat := 14762180406385098960
def w365 : Nat := 3684563670559306530
def w366 : Nat := 3684788555041406890
def w367 : Nat := 224888777015210
def w368 : Nat := 866959464094764810
def w369 : Nat := 4556251984700313354
def w370 : Nat := 1083695196010578690
def w371 : Nat := 1083695199442096010
def w372 : Nat := 17339123139605232876
def w373 : Nat := 1083695199446552526
def w374 : Nat := 4551519823284801290
def w375 : Nat := 4556304970903326474
def w376 : Nat := 18442521880344658000
def w377 : Nat := 71777214288363680
def w378 : Nat := 17339123139656806560
def w379 : Nat := 18446479134356930560
def w380 : Nat := 4294905610
def w381 : Nat := 14757398566092459982
def w382 : Nat := 14757382030468366532
def w383 : Nat := 18229952047455521996
def w384 : Nat := 14757395259018104782
def w385 : Nat := 14757395258765787332
def w386 : Nat := 18446462603027746570
def w387 : Nat := 18446462602775429120
def w388 : Nat := 1083695200255020810
def w389 : Nat := 1083695195960119050
def w390 : Nat := 14738257975613902730
def w391 : Nat := 18446743730106597290
def w392 : Nat := 17339139675275329450
def w393 : Nat := 14738254668539547530
def w394 : Nat := 71776123356184490
def w395 : Nat := 72057589743026090
def w396 : Nat := 14756256113381392576
def w397 : Nat := 17362767398427229436
def w398 : Nat := 14756269341678813376
def w399 : Nat := 14738254957115395276
def w400 : Nat := 17363048856274596080
def w401 : Nat := 3684563670553735970
def w402 : Nat := 17339123139651236000
def w403 : Nat := 17294087486913445116
def w404 : Nat := 1083976675484110602
def w405 : Nat := 13528738237520718506
def w406 : Nat := 3688504380361814832
def w407 : Nat := 71776870691635370
def w408 : Nat := 12321754776968276650
def w409 : Nat := 14771750482581897408
def w410 : Nat := 13546752618850331306
def w411 : Nat := 14714328930400914636
def w412 : Nat := 17298308645010862320
def w413 : Nat := 18374687579183185920
def w414 : Nat := 14954993707731570570
def w415 : Nat := 13871298511519137920
def w416 : Nat := 3490342969619263600
def w417 : Nat := 224884487670920
def w418 : Nat := 18446744072846101640
def w419 : Nat := 3431517320
def w420 : Nat := 18446744070272463650
def w421 : Nat := 18422818334753475720
def w422 : Nat := 14974134298210127822
def w423 : Nat := 216739039242486530
def w424 : Nat := 18446479138651836170
def w425 : Nat := 16535624093450
def w426 : Nat := 18446744069666901770
def w427 : Nat := 1083959766197927850
def w428 : Nat := 18422818331574275850
def w429 : Nat := 19365474966228172
def w430 : Nat := 18445320141726740720
def w431 : Nat := 18422537225712435200
def w432 : Nat := 24206843702149120
def w433 : Nat := 18446462963805061120
def w434 : Nat := 19140593910074572
def w435 : Nat := 23925377315307520
def w436 : Nat := 14757395255536123972
def w437 : Nat := 18446462598738411520
def w438 : Nat := 18422818335611289600
def w439 : Nat := 18422818331322023850
def w440 : Nat := 13816973011718941354
def w441 : Nat := 4557430888794701568
def w442 : Nat := 18445899635877805824
def w443 : Nat := 18229723555178806272
def w444 : Nat := 18378344610675097344
def w445 : Nat := 18433233068652297984
def w446 : Nat := 18229723551759347760
def w447 : Nat := 14974415777468305152
def w448 : Nat := 1139146612494041292
def w449 : Nat := 18446463474919538892
def w450 : Nat := 18432387754663935744
def w451 : Nat := 3689292524041522380
def w452 : Nat := 18446687779556477952
def w453 : Nat := 225180840348876
def w454 : Nat := 18446743854649507584
def w455 : Nat := 18446669013429430954
def w456 : Nat := 18446518897147392768
def w457 : Nat := 18432388849880596224
def w458 : Nat := 14757451553090633472
def w459 : Nat := 3688504380361867248
def w460 : Nat := 14771750479360622592
def w461 : Nat := 17361376567757635584
def w462 : Nat := 18446727516408508656
def w463 : Nat := 281410551218160
def w464 : Nat := 18424225730543659690
def w465 : Nat := 18379190079282282240
def w466 : Nat := 1085367506153045760
def w467 : Nat := 18446727516593909760
def w468 : Nat := 18446744009268330240
def w469 : Nat := 18446479160109960960
def w470 : Nat := 18379188984065621760
def w471 : Nat := 3689292520807661568
def w472 : Nat := 225176747560140
def w473 : Nat := 1152656586745774080
def w474 : Nat := 17361641481374334720
def w475 : Nat := 18446743707205675690
def w476 : Nat := 12302614530091559594
def w477 : Nat := 12299236778831424170
def w478 : Nat := 12321754755493440170
def w479 : Nat := 18229723554993208572
def w480 : Nat := 13889313185112834240
def w481 : Nat := 18432388626559008768
def w482 : Nat := 18432388630850633676
def w483 : Nat := 18446742978492890880

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w3,w311],[w312,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w3,w179,w2],[w313,w3,w2],[w148,w3,w2],[w79,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 17215835175425601248
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(1085102592571150095,4,[0,3,1,4],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[5,6,9,10,17],[0,1,2,4,18,20])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [32,64,512,1024,131072]
def s2_QM : List Nat := [1,2,4,16,262144,1048576]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 5 6 64 17043521 1073741823 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 12154274953883855020
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s3_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12297266784706800380
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,9,11,21],[0,10,12,17,18,20])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,16,512,2048,2097152]
def s4_QM : List Nat := [1,1024,4096,131072,262144,1048576]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 5 6 64 17043521 1073741823 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,128]
def s5_QM : List Nat := [1,2,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w314,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w315,w3,w2],[w316,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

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
def s7_d_2 : List (List Nat) := [[w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 255020220199601034
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,128,256,512]
def s8_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1]]
def s8_d_3 : List (List Nat) := [[w317,w3,w2,w4],[w6,w3,w40,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 7957419012188434030
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64]
def s9_QM : List Nat := [1,16,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,1]]
def s9_d_1 : List (List Nat) := [[w318,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w148,w6,w3],[w180,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12321]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3083886901221665484
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,512,2048,8192]
def s10_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1504]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 9262356915991249034
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,128,32768]
def s11_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12461650318627745008
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 13617967166949997820
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768]
def s13_QM : List Nat := [1,2,256,512,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2784]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12451517064844979404
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12451591848815554768
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,5,[4,3,1,0],true) := mkSlice (w := 4) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (3472328296227680304,3,[4,0,3],true) := mkSlice (w := 4) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (71777214294589695,4,[1,2,4,0],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (3689348814741910323,4,[2,3,0,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(14699973487531969536,4,[0,2,4],false),(17361641481138401520,5,[4,3,1,0],true),(4919131752989213764,4,[2,4,3],false),(12297829382473034410,4,[1,2,3,4],false),(3472328296227680304,3,[4,0,3],true),(6124988953138320640,4,[1,2,4],false),(71777214294589695,4,[1,2,4,0],false),(17361376567555522560,3,[0,1,3],false),(6148914691236517205,5,[1,2,3,4],false),(23925738098196565,3,[1,2,4],false),(3689348814741910323,4,[2,3,0,4],false),(18374966859414961920,5,[0,1,2,4],false),(14757395258967641292,5,[0,2,4,3],false),(18446462603027742720,4,[0,1,2,3],false),(18374686483949813760,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[(2,0,3)]),(9,[]),(10,[]),(11,[]),(1,[(1,1,2)]),(12,[]),(13,[]),(14,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,7,12,13,14,19,22,26,27,29,31],[0,2,3,5,9,10,11,17,20,21,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,128,4096,8192,16384,524288,4194304,67108864,134217728,536870912,2147483648]
def s15_QM : List Nat := [1,4,8,32,512,1024,2048,131072,1048576,2097152,16777216,33554432,268435456,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 17 17 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,8,12,5,14,0,2,4,6,3,11,7,10,15,17,20],[18,19,22,9,21,24,16,13,23,25,26,27,28,29,30,31],[33,32,34,35]]
def s15_d_3 : List (List Nat) := [[w181,w2,w120,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w182,w6,w3,w43,w0],[w121,w6,w2,w120,w0],[w24,w6,w43,w120,w0],[w24,w122,w6,w43,w0],[w181,w3,w43,w2,w0],[w24,w121,w6,w3,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 4 [3888443]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 6 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w6,w183,w3,w2,w4,w0],[w79,w319,w3,w2,w4,w0],[w79,w183,w3,w2,w4,w0],[w79,w3,w2,w184,w4,w0],[w6,w320,w2,w4,w0],[w6,w3,w2,w321,w0],[w182,w6,w3,w2,w4,w0],[w102,w6,w3,w43,w2,w0],[w322,w6,w3,w2,w4,w0],[w323,w3,w2,w4,w0],[w6,w3,w2,w324,w0],[w122,w6,w2,w4,w0],[w121,w6,w3,w2,w4,w0],[w6,w43,w2,w120,w0],[w122,w6,w43,w2,w0],[w121,w6,w3,w43,w2,w0],[w24,w6,w3,w43,w0],[w325,w3,w2,w4,w0],[w6,w326,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 6) (nx := s15_x_4) (decHints s15_P 86 [268264394049681760,6532338336564480827,13266199435229557178,13216881125391424689,11190166716109522257,8410102877463622147,398317021822431415]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 19 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w148,w3,w2,w4,w0],[w79,w6,w3,w2,w4,w0],[w79,w3,w2,w4,w0],[w6,w3,w2,w4,w0,w185],[w102,w6,w3,w2,w4,w0],[w6,w34,w3,w2,w4,w0],[w6,w66,w3,w2,w4,w0],[w44,w6,w3,w2,w4,w0],[w6,w3,w43,w2,w4,w0],[w6,w3,w43,w2,w0],[w186,w6,w3,w2,w0],[w6,w3,w55,w2,w4,w0],[w24,w6,w3,w2,w4,w0],[w6,w3,w2,w184,w4,w0],[w327,w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 19) (nx := s15_x_5) (decHints s15_P 450 [9080917240318067681,10602090444489818595,1229501484829489451,1231565791923082003,7430383827040973625,1372248475812980579,5312389837038359321,648712627895879238,4927378974657641363,10454562492034777238,1781371201358237971,3144957660101608982,7356084653473943226,4981639798099175268,7644708036317365412,2474006759804593915,8378004169809773986,4986086221184838517,9223412866225046853,2934939728191080491,12915769790902260520,8205651735756712752,13970285344202032501,16149400160563487237,1806471346379562547,9378749210958274569,3144719913478960096,6681937457640383104,2535862264183925504,16321749540330947909,4923860680424559234,12907923509715977604,35816064]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 15 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 15) (nx := s15_x_6) (decHints s15_P 44 [1303428914046132545,4775293656698538771,13838472021359113435,2526040566785]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 4485090715960753726
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32]
def s16_QM : List Nat := [1,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,1,3]]
def s16_d_1 : List (List Nat) := [[w3,w328]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w3,w179,w2],[w180,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 1 [0]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w6,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 4 [12321]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 16918593107414149834
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s17_QM : List Nat := [1,4,16,32,256,1024,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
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
def s18_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 16909548533351893196
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (4919131752989213764,3,[4,3,2],true) := mkSlice (w := 2) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (17361641481138401520,4,[1,0,4,3],false) := mkSlice (w := 4) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(4222189076152335,3,[0,1,4],false),(6148914691236517205,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,4,3],false),(4919131752989213764,3,[4,3,2],true),(17361641481138401520,4,[1,0,4,3],false),(18374966859414961920,4,[0,1,2,4],false),(14757395258967641292,4,[4,3,2,0],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,6,7,11,14,17,23,25,29,30],[0,1,9,10,12,13,16,18,22,26,28])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,64,128,2048,16384,131072,8388608,33554432,536870912,1073741824]
def s19_QM : List Nat := [1,2,512,1024,4096,8192,65536,262144,4194304,67108864,268435456]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 7 7 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,0,1,6,5,2,4,7,8,9,10,11,12,13,14,15],[16,17,18,19,20]]
def s19_d_4 : List (List Nat) := [[w102,w3,w187,w4,w0],[w188,w102,w3,w2,w0],[w44,w6,w34,w4,w0],[w44,w6,w86,w2,w0],[w6,w3,w329,w4,w0],[w122,w6,w3,w4,w0],[w6,w330,w3,w4,w0],[w6,w331,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [481]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 8 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w6,w3,w187,w4,w0],[w79,w6,w3,w4,w0],[w6,w3,w2,w5,w0],[w188,w6,w3,w2,w0],[w6,w3,w2,w4,w0,w185],[w102,w6,w3,w2,w4,w0],[w6,w34,w3,w4,w0],[w48,w6,w3,w4,w0],[w6,w86,w3,w2,w0],[w17,w6,w3,w2,w0],[w6,w66,w3,w2,w4,w0],[w44,w6,w3,w2,w4,w0],[w6,w3,w43,w4,w0],[w189,w6,w3,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 8) (nx := s19_x_4) (decHints s19_P 112 [370809198573920850,2179742503685595669,5802607203808317442,1600291427933566208,11759776120052921088,4975256249873740864,4280155862460341073,1094784085]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 14 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 14) (nx := s19_x_5) (decHints s19_P 50 [11612886253810352690,12768749697428562098,7544997994466489396,71749129837413]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 9836067953055939504
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,4,[3,0,1,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,5,7,8,11,23],[0,3,6,20,21,24])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,128,256,2048,8388608]
def s20_QM : List Nat := [1,8,64,1048576,2097152,16777216]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 4363592284471466
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[1,3,5,15,16],[0,9,11,13,14,20,24,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,32768,65536]
def s21_QM : List Nat := [1,512,2048,8192,16384,1048576,16777216,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 5 8 256 4311810305 1099511627775 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w6,w3,w2,w4,w0]]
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
def s22_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12316407014408104684
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12307472245479763148
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,7,10,13,14,18,25,27],[0,5,8,9,12,16,26,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,128,1024,8192,16384,262144,33554432,134217728]
def s24_QM : List Nat := [1,32,256,512,4096,65536,67108864,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2]]
def s24_d_5 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 12 [37387958821392]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 791519712142691068
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s16_B s16_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s25_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 12316500490076356592
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[4,7,8,11,19,21,22,25,31],[0,3,17,20,24,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,128,256,2048,524288,2097152,4194304,33554432,2147483648]
def s26_QM : List Nat := [1,8,131072,1048576,16777216,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 9 6 64 285942833483841 18014398509481983 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 4539134736135503614
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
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
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s27_QM : List Nat := [1,256,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 15 12 4 16 18764998447377 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w6,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1504]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 12681292111517908988
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,28,29),(1,0,2),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,4,8,12,14,19,20,21,22,24,25,26,29,31],[0,17,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,16,256,4096,16384,524288,1048576,2097152,4194304,16777216,33554432,67108864,536870912,2147483648]
def s28_QM : List Nat := [1,131072,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 15 14 4 16 4803839602528529 72057594037927935 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [3808]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 768704845861027068
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s29_B s27_B s27_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,5,[1,2,4,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[2,4,11,13,19,21,23,25,27],[0,9,18,20,24,29,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,16,2048,8192,524288,2097152,8388608,33554432,134217728]
def s29_QM : List Nat := [1,512,262144,1048576,16777216,536870912,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w6,w3,w2,w4,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2528]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 17581983130555436938
def s30_R : List Nat := [0,1,2,3,4,5]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (289360691352306692,4,[4,3,5],false) := mkSlice (w := 2) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (17361641481138401520,5,[4,1,0,3,5],false) := mkSlice (w := 4) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (3689348814741910323,5,[4,0,3,5,2],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (6148914691236517205,8,[2,4,3,1,5],false) := mkSlice (w := 0) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (868068828377776128,4,[0,3,5],false) := mkSlice (w := 18) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (71777214294589695,7,[4,0,1,2,5],false) := mkSlice (w := 0) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (361695345157406720,4,[3,5,1],false) := mkSlice (w := 16) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (281470681808895,5,[1,2,0,3,5],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (4919056694140731392,4,[2,3,5],false) := mkSlice (w := 18) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (12297829382473034410,6,[5,3,1,4,2],true) := mkSlice (w := 1) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (18446744069414584320,6,[2,4,0,1,3],false) := mkSlice (w := 32) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (14757395258967641292,6,[2,4,0,3,5],false) := mkSlice (w := 2) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (18446462603027742720,6,[2,0,3,5,1],false) := mkSlice (w := 16) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (1085102592571150095,6,[4,0,3,1,5],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(289360691352306692,4,[4,3,5],false),(17361641481138401520,5,[4,1,0,3,5],false),(3689348814741910323,5,[4,0,3,5,2],false),(6148914691236517205,8,[2,4,3,1,5],false),(868068828377776128,4,[0,3,5],false),(71777214294589695,7,[4,0,1,2,5],false),(361695345157406720,4,[3,5,1],false),(281470681808895,5,[1,2,0,3,5],false),(4919056694140731392,4,[2,3,5],false),(12297829382473034410,6,[5,3,1,4,2],true),(18446744069414584320,6,[2,4,0,1,3],false),(14757395258967641292,6,[2,4,0,3,5],false),(18446462603027742720,6,[2,0,3,5,1],false),(1085102592571150095,6,[4,0,3,1,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,2,3)]),(2,[(1,1,2)]),(3,[]),(4,[(1,0,1)]),(5,[(3,0,2),(2,1,3)]),(3,[(2,2,4),(0,2,3)]),(6,[]),(7,[(1,2,3)]),(8,[]),(5,[(0,1,2),(1,0,3)]),(9,[(3,1,3),(1,5,4)]),(9,[(3,1,3),(3,5,0)]),(9,[(1,1,4),(0,5,2)]),(5,[(2,1,2),(1,5,0)]),(9,[(3,1,3),(3,5,2)]),(5,[(3,0,2)]),(5,[(2,1,3)]),(10,[(1,2,4),(0,5,0)]),(5,[(0,1,3),(3,0,2)]),(5,[(1,0,3)]),(8,[(3,0,1)]),(6,[(0,0,2)]),(4,[]),(4,[(1,0,2)]),(5,[(0,2,3)]),(5,[]),(9,[]),(5,[(0,2,3),(3,5,1)]),(5,[(0,1,2)]),(10,[(1,2,4)]),(5,[(2,1,3),(0,2,3)]),(5,[(0,2,3),(1,3,4)]),(5,[(3,2,3)]),(5,[(3,2,3),(3,5,1)]),(5,[(2,1,3),(3,2,3)]),(5,[(3,3,4),(3,2,3)]),(5,[(2,2,4)]),(5,[(3,2,4)]),(3,[(3,2,3),(2,2,4)]),(3,[(0,2,4)]),(5,[(0,2,4)]),(9,[(3,1,2)]),(3,[(0,2,3)]),(5,[(1,1,2)]),(5,[(0,1,3)]),(3,[(1,2,4)]),(10,[(1,2,4),(0,5,3)]),(5,[(2,1,2),(0,1,2)]),(3,[(0,2,3),(1,0,2)]),(3,[(0,2,3),(2,1,2)]),(3,[(0,2,3),(3,2,4)]),(3,[(0,2,3),(1,2,4)]),(9,[(1,1,4)]),(5,[(3,0,3),(0,1,2)]),(9,[(1,0,4)]),(9,[(2,0,4)]),(9,[(3,1,3)]),(9,[(2,0,1)]),(5,[(2,1,2)]),(5,[(2,1,4),(0,1,2)]),(3,[(3,2,4)]),(3,[(2,2,3),(3,2,4)]),(5,[(1,0,2)]),(5,[(2,1,3),(1,0,2)]),(5,[(1,0,2),(0,5,1)]),(5,[(0,0,4),(1,0,2)]),(5,[(3,0,2),(3,5,1)]),(5,[(2,0,2),(1,5,3)]),(5,[(2,0,2),(3,5,3)]),(5,[(2,2,4),(1,5,3)]),(5,[(2,2,4),(3,5,0)]),(5,[(3,2,4),(1,5,3)]),(5,[(3,2,4),(3,5,3)]),(5,[(3,2,4),(3,5,1)]),(3,[(1,0,2),(0,5,3)]),(5,[(3,1,3)]),(3,[(3,0,2)]),(5,[(3,3,4)]),(5,[(0,3,4)]),(5,[(1,3,4)]),(3,[(3,0,4),(3,5,2)]),(5,[(0,1,3),(3,5,4)]),(5,[(2,1,3),(0,1,3)]),(5,[(2,1,4),(0,1,3)]),(5,[(0,1,3),(1,5,4)]),(3,[(0,0,2),(3,2,4)]),(3,[(2,2,4),(0,0,2)]),(5,[(2,1,3),(1,5,2)]),(3,[(3,0,2),(3,2,3)]),(5,[(2,1,3),(3,5,2)]),(3,[(3,0,2),(2,1,2)]),(3,[(3,0,2),(3,2,4)]),(3,[(3,0,2),(1,2,4)]),(5,[(0,0,3),(1,5,2)]),(5,[(0,0,3),(3,5,2)]),(5,[(1,0,3),(0,5,2)]),(5,[(1,0,3),(2,5,2)]),(5,[(1,0,3),(0,5,1)]),(5,[(3,0,3)]),(5,[(3,0,3),(3,5,1)]),(5,[(3,0,3),(3,5,4)]),(5,[(3,0,3),(0,0,4)]),(5,[(1,3,4),(0,5,2)]),(5,[(2,3,4)]),(5,[(1,3,4),(0,5,0)]),(5,[(3,3,4),(3,5,1)]),(3,[(2,1,2),(3,5,3)]),(3,[(2,1,2),(1,5,0)]),(5,[(2,0,4)]),(5,[(3,0,4)]),(5,[(0,0,4)]),(5,[(1,0,1)]),(3,[(0,2,4),(3,2,4)]),(5,[(1,1,4)]),(3,[(0,1,4),(3,5,2)]),(5,[(0,0,1),(3,5,4)]),(5,[(0,0,4),(3,5,1)]),(5,[(2,0,4),(3,5,2)]),(5,[(2,0,4),(1,5,3)]),(2,[]),(11,[]),(1,[]),(10,[(0,0,3)]),(10,[]),(5,[(0,0,2),(1,5,3)]),(5,[(3,0,2),(1,0,2)]),(7,[]),(12,[]),(13,[]),(8,[(3,0,2)]),(3,[(3,2,4),(3,5,3)]),(5,[(2,0,3),(3,5,2)]),(5,[(3,3,4),(3,5,2)]),(5,[(3,0,2),(0,5,3)]),(10,[(2,0,2)]),(10,[(1,1,2)]),(5,[(3,3,4),(1,5,1)]),(6,[(0,1,2)]),(5,[(1,0,2),(1,0,3)]),(5,[(3,0,2),(1,0,3)]),(5,[(3,0,2),(3,0,3)]),(5,[(0,0,4),(3,5,2)]),(5,[(0,0,4),(1,5,3)]),(5,[(0,0,4),(1,5,1)]),(5,[(1,2,3)]),(5,[(2,2,3)]),(3,[(3,2,3)]),(3,[(2,2,3)]),(5,[(0,0,2)]),(5,[(2,0,2)]),(3,[(2,3,4)]),(5,[(1,2,4)]),(3,[(0,3,4)]),(3,[(1,0,2)]),(3,[(0,0,2)]),(5,[(0,0,3)]),(5,[(2,0,3)]),(3,[(3,0,4)]),(3,[(1,0,4)]),(3,[(2,1,2)]),(5,[(0,0,1)]),(5,[(3,0,1)]),(5,[(0,1,4)]),(5,[(2,1,4)]),(3,[(2,1,4)]),(5,[(1,0,4)]),(3,[(0,1,4)]),(10,[(3,0,3)]),(3,[(0,3,4),(2,5,2)]),(10,[(2,3,4)]),(3,[(3,2,3),(3,5,4)]),(3,[(2,3,4),(1,5,0)]),(3,[(2,3,4),(1,5,2)]),(0,[(0,0,2)]),(3,[(2,3,4),(3,5,1)]),(5,[(3,2,4),(1,5,1)]),(10,[(3,2,3)]),(3,[(1,0,2),(0,5,4)]),(3,[(3,0,4),(2,5,2)]),(3,[(1,0,4),(0,5,3)]),(3,[(3,2,4),(1,0,4)]),(3,[(1,0,4),(2,5,2)]),(3,[(1,0,4),(0,5,1)]),(3,[(3,0,4),(1,5,2)]),(3,[(1,2,4),(3,0,4)]),(3,[(3,2,4),(3,0,4)]),(3,[(3,2,4),(0,5,1)]),(3,[(2,1,2),(3,5,4)]),(3,[(1,2,4),(0,5,3)]),(3,[(1,2,4),(2,5,0)]),(3,[(1,2,4),(0,5,1)]),(10,[(0,3,4)]),(3,[(3,2,4),(1,5,0)]),(3,[(3,2,4),(3,5,1)]),(3,[(0,1,4),(1,5,2)]),(3,[(2,1,4),(3,5,3)]),(3,[(2,1,4),(1,5,0)]),(3,[(2,1,4),(1,5,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,7,8,10,14,17,19,21,23,24,26,27,28,30,39,46,48,49,50,51,52,53,54,56,57,61,62,63],[0,2,5,6,12,16,18,20,22,32,33,34,35,36,37,38,40,41,42,44,45,58,59])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,128,256,1024,16384,131072,524288,2097152,8388608,16777216,67108864,134217728,268435456,1073741824,549755813888,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,72057594037927936,144115188075855872,2305843009213693952,4611686018427387904,9223372036854775808]
def s30_QM : List Nat := [1,4,32,64,4096,65536,262144,1048576,4194304,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,288230376151711744,576460752303423488]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 199 199 8388607 29 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,9,121,129,124,26,7,128,27,3,120,122,23,127,30,2],[1,8,4,17,29,78,16,58,20,25,61,111,41,45,59,18],[57,80,63,43,33,42,38,56,99,37,109,79,110,123,53,46],[55,170,214,15,225,202,47,158,203,215,13,227,248,199,200,209],[220,226,228,238,249,258,77,6,205,206,210,212,213,216,222,223],[224,229,231,234,245,251,255,259,136,167,201,207,11,217,230,235],[240,241,243,253,257,260,325,334,381,387,150,153,204,208,218,221],[233,236,239,242,244,247,250,256,262,264,39,267,278,297,309,338],[364,375,377,378,408,75,468,107,108,163,211,219,232,237,246,254],[261,21,22,265,266,40,295,299,312,314,318,354,361,371,372,376],[383,390,391,397,402,439,440,453,568,582,592,607,641,145,147,154],[156,160,5,252,263,24,272,276,284,298,303,305,306,307,308,311],[316,319,320,323,327,330,332,339,340,341,342,350,352,353,356,360],[365,366,368,373,379,382,389,393,394,399,404,411,412,71,428,430],[434,438,443,445,81,464,473,492,495,504,524,543,101,583,585,594],[597,613,626,628,115,683,137,718,144,146,149,157,159,10,12,271],[273,274,275,277,279,280,282,283,287,288,289]]
def s30_d_3 : List (List Nat) := [[w123,w56,w5,w1],[w27,w123,w26,w1],[w27,w332,w26,w0],[w9,w123,w87,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 4 = s30_d_3.length := rfl
def s30_d_4_0 : List (List Nat) := [[w56,w86,w5,w0,w1],[w7,w56,w3,w5,w0],[w27,w86,w26,w0,w1],[w27,w57,w2,w5,w1],[w149,w8,w2,w0,w1],[w190,w8,w4,w0,w1],[w8,w15,w5,w150,w1],[w124,w8,w15,w5,w1],[w25,w8,w2,w333,w0],[w189,w8,w151,w0,w1],[w334,w15,w5,w0,w1],[w25,w8,w15,w0,w1],[w11,w191,w8,w0,w1],[w8,w80,w5,w0,w1],[w192,w8,w4,w0,w1],[w16,w193,w4,w0,w1],[w16,w57,w2,w5,w1],[w335,w2,w5,w0,w1],[w7,w16,w26,w2,w0],[w152,w15,w5,w0,w1],[w336,w2,w5,w0,w1],[w16,w80,w5,w0,w1],[w16,w337,w2,w5,w1],[w9,w14,w5,w20,w1],[w11,w9,w3,w87,w1],[w9,w86,w87,w0,w1],[w14,w15,w5,w20,w1],[w88,w2,w5,w20,w1],[w3,w194,w5,w0,w1],[w81,w32,w5,w0,w1],[w32,w82,w2,w0,w1],[w54,w22,w2,w0,w1],[w195,w2,w5,w0,w1],[w83,w12,w5,w0,w1],[w36,w3,w33,w5,w0],[w36,w196,w2,w5,w0],[w153,w12,w4,w0,w1],[w10,w3,w125,w5,w0],[w153,w12,w4,w0,w67],[w36,w3,w125,w5,w0],[w36,w196,w12,w5,w0],[w14,w126,w5,w0,w1],[w25,w14,w12,w0,w1],[w25,w3,w126,w0,w1],[w84,w12,w5,w0,w1],[w3,w338,w5,w0,w1],[w57,w3,w12,w5,w1],[w9,w197,w4,w0,w1],[w9,w103,w5,w0,w1],[w7,w9,w3,w127,w0],[w7,w9,w3,w26,w0],[w11,w9,w198,w0,w1],[w339,w14,w5,w0,w1],[w9,w84,w5,w0,w1],[w9,w57,w3,w5,w1],[w9,w199,w4,w0,w1],[w49,w26,w4,w0,w1],[w7,w10,w49,w5,w0],[w3,w33,w5,w0,w28],[w200,w2,w5,w0,w28],[w24,w3,w26,w4,w13],[w128,w10,w3,w5,w0],[w201,w2,w5,w0,w1],[w14,w26,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_0 : LevelN true s30_T 4 s30_d_4_0 := levelStep_fast (nl := 4) (nx := s30_x_3) (decHints s30_P 4 [11953417286159]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_1 : List (List Nat) := [[w198,w15,w5,w0,w1],[w191,w14,w5,w0,w1],[w14,w202,w5,w0,w1],[w123,w56,w6,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4_1 : LevelN true s30_T 4 s30_d_4_1 := levelStep_fast (nl := 4) (nx := s30_x_3) (decHints s30_P 1 [527]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4 : List (List Nat) := (s30_d_4_0 ++ s30_d_4_1)
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := (LevelN_append s30_l_4_0 s30_l_4_1)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_4 : 68 = s30_d_4.length := by decide +kernel
def s30_d_5_0 : List (List Nat) := [[w8,w2,w5,w129,w0,w1],[w9,w3,w5,w129,w0,w1],[w3,w2,w5,w203,w0,w1],[w204,w3,w2,w5,w0,w1],[w205,w8,w2,w4,w0,w1],[w340,w3,w2,w4,w0,w1],[w7,w89,w3,w2,w5,w0],[w56,w3,w4,w5,w0,w1],[w7,w34,w3,w5,w0,w21],[w206,w3,w2,w5,w0,w1],[w34,w3,w33,w5,w0,w1],[w104,w8,w2,w5,w0,w1],[w104,w9,w3,w5,w0,w1],[w9,w3,w207,w4,w0,w1],[w3,w26,w40,w4,w0,w1],[w7,w10,w3,w40,w5,w0],[w208,w3,w2,w5,w0,w1],[w3,w2,w209,w5,w0,w1],[w3,w2,w210,w5,w0,w1],[w3,w2,w5,w211,w0,w1],[w3,w2,w341,w4,w0,w1],[w7,w48,w3,w5,w0,w21],[w8,w2,w105,w5,w0,w1],[w9,w3,w105,w5,w0,w1],[w3,w2,w212,w5,w0,w1],[w213,w3,w2,w5,w0,w1],[w7,w3,w106,w2,w5,w0],[w27,w3,w26,w4,w0,w1],[w7,w10,w27,w3,w5,w0],[w214,w3,w2,w5,w0,w1],[w27,w32,w2,w5,w0,w1],[w8,w2,w107,w5,w0,w1],[w3,w2,w215,w5,w0,w1],[w3,w216,w5,w0,w1],[w3,w2,w217,w5,w0,w1],[w154,w9,w3,w5,w0,w1],[w8,w2,w90,w5,w0,w1],[w9,w3,w90,w5,w0,w1],[w218,w3,w2,w5,w0,w1],[w58,w16,w2,w5,w0,w1],[w58,w3,w12,w5,w0,w1],[w58,w9,w3,w5,w0,w1],[w8,w2,w45,w5,w0,w1],[w16,w2,w45,w5,w0,w1],[w3,w12,w45,w5,w0,w1],[w9,w3,w45,w5,w0,w1],[w3,w2,w45,w91,w0,w1],[w342,w3,w2,w45,w0,w1],[w25,w17,w8,w2,w0,w1],[w25,w17,w3,w12,w0,w1],[w3,w2,w219,w5,w0,w1],[w17,w3,w2,w5,w50,w1],[w17,w3,w26,w2,w0,w1],[w343,w3,w2,w5,w0,w1],[w54,w17,w3,w2,w0,w1],[w220,w3,w2,w5,w0,w1],[w17,w3,w59,w5,w0,w1],[w3,w221,w4,w5,w0,w1],[w3,w222,w4,w5,w0,w1],[w7,w16,w8,w2,w0,w1],[w11,w8,w2,w5,w20,w1],[w108,w8,w2,w5,w0,w1],[w8,w2,w130,w5,w0,w1],[w8,w2,w4,w223,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 23 [3527179567461873072,2169039334928889,15211634296703]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w8,w92,w4,w5,w0,w1],[w72,w8,w4,w5,w0,w1],[w8,w2,w109,w5,w0,w1],[w11,w39,w8,w2,w5,w1],[w155,w8,w2,w4,w0,w1],[w131,w8,w2,w5,w0,w1],[w8,w60,w4,w5,w0,w1],[w8,w156,w4,w5,w0,w1],[w8,w2,w93,w5,w0,w1],[w8,w2,w4,w224,w0,w1],[w8,w2,w4,w5,w132,w1],[w8,w2,w4,w5,w51,w1],[w8,w110,w4,w5,w0,w1],[w81,w8,w4,w5,w0,w1],[w8,w2,w41,w5,w0,w1],[w8,w82,w2,w4,w0,w1],[w8,w3,w15,w5,w0,w1],[w8,w2,w4,w5,w344,w1],[w345,w8,w2,w4,w5,w1],[w8,w2,w4,w5,w0,w346],[w347,w8,w2,w4,w5,w0],[w11,w8,w2,w5,w150,w1],[w8,w221,w4,w5,w0,w1],[w348,w8,w4,w5,w0,w1],[w11,w124,w8,w2,w5,w1],[w8,w349,w4,w5,w0,w1],[w8,w350,w4,w5,w0,w1],[w8,w2,w4,w5,w351,w1],[w8,w2,w4,w5,w352,w1],[w8,w222,w4,w5,w0,w1],[w353,w8,w4,w5,w0,w1],[w25,w157,w8,w2,w4,w0],[w25,w8,w2,w18,w0,w1],[w8,w2,w5,w73,w0,w1],[w158,w8,w2,w5,w0,w1],[w8,w2,w5,w52,w0,w1],[w74,w8,w2,w5,w0,w1],[w2,w354,w4,w5,w0,w1],[w355,w2,w4,w5,w0,w1],[w8,w2,w5,w111,w0,w1],[w356,w2,w4,w5,w0,w1],[w357,w2,w4,w5,w0,w1],[w112,w8,w2,w5,w0,w1],[w8,w2,w94,w5,w0,w1],[w8,w2,w4,w151,w0,w1],[w8,w2,w4,w5,w0,w133],[w8,w2,w4,w5,w0,w28],[w8,w2,w5,w113,w0,w1],[w225,w8,w2,w4,w0,w1],[w358,w2,w4,w5,w0,w1],[w359,w2,w4,w5,w0,w1],[w7,w8,w2,w5,w0,w21],[w95,w8,w2,w5,w0,w1],[w8,w2,w4,w5,w50,w1],[w134,w8,w2,w4,w5,w1],[w8,w2,w135,w5,w0,w1],[w8,w26,w2,w4,w0,w1],[w7,w10,w8,w2,w5,w0],[w11,w8,w15,w5,w0,w1],[w8,w2,w15,w5,w0,w1],[w8,w15,w5,w0,w1],[w11,w8,w68,w5,w0,w1],[w35,w8,w2,w5,w0,w1],[w8,w2,w29,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 42 [1085503211298926911,868916543307322365,161851199702758095,1013258203539181435,17650397553202753839,4190830068208]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w25,w11,w8,w2,w0,w1],[w8,w2,w33,w5,w0,w1],[w8,w2,w37,w5,w0,w1],[w25,w8,w2,w4,w13,w0],[w54,w8,w2,w4,w0,w1],[w136,w8,w2,w5,w0,w1],[w360,w2,w4,w5,w0,w1],[w361,w2,w4,w5,w0,w1],[w8,w59,w4,w5,w0,w1],[w8,w159,w4,w5,w0,w1],[w8,w2,w69,w5,w0,w1],[w8,w2,w96,w5,w0,w1],[w8,w2,w4,w226,w0,w1],[w16,w60,w4,w5,w0,w1],[w16,w2,w93,w5,w0,w1],[w16,w2,w4,w5,w51,w1],[w149,w3,w2,w5,w0,w1],[w16,w32,w2,w5,w0,w1],[w362,w16,w4,w5,w0,w1],[w16,w2,w4,w5,w363,w1],[w227,w2,w5,w18,w0,w1],[w227,w2,w5,w0,w1],[w16,w2,w5,w52,w0,w1],[w74,w16,w2,w5,w0,w1],[w364,w2,w4,w5,w0,w1],[w7,w16,w2,w5,w0,w21],[w95,w16,w2,w5,w0,w1],[w16,w2,w4,w5,w50,w1],[w16,w26,w2,w4,w0,w1],[w7,w10,w16,w2,w5,w0],[w11,w152,w2,w5,w0,w1],[w152,w2,w5,w0,w1],[w11,w16,w15,w5,w0,w1],[w16,w15,w5,w0,w1],[w35,w16,w2,w5,w0,w1],[w16,w2,w29,w5,w0,w1],[w16,w149,w2,w5,w0,w1],[w16,w2,w33,w5,w0,w1],[w16,w2,w37,w5,w0,w1],[w54,w16,w2,w4,w0,w1],[w365,w2,w4,w5,w0,w1],[w16,w59,w4,w5,w0,w1],[w16,w2,w69,w5,w0,w1],[w366,w3,w2,w4,w0,w1],[w11,w23,w2,w5,w20,w1],[w11,w9,w3,w5,w20,w1],[w108,w9,w3,w5,w0,w1],[w9,w3,w4,w87,w0,w1],[w11,w14,w2,w5,w20,w1],[w14,w2,w5,w20,w1],[w11,w3,w15,w5,w20,w1],[w35,w3,w2,w5,w20,w1],[w3,w2,w29,w5,w20,w1],[w11,w3,w2,w87,w5,w1],[w228,w3,w2,w5,w0,w1],[w3,w2,w229,w5,w0,w1],[w32,w2,w5,w0,w20,w1],[w3,w2,w230,w5,w0,w1],[w9,w3,w130,w5,w0,w1],[w3,w2,w231,w5,w0,w1],[w232,w3,w2,w5,w0,w1],[w367,w3,w2,w4,w0,w1],[w233,w3,w2,w5,w0,w1],[w368,w3,w4,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 65 [15954983620900355087,3386744302372683245,16144824155055792882,17849932731687425969,4899301015697686572,4752739349871676304,2268513441381317533,8644294580368619987,10050379]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w7,w3,w92,w5,w0,w1],[w190,w3,w4,w5,w0,w1],[w7,w72,w3,w5,w0,w1],[w72,w3,w4,w5,w13,w1],[w9,w3,w109,w5,w0,w1],[w3,w2,w234,w5,w0,w1],[w235,w3,w2,w5,w0,w1],[w11,w236,w3,w2,w5,w1],[w7,w3,w114,w2,w5,w0],[w369,w3,w4,w5,w0,w1],[w11,w9,w39,w3,w5,w1],[w39,w3,w2,w29,w5,w1],[w237,w3,w2,w5,w0,w1],[w238,w3,w2,w5,w0,w1],[w155,w3,w12,w4,w0,w1],[w3,w160,w4,w5,w0,w1],[w3,w2,w239,w5,w0,w1],[w23,w3,w15,w5,w0,w1],[w131,w9,w3,w5,w0,w1],[w3,w193,w4,w5,w0,w1],[w370,w3,w4,w5,w0,w1],[w11,w3,w60,w5,w0,w1],[w371,w3,w4,w5,w0,w1],[w3,w12,w93,w5,w0,w1],[w9,w3,w93,w5,w0,w1],[w9,w3,w4,w5,w132,w1],[w3,w2,w5,w18,w51,w1],[w3,w12,w4,w5,w51,w1],[w9,w3,w4,w5,w51,w1],[w3,w2,w5,w240,w0,w1],[w3,w372,w4,w5,w0,w1],[w373,w3,w4,w5,w0,w1],[w241,w3,w2,w5,w0,w1],[w53,w3,w15,w5,w0,w1],[w242,w3,w4,w5,w0,w1],[w7,w3,w110,w5,w0,w1],[w374,w3,w4,w5,w0,w1],[w7,w81,w3,w5,w0,w1],[w9,w3,w41,w5,w0,w1],[w9,w82,w3,w4,w0,w1],[w242,w82,w3,w4,w0,w1],[w7,w82,w3,w2,w0,w1],[w375,w3,w4,w5,w0,w1],[w75,w32,w2,w5,w0,w1],[w137,w3,w2,w5,w0,w1],[w9,w22,w3,w5,w0,w1],[w22,w12,w5,w18,w0,w1],[w22,w2,w5,w73,w0,w1],[w22,w2,w5,w52,w0,w1],[w115,w22,w2,w5,w0,w1],[w243,w22,w2,w5,w0,w1],[w22,w2,w5,w0,w1,w244],[w137,w22,w2,w5,w0,w1],[w22,w12,w5,w0,w1],[w9,w22,w5,w0,w1],[w22,w2,w61,w5,w0,w1],[w22,w2,w42,w5,w0,w1],[w25,w22,w2,w5,w0,w1],[w22,w2,w5,w13,w0,w1],[w38,w22,w2,w5,w0,w1],[w97,w2,w5,w52,w0,w1],[w3,w12,w5,w52,w0,w1],[w74,w3,w12,w5,w0,w1],[w9,w3,w5,w73,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 41 [13093292121921360191,2265581874127943092,409927641884225782,13902890355079110909,1580863848799481853,0]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_4 : List (List Nat) := [[w9,w3,w5,w52,w0,w1],[w3,w2,w5,w376,w0,w1],[w245,w3,w2,w5,w0,w1],[w246,w2,w5,w0,w1],[w3,w2,w5,w247,w0,w1],[w83,w2,w5,w0,w1],[w54,w3,w2,w18,w0,w1],[w62,w2,w5,w18,w0,w1],[w3,w2,w5,w248,w0,w1],[w36,w3,w4,w5,w0,w21],[w7,w36,w3,w2,w5,w0],[w249,w36,w3,w2,w5,w0],[w36,w3,w26,w2,w4,w0],[w7,w9,w3,w12,w0,w1],[w63,w12,w4,w5,w0,w1],[w7,w3,w12,w5,w0,w21],[w95,w3,w12,w5,w0,w1],[w3,w12,w4,w5,w50,w1],[w3,w12,w26,w4,w0,w1],[w7,w10,w3,w12,w5,w0],[w3,w2,w125,w5,w0,w1],[w3,w12,w33,w5,w0,w1],[w250,w12,w4,w5,w0,w1],[w36,w3,w4,w5,w0,w67],[w7,w3,w12,w5,w0,w67],[w3,w12,w4,w5,w251,w1],[w250,w12,w4,w5,w0,w67],[w377,w3,w12,w5,w0,w67],[w3,w12,w4,w5,w251,w67],[w7,w36,w3,w12,w5,w0],[w25,w36,w3,w12,w4,w0],[w249,w36,w3,w12,w5,w0],[w36,w3,w12,w26,w4,w0],[w11,w14,w12,w5,w0,w1],[w14,w12,w5,w0,w1],[w11,w3,w126,w5,w0,w1],[w3,w126,w5,w0,w1],[w35,w3,w12,w5,w0,w1],[w3,w12,w29,w5,w0,w1],[w25,w11,w3,w12,w0,w1],[w32,w3,w12,w5,w0,w1],[w3,w12,w125,w5,w0,w1],[w3,w12,w37,w5,w0,w1],[w25,w3,w12,w4,w13,w0],[w54,w3,w12,w4,w0,w1],[w62,w12,w4,w5,w0,w1],[w3,w378,w4,w5,w0,w1],[w3,w12,w69,w5,w0,w1],[w252,w2,w4,w5,w0,w1],[w7,w138,w3,w2,w5,w0],[w9,w76,w4,w5,w0,w1],[w98,w9,w4,w5,w0,w1],[w9,w3,w5,w111,w0,w1],[w9,w99,w4,w5,w0,w1],[w9,w49,w4,w5,w0,w1],[w112,w9,w3,w5,w0,w1],[w9,w3,w4,w253,w0,w1],[w9,w3,w94,w5,w0,w1],[w9,w3,w4,w5,w0,w133],[w9,w3,w4,w5,w0,w28],[w9,w3,w5,w113,w0,w1],[w9,w63,w4,w5,w0,w1],[w9,w161,w4,w5,w0,w1],[w7,w9,w3,w5,w0,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_4 : LevelN true s30_T 5 s30_d_5_4 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 82 [3672036092776512256,378163784052656971,17744010940581687040,2735022393549582419,13871358702264579264,3534753617971326724,8890942219766693755,1364599167423542575,14918525003665183478,17296091488525968115,4557369397]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_5 : List (List Nat) := [[w95,w9,w3,w5,w0,w1],[w9,w3,w4,w127,w0,w1],[w9,w3,w4,w5,w50,w1],[w134,w9,w3,w4,w5,w1],[w9,w3,w135,w5,w0,w1],[w9,w3,w26,w4,w0,w1],[w7,w9,w10,w3,w5,w0],[w9,w14,w2,w5,w0,w1],[w9,w3,w4,w5,w0,w379],[w380,w9,w3,w4,w5,w0],[w9,w381,w4,w5,w0,w1],[w9,w382,w4,w5,w0,w1],[w9,w383,w4,w5,w0,w1],[w252,w9,w4,w5,w0,w1],[w7,w138,w9,w3,w5,w0],[w9,w384,w4,w5,w0,w1],[w9,w385,w4,w5,w0,w1],[w9,w3,w4,w5,w386,w1],[w9,w3,w4,w5,w387,w1],[w254,w7,w9,w3,w5,w0],[w11,w9,w70,w5,w0,w1],[w11,w9,w14,w5,w0,w1],[w9,w14,w3,w5,w0,w1],[w9,w14,w5,w0,w1],[w35,w9,w3,w5,w0,w1],[w9,w3,w29,w5,w0,w1],[w9,w32,w3,w5,w0,w1],[w9,w3,w37,w5,w0,w1],[w54,w9,w3,w4,w0,w1],[w136,w9,w3,w5,w0,w1],[w388,w3,w4,w5,w0,w1],[w389,w3,w4,w5,w0,w1],[w9,w162,w4,w5,w0,w1],[w9,w62,w4,w5,w0,w1],[w9,w3,w69,w5,w0,w1],[w9,w3,w96,w5,w0,w1],[w2,w197,w4,w5,w0,w1],[w7,w2,w76,w5,w0,w1],[w2,w76,w4,w5,w13,w1],[w7,w98,w2,w5,w0,w1],[w3,w2,w5,w255,w0,w1],[w256,w3,w2,w5,w0,w1],[w7,w116,w3,w2,w5,w0],[w3,w2,w257,w5,w0,w1],[w7,w99,w2,w5,w0,w1],[w390,w2,w4,w5,w0,w1],[w10,w49,w4,w5,w0,w1],[w7,w49,w2,w5,w0,w1],[w3,w26,w4,w0,w46,w1],[w7,w10,w3,w5,w0,w46],[w258,w3,w2,w5,w0,w1],[w3,w2,w259,w5,w0,w1],[w3,w2,w260,w5,w0,w1],[w103,w2,w94,w5,w0,w1],[w103,w2,w5,w0,w1],[w3,w2,w261,w5,w0,w1],[w139,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w28],[w262,w3,w2,w4,w0,w1],[w139,w3,w2,w5,w0,w28],[w3,w2,w4,w0,w28,w391],[w262,w3,w2,w4,w0,w28],[w24,w3,w26,w4,w0,w1],[w24,w7,w10,w3,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_5 : LevelN true s30_T 5 s30_d_5_5 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 53 [17536871336588017935,2268604712880246672,3598531663756392634,17608802066140956543,12825195949808638773,13420450572843465791,5476538749583699860,10681375]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_6 : List (List Nat) := [[w24,w10,w3,w4,w5,w13],[w128,w3,w2,w5,w0,w1],[w24,w3,w33,w5,w0,w1],[w3,w392,w2,w4,w0,w1],[w3,w77,w33,w5,w0,w1],[w153,w2,w4,w5,w0,w1],[w11,w63,w2,w5,w0,w1],[w393,w2,w4,w5,w0,w1],[w14,w2,w5,w0,w1,w21],[w35,w3,w2,w5,w0,w21],[w3,w2,w263,w5,w0,w1],[w3,w2,w37,w5,w0,w21],[w7,w3,w2,w127,w5,w0],[w3,w2,w5,w264,w0,w1],[w7,w10,w3,w2,w163,w0],[w7,w10,w3,w26,w2,w0],[w7,w3,w26,w2,w5,w0],[w11,w3,w26,w2,w0,w1],[w7,w3,w26,w2,w0,w1],[w3,w26,w2,w4,w13,w0],[w38,w3,w26,w2,w4,w0],[w140,w2,w4,w5,w0,w1],[w3,w2,w5,w265,w0,w1],[w10,w14,w2,w5,w0,w1],[w35,w10,w3,w2,w5,w0],[w7,w10,w3,w33,w5,w0],[w7,w10,w3,w100,w5,w0],[w10,w3,w2,w37,w5,w0],[w10,w3,w2,w69,w5,w0],[w70,w15,w5,w0,w1],[w70,w2,w29,w5,w0,w1],[w14,w3,w15,w5,w0,w1],[w14,w2,w15,w5,w0,w1],[w14,w15,w5,w0,w1],[w14,w68,w5,w0,w1],[w14,w2,w5,w0,w1,w78],[w14,w2,w29,w5,w0,w1],[w64,w11,w14,w2,w5,w1],[w88,w3,w2,w5,w0,w1],[w14,w2,w266,w5,w0,w1],[w14,w2,w5,w0,w1,w267],[w88,w14,w2,w5,w0,w1],[w14,w2,w42,w5,w0,w1],[w25,w14,w2,w5,w0,w1],[w3,w15,w5,w0,w1,w78],[w3,w15,w29,w5,w0,w1],[w64,w11,w3,w15,w5,w1],[w3,w2,w141,w5,w0,w1],[w268,w3,w15,w5,w0,w1],[w3,w141,w15,w5,w0,w1],[w269,w3,w15,w5,w0,w1],[w3,w15,w42,w5,w0,w1],[w25,w3,w15,w5,w0,w1],[w3,w68,w29,w5,w0,w1],[w84,w2,w5,w0,w1],[w3,w80,w5,w0,w1],[w64,w35,w3,w2,w5,w1],[w35,w3,w2,w42,w5,w0],[w25,w35,w3,w2,w5,w0],[w3,w2,w29,w61,w5,w1],[w64,w3,w2,w29,w5,w1],[w394,w3,w2,w5,w0,w1],[w7,w3,w270,w5,w0,w1],[w7,w3,w164,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_6 : LevelN true s30_T 5 s30_d_5_6 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 67 [13021084757610658847,12758498830268189445,2259500604031181556,15974276371578091740,2266989265476862201,8897956141862465546,1790102096690830155,67824157244585487,5832196186272910155,249600]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_7 : List (List Nat) := [[w7,w3,w2,w5,w271,w1],[w7,w57,w3,w2,w5,w1],[w57,w3,w2,w5,w1],[w7,w272,w2,w5,w0,w1],[w7,w83,w2,w5,w0,w1],[w7,w273,w2,w5,w0,w1],[w7,w84,w2,w5,w0,w1],[w7,w3,w80,w5,w0,w1],[w7,w3,w274,w5,w0,w1],[w3,w2,w37,w42,w5,w0],[w25,w3,w2,w37,w5,w0],[w71,w3,w2,w37,w5,w1],[w395,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w275,w0],[w7,w3,w2,w276,w5,w0],[w54,w7,w3,w2,w0,w1],[w396,w2,w4,w5,w0,w1],[w3,w2,w96,w61,w5,w1],[w25,w64,w3,w2,w4,w13],[w3,w397,w4,w5,w0,w1],[w398,w2,w4,w5,w0,w1],[w399,w2,w4,w5,w0,w1],[w3,w400,w4,w5,w0,w1],[w3,w2,w69,w42,w5,w0],[w3,w2,w277,w5,w0,w1],[w142,w2,w4,w5,w0,w1],[w278,w3,w2,w5,w0,w1],[w199,w2,w4,w5,w0,w1],[w401,w2,w4,w5,w0,w1],[w3,w402,w4,w5,w0,w1],[w192,w3,w4,w5,w0,w1],[w56,w6,w86,w4,w0,w1],[w7,w56,w6,w3,w4,w0],[w56,w30,w3,w4,w0,w1],[w27,w57,w6,w2,w4,w1],[w3,w2,w41,w165,w0,w1],[w6,w14,w15,w4,w20,w1],[w88,w6,w2,w4,w20,w1],[w6,w3,w403,w4,w0,w1],[w6,w3,w194,w4,w0,w1],[w6,w81,w32,w4,w0,w1],[w6,w32,w2,w41,w0,w1],[w8,w2,w41,w91,w0,w1],[w404,w3,w41,w91,w0,w1],[w58,w3,w2,w91,w0,w1],[w405,w22,w2,w4,w0,w1],[w6,w22,w2,w279,w0,w1],[w22,w2,w4,w0,w31,w1],[w6,w22,w2,w0,w47,w1],[w6,w195,w2,w4,w0,w1],[w6,w83,w2,w5,w0,w1],[w406,w6,w2,w4,w0,w1],[w10,w49,w6,w4,w0,w19],[w7,w10,w49,w6,w4,w0],[w6,w3,w33,w4,w0,w28],[w407,w3,w2,w4,w0,w28],[w408,w3,w2,w4,w0,w28],[w6,w200,w2,w4,w0,w28],[w10,w280,w6,w3,w4,w13],[w24,w10,w30,w3,w4,w13],[w24,w10,w6,w3,w4,w117],[w128,w10,w6,w3,w4,w0],[w10,w6,w3,w4,w13,w281],[w24,w10,w3,w4,w13,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_7 : LevelN true s30_T 5 s30_d_5_7 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 32 [17098950949678566251,17608893447257913631,18003934524260618001,17806985525516570464,124463735417417667]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_8 : List (List Nat) := [[w6,w409,w2,w4,w0,w1],[w201,w6,w2,w4,w0,w1],[w118,w3,w2,w4,w0,w21],[w166,w3,w2,w65,w0,w1],[w140,w30,w2,w4,w0,w1],[w30,w14,w2,w4,w0,w1],[w6,w14,w2,w65,w0,w1],[w10,w3,w4,w0,w31,w101],[w118,w10,w3,w2,w4,w0],[w6,w14,w15,w5,w0,w1],[w410,w14,w2,w4,w0,w1],[w6,w14,w202,w4,w0,w1],[w6,w14,w2,w0,w282,w1],[w6,w84,w2,w5,w0,w1],[w6,w3,w80,w5,w0,w1],[w6,w411,w2,w4,w0,w1],[w6,w32,w164,w4,w0,w1],[w57,w6,w3,w2,w5,w1],[w6,w3,w412,w4,w0,w1],[w6,w83,w100,w4,w0,w1],[w6,w3,w2,w413,w4,w1],[w142,w2,w4,w0,w31,w1],[w118,w3,w2,w0,w47,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_8 : LevelN true s30_T 5 s30_d_5_8 := levelStep_fast (nl := 68) (nx := s30_x_4) (decHints s30_P 7 [15591336187553961311,8]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ s30_d_5_3)) ++ ((s30_d_5_4 ++ s30_d_5_5) ++ (s30_d_5_6 ++ (s30_d_5_7 ++ s30_d_5_8))))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 s30_l_5_3)) (LevelN_append (LevelN_append s30_l_5_4 s30_l_5_5) (LevelN_append s30_l_5_6 (LevelN_append s30_l_5_7 s30_l_5_8))))
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 535 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w3,w2,w5,w129,w0,w1],[w205,w3,w2,w4,w5,w0,w1],[w89,w3,w2,w4,w5,w0,w1],[w34,w8,w2,w4,w5,w0,w1],[w34,w23,w2,w4,w5,w0,w1],[w9,w34,w3,w4,w5,w0,w1],[w34,w3,w4,w5,w0,w1,w21],[w7,w34,w3,w2,w5,w0,w1],[w8,w2,w40,w4,w5,w0,w1],[w9,w3,w40,w4,w5,w0,w1],[w10,w3,w40,w4,w5,w0,w1],[w104,w3,w2,w5,w0,w1],[w3,w2,w207,w4,w5,w0,w1],[w3,w2,w283,w4,w5,w0,w1],[w7,w3,w2,w40,w5,w0,w1],[w284,w3,w2,w5,w0,w1],[w167,w3,w2,w4,w5,w0,w1],[w285,w3,w2,w4,w5,w0,w1],[w48,w8,w2,w4,w5,w0,w1],[w48,w9,w3,w4,w5,w0,w1],[w48,w3,w4,w5,w0,w1,w21],[w7,w48,w3,w2,w5,w0,w1],[w3,w2,w105,w5,w0,w1],[w3,w414,w2,w4,w5,w0,w1],[w3,w106,w2,w4,w5,w0,w1],[w27,w8,w2,w4,w5,w0,w1],[w27,w23,w2,w4,w5,w0,w1],[w9,w27,w3,w4,w5,w0,w1],[w10,w27,w3,w4,w5,w0,w1],[w7,w27,w3,w2,w5,w0,w1],[w17,w3,w2,w107,w5,w0,w1],[w3,w2,w107,w5,w0,w1],[w154,w3,w2,w5,w0,w1],[w17,w3,w2,w90,w5,w0,w1],[w3,w2,w90,w5,w0,w1],[w58,w3,w2,w5,w0,w1],[w17,w3,w2,w5,w0,w1,w286],[w17,w3,w2,w45,w5,w0,w1],[w3,w2,w45,w5,w0,w1],[w17,w8,w2,w5,w0,w1],[w17,w16,w2,w5,w0,w1],[w17,w3,w12,w5,w0,w1],[w17,w9,w3,w2,w5,w0,w1],[w17,w9,w3,w5,w0,w1],[w17,w3,w2,w5,w0,w1,w21],[w17,w10,w3,w2,w5,w0,w1],[w17,w3,w2,w61,w5,w0,w1],[w17,w3,w2,w42,w5,w0,w1],[w25,w17,w3,w2,w5,w0,w1],[w17,w3,w2,w5,w13,w0,w1],[w38,w17,w3,w2,w5,w0,w1],[w3,w2,w287,w4,w5,w0,w1],[w288,w3,w2,w4,w5,w0,w1],[w124,w3,w2,w4,w5,w0,w1],[w289,w3,w2,w4,w5,w0,w1],[w157,w3,w2,w4,w5,w0,w1],[w16,w8,w2,w4,w0,w1],[w8,w66,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w20,w1],[w44,w8,w2,w4,w5,w0,w1],[w39,w8,w2,w4,w5,w0,w1],[w8,w23,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w1,w143],[w53,w8,w2,w4,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 423 [5985002493127426575,16110933522657995157,1086485358382537744,1147075460768862093,148053707195283635,12974672258482111216,17922339672314335475,24062889076727796,5692814851704689049,3453677457115152527,13238771235372185554,13084464349214667959,6582996341209718660,5833767580490330112,10601197890148784581,153368150178656537,699253787066698072,18306906045872807836,5906205933089906528,6124977960787359263,6557376688302326575,13480599382738565888,1493391566660664139,13267458340548853579,7201510551850251604,14173227313108437777,13530140067851711934,17315140256877478132,6578434710847837683,6886560593637486427,13064973629252170739,5443915487711539956,4543758191723590703,4575922284790943226,8897756078326958856,12394095293416798015,13309737812332941583,10661479799280610312,4540957799641558016,10491733107040537371,13020205194494343775,5405643775063803574,5840112675783707423,612582804118082923,1004607147356490892,13555554826309996291,9159547153536295673,13022323222314476537,16105083502452559748,13256825783053057281,7140815]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w75,w8,w2,w4,w5,w0,w1],[w8,w3,w2,w5,w18,w0,w1],[w11,w8,w3,w2,w5,w0,w1],[w7,w8,w3,w2,w5,w0,w1],[w25,w8,w3,w2,w4,w0,w1],[w415,w8,w2,w4,w5,w0,w1],[w8,w2,w287,w4,w5,w0,w1],[w167,w8,w2,w4,w5,w0,w1],[w416,w8,w2,w4,w5,w0,w1],[w288,w8,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w150,w1],[w417,w8,w2,w4,w5,w0,w1],[w124,w8,w2,w4,w5,w0,w1],[w289,w8,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w1,w418],[w419,w8,w2,w4,w5,w0,w1],[w157,w8,w2,w4,w5,w0,w1],[w8,w2,w5,w18,w0,w1],[w8,w55,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w46,w1],[w24,w8,w2,w4,w5,w0,w1],[w85,w8,w2,w4,w5,w0,w1],[w8,w77,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w1,w21],[w144,w8,w2,w4,w5,w0,w1],[w10,w8,w2,w4,w5,w0,w1],[w11,w8,w2,w5,w0,w1],[w7,w8,w2,w5,w0,w1],[w25,w8,w2,w4,w0,w1],[w8,w2,w4,w5,w13,w0,w1],[w8,w2,w4,w5,w0,w1,w145],[w38,w8,w2,w4,w5,w0,w1],[w71,w8,w2,w4,w5,w0,w1],[w3,w290,w2,w4,w5,w0,w1],[w16,w23,w2,w4,w5,w0,w1],[w53,w16,w2,w4,w5,w0,w1],[w7,w16,w3,w2,w5,w0,w1],[w16,w2,w4,w5,w0,w1,w420],[w16,w290,w2,w4,w5,w0,w1],[w16,w2,w5,w18,w0,w1],[w16,w2,w4,w5,w0,w1,w21],[w10,w16,w2,w4,w5,w0,w1],[w11,w16,w2,w5,w0,w1],[w7,w16,w2,w5,w0,w1],[w16,w2,w4,w5,w13,w0,w1],[w38,w16,w2,w4,w5,w0,w1],[w291,w3,w2,w4,w5,w0,w1],[w9,w66,w3,w4,w5,w0,w1],[w7,w66,w3,w2,w5,w0,w1],[w23,w2,w4,w5,w0,w20,w1],[w9,w3,w4,w5,w0,w20,w1],[w11,w3,w2,w5,w20,w1],[w108,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w20,w1],[w3,w2,w4,w87,w5,w0,w1],[w3,w2,w4,w5,w13,w20,w1],[w3,w2,w4,w5,w0,w292,w1],[w3,w2,w130,w5,w0,w1],[w3,w2,w4,w223,w5,w0,w1],[w3,w2,w4,w5,w0,w168,w1],[w44,w23,w2,w4,w5,w0,w1],[w44,w9,w3,w4,w5,w0,w1],[w44,w7,w3,w2,w5,w0,w1],[w3,w92,w4,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 457 [94445544051046351,1859787956777863945,339090044742660459,11208513875597068815,14770627625071857629,698393151559895472,13992929902675955787,1287977944992709048,17991967393128094494,10159275024599298829,17519529363072843675,11187801245804872221,1005622157195023608,10131862474018819091,9161720366349284304,16127986184304444926,3238142970087194145,10315768291514159003,16079251130518811891,3593826274021848625,6410270651883185657,10114974382246670815,12840007800876234383,9868022159893199044,17994616922051572303,14830309528414838706,6882659067300999909,12896278273639566092,14644757082725237215,5745764966665707467,13905017577333898497,1007503816661916687,16122250705819983811,10029406134063586352,2160478344972026335,17316868281784348628,10342996273809528093,10308052906129995148,1151642901425361870,5899447068069797368,4330864013699052489,13050851180581630175,13236083429034709471,18397731146559725047,717129001266527257,17390119943323131384,5329930314998441501,7052380766835080059,2157607248758676250,17293997756493389750,14671497179911528214,8015505510523576267,17328145981140017025,12858304172188768029,1004988246486909432,9687770057126670084,1996912077969968913,8003208933921126479,8936580310988420626,11743874706730225669,16128226235212406528,6229004985419296897,17691531596664348153,6994466190323855826,2890736300883828582,17696283373800914479,9358404413986568418,16162261258089265329,1154732400274610161,31931502065]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w72,w3,w4,w5,w0,w1],[w3,w2,w109,w5,w0,w1],[w236,w3,w2,w4,w5,w0,w1],[w3,w114,w2,w4,w5,w0,w1],[w9,w39,w3,w4,w5,w0,w1],[w11,w39,w3,w2,w5,w1],[w7,w39,w3,w2,w5,w0,w1],[w39,w3,w2,w4,w5,w13,w1],[w3,w2,w169,w4,w5,w0,w1],[w155,w3,w2,w4,w5,w0,w1],[w170,w3,w2,w4,w5,w0,w1],[w23,w3,w2,w5,w18,w0,w1],[w23,w3,w12,w4,w5,w0,w1],[w9,w23,w3,w4,w5,w0,w1],[w11,w23,w3,w2,w5,w0,w1],[w7,w23,w3,w2,w5,w0,w1],[w9,w3,w4,w5,w0,w1,w143],[w131,w3,w2,w5,w0,w1],[w3,w2,w4,w421,w5,w0,w1],[w3,w2,w60,w4,w5,w0,w1],[w3,w60,w4,w5,w0,w1],[w3,w156,w4,w5,w0,w1],[w3,w2,w93,w5,w0,w1],[w3,w2,w4,w224,w5,w0,w1],[w3,w2,w4,w5,w132,w1],[w3,w2,w4,w5,w51,w0,w1],[w3,w2,w4,w5,w51,w1],[w53,w3,w2,w5,w18,w0,w1],[w53,w3,w12,w4,w5,w0,w1],[w53,w9,w3,w4,w5,w0,w1],[w53,w11,w3,w2,w5,w0,w1],[w3,w110,w4,w5,w0,w1],[w81,w3,w4,w5,w0,w1],[w3,w2,w41,w5,w0,w1],[w82,w3,w2,w4,w5,w0,w1],[w82,w3,w2,w4,w0,w1],[w9,w75,w3,w4,w5,w0,w1],[w7,w75,w3,w2,w5,w0,w1],[w22,w3,w2,w5,w18,w0,w1],[w22,w3,w2,w5,w0,w1],[w22,w2,w5,w18,w0,w1],[w22,w2,w5,w0,w1],[w97,w2,w5,w18,w0,w1],[w3,w12,w5,w18,w0,w1],[w9,w3,w5,w18,w0,w1],[w3,w2,w61,w5,w18,w0,w1],[w3,w2,w42,w5,w18,w0,w1],[w25,w3,w2,w5,w18,w0,w1],[w3,w2,w5,w73,w18,w0,w1],[w3,w2,w5,w73,w0,w1],[w158,w3,w2,w5,w0,w1],[w3,w2,w5,w52,w18,w0,w1],[w3,w2,w5,w52,w0,w1],[w115,w3,w2,w5,w18,w0,w1],[w74,w3,w2,w5,w0,w1],[w3,w2,w5,w18,w13,w0,w1],[w38,w3,w2,w5,w18,w0,w1],[w3,w2,w4,w5,w0,w67],[w36,w3,w2,w4,w5,w0,w1],[w36,w3,w2,w4,w5,w0],[w9,w3,w12,w4,w0,w1],[w3,w12,w4,w5,w0,w1,w21],[w10,w3,w12,w4,w5,w0,w1],[w7,w3,w12,w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 657 [4009921190162432,6133233957300395793,17373088019654772831,17335875523899803677,656961081783478301,5877724779877627503,17777878927190085969,1828205159926391190,13289903826163326843,13663897027516266230,17316157565651105459,10511127278891260189,16106912050764802903,1823692090785707409,10511273210916532075,13843490558276797785,5829269048257535744,6583093861501848395,17744427723116941791,4255340755204913946,4268117225692328416,16094558749436353772,6155131624785575569,1571494126806939640,4259860584962875707,10334904301807646011,16080698347636792831,410869588351325089,17632051996970311515,2158962451112024605,13804059571047751466,8799457123509083640,9952379817055858539,11664041564216029664,766139169892274185,1153141338408083200,16180577301012155889,2070549239021837809,12610102017820581640,10417100944595570436,11821369648137376480,17987903694253896159,6553235858588949021,50067134838645215,5439076216336592971,8864403803244573151,5412746230097446832,13093567062985486559,13237960570774552254,16935148060750050743,8884194757979713771,5452484710786785147,12635699487514232751,2158825501411539720,18437650975066651627,2159389992592149533,1062480157990746924,4331890784904790107,14636124508323331419,7358332313928978432,15349774963858260447,13094408723216856019,13169051979469927381,17950980737616059893,6884910849561983773,6591980124093816315,6251523365064417759,13385225219882423909,13457282882468543334,13555260617024723813,4331893772782121551,16090037472414564187,6871186079196509377,8002240522039849978,6614694889558226107,15399695784525281644,13969985479125222896,17324040910423323601,16139808105652022301,6709804550839993025,18111332432604038064,2098099430588348847,3251020935184691148,13970390473388449740,5497802267075543148,16097586950939144192,18063663029365830480,17637740812058783005,4304025927266241821,15123082863403782623,18108724641159759612,46470753565]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w25,w3,w12,w2,w4,w0,w1],[w3,w12,w4,w5,w0,w1,w67],[w3,w12,w4,w5,w0,w67],[w36,w3,w12,w4,w5,w0,w1],[w36,w3,w12,w4,w5,w0],[w11,w3,w12,w5,w0,w1],[w7,w3,w12,w5,w0,w1],[w25,w3,w12,w4,w0,w1],[w3,w12,w4,w5,w13,w0,w1],[w38,w3,w12,w4,w5,w0,w1],[w293,w3,w2,w4,w5,w0,w1],[w294,w3,w2,w4,w5,w0,w1],[w3,w2,w295,w4,w5,w0,w1],[w138,w3,w2,w4,w5,w0,w1],[w3,w2,w296,w4,w5,w0,w1],[w9,w3,w55,w4,w5,w0,w1],[w9,w3,w4,w5,w0,w46,w1],[w24,w9,w3,w4,w5,w0,w1],[w9,w85,w3,w4,w5,w0,w1],[w9,w3,w77,w4,w5,w0,w1],[w9,w3,w4,w5,w0,w1,w21],[w144,w9,w3,w4,w5,w0,w1],[w9,w10,w3,w4,w5,w0,w1],[w11,w9,w3,w2,w5,w0,w1],[w7,w9,w3,w2,w5,w0,w1],[w167,w9,w3,w4,w5,w0,w1],[w9,w3,w422,w4,w5,w0,w1],[w423,w9,w3,w4,w5,w0,w1],[w9,w293,w3,w4,w5,w0,w1],[w294,w9,w3,w4,w5,w0,w1],[w9,w3,w4,w5,w0,w424,w1],[w425,w9,w3,w4,w5,w0,w1],[w9,w3,w295,w4,w5,w0,w1],[w138,w9,w3,w4,w5,w0,w1],[w9,w3,w4,w5,w0,w1,w426],[w254,w9,w3,w4,w5,w0,w1],[w9,w3,w296,w4,w5,w0,w1],[w11,w9,w3,w5,w0,w1],[w7,w9,w3,w5,w0,w1],[w9,w3,w4,w5,w13,w0,w1],[w9,w3,w4,w5,w0,w1,w145],[w38,w9,w3,w4,w5,w0,w1],[w71,w9,w3,w4,w5,w0,w1],[w2,w76,w4,w5,w0,w1],[w98,w2,w4,w5,w0,w1],[w3,w2,w5,w111,w0,w1],[w427,w3,w2,w4,w5,w0,w1],[w116,w3,w2,w4,w5,w0,w1],[w7,w3,w55,w2,w5,w0,w1],[w3,w55,w2,w4,w5,w13,w1],[w99,w2,w4,w5,w0,w1],[w49,w2,w4,w5,w0,w1],[w10,w3,w4,w5,w0,w46,w1],[w112,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w46,w1],[w3,w2,w4,w253,w5,w0,w1],[w3,w2,w4,w5,w0,w297,w1],[w3,w2,w94,w5,w0,w1],[w3,w2,w4,w151,w5,w0,w1],[w3,w2,w4,w5,w0,w133],[w3,w2,w4,w5,w0,w28,w1],[w3,w2,w4,w5,w0,w28],[w24,w10,w3,w4,w5,w0,w1],[w24,w7,w3,w2,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 521 [16088280633776064943,16092784231572245969,14433013594422693841,2157326605042458100,6921700433120583710,17637735383222783478,13472629395860897309,14186865651435360735,5827392737399152124,2163946497298537970,13237873709643063500,2160005846267731447,17738553473581840046,13149217567579168714,8358366307890349672,14629469358521187759,13975197181410693343,15122959683184014018,14677033337047883263,17604816719874884804,16090311494974103312,14181520625688770017,14178160518275337716,212196119641901810,8006820003849761247,17428659342366231596,6113894852269003143,13542851497694982623,17923748035559290984,10016056148569878301,6582996156030190303,16086908414477741558,17799034467028694274,16113930014249943085,3314560657680546562,677147146685712848,207083066851547995,13281360493748956662,12682691507956026872,1006755041687965176,1359806909552713653,18383122736292638193,6596476111430954486,1006753275235531504,13479116651959082949,10461290269394349560,6956888305410694988,3312432370828398815,1360035607922007985,2512740279975087886,13948174948087744096,17298939649768228293,5731827929674989488,17057967288968147659,16108023665237162161,3311872918529373218,16108129218354929522,17296621783973673506,16133316569131430445,15140521412901338146,16097553925315359200,2165705716267876176,17450875064468369887,5806688934497891039,17452256779482182367,4315061953914405677,9156165291320881887,16073629434622928415,4840792219238396000,23412935625666560,16130595539331899153,12762479322081769266,17956660223018457965,6624546519562298157,17524315060715467487,2742112696038023981,17335249923485933048,7019338919822125,16092937069528144981,5047957457426316850,2162766004690654472,1025432032844514015,9242194696656314193,3310673719063560927,16079027085935444000,4818812273414763330,3665793954583930613,65007246377874367]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w24,w3,w2,w4,w5,w13,w1],[w298,w3,w2,w4,w5,w0,w1],[w7,w85,w3,w2,w5,w0,w1],[w3,w2,w5,w113,w0,w1],[w225,w3,w2,w4,w5,w0,w1],[w7,w3,w77,w2,w5,w0,w1],[w63,w3,w2,w4,w5,w0,w1],[w63,w2,w4,w5,w0,w1],[w161,w2,w4,w5,w0,w1],[w11,w3,w2,w5,w0,w1,w21],[w7,w3,w2,w5,w0,w21],[w95,w3,w2,w5,w0,w1],[w3,w2,w4,w127,w5,w0,w1],[w3,w2,w4,w5,w13,w0,w21],[w3,w2,w4,w5,w50,w0,w1],[w3,w2,w4,w5,w50,w1],[w134,w3,w2,w4,w5,w1],[w3,w2,w135,w5,w0,w1],[w3,w2,w4,w428,w5,w0,w1],[w146,w3,w2,w4,w5,w0,w1],[w10,w3,w2,w4,w163,w0,w1],[w10,w3,w26,w2,w4,w0,w1],[w3,w26,w2,w4,w5,w0,w1],[w3,w26,w2,w4,w0,w1],[w3,w119,w2,w4,w5,w0,w1],[w11,w10,w3,w2,w5,w0,w1],[w7,w10,w3,w2,w5,w0,w1],[w7,w10,w3,w2,w5,w0],[w10,w3,w2,w4,w5,w13,w0],[w38,w10,w3,w2,w4,w5,w0],[w11,w70,w2,w5,w0,w1],[w11,w14,w3,w2,w5,w0,w1],[w11,w14,w2,w5,w0,w1],[w14,w3,w2,w5,w0,w1],[w14,w2,w5,w0,w1],[w11,w3,w2,w15,w5,w0,w1],[w11,w3,w15,w5,w0,w1],[w3,w2,w15,w5,w0,w1],[w3,w15,w5,w0,w1],[w11,w3,w68,w5,w0,w1],[w35,w3,w2,w5,w0,w1],[w11,w3,w2,w5,w0,w1,w78],[w11,w3,w2,w29,w5,w0,w1],[w3,w2,w29,w5,w0,w1],[w11,w3,w2,w61,w5,w1],[w64,w11,w3,w2,w5,w1],[w11,w3,w2,w42,w5,w0,w1],[w25,w11,w3,w2,w5,w0,w1],[w58,w7,w3,w2,w5,w0,w1],[w7,w3,w171,w2,w5,w0,w1],[w172,w7,w3,w2,w5,w0,w1],[w7,w32,w3,w2,w5,w0,w1],[w32,w3,w2,w5,w0,w1],[w173,w7,w3,w2,w5,w0,w1],[w7,w3,w2,w33,w5,w0,w1],[w3,w2,w33,w5,w0,w1],[w74,w7,w3,w2,w5,w0,w1],[w7,w3,w100,w2,w5,w0,w1],[w35,w7,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w174,w1],[w175,w7,w3,w2,w5,w0,w1],[w7,w3,w2,w37,w5,w0,w1],[w3,w2,w37,w5,w0,w1],[w7,w3,w2,w61,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 729 [16106478842782211899,17429039538251348546,12325620562504527917,13493593360434788696,6612460719133576026,16068914036599807835,17501053280110638944,265800536245199917,8024275639290016016,7718398862283372223,3403461337907459825,16085515476911739120,5971557238155638481,13374202999391445939,2157962763114469046,207025764342882173,5863113801451043160,17694559344615427691,10389233495692761862,2158879240910236518,1241702682841211347,3310239250624035643,4293346982654181552,17991699484032389855,17749494297036900443,12662697569552555880,16096130187098664447,11068428189878581856,16094558011392837049,6980381838161082162,3310403427905121786,3310344935195205525,16094558149719047109,13281923837432544850,17677676727952431962,7124421868850710061,7290753576412300210,4176964413730280159,16644582737746514399,17351252203520283359,7762828874066376237,1711376343987576699,17848065640501788523,7362806036998893869,17777872765174370683,17849655076178589229,13527612955022169645,1007507653370719734,3312645876968911139,8897728288145763265,13646715335539889408,5112114764628196119,15072975868719837457,15619811394543869819,13527600823998808344,17847891626646973940,3314089534665104925,13781823531145853921,8277452362699058679,8869471591646099665,17849655067463344863,3311943287698048557,7772047289676326534,17384421828859228895,13497533715484472861,8897819527536389622,6585870533797233119,8277428100152013542,14950643973825099190,8883904080342911225,8901960563254328166,13145368561991218694,13094623695195287037,3310479596171212390,13238250202079506359,13838918284213090230,8882257335177669485,5433230572503656374,17705547286123866987,13373077051009656621,9579560696746000326,7712413739302825835,3310566874202206943,7124531821902225318,13021796293085727739,8041733907913383412,17303638863389242809,2895234871706206117,6045717252453663455,16555534058494061333,17396016747959488785,18407020253828597293,17398213898349066285,3310289623191234349,9219989332951822664,14899239964475627761,14969039934681787889,14175223723454231729,3312029072229709233,9592091844415280536,3313997706001954159,6251104994245454610,5729737562763146255,13788715620653972149,6150627365387251187,1007622933553251039,9430280531383970907,17883229533412797948,7713554540047236043,6582954207418993483,3311481779544781279,17335163472076017958,482327794616572205]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_5 : List (List Nat) := [[w64,w7,w3,w2,w5,w0,w1],[w7,w3,w2,w42,w5,w0,w1],[w7,w3,w2,w42,w5,w0],[w25,w7,w3,w2,w5,w0],[w7,w3,w2,w5,w13,w0,w1],[w71,w7,w3,w2,w5,w0,w1],[w429,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w430,w0,w1],[w3,w2,w4,w431,w5,w0,w1],[w432,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w61,w5,w13,w1],[w71,w3,w2,w4,w61,w5,w1],[w3,w2,w4,w5,w0,w433,w1],[w25,w64,w3,w2,w4,w0,w1],[w64,w3,w2,w4,w5,w13,w1],[w434,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w275,w0,w1],[w435,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w42,w5,w13,w0],[w38,w3,w2,w4,w42,w5,w0],[w436,w3,w2,w4,w5,w0,w1],[w3,w2,w276,w4,w5,w0,w1],[w3,w2,w4,w5,w437,w0,w1],[w25,w3,w2,w4,w5,w13,w0],[w147,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w0,w101,w1],[w3,w2,w4,w13,w0,w299,w1],[w54,w3,w2,w4,w5,w0,w1],[w54,w3,w2,w4,w13,w0,w1],[w54,w3,w2,w4,w0,w1],[w136,w3,w2,w5,w0,w1],[w3,w2,w4,w438,w5,w0,w1],[w162,w2,w4,w5,w0,w1],[w62,w3,w2,w4,w5,w0,w1],[w62,w2,w4,w5,w0,w1],[w3,w2,w59,w4,w5,w0,w1],[w3,w59,w4,w5,w0,w1],[w3,w159,w4,w5,w0,w1],[w3,w2,w69,w5,w0,w1],[w3,w2,w4,w439,w5,w0,w1],[w3,w2,w96,w5,w0,w1],[w3,w2,w4,w226,w5,w0,w1],[w6,w3,w2,w4,w203,w0,w1],[w204,w6,w3,w2,w4,w0,w1],[w89,w440,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w279,w0,w1],[w89,w6,w3,w2,w4,w0,w19],[w7,w89,w6,w3,w2,w4,w0],[w56,w6,w3,w4,w0,w1],[w7,w6,w34,w3,w4,w0,w21],[w441,w6,w3,w2,w4,w0,w1],[w6,w206,w3,w2,w4,w0,w1],[w6,w34,w3,w33,w4,w0,w1],[w10,w6,w3,w40,w4,w0,w19],[w7,w10,w6,w3,w40,w4,w0],[w208,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w209,w0,w1],[w104,w6,w3,w2,w0,w1,w19],[w6,w3,w2,w4,w442,w0,w1],[w6,w3,w2,w443,w4,w0,w1],[w6,w3,w2,w210,w4,w0,w1],[w6,w3,w2,w4,w211,w0,w1],[w6,w3,w2,w4,w444,w0,w1],[w7,w48,w6,w3,w4,w0,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_5 : LevelN true s30_T 6 s30_d_6_5 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 299 [13087305344797086431,9430281493427867875,17623394358231903728,17469708206795901930,3310567711942859053,3313724314546522905,16090042231505864041,6114128615893043090,18111387390205784287,17983682500867389887,761917135973316397,329570935513472848,3311571625966342879,11165831257326061576,2160196871209194207,17955281698606382895,16092962401245508533,16094066227314667938,3615814296009308993,16099130178586504065,6272948865117386096,1254584503383321451,2512834564056258918,3310673672857979220,3335849070560346226,1008456531075529775,7715090770557001575,8578782307219618667,17705259407700261663,13165911110452202029,3310673513675752371,5425536707231604826,16094557848183329247,10620296318241601265,3403570327007055817,1463407737213677580,2113764521955190289,2275844548554055436,13623205806707222927,434213492750159616,17307164567951036461,17112905568270973485,17979283556717396511,80]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_6 : List (List Nat) := [[w6,w3,w2,w105,w0,w1,w19],[w6,w3,w2,w4,w212,w0,w1],[w213,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w445,w0,w1],[w6,w3,w106,w2,w4,w0,w19],[w7,w6,w3,w106,w2,w4,w0],[w6,w23,w2,w446,w4,w0,w1],[w10,w27,w6,w23,w4,w0,w1],[w10,w56,w6,w3,w4,w0,w1],[w10,w27,w30,w3,w4,w0,w1],[w10,w27,w6,w3,w4,w0,w19],[w7,w10,w27,w6,w3,w4,w0],[w6,w3,w447,w2,w4,w0,w1],[w27,w6,w176,w2,w4,w0,w1],[w177,w27,w6,w3,w4,w0,w1],[w214,w6,w3,w2,w4,w0,w1],[w27,w6,w32,w2,w4,w0,w1],[w6,w3,w2,w215,w4,w0,w1],[w6,w3,w216,w4,w0,w1],[w6,w3,w2,w4,w217,w0,w1],[w218,w6,w3,w2,w4,w0,w1],[w17,w3,w2,w4,w165,w0,w1],[w17,w6,w3,w2,w45,w0,w19],[w3,w2,w4,w45,w165,w0,w1],[w6,w3,w2,w45,w41,w0,w1],[w6,w3,w2,w4,w219,w0,w1],[w17,w6,w3,w2,w4,w50,w1],[w448,w6,w3,w2,w4,w0,w1],[w17,w30,w3,w2,w4,w0,w1],[w17,w6,w3,w2,w65,w0,w1],[w17,w10,w6,w3,w2,w0,w19],[w6,w3,w2,w4,w0,w449,w1],[w17,w3,w2,w4,w0,w31,w1],[w17,w6,w3,w2,w0,w47,w1],[w220,w6,w3,w2,w4,w0,w1],[w17,w6,w3,w59,w4,w0,w1],[w6,w3,w2,w4,w450,w0,w1],[w451,w6,w23,w2,w4,w0,w1],[w11,w6,w23,w2,w4,w20,w1],[w6,w23,w2,w4,w13,w20,w1],[w11,w6,w14,w2,w4,w20,w1],[w6,w14,w2,w4,w20,w1],[w11,w6,w3,w15,w4,w20,w1],[w35,w6,w3,w2,w4,w20,w1],[w6,w3,w2,w4,w29,w20,w1],[w228,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w229,w0,w1],[w108,w6,w3,w2,w0,w1,w19],[w6,w176,w2,w4,w0,w20,w1],[w6,w3,w2,w4,w117,w20,w1],[w6,w3,w2,w4,w0,w452,w1],[w6,w32,w2,w4,w0,w20,w1],[w6,w3,w2,w230,w4,w0,w1],[w3,w2,w4,w13,w31,w20,w1],[w6,w3,w2,w4,w20,w47,w1],[w453,w6,w3,w2,w4,w13,w1],[w6,w3,w2,w4,w0,w454,w1],[w6,w3,w2,w4,w231,w0,w1],[w232,w6,w3,w2,w4,w0,w1],[w3,w2,w4,w0,w168,w455,w1],[w6,w3,w2,w4,w0,w282,w1],[w6,w3,w2,w4,w0,w456,w1],[w233,w6,w3,w2,w4,w0,w1],[w6,w3,w92,w4,w0,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_6 : LevelN true s30_T 6 s30_d_6_6 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 99 [15320495099597046258,15610284727352307186,17735018033962429938,18262342118018095661,17304506795883388693,2236779246173268525,3083490941897707769,8044565327520330412,18334399369934777330,18068382528852070726,11516534007479466612,8107006181478902154,840346299789361375,204481405510387]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_7 : List (List Nat) := [[w7,w6,w3,w92,w4,w0,w1],[w6,w72,w3,w4,w0,w1,w19],[w7,w6,w72,w3,w4,w0,w1],[w6,w72,w3,w4,w13,w1],[w6,w3,w2,w109,w0,w1,w19],[w6,w3,w2,w4,w234,w0,w1],[w235,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w457,w0,w1],[w6,w3,w114,w2,w4,w0,w19],[w7,w6,w3,w114,w2,w4,w0],[w39,w6,w3,w2,w4,w29,w1],[w6,w3,w458,w2,w4,w0,w1],[w237,w6,w3,w2,w4,w0,w1],[w39,w6,w3,w2,w4,w47,w1],[w238,w6,w3,w2,w4,w0,w1],[w7,w6,w3,w2,w178,w0,w1],[w6,w23,w3,w160,w4,w0,w1],[w6,w3,w160,w4,w0,w1],[w6,w3,w2,w4,w239,w0,w1],[w459,w6,w3,w2,w4,w0,w1],[w30,w23,w3,w2,w4,w0,w1],[w6,w3,w460,w2,w4,w0,w1],[w6,w23,w3,w15,w4,w0,w1],[w23,w3,w2,w4,w0,w31,w1],[w300,w6,w3,w2,w4,w0,w1],[w300,w6,w3,w60,w4,w0,w1],[w6,w3,w461,w60,w4,w0,w1],[w11,w6,w3,w60,w4,w0,w1],[w6,w3,w2,w4,w0,w301,w1],[w6,w3,w2,w4,w18,w51,w1],[w6,w3,w2,w4,w51,w462,w1],[w6,w3,w2,w4,w51,w301,w1],[w6,w3,w2,w4,w240,w0,w1],[w241,w6,w3,w2,w4,w0,w1],[w53,w6,w3,w15,w4,w0,w1],[w7,w302,w3,w2,w4,w0,w1],[w7,w6,w3,w110,w4,w0,w1],[w7,w6,w81,w3,w4,w0,w1],[w3,w2,w4,w41,w91,w0,w1],[w7,w6,w3,w2,w41,w0,w1],[w3,w2,w41,w91,w0,w1],[w58,w6,w3,w2,w41,w0,w1],[w75,w6,w32,w2,w4,w0,w1],[w137,w6,w3,w2,w4,w0,w1],[w6,w22,w2,w4,w73,w0,w1],[w6,w22,w2,w4,w52,w0,w1],[w115,w6,w22,w2,w4,w0,w1],[w243,w6,w22,w2,w4,w0,w1],[w6,w22,w2,w4,w0,w1,w244],[w137,w6,w22,w2,w4,w0,w1],[w6,w22,w2,w4,w13,w0,w1],[w38,w6,w22,w2,w4,w0,w1],[w97,w6,w2,w4,w52,w0,w1],[w115,w97,w6,w2,w4,w0,w1],[w245,w6,w3,w2,w4,w0,w1],[w6,w246,w2,w4,w0,w1],[w6,w3,w2,w4,w247,w0,w1],[w6,w83,w2,w4,w0,w1],[w3,w2,w4,w18,w0,w31,w1],[w6,w3,w2,w18,w0,w47,w1],[w463,w6,w3,w2,w4,w0,w1],[w6,w62,w2,w4,w18,w0,w1],[w6,w3,w2,w4,w248,w0,w1],[w3,w2,w4,w303,w464,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_7 : LevelN true s30_T 6 s30_d_6_7 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 147 [1347097442584278895,9724002530709606758,18010899724591163893,16262694521008627193,11574331646571781616,1881928616072371979,8289758179347077658,17489423685972894175,11736146028683561501,57298518201613055,1153681125911147231,16071990219903046129,3314546930369819570,4259830385851346699,12816963869551818415,17296923960149745145,3310640366678465325,12156024546703306859,2158281810702626827,18068968680552095644,17992689460348149621,16093628647644026893,3311223047447246208,16117026247201911675,154316737]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_8 : List (List Nat) := [[w6,w2,w76,w4,w0,w1,w19],[w7,w6,w2,w76,w4,w0,w1],[w6,w2,w76,w4,w13,w1],[w98,w6,w2,w4,w0,w1,w19],[w7,w98,w6,w2,w4,w0,w1],[w6,w3,w2,w111,w0,w1,w19],[w6,w3,w2,w4,w255,w0,w1],[w256,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w465,w0,w1],[w116,w6,w3,w2,w4,w0,w19],[w7,w116,w6,w3,w2,w4,w0],[w466,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w257,w4,w0,w1],[w6,w99,w2,w4,w0,w1,w19],[w7,w6,w99,w2,w4,w0,w1],[w10,w49,w6,w4,w0,w1],[w49,w6,w2,w4,w0,w1,w19],[w7,w49,w6,w2,w4,w0,w1],[w10,w6,w3,w4,w0,w46,w19],[w7,w10,w6,w3,w4,w0,w46],[w258,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w259,w0,w1],[w112,w6,w3,w2,w0,w1,w19],[w6,w3,w2,w4,w0,w467,w1],[w6,w3,w2,w260,w4,w0,w1],[w6,w3,w2,w4,w0,w468,w1],[w6,w103,w2,w4,w94,w0,w1],[w6,w103,w2,w4,w0,w1],[w6,w3,w2,w4,w261,w0,w1],[w139,w6,w3,w2,w4,w0,w1],[w3,w2,w4,w0,w28,w304,w1],[w6,w3,w2,w4,w0,w305,w1],[w6,w3,w2,w4,w0,w28,w19],[w7,w6,w3,w2,w4,w0,w28],[w3,w2,w4,w0,w28,w304],[w6,w3,w2,w4,w0,w28,w305],[w139,w6,w3,w2,w4,w0,w28],[w10,w280,w6,w3,w4,w0,w1],[w24,w10,w30,w3,w4,w0,w1],[w24,w10,w6,w3,w4,w0,w19],[w24,w7,w10,w6,w3,w4,w0],[w24,w10,w6,w3,w4,w13,w1],[w24,w10,w6,w3,w4,w13],[w6,w3,w2,w4,w0,w469,w1],[w24,w177,w6,w3,w4,w0,w1],[w24,w6,w3,w2,w4,w117,w1],[w128,w6,w3,w2,w4,w0,w1],[w24,w6,w3,w33,w4,w0,w1],[w6,w3,w2,w4,w13,w281,w1],[w24,w3,w2,w4,w13,w31,w1],[w6,w3,w2,w4,w470,w0,w1],[w7,w6,w3,w2,w113,w0,w1],[w6,w3,w77,w33,w4,w0,w1],[w6,w3,w2,w4,w306,w0,w1],[w6,w63,w2,w4,w306,w0,w1],[w471,w6,w63,w2,w4,w0,w1],[w11,w6,w63,w2,w4,w0,w1],[w6,w14,w2,w4,w0,w1,w21],[w35,w6,w3,w2,w4,w0,w21],[w6,w3,w2,w4,w263,w0,w1],[w6,w3,w2,w37,w4,w0,w21],[w3,w2,w4,w13,w0,w31,w21],[w3,w2,w4,w0,w31,w21],[w6,w3,w2,w4,w0,w47,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_8 : LevelN true s30_T 6 s30_d_6_8 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 173 [3106677662386352427,17450872283889473121,16074242025359012760,49543112925688370,18136803840554622720,16071952558081887021,8015196636092167730,3312734934464671229,14064173407264020643,1156636614408925186,17522929604843744762,18822941988829577,3310161887529020912,17348673909891657780,3311060675181402925,14041990739102064412,14042053106251607539,7116495948199911857,17601079335817536191,17636904849535876141,17824171951552191277,5423142751791407057,4818570927257022475,15072294707037220349,17542411243992608565,2263762302534639947,26297155365762525]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_9 : List (List Nat) := [[w6,w3,w2,w4,w0,w307,w1],[w472,w6,w3,w2,w4,w50,w1],[w6,w3,w2,w4,w50,w307,w1],[w30,w146,w3,w2,w4,w0,w1],[w30,w3,w2,w4,w65,w0,w1],[w30,w3,w119,w2,w4,w0,w1],[w166,w10,w3,w2,w4,w0,w1],[w10,w30,w3,w2,w4,w0,w19],[w7,w10,w30,w3,w2,w4,w0],[w10,w30,w3,w2,w4,w13,w0],[w38,w10,w30,w3,w2,w4,w0],[w166,w3,w2,w4,w0,w1],[w11,w30,w3,w2,w4,w0,w1],[w7,w30,w3,w2,w4,w0,w1],[w30,w3,w2,w4,w13,w0,w1],[w6,w3,w2,w4,w264,w0,w1],[w7,w10,w6,w3,w2,w65,w0],[w3,w2,w4,w65,w163,w0,w1],[w11,w6,w3,w2,w65,w0,w1],[w7,w6,w3,w2,w65,w0,w1],[w140,w10,w6,w2,w4,w0,w1],[w10,w6,w3,w119,w2,w4,w13],[w140,w6,w2,w4,w0,w1],[w6,w3,w2,w4,w265,w0,w1],[w473,w6,w3,w2,w4,w0,w1],[w10,w6,w14,w2,w4,w0,w1],[w35,w10,w6,w3,w2,w4,w0],[w10,w6,w3,w2,w474,w4,w0],[w10,w6,w3,w2,w4,w117,w0],[w7,w10,w6,w3,w33,w4,w0],[w7,w10,w6,w3,w100,w4,w0],[w10,w6,w3,w2,w37,w4,w0],[w10,w3,w2,w4,w0,w31,w1],[w10,w3,w2,w4,w13,w0,w31],[w10,w3,w2,w4,w0,w31],[w10,w6,w3,w4,w13,w0,w101],[w10,w6,w3,w2,w4,w0,w47],[w10,w6,w3,w2,w4,w69,w0],[w3,w2,w4,w0,w308,w475,w1],[w6,w70,w15,w4,w0,w1],[w6,w70,w2,w4,w0,w1,w78],[w6,w70,w2,w4,w29,w0,w1],[w6,w14,w3,w15,w4,w0,w1],[w6,w14,w2,w15,w4,w0,w1],[w6,w14,w15,w4,w0,w1],[w6,w14,w68,w4,w0,w1],[w6,w14,w2,w4,w0,w1,w78],[w6,w14,w2,w4,w29,w0,w1],[w88,w6,w3,w2,w4,w0,w1],[w6,w14,w2,w266,w4,w0,w1],[w6,w14,w2,w4,w0,w1,w267],[w88,w6,w14,w2,w4,w0,w1],[w6,w3,w15,w4,w0,w1,w78],[w6,w3,w15,w4,w29,w0,w1],[w6,w3,w2,w141,w4,w0,w1],[w6,w268,w3,w15,w4,w0,w1],[w6,w3,w141,w15,w4,w0,w1],[w269,w6,w3,w15,w4,w0,w1],[w6,w3,w68,w4,w0,w1,w78],[w6,w3,w68,w4,w29,w0,w1],[w6,w84,w2,w4,w0,w1],[w6,w3,w80,w4,w0,w1],[w58,w6,w171,w2,w4,w0,w1],[w7,w476,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_9 : LevelN true s30_T 6 s30_d_6_9 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 156 [13559758591596818612,6625001737547649035,14712680024641822464,18033870798346108939,13673737274437622619,9286347862360808560,1992858212484735418,17423351581118750491,9208803863727692845,3310254437044190400,13771197355634384662,12101179697602420588,7042715007124817510,13262527368031035340,16099232182558810847,3312224763756328546,9286288488729206541,16102042926628474364,1978759601212751232,13127423791411698475,11736334646826285720,2102617401180171772,16074423350690917873,10084530296107954290,8277465679325983455,5561378685180128760,18338903797935276255,17874212782147823629,18410961533170250463,13331757]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_10 : List (List Nat) := [[w7,w6,w3,w270,w4,w0,w1],[w7,w6,w3,w164,w4,w0,w1],[w172,w6,w32,w2,w4,w0,w1],[w7,w6,w3,w2,w4,w271,w1],[w7,w57,w6,w3,w2,w4,w1],[w57,w6,w3,w2,w4,w1],[w173,w6,w3,w33,w4,w0,w1],[w7,w477,w3,w2,w4,w0,w1],[w7,w6,w272,w2,w4,w0,w1],[w7,w6,w83,w2,w4,w0,w1],[w74,w6,w3,w100,w4,w0,w1],[w7,w478,w3,w2,w4,w0,w1],[w7,w6,w273,w2,w4,w0,w1],[w7,w6,w84,w2,w4,w0,w1],[w7,w6,w3,w80,w4,w0,w1],[w7,w6,w3,w274,w4,w0,w1],[w7,w6,w3,w2,w0,w47,w1],[w35,w6,w3,w2,w4,w174,w1],[w7,w6,w3,w2,w96,w0,w1],[w175,w6,w3,w2,w37,w4,w1],[w71,w6,w3,w2,w37,w4,w1],[w7,w3,w2,w4,w0,w31,w1],[w147,w3,w2,w4,w0,w31,w1],[w3,w2,w4,w0,w31,w101,w1],[w3,w2,w4,w0,w31,w47,w1],[w118,w3,w2,w4,w13,w0,w1],[w118,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w277,w0,w1],[w6,w142,w2,w4,w13,w0,w1],[w6,w142,w2,w4,w0,w1],[w278,w6,w3,w2,w4,w0,w1],[w3,w2,w4,w0,w47,w299,w1],[w6,w3,w2,w4,w309,w0,w1],[w6,w62,w2,w479,w4,w0,w1],[w6,w62,w2,w4,w309,w0,w1],[w310,w6,w3,w2,w4,w0,w1],[w6,w480,w3,w59,w4,w0,w1],[w310,w6,w3,w59,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_10 : LevelN true s30_T 6 s30_d_6_10 := levelStep_fast (nl := 535) (nx := s30_x_5) (decHints s30_P 72 [7506928638955455199,17857581132492800223,3136807681539377965,3310901696966865594,16112241169356992408,15194876484725291474,15195054080595078650,3313948798462327993,11228282886635577320,16081170272182063839,10219476119623507154,3312553381120047385,3313234451844226972,9286152149253808077,11372397660157636794,68]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ (s30_d_6_3 ++ s30_d_6_4))) ++ ((s30_d_6_5 ++ (s30_d_6_6 ++ s30_d_6_7)) ++ (s30_d_6_8 ++ (s30_d_6_9 ++ s30_d_6_10))))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 (LevelN_append s30_l_6_3 s30_l_6_4))) (LevelN_append (LevelN_append s30_l_6_5 (LevelN_append s30_l_6_6 s30_l_6_7)) (LevelN_append s30_l_6_8 (LevelN_append s30_l_6_9 s30_l_6_10))))
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 678 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w34,w3,w2,w4,w5,w0,w1],[w3,w2,w40,w4,w5,w0,w1],[w48,w3,w2,w4,w5,w0,w1],[w27,w3,w2,w4,w5,w0,w1],[w17,w3,w2,w5,w0,w1],[w8,w3,w2,w4,w5,w0,w1],[w8,w2,w4,w5,w0,w1],[w16,w3,w2,w4,w5,w0,w1],[w16,w2,w4,w5,w0,w1],[w66,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w0,w20,w1],[w44,w3,w2,w4,w5,w0,w1],[w39,w3,w2,w4,w5,w0,w1],[w23,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w0,w1,w143],[w53,w3,w2,w4,w5,w0,w1],[w75,w3,w2,w4,w5,w0,w1],[w3,w2,w5,w18,w0,w1],[w3,w12,w2,w4,w5,w0,w1],[w3,w12,w4,w5,w0,w1],[w9,w3,w2,w4,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 1063 [9247297551587103200,1089593690907750648,995401813809949486,13141504610047967006,3314930813436485886,17473685444361126463,139629251651761648,16145952766659920816,616664935802340690,3408666022984552571,26741445369028610,2163152702169595648,2272071853235215365,14042296138179084547,2164489864440973769,8140750075913504271,35267054338508117,1257054847357910793,5423169714598965599,17330120410928641599,337852439744213047,74379088028783344,13914187243992576123,17370659509326591482,6146022451295322512,17906050030796904713,3387545659773762434,11190208727083602418,14121915693457324047,17681029865825958191,11205106076023881683,134831979558975583,10109734547543301628,17712578138237082414,14921825036682121068,17575313607598127545,2161023914582446365,10128261160065163217,2440720770556684728,17591587373787864706,16179381730063372829,72347887934738513,271274672083824699,1767858532460524480,612490545488785424,1005361412483301656,1157578071705108553,17564269572780072432,12686708885948523037,4359625390978727687,1797749617450553660,12754494555951789544,2258308905091551495,1252347125501532298,8934006621391143921,328758310595867103,16145414761599499264,1432306438325196273,17328813772325722049,635884912900879133,1226017488357421080,1536034853996527968,2157570636413788040,1270280196333855012,306771880453927168,7214189225006838032,9520045764753551360,12686803006746809600,80515171126775555,17434262158715248384,4259331935668481976,13844627387893387487,9436591469611828561,5899452955946508168,5738417919656579073,4967535513722410482,14884146083448786716,5621530297003735281,376959939056718303,16106312561289196805,545180814749501777,2160128990487002939,14102394540555713461,9816534288858160638,4260213791065878687,18248387692115653023,2161376455148190695,17029832020928470838,2157224660099588155,9224867392528319862,72350484485566600,12682154183648739391,18140798415097757699,17311004430680842324,18402235198598013469,554349431866372217,2818672826457018118,6944644437949219967,649784522016753072,8205344708803060591,8427842820175623126,17707153039042410575,2199973669259354066,27039741132773637,16075631786536853307,3170577147249033857,17320950694807111724,8010890540246648861,17492029520700993414,17350381861620056146,3173789650602964509,9358205173687842860,9262639857051683320,16342579943343270956,16859480420438804210,1809866571783937526,10878451054758157192,16085516438803177233,13118761355086919057,12857648686465311480,17908813473164867000,10511283846331197725,10511149676347596281,10511273888652507149,15]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w9,w3,w4,w5,w0,w1],[w3,w55,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w0,w46,w1],[w24,w3,w2,w4,w5,w0,w1],[w85,w3,w2,w4,w5,w0,w1],[w3,w77,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w0,w1,w21],[w144,w3,w2,w4,w5,w0,w1],[w10,w3,w2,w4,w5,w0,w1],[w11,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w1],[w3,w2,w4,w61,w5,w0,w1],[w64,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w42,w5,w0,w1],[w25,w3,w2,w4,w5,w0,w1],[w3,w2,w4,w5,w13,w0,w1],[w3,w2,w4,w5,w0,w1,w145],[w38,w3,w2,w4,w5,w0,w1],[w71,w3,w2,w4,w5,w0,w1],[w6,w3,w2,w4,w129,w0,w1],[w89,w6,w3,w2,w4,w0,w1],[w6,w34,w23,w2,w4,w0,w1],[w6,w34,w3,w4,w0,w1,w21],[w6,w34,w3,w2,w4,w0,w1,w19],[w7,w6,w34,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 1125 [17483500531693429215,3425193190226606621,11664140644617674638,11105305630288256502,4548226305173922271,10600899791959263416,2161041399967138271,10054489260430696309,16778756290845585198,16071972678971378421,4259824729763873201,6336652639075168256,12817112620918419935,2157224680807400965,18045738947612512361,12816981875656365750,13670226604057493769,12637488686428184429,2157746838790279175,583474665703332811,13858666853544173040,2159617123885522429,17294598683567853596,922989454415576093,17298326808426241054,2159126238584701126,17754691738603598204,16068958409945730828,13654767890811545793,6917811643231463015,1287851414451588342,5767635436541640717,14773496777644410885,2162765788721573888,13862027962072632678,13970157239720178422,16085454552494371773,49337414455771073,12319244953003995195,14225835284791758444,17713698373841415254,2158274596627299613,17559881391290661725,16106576443221245213,75346817521289425,12618538389151534854,2250457748078264321,6535232389505740802,16139201026157034165,15933169035035315153,15122825367229747679,14957574421504651279,2160496004569439742,16611081413177305,2170155486243053483,16086327890618278367,17392371733787751649,16108845867634486813,12663592165580958177,16275841169150057980,7734186238130723102,17433961283436019119,2292198007553535773,13326466166022533468,14419952153606954639,7354769273654212188,4548062438278261423,14263427132443189009,16075230994615967221,16113630971458353137,2160867864517409521,18244081119797567455,16113808770395209773,3471696981932044546,16209956236646679263,2440834411404521759,10324767745551154354,4268278838479270645,2160809421560018255,2159669153078829049,16085674923200208748,17501514947382981073,3313724648810307629,11542149373249118080,16139480167897817083,937556907018809760,16153831433141710728,1808574954313651952,17776166084283332280,9322501744466280221,84991921319239560,81396781696385416,9319383149186211856,7530321023713128840,2157551935855007878,2198161435779981135,6909913059258798815,9941837332291289843,6381494049737477711,17934734107344461391,206900484423933924,1292583637229776376,10461290442250523359,17343694148858417887,6033021655867703597,17909992042398450613,3611315176483015181,9759100341364842376,1006635940582425055,5336189086697905994,9490231066078928699,16073611793583497096,6845681454537045025,337745717476967167,16120345427772973791,887512462410446785,14317169368709746885,2512884359601597936,2512782290013314945,1359894870249103236,1231066953798462969,1157796867762895675,2167921437277382240,17395731856943823675,1419057770709078573,3310210851069288222,658334245759201394,4268200982403538747,15145042337949953520,13700758792618507516,7070080837090402803,2157384612707758991,14321377635494476555,4256248250135081919,2512759093150617601,1229538633914339615,16097660646777232927,1360081529021227441,9871926661446573586,361954739623997577,3665762379067707955,9814238561030763585,2464369298662005000,7455236611605999093,3257052522024476467,15953547779044990771,721772213895971840,202681919156959744,16081565726279732495,3243383792430085938,6994888936764809250,3665706024794276657,3313016410096185017,17645371290933666595,225403693]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w10,w6,w3,w40,w4,w0,w1],[w104,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w283,w4,w0,w1],[w6,w3,w2,w40,w4,w0,w1,w19],[w7,w6,w3,w2,w40,w4,w0,w1],[w284,w6,w3,w2,w4,w0,w1],[w285,w6,w3,w2,w4,w0,w1],[w48,w6,w3,w4,w0,w1,w21],[w48,w6,w3,w2,w4,w0,w1,w19],[w7,w48,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w105,w0,w1],[w6,w3,w106,w2,w4,w0,w1],[w27,w6,w23,w2,w4,w0,w1],[w10,w27,w6,w3,w4,w0,w1],[w27,w6,w3,w2,w4,w0,w1,w19],[w7,w27,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w481,w0,w1],[w17,w6,w3,w2,w107,w4,w0,w1],[w6,w3,w2,w107,w4,w0,w1],[w154,w6,w3,w2,w4,w0,w1],[w17,w6,w3,w2,w4,w90,w0,w1],[w6,w3,w2,w4,w90,w0,w1],[w58,w6,w3,w2,w4,w0,w1],[w17,w6,w3,w2,w4,w0,w1,w286],[w17,w6,w3,w2,w4,w45,w0,w1],[w6,w3,w2,w4,w45,w0,w1],[w17,w6,w3,w2,w4,w0,w1,w21],[w17,w10,w6,w3,w2,w4,w0,w1],[w17,w6,w3,w2,w0,w1,w19],[w17,w6,w3,w2,w4,w13,w0,w1],[w38,w17,w6,w3,w2,w4,w0,w1],[w6,w291,w3,w2,w4,w0,w1],[w6,w66,w3,w2,w4,w0,w1,w19],[w7,w6,w66,w3,w2,w4,w0,w1],[w6,w23,w2,w4,w0,w20,w1],[w11,w6,w3,w2,w4,w20,w1],[w108,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w20,w1,w19],[w7,w6,w3,w2,w4,w0,w20,w1],[w6,w3,w2,w4,w13,w20,w1],[w6,w3,w2,w4,w0,w292,w1],[w6,w3,w2,w4,w130,w0,w1],[w6,w3,w2,w4,w0,w168,w1],[w44,w6,w23,w2,w4,w0,w1],[w44,w6,w3,w2,w4,w0,w1,w19],[w44,w7,w6,w3,w2,w4,w0,w1],[w6,w3,w92,w4,w0,w1],[w6,w72,w3,w4,w0,w1],[w6,w3,w2,w4,w109,w0,w1],[w6,w3,w114,w2,w4,w0,w1],[w11,w39,w6,w3,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 1075 [17524636722941394955,17583185468054306880,9840842086941705005,17399395635497869913,17473701790389429037,2877873687437115632,3612236683289790857,16370005490078318640,5815206145968666389,3310781399227712223,3665668358199517923,8192048472475142301,16050552282231906743,5809829957539106823,17294305743086109407,12911832233575440417,2161832412752576512,13722338382120624310,309115675506422193,17658386239376105695,11279697375959564518,3833462830818677282,16075442310488330789,297107322939131970,13809212888221737472,18105278862691103059,2378696847004910637,2385159306824686884,3311258629423947522,6931937028197019507,6936121700547359555,7259544411403726320,16079024135833201654,1526142227686474578,17447999822646893555,5473861207351129389,3472879104181178396,2456556487307500624,2877951383399691168,12685408856816091951,17417515106657415169,13482256148853982509,1383081970096872355,18428477143458816417,18387934903740260721,12903135250544660819,4805801159097129777,4227059882348850676,18143361841630951947,14326444954901846541,18060651034891240609,18253897783173111651,17914135978486577677,5933663624309040429,5910959464362228386,13218834340174873276,3058771404381268642,13413459092226367341,6080667652540281008,5971611947268569407,7902880728862873309,7124594927520804130,532232969867701158,11719657254442001119,10491320707295371999,16092235697135629560,5345229259938311010,13835293301640600084,153903237904312263,2442690365793427218,16070864312535478548,8277470944062562674,8149199827576519699,2172310110882063071,10085098135224333692,806671532036382532,14299737469051086784,17758501825955100615,16078486836744783661,8277372624678156914,6997594223656524027,3312134822932136159,17852224040327406054,9910459667361294125,6877805115641705442,1259032834052356287,1566050977594837385,17663770742747240213,10458517157720623149,1301954334005145080,6017617614295413010,91269491479179647,11651288912705622560,5201085029569663419,11680076116709026491,16169081495441255215,2169011184292732968,17600312982304473311,17294352663393171501,16257477760294379672,6056770314859449841,17302295967795086047,5920149454559764466,13271528737082454610,16088203868522225455,2170735746117836162,16730297777311060512,9430293628818653919,12760128299448479231,8183848850660469522,1277051072041537815,22]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_3 : List (List Nat) := [[w39,w6,w3,w2,w4,w0,w1,w19],[w7,w39,w6,w3,w2,w4,w0,w1],[w39,w6,w3,w2,w4,w13,w1],[w6,w23,w3,w2,w169,w4,w0,w1],[w6,w3,w2,w169,w4,w0,w1],[w6,w23,w3,w2,w4,w178,w0,w1],[w6,w3,w2,w4,w178,w0,w1],[w170,w6,w23,w3,w2,w4,w0,w1],[w170,w6,w3,w2,w4,w0,w1],[w6,w23,w3,w2,w4,w18,w0,w1],[w10,w6,w23,w3,w2,w4,w0,w1],[w11,w6,w23,w3,w2,w4,w0,w1],[w7,w6,w23,w3,w2,w4,w0,w1],[w6,w23,w3,w2,w4,w13,w0,w1],[w131,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w60,w4,w0,w1],[w6,w3,w60,w4,w0,w1],[w6,w3,w156,w4,w0,w1],[w6,w3,w2,w4,w93,w0,w1],[w6,w3,w2,w4,w132,w1],[w6,w3,w2,w4,w51,w0,w1],[w6,w3,w2,w4,w51,w1],[w53,w6,w3,w2,w4,w18,w0,w1],[w53,w11,w6,w3,w2,w4,w0,w1],[w302,w3,w2,w4,w0,w1],[w6,w3,w110,w4,w0,w1],[w6,w81,w3,w4,w0,w1],[w6,w3,w2,w4,w41,w0,w1],[w6,w3,w2,w41,w0,w1],[w7,w75,w6,w3,w2,w4,w0,w1],[w6,w22,w3,w2,w4,w18,w0,w1],[w6,w22,w3,w2,w4,w0,w1],[w6,w22,w2,w4,w18,w0,w1],[w6,w22,w2,w4,w0,w1],[w97,w6,w2,w4,w18,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_3 : LevelN true s30_T 7 s30_d_7_3 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 810 [6594078580403503839,3110067536204934644,8264905958049898279,661453654736732895,12118612725592834527,1347072105045378113,13011707580939705878,2159643775402116978,1945594776250409204,1969641898709659808,10502893140530305911,11579611390323370136,5920957163440566730,9917384296769005349,17416179814357931160,11037747861601880365,12760138046442153259,11581645194338713105,2450161804285481695,10583369251579542051,9119522694916907708,17940692909336747819,2819550865685648095,2709066797570204343,6072285447251297106,4764817553493659120,4470475600645660164,12689737131145576962,8193729072777731649,1004315009152594359,16072029716811215050,11591985824690732192,12689747413280890444,11736111678309393409,16432257468608671920,4801645460247023089,887735793168277598,16374602124047279182,16135511318456442473,11937539135751769425,3132019474793958197,8147562709951533605,16590770539250967582,2193785312917069425,16222285684835684767,16091837633125358385,2829433818634212258,1954176168736449650,18419967747031698929,2180500857134643725,16436478489450885403,17416175240738632113,3310904269604608557,811504857330659178,11560540329752538612,7107488538939285314,6205380406573408951,2169011940295707112,17343607472294768863,2158315066462677549,16153885876452647014,16107702377135414809,135704138362910880,3018289336181726704,16081559958322274718,2163029350849322146,5900429135932743561,13970484915412533842,13553426854202558171,16211320334133897813,14326090181925461544,16079439609524334075,3313171563497255346,169436182242058186,29834916779362570,1979080605440496138,12727350531118199882,16135171443378887425,46425826463235937,4264328308750084866,3310344406456539931,18352978412054776667,121613592547027876,723683499714742863,12011908463671119546,12685242339768644319,13740676024426830592,16076613916480680369,2159969612035373746,1232578970272587799,849823466653933339]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_4 : List (List Nat) := [[w97,w6,w2,w4,w0,w1],[w6,w3,w2,w4,w73,w18,w0,w1],[w6,w3,w2,w4,w73,w0,w1],[w158,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w52,w18,w0,w1],[w6,w3,w2,w4,w52,w0,w1],[w115,w6,w3,w2,w4,w18,w0,w1],[w74,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w18,w13,w0,w1],[w38,w6,w3,w2,w4,w18,w0,w1],[w6,w3,w2,w4,w303,w0,w1],[w6,w2,w76,w4,w0,w1],[w98,w6,w2,w4,w0,w1],[w6,w3,w2,w4,w111,w0,w1],[w116,w6,w3,w2,w4,w0,w1],[w6,w3,w55,w2,w4,w0,w1,w19],[w7,w6,w3,w55,w2,w4,w0,w1],[w6,w3,w55,w2,w4,w13,w1],[w6,w99,w2,w4,w0,w1],[w49,w6,w2,w4,w0,w1],[w10,w6,w3,w4,w0,w46,w1],[w112,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w46,w1,w19],[w7,w6,w3,w2,w4,w0,w46,w1],[w6,w3,w2,w4,w0,w297,w1],[w6,w3,w2,w4,w94,w0,w1],[w6,w3,w2,w4,w0,w133],[w6,w3,w2,w4,w0,w28,w1],[w6,w3,w2,w4,w0,w28],[w24,w10,w6,w3,w4,w0,w1],[w24,w6,w3,w2,w4,w0,w1,w19],[w24,w7,w6,w3,w2,w4,w0,w1],[w24,w6,w3,w2,w4,w13,w1],[w298,w6,w3,w2,w4,w0,w1],[w85,w6,w3,w2,w4,w0,w1,w19],[w7,w85,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w113,w0,w1],[w7,w6,w3,w77,w2,w4,w0,w1],[w6,w63,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_4 : LevelN true s30_T 7 s30_d_7_4 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 917 [1179908589054078946,12889131648584424478,7369847767670616499,7373328419122809225,16088031463189394741,2457588363614666162,7905519300611518642,14947362360255013046,16090004638218482928,17353126786221427634,5992649024368086425,3102150240502483795,18190565617038994295,9275457331592649517,18017532258190691208,3131984895162387501,12381233975268412683,11181857453651959723,4336386666562072049,12984076474767584011,1923845555423993664,617160739344912555,13090648221788799488,2177036555463080624,16365563039974425058,14042194011219926569,14041969388423548407,2178018315100757529,16362672070253993728,18069250898558062948,9151703033252410637,2315001429976882677,18213365473080464179,14696456983383725655,14042032198599612553,30103762788273151,7048941614486729568,14712691272569335286,12885606899110829893,18045709023959708530,17425235424734841901,8172277263507830454,2189512910649443431,698584689380692087,2166250116774749969,432881440319738343,16090567554105286262,359762297820672096,16149468461970355168,17431020926876524149,16075051277991482893,12732153016981813458,8859482497250014829,11325980023457841638,9841601476625617631,8599181170641543705,14784741758224782133,9058539927110548913,3311503484932402679,15937664084897619837,13631818877645017823,17713466072492072823,10519034317770820909,6225723146382743704,8319129082303406815,9910452507048263710,2315662606333767680,4451022300921410336,16088052135986943859,3178960802889467106,16154445063007399936,16437703981492608625,16107409673474176113,16149946611517720034,5633428562476621361,10245110532095734207,2157226296483198439,712376882681610316,16365520188063474432,17419833396044963449,3678564443897708077,15852685956402594870,17294041316994714588,17362185185107373613,17528992910495063853,17578357756767711021,16347844489621491501,2158190889680428868,17500836930993184620,17500732798430299255,7112985249985204504,13364184701421674342,6967545956436183168,16097660248782745077,13141704116028729537,48446616123481584,6004198941283879305,7455338845007405539,13775936264182912269,9920122603396931059,10204413300957321,2429535549094289234,121626919872365107,484]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_5 : List (List Nat) := [[w6,w63,w2,w4,w0,w1],[w161,w6,w2,w4,w0,w1],[w11,w6,w3,w2,w4,w0,w1,w21],[w7,w6,w3,w2,w4,w0,w21],[w95,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w13,w0,w21],[w6,w3,w2,w4,w50,w0,w1],[w6,w3,w2,w4,w50,w1],[w134,w6,w3,w2,w4,w1],[w6,w3,w2,w4,w135,w0,w1],[w10,w30,w3,w2,w4,w0,w1],[w30,w3,w2,w4,w0,w1],[w10,w6,w146,w3,w2,w4,w0,w1],[w6,w146,w3,w2,w4,w0,w1],[w10,w6,w3,w2,w4,w65,w0,w1],[w6,w3,w2,w4,w65,w0,w1],[w10,w6,w3,w119,w2,w4,w0,w1],[w6,w3,w119,w2,w4,w0,w1],[w11,w10,w6,w3,w2,w4,w0,w1],[w10,w6,w3,w2,w4,w0,w19],[w7,w10,w6,w3,w2,w4,w0,w1],[w7,w10,w6,w3,w2,w4,w0],[w10,w6,w3,w2,w4,w13,w0,w1],[w10,w6,w3,w2,w4,w13,w0],[w38,w10,w6,w3,w2,w4,w0],[w6,w3,w2,w4,w0,w308,w1],[w11,w6,w70,w2,w4,w0,w1],[w6,w70,w2,w4,w0,w1],[w11,w6,w14,w3,w2,w4,w0,w1],[w11,w6,w14,w2,w4,w0,w1],[w6,w14,w3,w2,w4,w0,w1],[w6,w14,w2,w4,w0,w1],[w11,w6,w3,w2,w15,w4,w0,w1],[w11,w6,w3,w15,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_5 : LevelN true s30_T 7 s30_d_7_5 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 955 [5408245774117703152,5408247768035541471,11578787922343559600,1992667873947082656,792827178637254427,1978784418841166256,22485417856261915,6773946338464882494,12683226192000455652,279016654485315376,15408832066290166514,17511085036998509365,15122925212065367565,5383013696869418689,12733261825291404373,16092264354324104272,823151772933998256,16086925997539017739,7148410758943368451,7224059535206249574,9910564407077009220,3582157971207074278,3110675641772729910,1973109295264574310,16103480229500685814,17760804912941197009,7039607933641325325,3106100754586886367,6968790741011390235,4463825773679130123,5757674289287454608,1289174187337809424,6980306623791228030,2315001429981208056,6230558843639911219,13403802107271710020,6970374905208369376,4466394211188489718,16347798327606169040,18303719017286732557,16722214992738250813,846428269982072313,10583184291494322911,6920626008425029387,4464874548851945568,4466373977819561777,16097977090020990785,10993483789960874499,2325064811625127416,2529746575062810101,14995590386634842162,795882651323195138,12336609790120500725,10019939108813506987,12732417923446975369,10465796745864696912,6139170945435426731,1431869852833824243,9910664926780994379,3106113416850297311,17669385241299325919,16588854611636117821,50312637921845937,16087178785445651423,17357400012541072147,4464567281084522557,18172833514913444898,16113085579602367789,811531799794761442,4467487352816710965,14210322765916796321,4851007867414592716,17311263176608857588,6536715234064380127,12370031507798667487,3313192332378845919,17489508383337996286,17600334384172397117,17831500484859789629,9384928107361714493,16082836275105178591,2584818993343117859,4847076495410216443,1242419847401173812,7377378111236043846,1770364157283569932,889010359406563697,1161494901171471029,2584814582827657985,16080967446143545790,2159406766015823651,4468100868284211550,8943614363594973308,1950971169316397342,17378254264391360991,3737753611259685828,3737736087963123186,16081038419955986708,13526528356874778163,9879685006546578939,1878438779018207625,6494777077994205619,11608891943024542885,11646608833890083233,12761825095150489361,1061470595087844603,3737736748424557281,517335206474685352,3737892256001798833,12804034713429455290,1346615729721458161,17415748593312838321,17775177710414734141,16302451975955819476,7364297921847569179,16081143973072254563,13671769445395397683,30881068984249853]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_6 : List (List Nat) := [[w6,w3,w2,w15,w4,w0,w1],[w6,w3,w15,w4,w0,w1],[w11,w6,w3,w68,w4,w0,w1],[w6,w3,w68,w4,w0,w1],[w35,w6,w3,w2,w4,w0,w1],[w11,w6,w3,w2,w4,w0,w1,w78],[w11,w6,w3,w2,w4,w29,w0,w1],[w6,w3,w2,w4,w29,w0,w1],[w6,w176,w3,w2,w4,w0,w1],[w177,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w117,w0,w1],[w58,w7,w6,w3,w2,w4,w0,w1],[w7,w6,w3,w171,w2,w4,w0,w1],[w172,w7,w6,w3,w2,w4,w0,w1],[w7,w6,w32,w3,w2,w4,w0,w1],[w6,w32,w3,w2,w4,w0,w1],[w173,w7,w6,w3,w2,w4,w0,w1],[w7,w6,w3,w2,w33,w4,w0,w1],[w6,w3,w2,w33,w4,w0,w1],[w74,w7,w6,w3,w2,w4,w0,w1],[w7,w6,w3,w100,w2,w4,w0,w1],[w35,w7,w6,w3,w2,w4,w0,w1],[w7,w6,w3,w2,w4,w0,w174,w1],[w175,w7,w6,w3,w2,w4,w0,w1],[w7,w6,w3,w2,w37,w4,w0,w1],[w6,w3,w2,w37,w4,w0,w1],[w7,w6,w3,w2,w4,w13,w0,w1],[w71,w7,w6,w3,w2,w4,w0,w1],[w3,w2,w4,w13,w0,w31,w1],[w3,w2,w4,w0,w31,w1],[w147,w6,w3,w2,w4,w13,w0,w1],[w147,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w13,w0,w101,w1],[w6,w3,w2,w4,w0,w101,w1],[w6,w3,w2,w4,w13,w0,w47,w1],[w6,w3,w2,w4,w0,w47,w1],[w136,w6,w3,w2,w4,w0,w1],[w6,w162,w2,w4,w0,w1],[w6,w62,w3,w2,w4,w0,w1],[w6,w62,w2,w4,w0,w1],[w6,w3,w2,w59,w4,w0,w1],[w6,w3,w59,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_6 : LevelN true s30_T 7 s30_d_7_6 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 1013 [7380467246240928230,13117686208315923227,6301955763521063776,1972774880464032565,5754313136588379382,3341932293175246269,800483214170746191,1974295293102643995,7357643938359775967,13777600925108210651,15792828853359230448,1953161874437974814,13126659472228528128,17487833453841004141,13143454375106454589,8499089161500257,16626790509040951516,3136900872053845441,3764439926714841753,3687053107657749171,14677476501485194283,4463832211846388464,3737972563593387792,2108442480636804597,17740768562159612383,16080994458063061821,15200175536405869041,12745128731347554769,3572162882545296044,8597883886440067851,14821592288883499701,11935037340595274177,2037084958846233463,13296890631343779322,13045709124118161808,858795492701812592,17346371209411668907,10965008402602016557,17483729877598964011,16080959198248797997,14030133765366301938,10583217538138915504,9159748634718108614,7223205264498181087,11736244555627094011,11718117711864078798,18082479221736293343,16116299059171402813,14695773264732353408,12273511000090259150,11899174612043016055,18062375560558367455,3310355461196159789,18226594621169839023,2585030030858638397,16107556223075611972,16099362542198374848,13168772368268573490,4922641044521037296,4890686214861451957,4463159452064677822,18383114596522855841,17672128094959170315,6043825362326475325,7295256711987019251,16081093395553407967,2318776253194039554,18038006608056016683,207065793366011949,207161374025488532,17344218902039613381,12877273846295507005,13059861343979796306,4466166612998059307,17488980760544148421,3169121625458447677,17738490557473570289,16109144912531219773,18398294280700294147,3100233499372628955,1590541559543697707,3321231960625322623,16096377380128289256,17734759792045416898,4465076997940568017,1602704121382644626,16772880547265510847,4464318605972673201,1959533716924637653,11682695472138375963,16258470815273723716,7004854401038676386,16101622360815119115,17343839037530136610,16576450722136213053,5000085549039182002,17671552313270219787,5959019948603064543,1006983755204201484,15505322195639109948,877126547564434143,12843692208817909939,8450238701380574763,8315387784513230677,17771449412037736279,4468101089011520045,16203425773770973919,16251671905707302469,5988410040770506225,12859783691255636959,17374397949288717073,1274883792294726669,5480301931718295775,4463544299016208607,8133405698473179782,5489309267174035878,2180218384257441563,9910485877974044971,12833958979019875039,2180276631165617185,8590109850929590453,16096065351371332451,17776321212710872512,17430089880207055885,13218310213575882301,16436843531632782833,12735163655918128625,16441347200023311970,5]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_7 : List (List Nat) := [[w6,w3,w159,w4,w0,w1],[w6,w3,w2,w4,w69,w0,w1],[w6,w3,w2,w4,w96,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_7 : LevelN true s30_T 7 s30_d_7_7 := levelStep_fast (nl := 678) (nx := s30_x_6) (decHints s30_P 91 [5623908375853937120,7774090667233260004,2513004658117043230,806886128251555789,4806101991470088371,16077029847015445172,8219651067241111330,6043581241623983713,2977785280345]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (((s30_d_7_0 ++ s30_d_7_1) ++ (s30_d_7_2 ++ s30_d_7_3)) ++ ((s30_d_7_4 ++ s30_d_7_5) ++ (s30_d_7_6 ++ s30_d_7_7)))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append (LevelN_append s30_l_7_0 s30_l_7_1) (LevelN_append s30_l_7_2 s30_l_7_3)) (LevelN_append (LevelN_append s30_l_7_4 s30_l_7_5) (LevelN_append s30_l_7_6 s30_l_7_7)))
def s30_x_7 := toC16 s30_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_7 : 250 = s30_d_7.length := by decide +kernel
def s30_d_8_0 : List (List Nat) := [[w3,w2,w4,w5,w0,w1],[w6,w34,w3,w2,w4,w0,w1],[w6,w3,w2,w40,w4,w0,w1],[w48,w6,w3,w2,w4,w0,w1],[w27,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w482,w0,w1],[w17,w6,w3,w2,w4,w0,w1],[w6,w66,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w20,w1],[w44,w6,w3,w2,w4,w0,w1],[w39,w6,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_0 : LevelN true s30_T 8 s30_d_8_0 := levelStep_fast (nl := 250) (nx := s30_x_7) (decHints s30_P 897 [15933272446030901775,17307299251131192309,2234347608962502435,2519013170922575825,2252913683488867135,17298151319892083187,3399749460632902000,9365327750102544883,4123062114577236728,1080897102647146808,8355113139736645122,4842323096980640563,16934136251392652083,171963627213947394,7148202112782164738,7019211774712788497,9408726135912734241,2435923079772442368,3459612250220994622,1320176954847171056,2468573633289810466,1805705891893735905,2459866517198639134,504878493904928848,2449962612685733895,2538025719741743152,144783699769164574,9795381979245457458,17883772068601901059,2893880635707121643,2462095865652586792,2460128822153388581,10235221809676823615,3399691250864108514,17996913667469418025,2162257915030772929,16311483873242981349,3611418381125819985,2455128454583943906,16222601522980201074,3482787780557797633,11899971139957947711,5740224229041184319,16127423202187025904,15364018390094188033,4030783170697764445,11678420239167856672,346497552027112098,1643626216051071871,153264844979574735,72469915464102206,1518559359363217265,4740022261784657681,2459283232753979713,121626885646067575,18154422490759889271,2172730708353349839,9408616037919814624,2864887626750526098,8205591685990590270,12462277303690474014,14950984420768752210,2197052322755704779,9770315584050896370,8320249074787260295,8584465034868023157,17383333951866107719,81082454708916464,1665812279014961446,6926103045103234767,2440876218286991200,352004810122337906,5927332989592871391,2459284607679471090,17573078895125537316,8926699808118399220,1663819342618165730,5760939697735138143,6199082770]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_1 : List (List Nat) := [[w6,w23,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w1,w143],[w53,w6,w3,w2,w4,w0,w1],[w75,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w18,w0,w1],[w186,w6,w3,w2,w4,w0,w1],[w6,w3,w55,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w46,w1],[w24,w6,w3,w2,w4,w0,w1],[w85,w6,w3,w2,w4,w0,w1],[w6,w3,w77,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_1 : LevelN true s30_T 8 s30_d_8_1 := levelStep_fast (nl := 250) (nx := s30_x_7) (decHints s30_P 913 [4468169559806853008,72126880182038591,18185306890039149569,2440768687980593693,9197788621688675837,2459020234551924508,2389769362887303920,154323200842340815,10323378101536161935,17550321160622772673,16145954283003659316,5468076463348653636,1165907982007796962,3593631856247039006,5278854774418185798,10323433437428009032,4992576496601454068,12906743816496893535,153917462911337588,1004440675782221858,2314358731192721273,4747431866282945056,13971321635366565360,10340872937118691614,1449578873578727463,9867990562586440162,2482084093607821791,1068443956611588626,310222387362677854,1958859937678378094,6088678885927289156,5186185291649405471,14776356076652040,4746680715706310227,17441103298946145784,40257526176014248,3906365686756478815,16120905230963487499,4746726871396740417,12976310835332062719,9481042103314105584,3595283326974530435,3689630302603785013,3882171400217038479,3843036497796261150,4051324178448901470,8583302608446175289,16082424153595130592,3316745957486507857,3698356365827461603,4483704923102655286,11897935718128180791,7477415701756376447,1166978773656133735,3531112900640452209,16100701201667133441,1157600418213297489,8607284008698734128,5974012939763868534,18280849600832558967,8607330924020052742,3617297839332865908,3833464466706411570,16077346414232986483,8499089425430113,135985407270585375,4450369099815919107,8060350919321990974,16696565618003803585,2314880346395011329,3849503898329380710,3593984954655372851,105560127028200192,8579386984252847622,3995596900770972080,6480907907060949875,4121321933418131663,5035197007232776504,3688504320285946628,17734598440681490144,14786271074214695731,945300600502051811,26917445444]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_2 : List (List Nat) := [[w6,w3,w2,w4,w0,w1,w21],[w144,w6,w3,w2,w4,w0,w1],[w10,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w483,w1],[w11,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w0,w1,w19],[w7,w6,w3,w2,w4,w0,w1],[w6,w3,w2,w4,w13,w0,w1],[w6,w3,w2,w4,w0,w1,w145],[w38,w6,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_2 : LevelN true s30_T 8 s30_d_8_2 := levelStep_fast (nl := 250) (nx := s30_x_7) (decHints s30_P 862 [17321110038277796320,4742059810927791900,9795338257151117385,3332769393415227075,4918566799886348767,3906363272335617858,8027222463069041475,16088340308212788803,5711812471951410801,4115789022612440903,2175293811209091128,3690474723239108405,4222254336459574,2181396091800511566,16126704575190551523,13374794244731931761,4924398803921969648,799421852666515636,17827329040136713295,14038784550053917,6944776905875770627,3499842529637223744,17320873903056927247,2158966616915723288,12340764867203560437,8019678704668106598,11476519819614844662,10918857343463973229,2816740875799224711,8589181556757702519,5645074614186829623,10481925237243769575,17430041859642328703,18339184492720343069,8013620203333214185,3123560800283336185,6310069978391342127,13013465554876046935,7017418606666440514,1689164690482429781,2184557077298505713,10309460508607696753,16096831979032536342,8266123256534488193,5273224664760802893,2270642210803829064,14969112830854241884,4910079124258823679,1653559544719205668,4847073091029714335,16086371148213621215,13401398949467082385,360166884856363919,11664078539029783007,11664099429752380914,16088256043484323317,17964746892063881377,16085441397845895709,17724854624878681505,10664440642218878258,17388150058989779215,17601069157537931212,2157347045192623538,7418706169297280934,17601386024692242287,3450304190115609117,16108847628573089556,3142984298036850865,1274921250087597848,12619587476041560332,17401204659095018997,6973482032257257447,17488433592639626739,7737711340300400212,3155326250630139718,13352939046170487541,8377903619734943602,1231241358924334126,16251124389001445863,7095265569513152117,7437544388240205598,13184102604224741863,10701824387681514615,2158423005701546468,12667251311847649195,2158443490213830216,16246592853517812987,16074014860424339810,7053788691978646944,4717258363027329457,3334483896075613726,4748832788351991199]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8_3 : List (List Nat) := [[w71,w6,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8_3 : LevelN true s30_T 8 s30_d_8_3 := levelStep_fast (nl := 250) (nx := s30_x_7) (decHints s30_P 74 [1668345581560891287,873125856744531767,9293144716661446519,1362178445573779729,7225496146228417601,4893154526720283111]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_d_8 : List (List Nat) := ((s30_d_8_0 ++ s30_d_8_1) ++ (s30_d_8_2 ++ s30_d_8_3))
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := (LevelN_append (LevelN_append s30_l_8_0 s30_l_8_1) (LevelN_append s30_l_8_2 s30_l_8_3))
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 33 = s30_d_8.length := rfl
def s30_d_9 : List (List Nat) := [[w6,w3,w2,w4,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_9 : LevelN true s30_T 9 s30_d_9 := levelStep_fast (nl := 33) (nx := s30_x_8) (decHints s30_P 45 [16077623040357234665,3450027592315264474,143921609404523504,17451204421219078431,2247846241812635443,69067977316966228,125289285941007]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 10 := lowSearch s30_B s30_l_9 (by decide +kernel)

def T_raw : Nat := 17581983130555436938
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [14, 4]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s30_T) (V := 12) (p0 := 1) (p1 := 33) (p2 := 49) (p3 := 59) (by decide +kernel) (by decide +kernel) s30_B (by change LowN true s30_R s30_T 10; exact s30_L) h hlt

end PEqualNP.Outside.V_meta_128704__k12

theorem PEqualNP.Outside.V_meta_128704__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17581983130555436938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17581983130555436938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128704__k12.upper, PEqualNP.Outside.V_meta_128704__k12.lower⟩
