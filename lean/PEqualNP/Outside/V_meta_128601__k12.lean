import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128601__k12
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 12297829382473034410
def w5 : Nat := 47851476196393130
def w6 : Nat := 18446687779573189836
def w7 : Nat := 71776119077928960
def w8 : Nat := 18432388630850633676
def w9 : Nat := 18422818335611355050
def w10 : Nat := 18446727516610621680
def w11 : Nat := 264913582878960
def w12 : Nat := 12297641735351828480
def w13 : Nat := 18446742978492890880
def w14 : Nat := 3689292520605548544
def w15 : Nat := 17361376567555522560
def w16 : Nat := 18229723555195321596
def w17 : Nat := 3472328296227680304
def w18 : Nat := 225176545447116
def w19 : Nat := 18374967589559402410
def w20 : Nat := 13889366167627297008
def w21 : Nat := 11574427654092267680
def w22 : Nat := 187647121205930
def w23 : Nat := 1085086035472220160
def w24 : Nat := 67555025218437360
def w25 : Nat := 12297818344407081120
def w26 : Nat := 17578658688232845552
def w27 : Nat := 2459565876494606882
def w28 : Nat := 18429010879589711808
def w29 : Nat := 14974412466062085324
def w30 : Nat := 71777149870080240
def w31 : Nat := 281251638476748
def w32 : Nat := 278159262022908
def w33 : Nat := 18374967735588290508
def w34 : Nat := 13889313184910721216
def w35 : Nat := 868082074056920076
def w36 : Nat := 14757170082422194176
def w37 : Nat := 13889326430589865164
def w38 : Nat := 3038287259199220266
def w39 : Nat := 17348130476094714048
def w40 : Nat := 17361654726817545468
def w41 : Nat := 14757448241684217084
def w42 : Nat := 18432107379212156928
def w43 : Nat := 18446743854666219468
def w44 : Nat := 14355223815585792
def w45 : Nat := 18442521884633399280
def w46 : Nat := 1085350949055099120
def w47 : Nat := 12297679264776069666
def w48 : Nat := 723401728380766730
def w49 : Nat := 17361640450346250240
def w50 : Nat := 18389322083230547712
def w51 : Nat := 18446462809186172976
def w52 : Nat := 47851433246720160
def w53 : Nat := 18229445395933298688
def w54 : Nat := 14771750482783227084
def w55 : Nat := 17216923606038006988
def w56 : Nat := 3689348595698578176
def w57 : Nat := 14757432788391882478
def w58 : Nat := 2459528347070365696
def w59 : Nat := 47850892080840738
def w60 : Nat := 18229670572478745804
def w61 : Nat := 17361429550272098352
def w62 : Nat := 17348130682253144304
def w63 : Nat := 37529424241186
def w64 : Nat := 57421771435671756
def w65 : Nat := 17362485906068730096
def w66 : Nat := 11822129413226538
def w67 : Nat := 13511005043687472
def w68 : Nat := 868346987639799036
def w69 : Nat := 15046791272130998512
def w70 : Nat := 12297791853048793224
def w71 : Nat := 18374967005443850018
def w72 : Nat := 3689517697150995660
def w73 : Nat := 18442520853841248000
def w74 : Nat := 17294087486712115440
def w75 : Nat := 9838301035402668714
def w76 : Nat := 6872211557990727680
def w77 : Nat := 71776995251257548
def w78 : Nat := 11574438692158220970
def w79 : Nat := 47850746051952640
def w80 : Nat := 18446515585744318512
def w81 : Nat := 3689345503322124336
def w82 : Nat := 5787390436101386480
def w83 : Nat := 17361464872083148880
def w84 : Nat := 18446740762289765628
def w85 : Nat := 18378908608601456640
def w86 : Nat := 1030792151280
def w87 : Nat := 9838263505978427528
def w88 : Nat := 14757430580778691820
def w89 : Nat := 71776325236359216
def w90 : Nat := 18379188984066604800
def w91 : Nat := 18432951804142485504
def w92 : Nat := 18446463633819894000
def w93 : Nat := 52982716575792
def w94 : Nat := 732409065076558378
def w95 : Nat := 4557361348983324672
def w96 : Nat := 18422801799987261600
def w97 : Nat := 18446475848706886668
def w98 : Nat := 17361652519204354810
def w99 : Nat := 1084258154755919628
def w100 : Nat := 176609055252640
def w101 : Nat := 17578393774649966592
def w102 : Nat := 67553994426286080
def w103 : Nat := 17365863605790044400
def w104 : Nat := 17361588498421825728
def w105 : Nat := 3472275313511104512
def w106 : Nat := 15046755950319947984
def w107 : Nat := 18378344610675883788
def w108 : Nat := 18445899635894321148
def w109 : Nat := 18432387754677305088
def w110 : Nat := 18446744009285042160
def w111 : Nat := 18442240478376099840
def w112 : Nat := 18374950366740541440
def w113 : Nat := 14699974363705298124
def w114 : Nat := 2314885530818453536
def w115 : Nat := 17506319619201364208
def w116 : Nat := 723578337436019370
def w117 : Nat := 17072280789786094828
def w118 : Nat := 11574251045037015040
def w119 : Nat := 18446639212082995360
def w120 : Nat := 18085032171453214960
def w121 : Nat := 4222124651642880
def w122 : Nat := 1085102528146640640
def w123 : Nat := 1085099281151364108
def w124 : Nat := 18374967546609729440
def w125 : Nat := 17732923536900096
def w126 : Nat := 4551519824092217130
def w127 : Nat := 4557414331699900464
def w128 : Nat := 18446743803126611904
def w129 : Nat := 14355429974016048
def w130 : Nat := 18433233055780962252
def w131 : Nat := 18422818292661682080
def w132 : Nat := 4919281870686178508
def w133 : Nat := 12297652773417781770
def w134 : Nat := 18386788988828188458
def w135 : Nat := 18440833009002938346
def w136 : Nat := 18433176980687932620
def w137 : Nat := 12297641881380716578
def w138 : Nat := 6148909172203540560
def w139 : Nat := 8608349214746279936
def w140 : Nat := 12153149036796881064
def w141 : Nat := 17723071912712929280
def w142 : Nat := 16131837570565786828
def w143 : Nat := 723390690314813440
def w144 : Nat := 14974187289516638208
def w145 : Nat := 18374967890207113200
def w146 : Nat := 70932776479359228
def w147 : Nat := 11719107999768421026
def w148 : Nat := 11038065953290
def w149 : Nat := 18389041707765399552
def w150 : Nat := 17506321826814554866
def w151 : Nat := 9982943851654580874
def w152 : Nat := 47850883490906144
def w153 : Nat := 9259665749612490992
def w154 : Nat := 18226345855474007292
def w155 : Nat := 14758239683897969868
def w156 : Nat := 14754017559246326988
def w157 : Nat := 17361650311591164152
def w158 : Nat := 11577242403860029600
def w159 : Nat := 54308109123907824
def w160 : Nat := 12297829339523361440
def w161 : Nat := 18229710309516177648
def w162 : Nat := 18446674533894045888
def w163 : Nat := 57420895262343168
def w164 : Nat := 14770906264011328764
def w165 : Nat := 14757394382794312704
def w166 : Nat := 876173328588
def w167 : Nat := 2459715994191571626
def w168 : Nat := 150117696964744
def w169 : Nat := 14757245141270676548
def w170 : Nat := 12297827174859843752
def w171 : Nat := 217017207094444032
def w172 : Nat := 17216961135462248174
def w173 : Nat := 17348130613533667552
def w174 : Nat := 18216212687590587628
def w175 : Nat := 11574511543393512684
def w176 : Nat := 6872299862518354000
def w177 : Nat := 71776943711649984
def w178 : Nat := 13907046108447621312
def w179 : Nat := 18374967941746720764
def w180 : Nat := 71776170617536524
def w181 : Nat := 18422593451123684130
def w182 : Nat := 3526371491768709168
def w183 : Nat := 18392699782951862016
def w184 : Nat := 4557430618215890688
def w185 : Nat := 1082331758844
def w186 : Nat := 18445898553562562304
def w187 : Nat := 18229722472863562752
def w188 : Nat := 18446743030032498444
def w189 : Nat := 18443365278771576576
def w190 : Nat := 17578660955975578368
def w191 : Nat := 18433232179607633664
def w192 : Nat := 18446727310452191424
def w193 : Nat := 18445899429735890892
def w194 : Nat := 1084522862180368332
def w195 : Nat := 18432372086636605632
def w196 : Nat := 17348147020308742092
def w197 : Nat := 225382703877372
def w198 : Nat := 3689292726763978800
def w199 : Nat := 14757395465126071548
def w200 : Nat := 57421977594102012
def w201 : Nat := 17361641532678009084
def w202 : Nat := 17361640656504680496
def w203 : Nat := 18229723349036891340
def w204 : Nat := 14178682706715790540
def w205 : Nat := 17361500193894199408
def w206 : Nat := 14757253971723439180
def w207 : Nat := 18432388776879521774
def w208 : Nat := 3674993517911880482
def w209 : Nat := 17294087143114731680
def w210 : Nat := 67554338023669840
def w211 : Nat := 2497846473336168994
def w212 : Nat := 18374967039803588394
def w213 : Nat := 12297641872790781984
def w214 : Nat := 17361601744100969676
def w215 : Nat := 13889154236760993840
def w216 : Nat := 18422817751495802658
def w217 : Nat := 17294087280553685184
def w218 : Nat := 67554200584716336
def w219 : Nat := 17940362863843014904
def w220 : Nat := 8102099357864587376
def w221 : Nat := 17868014964358770928
def w222 : Nat := 18446500132451983906
def w223 : Nat := 15986934255957377024
def w224 : Nat := 2459563668881416224
def w225 : Nat := 2314887738431644194
def w226 : Nat := 9259626012575059148
def w227 : Nat := 14902075604643794638
def w228 : Nat := 14902073397030603980
def w229 : Nat := 18374966902364634890
def w230 : Nat := 9838113388281462784
def w231 : Nat := 70369774986199280
def w232 : Nat := 3038240899322216448
def w233 : Nat := 46359877003818
def w234 : Nat := 71777201409687804
def w235 : Nat := 18388477864458649392
def w236 : Nat := 12297677057162879008
def w237 : Nat := 17365019232399323388
def w238 : Nat := 17307597460963651632
def w239 : Nat := 18443349816889307376
def w240 : Nat := 3472540227093983472
def w241 : Nat := 3688504376926679856
def w242 : Nat := 11574436484545030312
def w243 : Nat := 11719105792155230368
def w244 : Nat := 17216958927849057516
def w245 : Nat := 144680345676153346
def w246 : Nat := 4551503288468123680
def w247 : Nat := 18386772453204095008
def w248 : Nat := 18440816473378844896
def w249 : Nat := 9259595105990389936
def w250 : Nat := 2315110707363900652
def w251 : Nat := 71777012431126736
def w252 : Nat := 2459753523615812812
def w253 : Nat := 47851330167505032
def w254 : Nat := 18374967873027244012
def w255 : Nat := 6655472510158306556
def w256 : Nat := 6872476471573606640
def w257 : Nat := 723655603897692400
def w258 : Nat := 18422590143998865440
def w259 : Nat := 3722844263963833122
def w260 : Nat := 17341937889166684320
def w261 : Nat := 7378810217756544204
def w262 : Nat := 6510781126416199920
def w263 : Nat := 14757282670694917734
def w264 : Nat := 17361475910149102170
def w265 : Nat := 18429011059978338282
def w266 : Nat := 4539697875067617066
def w267 : Nat := 18226345838294138104
def w268 : Nat := 3526371766646616176
def w269 : Nat := 1084258163345854222
def w270 : Nat := 9847833655188818056
def w271 : Nat := 768437724664957450
def w272 : Nat := 922125544475855948
def w273 : Nat := 18374967580969467816
def w274 : Nat := 18374967555199664034
def w275 : Nat := 18410996386586754986
def w276 : Nat := 4557427577379044412
def w277 : Nat := 18162169560769035516
def w278 : Nat := 1085364194734243068
def w279 : Nat := 3472500490056551628
def w280 : Nat := 18422817742905868064
def w281 : Nat := 1085139018188795952
def w282 : Nat := 23925441745453072
def w283 : Nat := 14580400361032908
def w284 : Nat := 1097769159799607100
def w285 : Nat := 732398035600539682
def w286 : Nat := 14636475454062540
def w287 : Nat := 54097002891325680
def w288 : Nat := 17578671933911989500
def w289 : Nat := 1085152263867939900
def w290 : Nat := 768437862103910954
def w291 : Nat := 14106383374721741040
def w292 : Nat := 4487038234521840
def w293 : Nat := 18379173522184335600
def w294 : Nat := 3689349471871906764
def w295 : Nat := 1085103558938791920
def w296 : Nat := 14714329587520883916
def w297 : Nat := 17298309611363758320
def w298 : Nat := 17940089119807373312
def w299 : Nat := 273744035641592
def w300 : Nat := 8608424273594762308
def w301 : Nat := 17940239237504338056
def w302 : Nat := 9838387132317104376
def w303 : Nat := 18446497924838793248
def w304 : Nat := 16131612394020339712
def w305 : Nat := 17506054705618485248
def w306 : Nat := 267121196069618
def w307 : Nat := 18446464810640933378
def w308 : Nat := 18301784464964780032
def w309 : Nat := 18446692194799571152
def w310 : Nat := 3399936244479623168
def w311 : Nat := 144715667487203874
def w312 : Nat := 2459530554683556354
def w313 : Nat := 17072020291429597184
def w314 : Nat := 18446723101384240364
def w315 : Nat := 260498356497644
def w316 : Nat := 1374442311598145536
def w317 : Nat := 17072245467975044300
def w318 : Nat := 3689327842416599072
def w319 : Nat := 17072196900484849824
def w320 : Nat := 6872295447291972684
def w321 : Nat := 12948869965690413216
def w322 : Nat := 3689294728218739202
def w323 : Nat := 18302009641510227148
def w324 : Nat := 17651011002943470844
def w325 : Nat := 12731729132257292336
def w326 : Nat := 18394108034009071564
def w327 : Nat := 15914873346187918588
def w328 : Nat := 16927554084232937664
def w329 : Nat := 12152963597288865792
def w330 : Nat := 6076759957906455804
def w331 : Nat := 12587011257156897804
def w332 : Nat := 11718929183099977728
def w333 : Nat := 18374967443530514312
def w334 : Nat := 18229688233384271068
def w335 : Nat := 14699974071647521928
def w336 : Nat := 57421187320119364
def w337 : Nat := 18442521927583072250
def w338 : Nat := 1080880446444670730
def w339 : Nat := 13889359544787725034
def w340 : Nat := 185439508015272
def w341 : Nat := 18229538115687306324
def w342 : Nat := 868260890725363374
def w343 : Nat := 178816668443298
def w344 : Nat := 12297783022596030592
def w345 : Nat := 9259588483150817962
def w346 : Nat := 4340410370284600380
def w347 : Nat := 4557374594662468620
def w348 : Nat := 18446648042535757992
def w349 : Nat := 6293499005738876928
def w350 : Nat := 18229458641612442636
def w351 : Nat := 18445618178097414144
def w352 : Nat := 281457796907004
def w353 : Nat := 70931694147600384
def w354 : Nat := 144865785184168618
def w355 : Nat := 12297643942965019138
def w356 : Nat := 12153151244410071722
def w357 : Nat := 18158791861047721212
def w358 : Nat := 68398419356614656
def w359 : Nat := 12297650565804591112
def w360 : Nat := 578900199373056682
def w361 : Nat := 936480493413534732
def w362 : Nat := 2315037856128608938
def w363 : Nat := 1098596834357477376
def w364 : Nat := 18446479147241770764
def w365 : Nat := 17362220992485851136
def w366 : Nat := 18432388837009063932
def w367 : Nat := 18432123923426184972
def w368 : Nat := 17364754267276836864
def w369 : Nat := 264965122486524
def w370 : Nat := 18389266008137518080
def w371 : Nat := 17364755143450165452
def w372 : Nat := 57685860384829692
def w373 : Nat := 12153140206344118432
def w374 : Nat := 14757434996005073136
def w375 : Nat := 11574429861705458338
def w376 : Nat := 11574286366848065568
def w377 : Nat := 12249978490392193672
def w378 : Nat := 18422818627669131246
def w379 : Nat := 18445843354642861260
def w380 : Nat := 14757451540219101180
def w381 : Nat := 14770680881307451392
def w382 : Nat := 14770906057852898508
def w383 : Nat := 12297642422546596000
def w384 : Nat := 12153113714985830536
def w385 : Nat := 70932570320928972
def w386 : Nat := 23925716623360080
def w387 : Nat := 9838298827789478056
def w388 : Nat := 17072282997399285486
def w389 : Nat := 12297828798357482018
def w390 : Nat := 18216212756310064380
def w391 : Nat := 18446612720724707464
def w392 : Nat := 5497853135693827148
def w393 : Nat := 18446473641093696010
def w394 : Nat := 18446463479201071308
def w395 : Nat := 281406257299440
def w396 : Nat := 868294004923223244
def w397 : Nat := 14757183328101338124
def w398 : Nat := 18446744069414584320

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s0_d_2 : List (List Nat) := [[w87,w172,w2],[w4,w1,w150],[w151,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w87,w4,w1,w2],[w4,w1,w172,w2],[w48,w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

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
def s1_d_2 : List (List Nat) := [[w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 776882790012029640
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,64,128,512,2048]
def s2_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_3 : List (List Nat) := [[w64,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 1) (nx := s2_x_3) (decHints s2_P 4 [12816]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3092894237917457132
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,64,128,512,2048,8192]
def s3_QM : List Nat := [1,2,16,256,1024,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [36832]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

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
def s4_d_2 : List (List Nat) := [[w4,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 571402921639282670
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,256,512,1024]
def s5_QM : List Nat := [1,16,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [36832]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 777445748555516618
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,512,2048]
def s6_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 215613122155512574
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64,128,512]
def s7_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w4,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12100039567146220
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (47851476196393130,5,[1,2,4],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (1085102592571150095,4,[1,0,4,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(47851476196393130,5,[1,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(67555025218437360,3,[0,1,4],false),(723401728380766730,3,[1,4,3],false),(71777214294589695,6,[0,1,2,4],false),(3472328296227680304,3,[0,3,4],false),(4222189076152335,3,[0,1,4],false),(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,4,[1,0,4,3],false),(17361641481138401520,4,[0,1,3,4],false),(2459565876494606882,3,[2,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_10
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(2,0,2)]),(2,[]),(0,[]),(0,[(3,0,1),(1,3,2)]),(3,[]),(4,[]),(1,[(2,1,3)]),(5,[]),(6,[]),(0,[(2,0,2)]),(1,[]),(7,[]),(8,[]),(9,[]),(7,[(3,1,3),(1,4,0)]),(7,[(1,0,3)]),(0,[(1,0,2)]),(10,[]),(0,[(3,1,2),(1,3,0)]),(7,[(1,1,3)]),(4,[(2,1,3)]),(4,[(1,1,3)]),(7,[(3,0,3),(1,4,1)]),(4,[(3,1,3)]),(4,[(0,1,3)]),(0,[(1,0,1)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(0,0,2)]),(0,[(2,0,2),(1,3,1)]),(7,[(1,0,1)]),(7,[(3,0,3)]),(0,[(3,0,2)]),(7,[(3,1,3)]),(0,[(3,1,2)]),(0,[(3,0,1)]),(0,[(2,1,2)]),(0,[(2,0,1)]),(0,[(2,0,2),(3,3,1)]),(0,[(3,0,2),(1,3,1)]),(0,[(3,0,2),(3,3,1)]),(0,[(3,1,2),(3,3,0)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,19,21],[0,1,4,8,9,16,18,20,22,23,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152]
def s8_QM : List Nat := [1,2,16,256,512,65536,262144,1048576,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 43 43 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[11,14,13,6,12,2,3,8,5,9,18,7,22,1,16,24],[32,17,21,20,10,0,31,25,26,34,33,15,29,286,35,52],[81,47,48,23,127,37,49,51,54,58,60,90,132,57,95,124],[182,200,201,208,28,298,299,550,43,45,46,50,59,64,82,86],[87,106,109,122,135,144,151,176,216,291,358,379,38,66,74,75],[84,93,94,98,104,105,111,115,117,119,121,134,136,140,148,149],[150,154,169,170,179,181,183,192,202,204,205,207,221,234,237,272],[276,320,357,359,376,44,63,65,67,68,71,72,76,103,107,108],[113,114,120,123,126,130,141,143,147,152,27,155,157,158,163,166],[168,172,178,180,184,187,189,190,191,195,196,197,198,199,203,206],[209,211,212,219,222,227,228,232,233,238,240,251,252,253,254,264],[265,266,267,268,273,281,282,287,288,290,293,294,297,301,302,303],[304,307,313,325,326,327,328,329,330,338,347,349,350,353,363,366],[367,374,380,382,609,646,694,861,53,56,61,62,78,83,88,89],[91,96,99,100,102,110,112,116,118,125,128,142,145,146,153,159],[160,161,165,171,173,174,175,177,185,188,193,194,210,214,217,220],[223,224,225,229,230,231,235,241,243,244,246]]
def s8_d_3 : List (List Nat) := [[w1,w96,w28,w0],[w246,w1,w3,w0],[w5,w68,w8,w0],[w152,w1,w2,w51],[w31,w5,w1,w26],[w52,w1,w39,w0],[w31,w52,w1,w2],[w31,w5,w29,w2],[w31,w5,w1,w65],[w52,w1,w49,w0],[w79,w1,w173,w0],[w79,w2,w174,w0],[w1,w3,w247,w0],[w1,w28,w248,w0],[w59,w1,w2,w51],[w52,w1,w2,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 16 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w153,w4,w3,w0,w6],[w249,w4,w3,w0,w6],[w250,w4,w2,w3,w0],[w251,w4,w1,w2,w0],[w25,w1,w106,w3,w0],[w4,w69,w55,w3,w0],[w4,w69,w3,w0,w6],[w18,w4,w69,w3,w0],[w252,w4,w2,w3,w0],[w70,w1,w2,w71,w0],[w253,w1,w2,w71,w0],[w12,w1,w2,w71,w0],[w4,w1,w2,w254,w0],[w255,w4,w1,w3,w0],[w256,w4,w1,w3,w0],[w12,w88,w2,w3,w0],[w12,w1,w2,w124,w0],[w32,w21,w12,w1,w3],[w17,w175,w4,w3,w0],[w176,w25,w1,w3,w0],[w257,w4,w1,w3,w0],[w2,w9,w28,w0,w6],[w1,w9,w28,w0,w10],[w125,w1,w2,w9,w0],[w126,w2,w3,w0,w6],[w126,w1,w3,w0,w10],[w7,w126,w1,w2,w0],[w177,w1,w2,w9,w0],[w127,w1,w3,w9,w0],[w34,w1,w3,w96,w0],[w178,w1,w2,w9,w0],[w68,w1,w3,w9,w0],[w7,w1,w2,w53,w9],[w1,w2,w179,w9,w0],[w32,w7,w1,w2,w9],[w180,w1,w2,w9,w0],[w89,w1,w2,w9,w0],[w1,w2,w3,w258,w0],[w72,w2,w3,w9,w0],[w20,w3,w9,w0,w6],[w7,w1,w40,w9,w0],[w7,w1,w61,w9,w0],[w7,w1,w2,w181,w0],[w18,w20,w3,w9,w0],[w7,w1,w26,w9,w0],[w7,w20,w1,w9,w0],[w46,w1,w3,w9,w0],[w1,w15,w3,w96,w0],[w7,w1,w2,w96,w0],[w52,w1,w2,w96,w0],[w11,w37,w3,w9,w0],[w7,w29,w2,w9,w0],[w7,w37,w2,w9,w0],[w7,w1,w65,w9,w0],[w7,w1,w62,w9,w0],[w7,w1,w154,w9,w0],[w7,w182,w1,w9,w0],[w7,w259,w1,w2,w0],[w7,w1,w260,w2,w0],[w7,w155,w2,w9,w0],[w7,w156,w2,w9,w0],[w66,w2,w3,w0,w6],[w66,w1,w3,w0,w10],[w66,w1,w2,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 6 [773000507218870237]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w5,w2,w28,w0,w6],[w5,w1,w28,w0,w10],[w5,w1,w2,w0,w128],[w5,w1,w2,w183,w0],[w5,w127,w1,w3,w0],[w5,w184,w1,w2,w0],[w5,w1,w39,w16,w0],[w5,w39,w16,w8,w0],[w5,w15,w16,w8,w0],[w32,w5,w2,w8,w0],[w32,w5,w24,w1,w0],[w5,w68,w1,w3,w0],[w5,w1,w16,w73,w0],[w185,w5,w1,w2,w0],[w5,w1,w2,w186,w0],[w5,w1,w2,w53,w13],[w32,w5,w1,w2,w13],[w5,w1,w49,w16,w0],[w5,w1,w2,w187,w0],[w11,w5,w1,w107,w0],[w5,w1,w2,w0,w188],[w5,w2,w8,w0,w97],[w5,w1,w2,w189,w0],[w11,w5,w35,w8,w0],[w5,w1,w2,w190,w0],[w5,w1,w2,w0,w51],[w5,w1,w2,w51],[w67,w5,w2,w0,w6],[w18,w67,w5,w2,w0],[w152,w1,w2,w3,w0],[w5,w24,w1,w0,w80],[w5,w89,w1,w2,w0],[w5,w1,w2,w191,w0],[w5,w24,w17,w0,w6],[w18,w5,w24,w17,w0],[w5,w17,w1,w90,w0],[w31,w5,w1,w2,w6],[w5,w39,w2,w0,w6],[w5,w2,w42,w8,w6],[w31,w5,w2,w8,w6],[w5,w40,w8,w0],[w18,w5,w39,w2,w0],[w5,w1,w26,w8,w0],[w5,w20,w1,w8,w0],[w31,w5,w14,w1,w2],[w5,w1,w39,w108,w0],[w5,w1,w2,w0,w192],[w5,w1,w39,w0,w10],[w5,w1,w2,w8,w51],[w5,w1,w2,w8,w91],[w5,w2,w60,w8,w0],[w5,w1,w2,w193,w0],[w5,w194,w1,w2,w0],[w52,w1,w2,w8,w0],[w31,w5,w1,w2,w10],[w5,w1,w2,w195,w0],[w129,w5,w1,w2,w0],[w5,w41,w2,w8,w0],[w5,w29,w2,w8,w0],[w5,w1,w2,w130,w0],[w5,w1,w196,w2,w0],[w31,w5,w23,w1,w2],[w31,w5,w1,w2,w43],[w5,w56,w2,w0,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 27 [63047572433268011,8973359339517871700,4310150948833468]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_2 : List (List Nat) := [[w31,w44,w5,w1,w2],[w31,w59,w1,w2,w0],[w5,w1,w65,w8,w0],[w5,w1,w62,w8,w0],[w5,w2,w109,w0,w6],[w5,w72,w2,w3,w0],[w5,w36,w1,w2,w92],[w5,w20,w3,w0,w6],[w5,w2,w50,w0,w6],[w5,w56,w2,w0,w6],[w59,w24,w1,w2,w0],[w59,w1,w2,w0,w13],[w5,w1,w40,w0,w13],[w5,w1,w61,w0,w13],[w18,w5,w20,w3,w0],[w18,w5,w2,w50,w0],[w18,w5,w1,w2,w92],[w18,w5,w56,w2,w0],[w5,w1,w26,w50,w0],[w5,w1,w26,w0,w13],[w5,w20,w1,w50,w0],[w5,w20,w1,w0,w13],[w197,w5,w1,w2,w0],[w5,w198,w1,w2,w0],[w5,w1,w199,w2,w0],[w5,w24,w81,w1,w0],[w5,w24,w1,w41,w0],[w5,w1,w73,w0,w10],[w5,w46,w1,w3,w0],[w52,w1,w2,w131,w0],[w52,w1,w2,w0,w13],[w5,w1,w49,w0,w10],[w5,w200,w1,w2,w0],[w11,w5,w37,w3,w0],[w11,w5,w1,w90,w0],[w5,w29,w2,w130,w0],[w5,w29,w2,w0,w13],[w5,w37,w2,w0,w13],[w5,w1,w201,w0,w13],[w5,w1,w202,w0,w13],[w5,w1,w49,w0,w110],[w5,w1,w2,w203,w0],[w261,w4,w2,w3,w0],[w38,w55,w2,w3,w0],[w4,w55,w2,w28,w0],[w4,w20,w55,w3,w0],[w132,w4,w69,w3,w0],[w262,w4,w1,w3,w0],[w82,w4,w204,w3,w0],[w82,w4,w37,w3,w0],[w47,w57,w2,w3,w0],[w47,w1,w2,w19,w0],[w4,w57,w157,w3,w0],[w4,w1,w157,w19,w0],[w4,w1,w205,w19,w0],[w4,w263,w2,w3,w0],[w4,w57,w40,w3,w0],[w70,w1,w2,w19,w0],[w133,w1,w2,w19,w0],[w4,w88,w98,w3,w0],[w4,w88,w2,w19,w0],[w4,w206,w2,w19,w0],[w4,w1,w264,w3,w0],[w25,w1,w83,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_2 : LevelN true s8_T 4 s8_d_4_2 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 10 [68896269276071628,76]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_3 : List (List Nat) := [[w25,w1,w2,w19,w0],[w79,w1,w2,w207,w0],[w79,w208,w1,w2,w0],[w79,w1,w209,w2,w0],[w79,w210,w1,w2,w0],[w38,w1,w2,w19,w0],[w4,w1,w2,w265,w0],[w266,w4,w1,w2,w0],[w4,w1,w2,w53,w19],[w32,w4,w1,w2,w19],[w211,w1,w2,w19,w0],[w4,w1,w267,w19,w0],[w268,w4,w1,w19,w0],[w4,w1,w173,w19,w0],[w269,w4,w1,w19,w0],[w270,w1,w2,w19,w0],[w4,w1,w40,w19,w0],[w4,w1,w61,w19,w0],[w4,w1,w26,w19,w0],[w4,w20,w1,w19,w0],[w271,w1,w2,w19,w0],[w4,w2,w174,w19,w0],[w272,w4,w2,w19,w0],[w158,w1,w2,w19,w0],[w4,w29,w2,w19,w0],[w4,w37,w2,w19,w0],[w4,w1,w2,w212,w0],[w4,w1,w2,w273,w0],[w4,w1,w2,w274,w0],[w2,w3,w134,w0,w6],[w1,w3,w134,w0,w10],[w7,w1,w2,w134,w0],[w38,w1,w2,w212,w0],[w38,w3,w0,w6,w10],[w11,w38,w3,w0,w6],[w38,w3,w0,w6,w84],[w93,w38,w3,w0,w6],[w38,w54,w2,w3,w0],[w4,w54,w2,w28,w0],[w2,w28,w135,w0,w6],[w1,w28,w135,w0,w10],[w125,w1,w2,w135,w0],[w66,w2,w28,w0,w6],[w66,w1,w28,w0,w10],[w66,w1,w2,w0,w128],[w32,w4,w2,w28,w0],[w4,w28,w0,w6,w10],[w11,w4,w28,w0,w6],[w4,w28,w0,w6,w84],[w93,w4,w28,w0,w6],[w4,w1,w2,w275,w0],[w4,w20,w3,w0,w6],[w127,w4,w3,w0,w6],[w276,w4,w3,w0,w6],[w94,w1,w16,w3,w0],[w32,w4,w8,w45,w0],[w4,w16,w8,w111,w0],[w94,w16,w3,w8,w0],[w68,w4,w3,w8,w0],[w4,w16,w8,w73,w0],[w32,w7,w4,w2,w8],[w4,w1,w277,w3,w0],[w32,w24,w7,w4,w1],[w278,w4,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_3 : LevelN true s8_T 4 s8_d_4_3 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 17 [8290561548651097503,3101696702317303563,237]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_4 : List (List Nat) := [[w213,w1,w2,w3,w0],[w213,w1,w2,w3,w51],[w89,w4,w1,w2,w51],[w18,w4,w2,w3,w91],[w4,w2,w3,w91,w136],[w279,w4,w2,w3,w0],[w1,w2,w3,w280,w0],[w4,w1,w3,w85,w80],[w281,w4,w1,w3,w0],[w152,w89,w1,w2,w0],[w282,w89,w1,w2,w0],[w17,w4,w214,w3,w0],[w18,w17,w4,w3,w85],[w94,w2,w3,w0,w6],[w283,w4,w2,w3,w0],[w4,w62,w3,w0,w6],[w7,w4,w40,w8,w0],[w18,w94,w2,w3,w0],[w18,w4,w62,w3,w0],[w4,w1,w26,w3,w42],[w31,w4,w1,w26,w3],[w4,w41,w8,w45,w0],[w284,w4,w1,w3,w0],[w94,w1,w3,w0,w10],[w25,w1,w39,w3,w0],[w30,w4,w1,w39,w0],[w99,w4,w1,w3,w51],[w25,w1,w2,w3,w42],[w31,w25,w1,w2,w3],[w30,w4,w1,w2,w42],[w31,w30,w4,w1,w2],[w31,w4,w29,w2,w3],[w285,w1,w2,w3,w0],[w7,w4,w154,w8,w0],[w286,w4,w1,w2,w3],[w4,w1,w65,w3,w42],[w31,w4,w1,w65,w3],[w137,w1,w2,w33,w0],[w4,w54,w62,w3,w0],[w159,w4,w3,w0,w6],[w287,w4,w3,w0,w6],[w4,w215,w3,w0,w6],[w72,w4,w288,w3,w0],[w72,w4,w215,w3,w0],[w289,w4,w1,w3,w0],[w7,w1,w2,w216,w0],[w47,w1,w2,w71,w0],[w4,w1,w2,w33,w85],[w56,w4,w2,w33,w0],[w59,w1,w217,w2,w0],[w59,w218,w1,w2,w0],[w59,w1,w2,w0,w43],[w290,w1,w2,w33,w0],[w4,w1,w2,w33,w51],[w4,w41,w2,w33,w0],[w72,w4,w26,w3,w0],[w72,w4,w20,w3,w0],[w18,w4,w2,w3,w136],[w4,w291,w1,w3,w0],[w4,w20,w29,w3,w0],[w4,w20,w54,w3,w0],[w25,w20,w1,w3,w0],[w30,w4,w20,w1,w0],[w292,w4,w1,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_4 : LevelN true s8_T 4 s8_d_4_4 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 12 [1133988449039945469,12127419584]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_5 : List (List Nat) := [[w4,w1,w3,w293,w0],[w46,w4,w1,w3,w0],[w46,w25,w1,w3,w0],[w25,w1,w15,w112,w0],[w46,w138,w1,w3,w0],[w46,w4,w1,w112,w0],[w30,w46,w4,w1,w0],[w7,w1,w2,w131,w0],[w25,w88,w2,w3,w0],[w25,w1,w2,w124,w0],[w25,w1,w49,w3,w0],[w30,w4,w1,w49,w0],[w129,w52,w1,w2,w0],[w86,w52,w1,w2,w0],[w30,w4,w1,w2,w51],[w46,w4,w29,w3,w0],[w46,w4,w37,w3,w0],[w4,w29,w2,w3,w91],[w4,w37,w74,w3,w0],[w294,w4,w2,w3,w0],[w160,w1,w49,w3,w0],[w295,w4,w1,w3,w0],[w4,w296,w2,w3,w0],[w4,w113,w62,w3,w0],[w4,w1,w297,w3,w0],[w4,w156,w74,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4_5 : LevelN true s8_T 4 s8_d_4_5 := levelStep_fast (nl := 16) (nx := s8_x_3) (decHints s8_P 7 [21651913359248460]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := ((s8_d_4_0 ++ (s8_d_4_1 ++ s8_d_4_2)) ++ (s8_d_4_3 ++ (s8_d_4_4 ++ s8_d_4_5)))
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append (LevelN_append s8_l_4_0 (LevelN_append s8_l_4_1 s8_l_4_2)) (LevelN_append s8_l_4_3 (LevelN_append s8_l_4_4 s8_l_4_5)))
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 346 = s8_d_4.length := by decide +kernel
def s8_d_5_0 : List (List Nat) := [[w4,w1,w15,w219,w3,w0],[w4,w1,w2,w298,w3,w0],[w299,w4,w1,w2,w3,w0],[w220,w4,w2,w3,w0,w6],[w139,w4,w2,w3,w0,w6],[w139,w4,w1,w221,w3,w0],[w4,w1,w221,w3,w0],[w139,w153,w4,w1,w3,w0],[w153,w4,w1,w3,w0],[w300,w4,w2,w3,w0,w6],[w4,w1,w2,w301,w3,w0],[w87,w4,w2,w60,w3,w0],[w302,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w303],[w4,w1,w304,w2,w3,w0],[w114,w12,w1,w2,w3,w0],[w114,w4,w2,w3,w0,w6],[w18,w114,w4,w2,w3,w0],[w11,w4,w1,w150,w3,w0],[w4,w1,w2,w305,w3,w0],[w306,w4,w1,w2,w3,w0],[w27,w140,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w307],[w4,w1,w2,w308,w3,w0],[w12,w1,w106,w2,w3,w0],[w4,w106,w2,w3,w0,w6],[w4,w1,w2,w3,w0,w309],[w310,w4,w1,w2,w3,w0],[w4,w1,w106,w3,w0,w10],[w27,w75,w1,w2,w3,w0],[w27,w4,w1,w115,w3,w0],[w27,w4,w1,w69,w3,w0],[w58,w75,w1,w2,w3,w0],[w58,w4,w55,w2,w3,w0],[w58,w4,w1,w115,w3,w0],[w4,w1,w115,w3,w0],[w58,w4,w1,w69,w3,w0],[w4,w1,w69,w3,w0],[w58,w4,w2,w3,w0,w6],[w18,w58,w4,w2,w3,w0],[w12,w1,w2,w3,w0,w222],[w27,w70,w1,w2,w3,w0],[w27,w4,w1,w2,w71,w0],[w63,w70,w1,w2,w3,w0],[w63,w4,w57,w2,w3,w0],[w63,w4,w1,w2,w71,w0],[w4,w1,w2,w71,w0],[w63,w12,w1,w2,w3,w0],[w4,w223,w2,w3,w0,w6],[w27,w1,w2,w141,w3,w0],[w48,w27,w2,w3,w0,w6],[w11,w48,w27,w1,w3,w0],[w12,w47,w1,w2,w3,w0],[w27,w12,w55,w2,w3,w0],[w27,w132,w12,w2,w3,w0],[w27,w12,w2,w3,w0,w6],[w18,w27,w12,w2,w3,w0],[w27,w70,w2,w3,w0,w6],[w27,w4,w1,w26,w3,w0],[w27,w4,w20,w1,w3,w0],[w311,w4,w1,w2,w3,w0],[w116,w27,w1,w2,w3,w0],[w27,w4,w2,w60,w3,w0],[w224,w4,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_0 : LevelN true s8_T 5 s8_d_5_0 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 77 [15083981730405535755,8126510502883727501,14348746812704288012,13589638011850343494,14142340836772003855,13865418706495163460,352099842133197]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1 : List (List Nat) := [[w27,w25,w1,w2,w3,w0],[w30,w27,w4,w1,w2,w0],[w312,w4,w1,w2,w3,w0],[w27,w133,w1,w2,w3,w0],[w225,w4,w1,w2,w3,w0],[w27,w4,w29,w2,w3,w0],[w12,w1,w117,w2,w3,w0],[w4,w36,w117,w2,w3,w0],[w14,w4,w117,w2,w3,w0],[w4,w1,w313,w2,w3,w0],[w4,w1,w2,w3,w0,w314],[w315,w4,w1,w2,w3,w0],[w316,w4,w1,w2,w3,w0],[w4,w1,w317,w2,w3,w0],[w118,w4,w1,w16,w3,w0],[w118,w4,w1,w3,w0,w10],[w21,w12,w1,w2,w3,w119],[w21,w25,w1,w2,w3,w0],[w12,w1,w2,w3,w0,w119],[w25,w1,w2,w3,w0,w119],[w25,w1,w2,w3,w0],[w318,w4,w1,w2,w3,w0],[w4,w1,w88,w2,w3,w0],[w4,w88,w2,w3,w0],[w4,w1,w2,w124,w0],[w100,w12,w1,w2,w3,w0],[w21,w4,w142,w2,w3,w0],[w226,w21,w4,w2,w3,w0],[w76,w21,w12,w1,w2,w3],[w76,w4,w142,w2,w3,w0],[w4,w1,w142,w2,w3,w0],[w4,w142,w2,w3,w0],[w76,w226,w4,w2,w3,w0],[w76,w4,w1,w3,w0,w10],[w76,w4,w1,w16,w3,w0],[w17,w76,w4,w1,w3,w0],[w11,w76,w4,w1,w3,w0],[w12,w25,w1,w2,w3,w0],[w21,w12,w1,w120,w3,w0],[w82,w21,w12,w1,w3,w0],[w21,w12,w1,w16,w3,w0],[w17,w21,w12,w1,w3,w0],[w21,w12,w1,w3,w0,w10],[w11,w21,w12,w1,w3,w0],[w21,w4,w1,w3,w0,w84],[w32,w21,w4,w1,w3,w0],[w21,w4,w1,w3,w0,w80],[w17,w21,w4,w3,w0,w6],[w18,w17,w21,w4,w3,w0],[w4,w1,w319,w2,w3,w0],[w21,w4,w1,w161,w3,w0],[w320,w4,w1,w2,w3,w0],[w21,w70,w1,w2,w3,w0],[w175,w4,w1,w2,w3,w0],[w21,w47,w1,w2,w3,w0],[w21,w4,w1,w40,w3,w0],[w21,w4,w1,w2,w33,w0],[w4,w321,w1,w2,w3,w0],[w21,w4,w1,w26,w3,w0],[w30,w21,w4,w1,w2,w0],[w176,w4,w1,w3,w0,w10],[w21,w25,w1,w3,w0,w10],[w81,w21,w4,w1,w3,w0],[w30,w21,w4,w1,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_1 : LevelN true s8_T 5 s8_d_5_1 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 77 [16069478038676448960,6161732015768745776,18357095460122839425,12037049839997992976,13154950787874922567,4701986294475826760,12340055440524025600,43879]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_2 : List (List Nat) := [[w21,w4,w1,w41,w3,w0],[w21,w4,w29,w2,w3,w0],[w21,w4,w37,w2,w3,w0],[w4,w227,w2,w3,w0,w6],[w4,w228,w2,w3,w0],[w11,w143,w4,w1,w3,w0],[w322,w4,w1,w2,w3,w0],[w4,w1,w2,w229,w0],[w4,w1,w141,w16,w3,w0],[w4,w1,w2,w323,w3,w0],[w4,w1,w141,w3,w0,w10],[w32,w48,w4,w1,w3,w0],[w48,w17,w4,w3,w0,w6],[w48,w4,w1,w41,w3,w0],[w1,w2,w9,w28,w0],[w126,w1,w2,w3,w0],[w1,w2,w3,w9,w0,w162],[w95,w1,w2,w3,w9,w0],[w34,w2,w3,w9,w0,w6],[w34,w1,w3,w9,w0,w10],[w7,w34,w1,w2,w9,w0],[w1,w15,w16,w3,w9,w0],[w1,w2,w53,w3,w9,w0],[w32,w1,w2,w3,w9,w0],[w7,w1,w2,w16,w9,w0],[w1,w2,w3,w9,w0,w97],[w1,w2,w101,w3,w9,w0],[w11,w35,w1,w3,w9,w0],[w7,w35,w1,w2,w9,w0],[w1,w2,w3,w9,w0,w80],[w1,w144,w2,w3,w9,w0],[w17,w2,w3,w9,w0,w6],[w18,w17,w2,w3,w9,w0],[w23,w17,w1,w3,w9,w0],[w7,w17,w1,w2,w9,w0],[w36,w2,w3,w9,w0,w6],[w7,w36,w1,w2,w9,w0],[w14,w2,w3,w9,w0,w6],[w7,w1,w2,w9,w0,w6],[w77,w1,w2,w9,w0,w6],[w77,w1,w2,w9,w0],[w1,w40,w3,w9,w0],[w1,w61,w3,w9,w0],[w1,w2,w33,w9,w0],[w1,w2,w3,w181,w0],[w18,w14,w2,w3,w9,w0],[w18,w7,w1,w2,w9,w0],[w14,w1,w26,w3,w9,w0],[w1,w26,w3,w9,w0],[w14,w20,w1,w3,w9,w0],[w20,w1,w3,w9,w0],[w7,w14,w1,w2,w9,w0],[w1,w2,w60,w3,w9,w0],[w1,w15,w3,w9,w0,w10],[w7,w1,w15,w2,w9,w0],[w81,w1,w2,w3,w9,w0],[w7,w1,w2,w9,w0,w10],[w30,w1,w2,w9,w0],[w1,w2,w3,w96,w0],[w1,w41,w2,w3,w9,w0],[w1,w2,w145,w9,w0],[w11,w23,w1,w3,w9,w0],[w11,w7,w1,w2,w9,w0],[w1,w29,w2,w3,w9,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_2 : LevelN true s8_T 5 s8_d_5_2 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 183 [17344859750104649995,12259073787991428019,3360283016825455610,4674623043167058601,2373994281745571637,17316327365579898175,3599854805320700941,4755028108922299423,4153197717058568415,17679254192905994463,7740341631621384947,17700741537607871283,11723971892777429546,16112658677753424435,5904974593024968016,1105850693628268022,9890172027967573845,5824472885851273977,17702299203349666553,1004836037365945604,2254881963424544197,86]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_3 : List (List Nat) := [[w29,w2,w3,w9,w0],[w37,w2,w3,w9,w0],[w7,w23,w1,w2,w9,w0],[w163,w7,w1,w2,w9,w0],[w7,w1,w54,w2,w9,w0],[w44,w7,w1,w2,w9,w0],[w7,w113,w1,w2,w9,w0],[w102,w7,w1,w2,w9,w0],[w7,w1,w2,w103,w9,w0],[w121,w7,w1,w2,w9,w0],[w7,w1,w74,w2,w9,w0],[w66,w1,w2,w3,w0],[w5,w1,w2,w28,w0],[w5,w1,w2,w3,w0,w162],[w5,w95,w1,w2,w3,w0],[w5,w34,w2,w3,w0,w6],[w5,w34,w1,w3,w0,w10],[w5,w34,w1,w2,w0,w13],[w5,w1,w2,w16,w8,w0],[w5,w2,w16,w8,w0],[w5,w24,w1,w16,w0],[w5,w1,w15,w16,w3,w0],[w5,w146,w1,w2,w0],[w5,w1,w2,w53,w3,w0],[w32,w5,w1,w2,w3,w0],[w5,w1,w2,w16,w0,w13],[w5,w1,w2,w107,w0],[w5,w1,w2,w3,w0,w97],[w5,w1,w2,w101,w3,w0],[w5,w35,w2,w8,w0],[w11,w5,w35,w1,w3,w0],[w5,w35,w1,w2,w0,w13],[w67,w5,w1,w2,w0],[w5,w1,w2,w3,w0,w80],[w5,w1,w144,w2,w3,w0],[w5,w17,w1,w2,w8,w0],[w5,w17,w2,w3,w0,w6],[w18,w5,w17,w2,w3,w0],[w5,w24,w17,w1,w0],[w5,w23,w17,w1,w3,w0],[w5,w17,w1,w2,w0,w13],[w5,w1,w2,w8,w0,w6],[w5,w2,w8,w0,w6],[w18,w5,w2,w8,w0],[w5,w14,w1,w2,w8,w0],[w5,w1,w39,w2,w8,w0],[w5,w1,w39,w2,w0],[w5,w1,w2,w8,w108,w0],[w67,w5,w1,w2,w8,w0],[w5,w99,w1,w2,w8,w0],[w5,w1,w15,w2,w8,w0],[w5,w1,w2,w8,w0,w10],[w11,w5,w1,w2,w8,w0],[w5,w23,w1,w2,w8,w0],[w5,w1,w2,w42,w8,w0],[w5,w1,w2,w8,w0,w43],[w5,w1,w2,w0,w43],[w31,w5,w1,w2,w8,w0],[w31,w5,w1,w2,w0],[w44,w5,w1,w2,w8,w0],[w5,w1,w2,w109,w0],[w5,w36,w2,w3,w0,w6],[w5,w24,w36,w1,w2,w0],[w5,w36,w1,w2,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_3 : LevelN true s8_T 5 s8_d_5_3 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 387 [2257968563359601932,7706982598861216342,12639263852063711455,12188141023286845272,2272113917959049914,4150396126892527514,10885081893685638387,3817116496087561999,8139710329279281695,7376254303806340015,9454564282430978133,2258701828385189715,3712449205251326461,8427176150247109877,5728847935904545967,5900607577759148792,1005773655950084431,6378780397099442968,16112934957518355023,9286173428854047616,16096198842750279301,9286240466208659840,17663950081608603963,1005860188922269584,13775299578165393560,1109629043045271680,8877487607774511866,6723683696205273899,10444743754547669803,13164289009485360923,17899704664759530802,11599170738736825332,5735442943753880367,6356141002948212110,13784377577587257695,3030349426149643621,9966334219901596511,6870136637388666815,4932273611722423093,12877606592790933323,7379632596830043959,11212585877878552159,13770694803881786447,13543225991481764857,13800648820623902763,309340]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_4 : List (List Nat) := [[w5,w14,w2,w3,w0,w6],[w5,w24,w1,w2,w0,w6],[w5,w1,w2,w0,w6,w13],[w5,w1,w2,w0,w6,w43],[w59,w1,w2,w3,w0],[w5,w1,w40,w3,w0],[w5,w1,w61,w3,w0],[w5,w1,w2,w33,w0],[w18,w5,w14,w2,w3,w0],[w18,w5,w24,w1,w2,w0],[w18,w5,w1,w2,w0,w13],[w5,w14,w1,w26,w3,w0],[w5,w1,w26,w3,w0],[w5,w14,w20,w1,w3,w0],[w5,w20,w1,w3,w0],[w5,w14,w1,w2,w50,w0],[w5,w1,w2,w50,w0],[w5,w24,w14,w1,w2,w0],[w5,w14,w1,w2,w0,w13],[w5,w1,w164,w2,w0],[w5,w1,w2,w0,w92],[w86,w5,w1,w2,w0],[w5,w24,w1,w0,w10],[w11,w5,w24,w1,w0],[w5,w1,w2,w60,w3,w0],[w5,w1,w2,w73,w0],[w5,w1,w15,w3,w0,w10],[w5,w1,w15,w2,w0,w13],[w52,w1,w2,w3,w0],[w5,w81,w1,w2,w3,w0],[w5,w1,w2,w0,w10,w13],[w5,w30,w1,w2,w0],[w5,w1,w41,w2,w3,w0],[w11,w5,w23,w1,w3,w0],[w11,w5,w1,w2,w0,w13],[w5,w1,w29,w2,w3,w0],[w5,w29,w2,w3,w0],[w5,w37,w2,w3,w0],[w5,w1,w2,w90,w0],[w5,w23,w1,w2,w0,w13],[w5,w165,w1,w2,w0,w13],[w5,w1,w2,w0,w13,w43],[w166,w5,w1,w2,w0,w13],[w5,w56,w1,w2,w0,w13],[w5,w56,w1,w2,w0],[w5,w1,w49,w2,w0,w13],[w5,w1,w49,w2,w0],[w5,w1,w2,w0,w13,w110],[w86,w5,w1,w2,w0,w13],[w5,w122,w1,w2,w0,w13],[w12,w1,w57,w2,w3,w0],[w12,w1,w83,w2,w3,w0],[w22,w12,w1,w2,w19,w0],[w12,w1,w2,w19,w0],[w167,w12,w1,w2,w3,w0],[w230,w4,w55,w2,w3,w0],[w4,w34,w55,w2,w3,w0],[w17,w4,w55,w2,w3,w0],[w4,w36,w55,w2,w3,w0],[w14,w4,w55,w2,w3,w0],[w75,w12,w1,w2,w3,w0],[w12,w4,w1,w115,w3,w0],[w12,w4,w1,w69,w3,w0],[w58,w132,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_4 : LevelN true s8_T 5 s8_d_5_4 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 319 [5922098282755192671,12266766921778300408,6532952683183840043,12275457016789422773,3693719469608700203,12745147346119760776,18041298028578090858,13776996555778545332,17678109534701969310,3395302721155192261,17955741968717275029,17955652819830529973,18185400627487091469,6899324627972443074,9803480582137537894,7373833561721571379,8012860900450325861,17600953487314147456,17526064681597663713,15372294012758290198,15201476087539250519,16106335949202670979,3397667329351586976,14070922523588162302,3110668200574218064,6403607527450391978,17506955563937559876,7473775583354175283,7507248907113819997,17003445068068782838,9572531823425521263,9900871849920639880,17496305391870306437,14950909591070801165,16363884019]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_5 : List (List Nat) := [[w12,w4,w1,w324,w3,w0],[w12,w4,w325,w1,w3,w0],[w12,w4,w1,w2,w326,w0],[w116,w12,w1,w2,w3,w0],[w118,w4,w1,w120,w3,w0],[w231,w12,w4,w1,w2,w0],[w4,w1,w15,w120,w3,w0],[w231,w4,w1,w2,w0],[w78,w12,w1,w2,w3,w0],[w12,w4,w228,w2,w3,w0],[w12,w4,w204,w2,w3,w0],[w143,w82,w4,w1,w3,w0],[w4,w1,w327,w2,w3,w0],[w35,w82,w4,w1,w3,w0],[w23,w82,w4,w1,w3,w0],[w4,w1,w328,w2,w3,w0],[w232,w4,w1,w2,w3,w0],[w38,w12,w1,w2,w3,w0],[w12,w4,w1,w2,w28,w0],[w329,w4,w1,w2,w3,w0],[w330,w4,w1,w2,w3,w0],[w140,w12,w1,w2,w3,w0],[w12,w4,w1,w2,w53,w3],[w32,w12,w4,w1,w2,w3],[w4,w331,w1,w2,w3,w0],[w332,w4,w1,w2,w3,w0],[w147,w12,w1,w2,w3,w0],[w12,w4,w1,w40,w3,w0],[w12,w4,w1,w61,w3,w0],[w12,w4,w1,w2,w33,w0],[w12,w4,w1,w26,w3,w0],[w12,w4,w20,w1,w3,w0],[w30,w12,w4,w1,w2,w0],[w12,w4,w29,w2,w3,w0],[w12,w4,w37,w2,w3,w0],[w22,w47,w1,w2,w3,w0],[w22,w4,w1,w157,w3,w0],[w22,w4,w1,w205,w3,w0],[w22,w4,w1,w2,w333,w0],[w168,w4,w57,w2,w3,w0],[w168,w4,w1,w2,w19,w0],[w4,w1,w57,w2,w19,w0],[w4,w57,w2,w16,w3,w0],[w35,w4,w57,w2,w3,w0],[w4,w57,w2,w3,w0,w6],[w18,w4,w57,w2,w3,w0],[w22,w70,w1,w2,w3,w0],[w22,w4,w1,w2,w71,w0],[w63,w4,w169,w2,w3,w0],[w63,w4,w1,w2,w19,w0],[w4,w169,w1,w2,w19,w0],[w22,w133,w1,w2,w3,w0],[w22,w4,w88,w2,w3,w0],[w22,w4,w206,w2,w3,w0],[w22,w4,w1,w2,w124,w0],[w100,w4,w1,w98,w3,w0],[w100,w4,w1,w2,w19,w0],[w4,w1,w2,w98,w19,w0],[w11,w4,w1,w98,w3,w0],[w22,w25,w1,w2,w3,w0],[w22,w4,w1,w2,w229,w0],[w148,w4,w1,w83,w3,w0],[w148,w4,w1,w2,w19,w0],[w4,w1,w83,w2,w19,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_5 : LevelN true s8_T 5 s8_d_5_5 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 99 [4690346571700440564,16857684767005443825,17469512364415307565,1081422741689629965,11211413576425083069,4554994989902267855,17784599435996433905,13183345564298931068,17625882720915633884,11272398606882040972,14955607118406967567,17538632072493909754,41825431331]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_6 : List (List Nat) := [[w4,w1,w2,w334,w3,w0],[w4,w1,w83,w16,w3,w0],[w4,w1,w83,w3,w0,w10],[w22,w79,w1,w2,w19,w0],[w79,w1,w2,w19,w0],[w4,w34,w1,w2,w19,w0],[w4,w1,w2,w16,w19,w0],[w35,w4,w1,w2,w19,w0],[w17,w4,w1,w2,w19,w0],[w4,w335,w1,w2,w19,w0],[w4,w1,w2,w19,w207,w0],[w336,w4,w1,w2,w19,w0],[w208,w4,w1,w2,w19,w0],[w4,w36,w1,w2,w19,w0],[w4,w1,w2,w19,w0,w6],[w18,w4,w1,w2,w19,w0],[w14,w4,w1,w2,w19,w0],[w4,w1,w209,w2,w19,w0],[w4,w1,w2,w19,w337,w0],[w210,w4,w1,w2,w19,w0],[w338,w4,w1,w2,w19,w0],[w4,w1,w15,w2,w19,w0],[w4,w1,w2,w19,w0,w10],[w11,w4,w1,w2,w19,w0],[w23,w4,w1,w2,w19,w0],[w4,w339,w1,w2,w3,w0],[w233,w4,w1,w2,w3,w0],[w22,w38,w1,w2,w3,w0],[w22,w4,w1,w2,w28,w0],[w340,w4,w1,w2,w3,w0],[w4,w1,w2,w341,w3,w0],[w22,w4,w1,w2,w53,w3],[w22,w32,w4,w1,w2,w3],[w342,w4,w1,w2,w3,w0],[w343,w4,w1,w2,w3,w0],[w22,w4,w1,w40,w3,w0],[w22,w4,w1,w61,w3,w0],[w22,w4,w1,w2,w33,w0],[w22,w4,w1,w26,w3,w0],[w22,w4,w20,w1,w3,w0],[w22,w30,w4,w1,w2,w0],[w22,w4,w29,w2,w3,w0],[w22,w4,w37,w2,w3,w0],[w38,w4,w2,w3,w0,w6],[w38,w4,w1,w3,w0,w10],[w1,w2,w3,w134,w0],[w66,w38,w1,w2,w3,w0],[w232,w38,w1,w2,w3,w0],[w233,w38,w1,w2,w3,w0],[w38,w2,w3,w0,w6],[w38,w1,w3,w0,w10],[w11,w38,w1,w3,w0],[w38,w1,w2,w3,w0,w13],[w7,w38,w1,w2,w3,w0],[w17,w4,w2,w3,w0,w6],[w4,w2,w3,w28,w0,w6],[w4,w1,w3,w28,w0,w10],[w4,w1,w2,w28,w0,w13],[w7,w4,w1,w2,w28,w0],[w4,w1,w2,w3,w0,w128],[w125,w4,w1,w2,w3,w0],[w1,w2,w28,w135,w0],[w66,w4,w1,w2,w28,w0],[w66,w1,w2,w28,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_6 : LevelN true s8_T 5 s8_d_5_6 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 191 [8013026204769477183,18217050555887259134,6849402106031320845,1007927667138101199,12614009031194894223,9153559024513774399,18378616374520933217,1004586249171631727,17755841543226128126,14768499575429914508,11299425289241632243,1067157189069758210,9173972123745976799,16097716093136627345,11853380022047822593,3241017203835109290,9797896858309751408,1081391539214418399,2515128413885257712,17347023399547969714,17442184617200467808,1126450005246811956,17439924987661745926,16116872414149380641,10572950352853304081,16107171694685793177,648839927313]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_7 : List (List Nat) := [[w4,w2,w16,w28,w0],[w4,w2,w28,w0,w6],[w4,w1,w28,w0,w10],[w11,w4,w1,w28,w0],[w4,w1,w2,w28,w0,w128],[w125,w4,w1,w2,w28,w0],[w344,w4,w1,w2,w3,w0],[w177,w4,w1,w2,w3,w0],[w345,w4,w1,w2,w3,w0],[w95,w4,w2,w3,w0,w6],[w95,w4,w1,w3,w0,w10],[w95,w4,w20,w1,w3,w0],[w4,w20,w1,w3,w0],[w4,w1,w2,w3,w183,w0],[w11,w95,w4,w1,w3,w0],[w346,w4,w2,w3,w0],[w32,w4,w34,w2,w3,w0],[w347,w4,w2,w3,w0,w6],[w4,w34,w3,w0,w6,w10],[w11,w4,w34,w3,w0,w6],[w4,w34,w3,w0,w6,w84],[w93,w4,w34,w3,w0,w6],[w127,w4,w1,w3,w0],[w184,w4,w1,w2,w3,w0],[w4,w178,w1,w2,w3,w0],[w4,w34,w54,w2,w3,w0],[w4,w1,w2,w3,w0,w348],[w349,w4,w1,w2,w3,w0],[w32,w17,w4,w2,w3,w0],[w4,w1,w39,w16,w3,w0],[w146,w4,w1,w2,w8,w0],[w4,w16,w8,w45,w0],[w4,w39,w16,w3,w8,w0],[w4,w15,w16,w3,w8,w0],[w32,w4,w2,w3,w8,w0],[w7,w4,w2,w16,w8,w0],[w64,w4,w15,w16,w3,w0],[w32,w64,w4,w2,w3,w0],[w4,w1,w104,w16,w3,w0],[w4,w1,w2,w53,w3,w6],[w32,w4,w1,w2,w3,w6],[w4,w1,w2,w60,w3,w0],[w4,w20,w1,w16,w3,w0],[w4,w1,w41,w2,w3,w0],[w14,w4,w1,w2,w53,w3],[w32,w14,w4,w1,w2,w3],[w32,w4,w1,w3,w45,w0],[w4,w1,w16,w3,w111,w0],[w102,w4,w1,w16,w3,w0],[w32,w24,w4,w1,w3,w0],[w24,w7,w4,w1,w16,w0],[w68,w4,w1,w2,w3,w0],[w116,w4,w1,w16,w3,w0],[w68,w4,w1,w15,w3,w0],[w68,w4,w1,w16,w3,w0],[w68,w4,w1,w3,w0],[w4,w1,w16,w3,w73,w0],[w4,w1,w15,w3,w0,w84],[w32,w4,w1,w15,w3,w0],[w4,w1,w15,w16,w3,w0],[w4,w1,w2,w350,w3,w0],[w78,w4,w1,w16,w3,w0],[w32,w23,w4,w1,w3,w0],[w4,w1,w2,w3,w351,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_7 : LevelN true s8_T 5 s8_d_5_7 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 174 [9303864152747448362,13257048439489958367,16068979886667144695,3349129423610573585,17980377561122895769,17469630041982700471,199232735150137171,8840296879708908577,9163725806836910859,9209894166622873592,853426708599021051,1692247213488338732,12625779961743275895,871867932699004411,12971861240940921876,8135743038207178621,17322238493094448928,16716428537736691649,12685358248383422943,17347320303537228608,17300843568548905501,647989532653629233,3134238893]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_8 : List (List Nat) := [[w352,w4,w1,w2,w3,w0],[w353,w4,w1,w2,w3,w0],[w185,w4,w1,w2,w3,w0],[w146,w7,w4,w1,w2,w0],[w32,w4,w1,w2,w3,w0],[w354,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w186,w0],[w4,w1,w2,w53,w3,w13],[w7,w4,w1,w2,w53,w3],[w170,w4,w1,w2,w3,w0],[w170,w1,w2,w3,w0],[w234,w4,w1,w2,w0],[w4,w1,w2,w53,w3,w0],[w355,w4,w1,w2,w3,w0],[w32,w4,w1,w40,w3,w0],[w4,w1,w2,w3,w179,w0],[w32,w4,w1,w2,w3,w13],[w32,w7,w4,w1,w2,w3],[w356,w4,w1,w2,w3,w0],[w4,w29,w2,w3,w0],[w4,w1,w26,w3,w0],[w4,w1,w49,w16,w3,w0],[w4,w1,w2,w187,w3,w0],[w4,w1,w2,w357,w3,w0],[w147,w4,w1,w3,w0,w10],[w11,w147,w4,w1,w3,w0],[w11,w4,w1,w3,w107,w0],[w7,w4,w1,w2,w107,w0],[w4,w1,w2,w3,w0,w188],[w358,w4,w1,w2,w3,w0],[w359,w4,w1,w2,w3,w0],[w17,w4,w2,w3,w0,w97],[w4,w2,w3,w8,w0,w97],[w180,w4,w1,w2,w3,w0],[w360,w4,w1,w2,w3,w0],[w4,w1,w101,w26,w3,w0],[w11,w4,w1,w101,w3,w0],[w4,w1,w101,w3,w0,w10],[w4,w1,w2,w3,w189,w0],[w11,w35,w4,w3,w8,w0],[w7,w35,w4,w2,w8,w0],[w11,w68,w4,w1,w3,w0],[w4,w1,w2,w190,w3,w0],[w361,w4,w1,w2,w3,w0],[w35,w4,w1,w74,w3,w0],[w151,w4,w2,w3,w0,w6],[w4,w2,w3,w235,w0,w6],[w4,w1,w2,w3,w0,w51],[w4,w1,w2,w3,w51],[w4,w1,w2,w3,w91,w0],[w4,w1,w2,w3,w91],[w67,w4,w2,w3,w0,w6],[w18,w67,w4,w2,w3,w0],[w67,w7,w4,w1,w2,w0],[w105,w4,w2,w3,w0,w6],[w18,w105,w4,w2,w3,w0],[w236,w4,w1,w2,w3,w0],[w236,w1,w2,w3,w0],[w24,w4,w1,w3,w0,w80],[w4,w1,w15,w3,w0,w80],[w89,w4,w1,w2,w3,w0],[w89,w4,w1,w2,w0],[w93,w23,w4,w1,w3,w0],[w362,w4,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_8 : LevelN true s8_T 5 s8_d_5_8 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 84 [4752283865031210224,4674601117797102053,12631785865491914237,1274513135181057806,16103271343943900939,9769641426108150656,17981784655322282376,17670142035559511336,6408952643182982402,17451975303486365451,1004937338737104909,2158404957856915444,784092794707]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_9 : List (List Nat) := [[w4,w144,w2,w3,w0,w6],[w4,w1,w2,w3,w191,w0],[w4,w29,w2,w3,w0,w6],[w17,w4,w3,w45,w0,w6],[w24,w17,w4,w3,w0,w6],[w17,w4,w15,w3,w0,w6],[w23,w17,w4,w3,w0,w6],[w17,w4,w104,w3,w0,w6],[w123,w17,w4,w3,w0,w6],[w17,w4,w40,w3,w0],[w18,w24,w17,w4,w3,w0],[w18,w17,w4,w15,w3,w0],[w17,w4,w1,w3,w85,w0],[w24,w7,w17,w4,w1,w0],[w17,w78,w4,w1,w3,w0],[w17,w4,w1,w3,w90,w0],[w17,w4,w54,w2,w3,w0],[w77,w4,w1,w2,w8,w0],[w4,w1,w2,w3,w42,w6],[w31,w4,w1,w2,w3,w6],[w4,w2,w8,w45,w0,w6],[w4,w39,w2,w3,w0,w6],[w7,w4,w2,w8,w0,w6],[w77,w4,w2,w8,w0,w6],[w4,w2,w3,w42,w8,w6],[w4,w2,w3,w42,w0,w6],[w31,w4,w2,w3,w8,w6],[w44,w4,w2,w3,w0,w6],[w4,w40,w3,w8,w0],[w18,w4,w39,w2,w3,w0],[w18,w7,w4,w2,w8,w0],[w18,w4,w2,w3,w42,w0],[w18,w44,w4,w2,w3,w0],[w4,w1,w26,w3,w8,w0],[w4,w20,w1,w3,w8,w0],[w4,w1,w2,w50,w8,w0],[w14,w4,w1,w2,w3,w42],[w31,w14,w4,w1,w2,w3],[w4,w1,w39,w8,w45,w0],[w11,w4,w1,w8,w45,w0],[w4,w1,w2,w8,w111,w0],[w94,w1,w2,w3,w8,w0],[w4,w1,w39,w3,w108,w0],[w94,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w192],[w363,w4,w1,w2,w3,w0],[w4,w1,w39,w3,w0,w10],[w7,w4,w1,w39,w2,w0],[w4,w1,w2,w3,w8,w51],[w4,w1,w2,w3,w8,w91],[w67,w99,w4,w1,w3,w0],[w4,w1,w2,w3,w0,w364],[w4,w1,w2,w365,w3,w0],[w11,w99,w4,w1,w3,w0],[w4,w2,w60,w3,w8,w0],[w4,w1,w2,w8,w73,w0],[w4,w1,w2,w3,w193,w0],[w194,w4,w1,w2,w3,w0],[w25,w1,w2,w3,w8,w0],[w30,w4,w1,w2,w8,w0],[w4,w1,w2,w3,w42,w10],[w31,w4,w1,w2,w3,w10],[w4,w1,w2,w3,w195,w0],[w129,w4,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_9 : LevelN true s8_T 5 s8_d_5_9 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 132 [14409023958660543887,16077383380894101983,3593720984243599153,14192039845398961922,2015273563676860167,16092832829350344591,16091367341917429264,17415475817791576881,4827069211487744797,16088317965077721567,7202294839195422257,16497848577351016690,2157807091415335391,4319554703805505411,3755428346626699779,9867956276489887223,6852384149609418975,17707955764192120625,17319712286636586013,13328842665556395037,3648161752460258290,3535379]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_10 : List (List Nat) := [[w4,w41,w2,w3,w8,w0],[w4,w1,w2,w145,w8,w0],[w4,w1,w2,w3,w366,w0],[w4,w1,w2,w3,w367,w0],[w4,w29,w2,w3,w8,w0],[w4,w1,w2,w3,w130,w0],[w4,w1,w196,w2,w3,w0],[w23,w4,w1,w2,w3,w42],[w31,w23,w4,w1,w2,w3],[w7,w4,w54,w2,w8,w0],[w7,w4,w113,w2,w8,w0],[w7,w4,w1,w2,w0,w43],[w7,w4,w1,w2,w33,w0],[w7,w4,w1,w2,w42,w8],[w31,w7,w4,w1,w2,w8],[w31,w7,w4,w1,w2,w0],[w4,w1,w2,w3,w42,w43],[w44,w4,w1,w2,w3,w42],[w31,w4,w1,w2,w3,w43],[w56,w4,w2,w3,w0,w43],[w77,w4,w1,w2,w0,w43],[w137,w1,w2,w3,w8,w0],[w31,w44,w4,w1,w2,w3],[w31,w137,w1,w2,w3,w0],[w137,w1,w2,w3,w0],[w31,w4,w1,w2,w33,w0],[w4,w1,w65,w3,w8,w0],[w4,w1,w62,w3,w8,w0],[w44,w4,w54,w2,w3,w0],[w44,w4,w1,w65,w3,w0],[w4,w1,w65,w3,w0],[w44,w4,w1,w62,w3,w0],[w4,w1,w62,w3,w0],[w44,w4,w1,w2,w50,w0],[w4,w1,w15,w237,w3,w0],[w4,w1,w2,w368,w3,w0],[w369,w4,w1,w2,w3,w0],[w4,w238,w2,w3,w0,w6],[w4,w2,w3,w149,w0,w6],[w4,w1,w3,w149,w239,w0],[w4,w1,w3,w239,w0],[w159,w4,w1,w3,w149,w0],[w159,w4,w1,w3,w0],[w4,w2,w3,w370,w0,w6],[w4,w1,w2,w371,w3,w0],[w64,w4,w2,w60,w3,w0],[w372,w4,w1,w2,w3,w0],[w64,w4,w41,w2,w3,w0],[w167,w4,w2,w3,w0,w6],[w373,w4,w1,w2,w3,w0],[w4,w1,w15,w161,w3,w0],[w240,w4,w2,w3,w0,w6],[w4,w2,w3,w109,w0,w6],[w7,w4,w1,w2,w109,w0],[w14,w4,w2,w3,w0,w6],[w14,w4,w1,w26,w3,w0],[w14,w4,w20,w1,w3,w0],[w72,w4,w2,w3,w0,w6],[w72,w4,w2,w3,w0],[w4,w36,w1,w2,w3,w92],[w4,w36,w1,w2,w3,w85],[w4,w36,w2,w60,w3,w0],[w4,w1,w374,w2,w3,w0],[w4,w36,w54,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_10 : LevelN true s8_T 5 s8_d_5_10 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 101 [17544882881996038367,11592182006618021848,14131720997768922375,5639034310573300576,15284639567470424820,6846911744644694495,11238274395732089766,16089883673930645983,1521642034301968721,814361944208046465,17370796445359050608,2545060506687343080,2157999532570033931,1106870787770539845,132982269725692]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_11 : List (List Nat) := [[w4,w1,w2,w71,w0,w6],[w4,w1,w26,w3,w0,w6],[w4,w20,w1,w3,w0,w6],[w75,w4,w2,w3,w0,w6],[w14,w4,w26,w3,w0,w6],[w14,w4,w20,w3,w0,w6],[w4,w20,w2,w3,w0,w6],[w4,w20,w3,w0,w6],[w4,w2,w3,w50,w0,w6],[w241,w4,w2,w3,w0,w6],[w24,w77,w4,w1,w2,w0],[w25,w1,w2,w3,w0,w6],[w81,w4,w2,w3,w0,w6],[w4,w1,w104,w3,w0,w10],[w30,w4,w1,w2,w0,w6],[w4,w41,w2,w3,w0,w6],[w11,w123,w4,w1,w3,w0],[w4,w1,w214,w2,w3,w0],[w4,w1,w104,w3,w0,w84],[w170,w1,w2,w3,w0,w6],[w234,w4,w1,w2,w0,w6],[w93,w123,w4,w1,w3,w0],[w375,w4,w1,w2,w3,w0],[w56,w4,w2,w3,w0,w6],[w77,w4,w1,w2,w0,w13],[w376,w47,w1,w2,w3,w0],[w1,w2,w3,w216,w0],[w59,w47,w1,w2,w3,w0],[w63,w47,w1,w2,w3,w0],[w24,w47,w1,w2,w3,w0],[w47,w1,w15,w2,w3,w0],[w11,w47,w1,w2,w3,w0],[w47,w1,w2,w3,w0,w13],[w7,w47,w1,w2,w3,w0],[w242,w4,w1,w2,w3,w0],[w4,w1,w15,w40,w3,w0],[w11,w4,w1,w40,w3,w0],[w242,w4,w1,w40,w3,w0],[w4,w1,w40,w3,w0,w13],[w7,w4,w1,w40,w3,w0],[w4,w1,w61,w3,w0,w13],[w7,w4,w1,w61,w3,w0],[w59,w1,w2,w3,w33,w0],[w24,w4,w1,w2,w33,w0],[w4,w1,w2,w33,w0,w13],[w377,w4,w1,w2,w33,w0],[w1,w2,w33,w378,w0],[w59,w4,w1,w2,w33,w0],[w59,w1,w2,w33,w0],[w4,w1,w217,w2,w33,w0],[w218,w4,w1,w2,w33,w0],[w4,w1,w15,w2,w33,w0],[w11,w4,w1,w2,w33,w0],[w4,w1,w2,w33,w0,w43],[w14,w72,w4,w2,w3,w0],[w18,w75,w4,w2,w3,w0],[w18,w14,w4,w26,w3,w0],[w18,w14,w4,w20,w3,w0],[w18,w4,w20,w2,w3,w0],[w18,w4,w20,w3,w0],[w18,w4,w2,w3,w50,w0],[w18,w4,w1,w2,w3,w92],[w18,w4,w1,w2,w3,w85],[w18,w4,w41,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_11 : LevelN true s8_T 5 s8_d_5_11 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 102 [8499153556925541196,4811690761650113291,16101808961025339565,17994866416773187409,17994503804690269469,18099697557786549666,334708476333907754,3120870699120087519,17992640181112582634,16115672881607722269,440772752930897745,17410637566528082399,7052415043733938168,1093334619603726514,16080770056440503284,17475200066441312849,2857]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_12 : List (List Nat) := [[w18,w56,w4,w2,w3,w0],[w14,w4,w1,w115,w3,w0],[w14,w4,w1,w69,w3,w0],[w58,w4,w1,w26,w3,w0],[w58,w4,w20,w1,w3,w0],[w75,w4,w1,w26,w3,w0],[w75,w4,w20,w1,w3,w0],[w14,w4,w2,w60,w3,w0],[w105,w4,w1,w26,w3,w0],[w4,w20,w1,w26,w3,w0],[w4,w1,w26,w3,w50,w0],[w44,w4,w1,w26,w3,w0],[w243,w4,w1,w2,w3,w0],[w4,w1,w15,w26,w3,w0],[w11,w4,w1,w26,w3,w0],[w243,w4,w1,w26,w3,w0],[w4,w1,w26,w3,w0,w13],[w7,w4,w1,w26,w3,w0],[w14,w4,w29,w2,w3,w0],[w171,w4,w20,w1,w3,w0],[w4,w20,w1,w3,w50,w0],[w44,w4,w20,w1,w3,w0],[w4,w20,w1,w3,w0,w10],[w23,w4,w20,w1,w3,w0],[w4,w20,w1,w41,w3,w0],[w4,w20,w1,w3,w0,w13],[w7,w4,w20,w1,w3,w0],[w7,w4,w1,w2,w50,w0],[w14,w4,w54,w2,w3,w0],[w14,w4,w1,w65,w3,w0],[w14,w4,w1,w62,w3,w0],[w14,w25,w1,w2,w3,w0],[w30,w14,w4,w1,w2,w0],[w4,w1,w3,w111,w0,w10],[w4,w1,w41,w3,w45,w0],[w11,w121,w4,w1,w3,w0],[w4,w1,w2,w3,w379,w0],[w160,w1,w2,w3,w0],[w30,w4,w1,w2,w0],[w4,w1,w380,w2,w3,w0],[w4,w155,w2,w3,w0],[w4,w1,w381,w2,w3,w0],[w197,w4,w1,w2,w3,w0],[w7,w4,w1,w164,w2,w0],[w4,w1,w382,w2,w3,w0],[w102,w4,w1,w3,w0,w10],[w383,w1,w2,w3,w0],[w198,w4,w1,w2,w3,w0],[w7,w4,w1,w2,w0,w92],[w4,w1,w199,w2,w3,w0],[w86,w7,w4,w1,w2,w0],[w4,w1,w2,w3,w136,w0],[w4,w2,w3,w136,w0],[w11,w4,w1,w3,w85,w0],[w24,w81,w4,w1,w3,w0],[w24,w7,w4,w1,w0,w10],[w24,w4,w1,w41,w3,w0],[w11,w24,w7,w4,w1,w0],[w7,w30,w4,w1,w2,w0],[w24,w7,w4,w1,w103,w0],[w24,w7,w4,w1,w74,w0],[w116,w4,w1,w3,w0,w10],[w384,w4,w1,w2,w3,w0],[w385,w4,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_12 : LevelN true s8_T 5 s8_d_5_12 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 85 [17926615408654942095,16365511180866765520,1113513973938898417,17980729124896232959,13276544565764920861,11753816788461435632,16111097640138961185,16504467907097655905,2401889746859087137,5928458884262301903,17801385673888844021,1694956021]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_13 : List (List Nat) := [[w4,w1,w41,w15,w3,w0],[w4,w1,w15,w3,w0,w10],[w11,w23,w4,w1,w3,w0],[w4,w1,w3,w73,w0,w10],[w7,w4,w1,w2,w73,w0],[w4,w29,w15,w2,w3,w0],[w4,w37,w15,w2,w3,w0],[w25,w1,w15,w2,w3,w0],[w46,w4,w1,w2,w3,w0],[w30,w4,w1,w15,w2,w0],[w46,w4,w1,w2,w3],[w25,w1,w15,w3,w0,w10],[w138,w1,w15,w3,w0,w10],[w81,w4,w1,w15,w3,w0],[w46,w4,w1,w15,w3,w0],[w46,w4,w1,w3,w0,w10],[w46,w4,w1,w3,w0],[w4,w1,w15,w112,w0,w10],[w30,w4,w1,w15,w0,w10],[w4,w1,w15,w103,w3,w0],[w30,w25,w4,w1,w2,w0],[w4,w1,w244,w2,w3,w0],[w25,w1,w2,w112,w0],[w30,w25,w1,w2,w0],[w11,w25,w1,w2,w3,w0],[w25,w1,w244,w2,w3,w0],[w224,w25,w1,w2,w3,w0],[w25,w1,w2,w3,w131,w0],[w1,w2,w3,w131,w0],[w52,w25,w1,w2,w3,w0],[w100,w25,w1,w2,w3,w0],[w25,w1,w2,w3,w0,w13],[w7,w25,w1,w2,w3,w0],[w30,w138,w1,w2,w0],[w11,w30,w4,w1,w2,w0],[w78,w4,w1,w3,w0,w10],[w4,w37,w3,w0,w10],[w4,w1,w49,w3,w0,w10],[w30,w4,w1,w2,w0,w13],[w52,w30,w4,w1,w2,w0],[w52,w30,w1,w2,w0],[w386,w30,w1,w2,w0],[w129,w30,w4,w1,w2,w0],[w86,w30,w4,w1,w2,w0],[w387,w4,w1,w2,w3,w0],[w200,w4,w1,w2,w3,w0],[w23,w4,w1,w41,w3,w0],[w4,w1,w2,w145,w0,w13],[w11,w4,w29,w2,w3,w0],[w11,w4,w37,w2,w3,w0],[w11,w46,w4,w1,w3,w0],[w23,w46,w4,w1,w3,w0],[w11,w78,w4,w1,w3,w0],[w11,w23,w4,w29,w3,w0],[w11,w23,w4,w37,w3,w0],[w11,w4,w37,w3,w0],[w11,w4,w1,w3,w90,w0],[w11,w122,w4,w1,w3,w0],[w78,w4,w29,w2,w3,w0],[w78,w4,w37,w2,w3,w0],[w4,w1,w388,w2,w3,w0],[w225,w4,w29,w2,w3,w0],[w4,w29,w2,w3,w130,w0],[w105,w4,w29,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_13 : LevelN true s8_T 5 s8_d_5_13 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 133 [848398549616888587,5331525146833011055,2158807338368595359,5328443676801752839,1901045808106598879,5857482270871736747,6257006975896087573,2591600712409575903,16074879649663185375,8579732737577276017,17686163308740809073,16092957596183723369,7689151690482997105,18126873180097339158,808099900471342877,8205279221256229899,795748498288013498,5115859426206742047,64690386847]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_14 : List (List Nat) := [[w4,w29,w2,w3,w0,w13],[w7,w4,w29,w2,w3,w0],[w4,w37,w2,w3,w0,w13],[w7,w4,w37,w2,w3,w0],[w7,w4,w1,w2,w90,w0],[w23,w4,w1,w74,w3,w0],[w4,w165,w2,w3,w0,w43],[w389,w1,w2,w3,w0,w13],[w4,w1,w201,w3,w0,w13],[w4,w1,w202,w3,w0,w13],[w166,w56,w4,w2,w3,w0],[w7,w56,w4,w1,w2,w0],[w4,w1,w49,w3,w0,w110],[w7,w4,w1,w49,w2,w0],[w4,w1,w2,w203,w3,w0],[w160,w1,w2,w3,w0,w13],[w86,w122,w4,w1,w3,w0],[w163,w4,w54,w2,w3,w0],[w7,w4,w1,w65,w3,w0],[w7,w4,w1,w62,w3,w0],[w44,w4,w113,w2,w3,w0],[w7,w211,w1,w2,w3,w0],[w7,w4,w1,w154,w3,w0],[w7,w182,w4,w1,w3,w0],[w102,w4,w1,w103,w3,w0],[w7,w158,w1,w2,w3,w0],[w158,w1,w2,w3,w0],[w7,w4,w155,w2,w3,w0],[w7,w4,w156,w2,w3,w0],[w121,w4,w1,w74,w3,w0],[w4,w1,w2,w390,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5_14 : LevelN true s8_T 5 s8_d_5_14 := levelStep_fast (nl := 346) (nx := s8_x_4) (decHints s8_P 50 [4456063279603773503,8024721790495825396,2159036186484481269,17858865348158283767,17402435661091436317,6980342056515395434,9592089420976627185,4043660374730209311,17409492392608952799,9358277844155713565,35]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5 : List (List Nat) := (((s8_d_5_0 ++ (s8_d_5_1 ++ s8_d_5_2)) ++ ((s8_d_5_3 ++ s8_d_5_4) ++ (s8_d_5_5 ++ s8_d_5_6))) ++ (((s8_d_5_7 ++ s8_d_5_8) ++ (s8_d_5_9 ++ s8_d_5_10)) ++ ((s8_d_5_11 ++ s8_d_5_12) ++ (s8_d_5_13 ++ s8_d_5_14))))
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := (LevelN_append (LevelN_append (LevelN_append s8_l_5_0 (LevelN_append s8_l_5_1 s8_l_5_2)) (LevelN_append (LevelN_append s8_l_5_3 s8_l_5_4) (LevelN_append s8_l_5_5 s8_l_5_6))) (LevelN_append (LevelN_append (LevelN_append s8_l_5_7 s8_l_5_8) (LevelN_append s8_l_5_9 s8_l_5_10)) (LevelN_append (LevelN_append s8_l_5_11 s8_l_5_12) (LevelN_append s8_l_5_13 s8_l_5_14))))
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 927 = s8_d_5.length := by decide +kernel
def s8_d_6_0 : List (List Nat) := [[w4,w1,w2,w219,w3,w0],[w220,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w391],[w139,w4,w1,w2,w3,w0],[w87,w4,w2,w3,w0,w6],[w87,w4,w1,w15,w2,w3,w0],[w11,w87,w4,w1,w2,w3,w0],[w114,w27,w4,w1,w2,w3,w0],[w114,w4,w1,w2,w3,w0],[w4,w1,w2,w150,w3,w0],[w245,w27,w4,w1,w2,w3,w0],[w245,w4,w1,w2,w3,w0],[w4,w1,w106,w2,w3,w0],[w58,w27,w4,w1,w2,w3,w0],[w58,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w222],[w63,w27,w4,w1,w2,w3,w0],[w63,w4,w1,w2,w3,w0],[w4,w1,w223,w2,w3,w0],[w48,w27,w1,w2,w3,w0],[w27,w12,w1,w2,w3,w0],[w27,w4,w1,w2,w16,w3,w0],[w27,w17,w4,w1,w2,w3,w0],[w27,w4,w1,w2,w3,w0,w6],[w27,w4,w2,w3,w0,w6],[w18,w27,w4,w2,w3,w0],[w27,w14,w4,w1,w2,w3,w0],[w27,w4,w1,w15,w2,w3,w0],[w27,w4,w1,w2,w3,w0,w10],[w11,w27,w4,w1,w2,w3,w0],[w23,w27,w4,w1,w2,w3,w0],[w48,w21,w1,w2,w3,w0],[w21,w4,w1,w117,w2,w3,w0],[w4,w1,w117,w2,w3,w0],[w392,w21,w4,w1,w2,w3,w0],[w118,w4,w1,w2,w3,w0],[w21,w4,w1,w2,w3,w0,w119],[w4,w1,w2,w3,w0,w119],[w100,w4,w1,w2,w3,w0],[w76,w21,w4,w1,w2,w3,w0],[w76,w4,w1,w2,w3,w0],[w21,w12,w1,w2,w3,w0],[w21,w4,w1,w2,w16,w3,w0],[w21,w4,w1,w16,w3,w0],[w35,w21,w4,w1,w2,w3,w0],[w17,w21,w4,w1,w3,w0],[w21,w4,w36,w1,w2,w3,w0],[w21,w4,w1,w2,w3,w0,w6],[w18,w21,w4,w1,w2,w3,w0],[w14,w21,w4,w1,w2,w3,w0],[w21,w4,w1,w2,w3,w0,w10],[w21,w4,w1,w3,w0,w10],[w11,w21,w4,w1,w3,w0],[w23,w21,w4,w1,w2,w3,w0],[w4,w1,w227,w2,w3,w0],[w143,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w393],[w148,w4,w1,w2,w3,w0],[w4,w1,w2,w141,w3,w0],[w48,w4,w1,w16,w3,w0],[w48,w17,w4,w1,w3,w0],[w48,w4,w1,w2,w3,w0,w6],[w48,w14,w4,w1,w2,w3,w0],[w48,w4,w1,w3,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1176 [288324115082885888,11813875522131263492,8286693702504685265,8141664356379292210,304908746544625442,482847443812106304,2612088248900797872,13813608920139940220,7783827365971484735,13865457816573292544,15135928745082663860,801683824525237293,2968483150078589809,17936878688464183075,4657102721677720592,1202237985445187904,9348094142471871295,6134449991322784529,15274418428476260928,2968482262907356170,17579309522634202915,3600980704571487154,1004930628064649130,1005134007573869012,6700049657415840517,4656909116270945039,4193169166628989504,5827476850413812635,1322739923191573093,3942537189320749857,11818575380178254499,11938942145529948700,37640930646429994,14199277218769174560,7383123236796146244,18357868405711729143,17775437305926543059,12646657811853350413,4702393595067640343,2234976485752927274,14318841243347451973,17560726011817687717,4939027913491823457,266803386691616827,11216120524314423232,357097478234548143,2472373506875121467,1589757410067583476,1092725782992975777,17411322922781028167,8653212465627088817,2315538598882337858,15833380037096879291,17748646390640915791,18207839703447635137,2451290512821170129,12840487261866094722,18352769368715295118,17922840752642346372,10034382573721783274,12903960972794843632,17402154290874854202,4039158370110808740,4723011405529363234,10444450665294299359,17978614984907375634,17582255315491989517,2464528664544088354,17441310302601428203,1286281335669060130,16046190191124071759,4928675156588466417,1896846877491658063,5760664389705269522,15790389766978778187,4664528431211308763,2575890465799020612,3429504250940629122,200706982938029955,15128172721828988495,193925466854204914,17449775059622299071,17627334271670421045,5557073337265156833,1129184659465696804,18066391806776124152,18090758167265774402,4918531688917284466,9406654451389973538,9597057302588985522,5226580869533090187,552801329061165122,1219095029746249796,9309313237232237559,10000455115797238135,2603393666395677832,1660078600494004276,6346470276348326160,11350342270568161157,5206865431948242824,1240914533437871234,1248627669614005169,7444878243101374767,4793932270336105750,4759733577751859522,17735036248839387951,6275961250522431922,1537825428119679457,26484402491716]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := [[w11,w48,w4,w1,w3,w0],[w34,w1,w2,w3,w9,w0],[w1,w2,w16,w3,w9,w0],[w35,w1,w2,w3,w9,w0],[w17,w1,w2,w3,w9,w0],[w36,w1,w2,w3,w9,w0],[w1,w2,w3,w9,w0,w6],[w18,w1,w2,w3,w9,w0],[w14,w1,w2,w3,w9,w0],[w1,w15,w2,w3,w9,w0],[w1,w2,w3,w9,w0,w10],[w11,w1,w2,w3,w9,w0],[w23,w1,w2,w3,w9,w0],[w7,w1,w2,w9,w0],[w5,w34,w1,w2,w3,w0],[w5,w1,w2,w16,w3,w0],[w5,w35,w1,w2,w3,w0],[w5,w17,w1,w2,w3,w0],[w5,w1,w2,w8,w0],[w5,w36,w1,w2,w3,w0],[w5,w1,w2,w3,w0,w6],[w18,w5,w1,w2,w3,w0],[w5,w14,w1,w2,w3,w0],[w5,w24,w1,w2,w0],[w5,w1,w15,w2,w3,w0],[w5,w1,w2,w3,w0,w10],[w11,w5,w1,w2,w3,w0],[w5,w23,w1,w2,w3,w0],[w5,w1,w2,w0,w13],[w22,w12,w1,w2,w3,w0],[w230,w12,w4,w1,w2,w3,w0],[w12,w4,w1,w55,w2,w3,w0],[w4,w1,w55,w2,w3,w0],[w58,w12,w4,w1,w2,w3,w0],[w132,w12,w4,w1,w2,w3,w0],[w118,w12,w4,w1,w2,w3,w0],[w12,w4,w1,w2,w120,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1092 [802222815714428040,12306211294105545864,5378206897928812714,13810956394001574468,11008480475281533102,6531724178539503514,4952610847369157557,16570356377943669749,17724659922183084714,1654416066101249786,5204071729259279781,18243952942917277828,12623476085705574710,13448956003613189546,287309857800089509,4268034878181433258,9490132067868624634,3581301724791551365,4270457460020589339,6705288831248449188,4920925015090625443,8878558849533009834,4393185001832772586,9724869245887286698,6572076437467581685,13095640509360790340,9970119201349022901,6378302380094032943,6880648699809953928,9622878685098564188,3835500459391813327,4992468166948902197,17979364395162699845,1655170188228921516,17702928411513536137,3845195433024147235,16997417912061154133,8013018553239176581,17356816886376828414,3739781054292024562,16641630135501283123,4497248010512565233,10657262731811813327,10780112263520253590,16110283616778426681,3141703542375422192,9191987062288354809,10571561744628833169,16095393924578777493,17678092352479952880,3467196806435377181,11143614077664763381,5995791945443915097,10571521734619824607,6232797110044456235,9818425502398996329,17957962332444858713,2159805435922479495,17981048397399718368,16614643100330883479,4031424439620232777,17488378815678021419,16096179471456001875,16120628816729995025,15068477081945373457,16713176937433693996,2020145354910858767,12940347489867424198,3113055842096512178,12878080376862092107,4281634393272417458,2160303813569178427,1953244052446330864,13534649293861936939,3581082267633720817,8870738539679289115,5258430536407030571,17954538413499206443,8872968640542216989,3146498380149764987,8897812270138176575,16087735243654499883,15399415691890636081,6283048516455469499,13416750194638729695,14639851412183522804,7562313237957906911,7371217340860587851,17934211081570764388,4579934181386302839,10347011759853754454,14059662106765172209,7589200750274797400,16110135912563246749,17983886636909301761,9870069975058301981,17702340297601159065,3121774129709471400,10345122245589569365,6139872172110599576,12978804220002672015,10620606713940251321,10996804405957274773,18177055421720813464,17678294726074815517,2157986592195601437,3698885887368844549,6437154042993833369,7371801458888678905,1287862316152330228,15212584710873610963,2161181660714062303,17982720608660741973,17893328986294050760,17744174810862163229,15046701470578885917,6945077769589955057,16094503828606837830,7705681993687564897,13165064302318825684,7729898741584303349,13164902500969955179,17897832151911498806,4880320756966921757,7881826864874102589,13015140555890761200,11597260665419618814,7462756]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := [[w4,w1,w2,w120,w3,w0],[w143,w12,w4,w1,w2,w3,w0],[w82,w12,w4,w1,w2,w3,w0],[w82,w4,w1,w2,w3,w0],[w12,w4,w34,w1,w2,w3,w0],[w12,w4,w1,w2,w16,w3,w0],[w35,w12,w4,w1,w2,w3,w0],[w17,w12,w4,w1,w2,w3,w0],[w12,w4,w36,w1,w2,w3,w0],[w12,w4,w1,w2,w3,w0,w6],[w18,w12,w4,w1,w2,w3,w0],[w14,w12,w4,w1,w2,w3,w0],[w12,w4,w1,w15,w2,w3,w0],[w12,w4,w1,w2,w3,w0,w10],[w11,w12,w4,w1,w2,w3,w0],[w23,w12,w4,w1,w2,w3,w0],[w168,w22,w4,w1,w2,w3,w0],[w22,w4,w1,w57,w2,w3,w0],[w4,w1,w57,w2,w3,w0],[w63,w22,w4,w1,w2,w3,w0],[w22,w4,w169,w1,w2,w3,w0],[w100,w22,w4,w1,w2,w3,w0],[w22,w4,w1,w2,w98,w3,w0],[w4,w1,w2,w98,w3,w0],[w148,w22,w4,w1,w2,w3,w0],[w22,w4,w1,w83,w2,w3,w0],[w4,w1,w83,w2,w3,w0],[w22,w4,w1,w2,w19,w0],[w4,w1,w2,w19,w0],[w22,w4,w34,w1,w2,w3,w0],[w22,w4,w1,w2,w16,w3,w0],[w22,w35,w4,w1,w2,w3,w0],[w22,w17,w4,w1,w2,w3,w0],[w22,w4,w36,w1,w2,w3,w0],[w22,w4,w1,w2,w3,w0,w6],[w22,w18,w4,w1,w2,w3,w0],[w22,w14,w4,w1,w2,w3,w0],[w22,w4,w1,w15,w2,w3,w0],[w22,w4,w1,w2,w3,w0,w10],[w22,w11,w4,w1,w2,w3,w0],[w22,w23,w4,w1,w2,w3,w0],[w38,w4,w1,w2,w3,w0],[w38,w1,w2,w3,w0],[w17,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w28,w0],[w4,w1,w2,w28,w0],[w4,w1,w2,w3,w0,w162],[w95,w4,w1,w2,w3,w0],[w4,w34,w2,w16,w3,w0],[w4,w34,w2,w3,w0,w6],[w4,w34,w1,w3,w0,w10],[w11,w4,w34,w1,w3,w0],[w4,w34,w1,w2,w3,w0,w13],[w7,w4,w34,w1,w2,w3,w0],[w140,w4,w1,w2,w16,w3,w0],[w140,w4,w1,w2,w3,w0],[w17,w4,w2,w16,w3,w0],[w4,w1,w2,w16,w3,w8,w0],[w4,w2,w16,w3,w8,w0],[w64,w4,w2,w16,w3,w0],[w4,w1,w2,w16,w3,w0,w6],[w14,w4,w1,w2,w16,w3,w0],[w4,w1,w16,w3,w45,w0],[w24,w4,w1,w16,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1041 [1446953010156637047,8205366181428729685,1455350833545949457,2158475324933665346,17770962361979443287,2450652117715927595,10660750953161175699,2280824655451124265,16103170391037566720,2157532768188198257,1737813346934935543,9358202407026328031,14350484088559886148,12971263518503460686,2280440072753332037,16098149801110736200,8859441412695783297,16111660618968220763,1665755804486138497,11597947173646671682,13903247398760734564,2158193850144003375,17562193424994656200,16071409728481126429,10511122880844751249,17316607275565709747,6576860804610214173,10511209062961553403,9880325363411262965,17295019111552852242,5832401668693530909,17319555303518999007,10511139629919353117,1881924797348781566,4187769491229366454,16957356476662947321,1256522374984060593,17443640052438146545,11664068393289345565,11664077955291291128,17980661662330002936,14564062901760362521,15716983549542871586,10511126781073104370,15644938384001539571,17987903896117551583,18348191987731442205,16097828924786406685,1953982460091850849,17632119461130711519,16103497837976705821,2160234545215830193,12817203986359771067,2026040122863721982,16069378091309515231,5263333507687380161,6421559656639283679,16073782605482417936,16117290105011304897,17355780035400633281,8248102109668469021,14666849552674004466,12970852575405904351,2158415268715552579,16725793403112910985,6976603571701596639,2157736453465644538,15716983878623161133,5089594525283893727,2711693922030919158,2159732336190734815,1638131885274428,140725368800944196,12189170641384775162,46938012468096847,2441100333494489567,18001414982762926730,773807673461046012,8246779212209446814,2159896936158450143,708369192974845,9174885287998067,15850886671252971999,5713178587945738063,16082412408438509471,16275782770590089953,6781850727795458195,2441089665238703609,18005918586685264522,8943580236855553565,16275866167839490058,3306169284105994252,2160036900994212319,4751824887360413455,3540148319571788255,139614826303775199,3316041165797711684,16079805459944381938,251671584226359281,17428649125643021296,716599169793335300,10425584583344488976,2157542122608910815,18217587188074217663,16069373293512155061,5700976589569651425,17230206964673224176,8574871295047441905,9207044091068010975,16005216802186532720,17366688816883955575,16077331112106909469,2891999401266522097,16275888154979783135,859939013193051694,238160753368833526,206886319237292511,7093239979161034227,13489936610341478879,12916328415954657600,13969972727501503933,13524611014747762168,1308086650240769533,9182890153622962328,206938534479076866,4032370201070870841,206927375431063296,3698391346762872107,16153836822289315122,8071954506590461952,5312235533512181,2390832033291166175,16073665108889506527,8155445061150123282,16093357209795695327,3675802684617095682,1878809278289932592,12767125592506115547,3842186143686571349,3679925228986195]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_3 : List (List Nat) := [[w4,w1,w15,w2,w16,w3,w0],[w4,w1,w15,w16,w3,w0],[w11,w4,w1,w2,w16,w3,w0],[w23,w4,w1,w16,w3,w0],[w4,w1,w2,w3,w108,w0],[w146,w4,w1,w2,w3,w0],[w4,w1,w2,w53,w16,w3,w0],[w4,w1,w2,w53,w3,w0],[w4,w1,w2,w3,w0,w84],[w32,w4,w1,w2,w16,w3,w0],[w32,w4,w1,w2,w3,w0],[w171,w4,w1,w2,w3,w0],[w4,w1,w2,w16,w3,w0,w13],[w7,w4,w1,w2,w16,w3,w0],[w147,w4,w1,w2,w3,w0],[w4,w1,w2,w16,w3,w0],[w4,w1,w2,w3,w107,w0],[w4,w1,w2,w3,w0,w97],[w4,w1,w2,w101,w3,w0],[w35,w17,w4,w2,w3,w0],[w35,w4,w2,w3,w8,w0],[w35,w4,w1,w15,w2,w3,w0],[w35,w4,w1,w3,w0,w10],[w11,w35,w4,w1,w2,w3,w0],[w11,w35,w4,w1,w3,w0],[w35,w4,w1,w2,w3,w0,w13],[w7,w35,w4,w1,w2,w3,w0],[w151,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w235,w0],[w67,w4,w1,w2,w3,w0],[w105,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w80],[w93,w4,w1,w2,w3,w0],[w4,w1,w144,w2,w3,w0],[w17,w4,w1,w2,w3,w8,w0],[w17,w4,w1,w2,w3,w0,w6],[w17,w4,w2,w3,w0,w6],[w18,w17,w4,w2,w3,w0],[w17,w14,w4,w1,w2,w3,w0],[w17,w4,w1,w3,w45,w0],[w24,w17,w4,w1,w3,w0],[w17,w4,w1,w15,w3,w0],[w23,w17,w4,w1,w3,w0],[w17,w4,w1,w2,w3,w0,w13],[w7,w17,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w8,w0,w6],[w4,w2,w3,w8,w0,w6],[w18,w4,w2,w3,w8,w0],[w14,w4,w1,w2,w3,w8,w0],[w4,w1,w2,w8,w45,w0],[w4,w1,w39,w2,w3,w8,w0],[w4,w1,w39,w2,w3,w0],[w4,w1,w2,w3,w8,w108,w0],[w67,w4,w1,w2,w3,w8,w0],[w99,w4,w1,w2,w3,w8,w0],[w99,w4,w1,w2,w3,w0],[w4,w1,w15,w2,w3,w8,w0],[w4,w1,w2,w3,w8,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_3 : LevelN true s8_T 6 s8_d_6_3 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1155 [18379999259490594290,13847990648487141314,17375695512803410655,1274850691807912493,2512952869938012895,299626279275303,1680253177491161105,1675705977638412049,1955370491579405585,17371228407365715163,6752397577514500653,16091666652561736159,11462208805766225442,2314286980419215176,4696674608444703199,144802580178067232,1241905938742244113,6132512030083658463,4702115570744832735,1450967569345614103,16096760007656411921,207010749234552610,3311351623532482743,10605398789561643139,18028717665537617920,17352191127160345133,845583757436989469,207007450497020383,9308363267221040637,1523025644797629151,14064173407265762801,2176047249940673601,8299554882477829617,3310431796507828053,3310449388814524195,1279635760209588690,3314089536450085599,3311046088201204689,2279737390606057667,48908337252785969,16069025447669791249,4705049653579477826,14794606272902594645,17450869608124993841,2253295278164669777,17659479528393859137,3311663249547613229,6925972587670271348,3310231221187461855,1302122269157547940,16069059172094979571,2157346599135560833,3665899507673325680,16070301358976327471,4054047896645082946,11830377924993687552,17943188660543451136,8595107871338837037,3831988238934734114,1387916898164220639,3310674613455937879,797443972767241715,17344579182958554609,4818582294137348653,4818582269594563108,17296959673169024767,16070672324137874477,17821551937488549458,4765743949072786477,9833736746406511640,10918183398176424487,5971618156869088409,4789992866429543033,18037724796608991876,15361211336891741485,16133351758192679048,2901479668963225426,3644396290066092767,8340427013816817778,5056969768678489965,3312239265487025268,1157548740877087318,16102447703530092951,2743500487056828514,2957503245047769394,9028137114135834098,1661321247902728671,3310991321286979063,3608288584293038022,32108451576283615,5971492202917990258,13127420590600564217,18316948745456392607,3314369911596986210,8277342534269853670,970727321185777,2158033767781957639,3314458970378730526,16101564073061512998,17830075449924777330,10914247412573216285,10531639338604132126,17470028243169980471,2693960933554943789,8277605317450111112,2314886273987436437,17438511187425125087,17831759279164426029,17295916688553218093,17970171139890587437,2821249177673129954,8277378012625837559,3314419554355212811,3313649728746766215,12805056570114367447,16099079289104873137,6796740013879050098,16082832660748152837,3311415521256010370,3317639117360766808,14628588804080414197,6998021773026898352,17667050154222918555,16116181816211110656,18267409089425423234,8150938404514949165,16102451182298956511,17811163710810978818,10583304329967623975,3311961650623416066,3508354619477712713,4774419867704569329,12103739018413530920,17447648841227579952,618099529156653,10559021320785228338,9198934262048546594,8442282133645615003,12762634626786733553,13915544519163063794,3463818152078340469,17431514346630091011,17388804246427662637,17301191483446987309,4192273127446659117,6153503545276116466,16098730340118617968,17373096118538074018,43565]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_4 : List (List Nat) := [[w11,w4,w1,w2,w3,w8,w0],[w23,w4,w1,w2,w3,w8,w0],[w7,w4,w1,w2,w8,w0],[w4,w1,w2,w3,w42,w8,w0],[w4,w1,w2,w3,w42,w0],[w4,w1,w2,w3,w8,w0,w43],[w4,w1,w2,w3,w0,w43],[w31,w4,w1,w2,w3,w8,w0],[w31,w4,w1,w2,w3,w0],[w44,w4,w1,w2,w3,w8,w0],[w44,w4,w1,w2,w3,w0],[w4,w1,w2,w237,w3,w0],[w4,w1,w238,w2,w3,w0],[w4,w1,w2,w3,w0,w394],[w4,w1,w2,w3,w149,w0],[w64,w4,w2,w3,w0,w6],[w64,w4,w1,w15,w2,w3,w0],[w11,w64,w4,w1,w2,w3,w0],[w167,w4,w1,w2,w3,w0],[w4,w1,w2,w161,w3,w0],[w240,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w109,w0],[w14,w4,w1,w2,w3,w0],[w4,w36,w2,w3,w0,w6],[w24,w4,w36,w1,w2,w3,w0],[w4,w36,w1,w15,w2,w3,w0],[w11,w4,w36,w1,w2,w3,w0],[w4,w36,w1,w2,w3,w0,w13],[w7,w4,w36,w1,w2,w3,w0],[w70,w4,w1,w2,w3,w0,w6],[w70,w4,w1,w2,w3,w0],[w63,w4,w1,w2,w3,w0,w6],[w14,w4,w1,w2,w3,w0,w6],[w14,w4,w2,w3,w0,w6],[w4,w1,w2,w3,w45,w0,w6],[w24,w4,w1,w2,w3,w0,w6],[w4,w1,w15,w2,w3,w0,w6],[w4,w1,w2,w3,w0,w6,w10],[w11,w4,w1,w2,w3,w0,w6],[w23,w4,w1,w2,w3,w0,w6],[w4,w1,w104,w2,w3,w0,w6],[w4,w1,w104,w2,w3,w0],[w4,w1,w2,w3,w0,w6,w84],[w93,w4,w1,w2,w3,w0,w6],[w123,w4,w1,w2,w3,w0,w6],[w123,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w6,w13],[w7,w4,w1,w2,w3,w0,w6],[w4,w1,w2,w3,w0,w6,w43],[w77,w4,w1,w2,w3,w0,w6],[w77,w4,w1,w2,w3,w0],[w47,w4,w1,w2,w3,w0],[w47,w1,w2,w3,w0],[w4,w1,w2,w40,w3,w0],[w4,w1,w40,w3,w0],[w4,w1,w61,w2,w3,w0],[w4,w1,w61,w3,w0],[w4,w1,w2,w3,w33,w0],[w4,w1,w2,w33,w0],[w4,w1,w2,w3,w0,w6],[w18,w14,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_4 : LevelN true s8_T 6 s8_d_6_4 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1103 [3310775346295186143,2679074979675239130,18027329465752916703,17416227971808565040,460408258493806039,11459251313782862559,206996477119770107,3310571096242466302,12889027453104873368,16117026241946565112,12889024198381416737,13599941648739858360,4373841594837385676,9430492737098493424,17375221076516679156,13596420269339015725,3311481079965887996,1966906652820168647,13000562531446254363,13519554370830282228,16099720915846901233,16087453790093115586,3314001574265484674,11181362502000417564,16082936049285972703,2007248582687589570,17994624340391066491,16107737528523548461,16076631508632712114,17419504304819926466,4970597597572161288,1784233738302054395,14041989179619525343,13599941646871178747,15788982039403426996,17659423586441843732,17432358780706872365,2322036773303221293,231855221637891,1953280377144619635,1302106553687913579,5425430292895832859,3590177056950826235,3310462393298911280,3311503481844719405,7710163544318882141,131412537488780784,905386382512863,3310950765962973919,188357272264372365,4899917153480397535,739816508199407904,851989169073596320,16164898235727417695,3311079425653470485,3635317529441804659,1068161255291908626,2440892847596728871,3310993449651290567,3313716944735531261,16094532852232997646,17522926905810092514,13020890714253176305,8494759380975668,17330447251758984688,2174658145842883885,2666137451370524144,2673158932627598832,16081741700173868528,5453026998343370978,16069952526273956656,4680287500697088226,3607704750755394575,13786067888781880171,16111942074474148788,12974670534492944273,6637758168859291123,3314617300757177055,17500758551364296463,16069051884851210739,10470638171622080098,16092015562819901721,6858405151924681761,2603889208630155760,3310391045853213407,716880598181011327,2157260508333208065,16072611358279856879,17336094329108561138,4768734620356370329,1359841076804884552,17500724278609519137,16140652522236993320,18387618599879440370,3310562384638317279,17441705641797087744,4464264599926028077,3535345374912253968,1680248472369894165,17519070652160275167,17850754908298620989,16084874049100111702,4499905247597146627,3310852570845784560,3797013234140781563,12898364032198582546,13579161133992309174,122445872778572209,11833694220091147264,13446525447057572923,16077299711810878889,16091429615157355523,12034708524098975235,279073659949791712,13475860368882655097,16114181423866330617,8277355394842578179,4463438109745430020,17375821062251344352,11605798088735846957,16115445038379921317,3310955717252327041,1519206243474800711,4464502311890060255,2927982156606993681,2819577873645953176,16116457418275628839,16114215777469330896,2822033687000885121,1432024920091993895,2159398723983746996,5854109644746242595,4465173002503341199,8159950435170461537,2162707602896772987,1432048009837257567,9358386652543794681,13924560366065541032,4465285211828076023,17636904291458856945,4270452257049312045,16347818165006360324,12905963175532486401,16167410226018844673,16078481733806075380,4464232572158603874,9430381755185225554,28182638603]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_5 : List (List Nat) := [[w18,w24,w4,w1,w2,w3,w0],[w18,w4,w1,w15,w2,w3,w0],[w18,w11,w4,w1,w2,w3,w0],[w18,w4,w1,w2,w3,w0,w13],[w18,w7,w4,w1,w2,w3,w0],[w58,w14,w4,w1,w2,w3,w0],[w14,w75,w4,w1,w2,w3,w0],[w75,w4,w1,w2,w3,w0],[w105,w14,w4,w1,w2,w3,w0],[w14,w4,w1,w2,w26,w3,w0],[w14,w4,w1,w26,w3,w0],[w4,w1,w2,w26,w3,w0],[w4,w1,w26,w3,w0],[w171,w14,w4,w1,w2,w3,w0],[w14,w4,w20,w1,w2,w3,w0],[w14,w4,w20,w1,w3,w0],[w4,w20,w1,w2,w3,w0],[w4,w20,w1,w3,w0],[w14,w4,w1,w2,w3,w50,w0],[w4,w1,w2,w3,w50,w0],[w44,w14,w4,w1,w2,w3,w0],[w14,w4,w1,w2,w3,w45,w0],[w24,w14,w4,w1,w2,w3,w0],[w14,w4,w1,w15,w2,w3,w0],[w14,w4,w1,w2,w3,w0,w10],[w11,w14,w4,w1,w2,w3,w0],[w23,w14,w4,w1,w2,w3,w0],[w14,w4,w1,w2,w3,w0,w13],[w7,w14,w4,w1,w2,w3,w0],[w241,w4,w1,w2,w3,w0],[w24,w4,w1,w2,w45,w0],[w4,w1,w3,w45,w0,w10],[w11,w4,w1,w3,w45,w0],[w4,w1,w2,w3,w111,w0],[w4,w1,w2,w3,w0,w110],[w395,w4,w1,w2,w3,w0],[w121,w4,w1,w2,w3,w0],[w4,w1,w164,w2,w3,w0],[w102,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w92],[w86,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w85,w0],[w24,w4,w1,w3,w0,w10],[w11,w24,w4,w1,w3,w0],[w24,w7,w4,w1,w2,w0],[w116,w4,w1,w2,w3,w0],[w4,w1,w15,w2,w60,w3,w0],[w4,w1,w2,w60,w3,w0],[w396,w4,w1,w15,w2,w3,w0],[w11,w4,w1,w15,w3,w0],[w11,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w73,w0],[w23,w4,w1,w15,w2,w3,w0],[w23,w4,w1,w15,w2,w3],[w23,w4,w1,w2,w3,w0],[w4,w1,w15,w2,w3,w0,w10],[w4,w1,w15,w2,w3,w10],[w4,w1,w15,w3,w0,w10],[w4,w1,w15,w2,w3,w0,w13],[w7,w4,w1,w15,w2,w3,w0],[w25,w4,w1,w2,w3,w0,w10],[w25,w4,w1,w2,w3,w0],[w25,w1,w2,w3,w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_5 : LevelN true s8_T 6 s8_d_6_5 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1172 [1431904439252688976,4465358475335954486,4465414885419900818,4463876737518985104,17322865010768021985,279117889936618029,795487727537872687,3548257149097360886,5989210268099875807,16122954793222290928,17309500364763820563,17362669786551531565,4752910393905259487,4752689854853406556,3737709780544970587,2383041600526434801,12704473147651375027,4467257329339072437,11489776522349113634,4463405046850338297,3737860752459821635,4480515255654297072,5998220205039563743,2160268629475996639,13777142345410410339,8454404885674770711,4463438114421016337,2378834301547311491,1888098364027800688,16105450578104834241,2098106545775531825,17822934150092494732,16074777733052747309,12915748794961698370,16348017435397537269,3310677056277261810,4467064914396967455,16081841833367275762,3310412769788818483,4467346390710935518,13272635098386184452,9521774953038294512,2316559807475255332,13047736399531551026,10561594502142943008,2918935356962520562,2368633887453280267,3251027906972383481,17479193680312262440,15577380941783503933,12894614828461635851,4890790322967297520,3737775682361745300,16085946233368296949,12906741211321383473,1960401207114577147,2388917569087993011,451449904308286641,16106066299588653107,7151147348304722243,1842337062887375839,1165361238055735953,16073385819053964784,13094853494243717443,5228443938864628,4463704806016630258,5463743744123854771,16123799193868169987,8379394553802519875,11059003617569878033,4747681815423056145,1273204886081839462,16073682633045931889,4890655290568023107,3313182135146853277,11089056322720340265,4120223704769928521,2563438350266785545,11034825250863706425,1446787143898453265,1807418932115996932,3684105384111031369,4907112807991028018,1224998019015315516,4463367910401085777,3593694061050256356,16083782741158862382,4464605813970785363,2450650056131625573,6043596585015202450,17702510070311114024,16099856245306201405,3544942396406302755,17677496306913727825,14212780449887032637,10826539740490244610,8587789735870946463,5787395167638339056,3833992176601653983,2688988934467167521,3339511341231069874,1602706788172297643,3684548347511062005,9390623299519897379,9835971396179140786,4464551837594557945,4464863600549551958,18110064074973962085,7196489860385236425,4465445336150569783,2316248796459425574,10518302345402004036,17938169335209646114,2295759182490011197,16095007607874797050,10173052815130108737,17510560651556741855,518722348977699373,17343960491865857808,9423287381020292669,4912692578539844248,2533611379031727880,7196503891191105569,5320040070476585373,3310306954350633695,11413211287369453626,8349413373833509154,15437772603570732528,1306634888365019425,5034861162195780,17443128917219169041,2554631165031994941,17375486705828880273,9673160318256305981,8592294641624741583,7196619429720022903,4465727907423403518,8349611303193796519,16662741459901411885,6863920411464137970,80910722808877333,12336504247476585439,15507292882922587051,10061311684671746324,1780418657381687775,1617881972830466420,4463437841369601310,327409448]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_6 : List (List Nat) := [[w25,w1,w2,w3,w0],[w138,w1,w2,w3,w0,w10],[w81,w4,w1,w2,w3,w0],[w11,w4,w1,w2,w3,w0,w10],[w11,w4,w1,w2,w3,w10],[w23,w4,w1,w3,w0,w10],[w4,w1,w2,w3,w0,w10,w13],[w7,w4,w1,w2,w3,w0,w10],[w4,w1,w2,w112,w0,w10],[w30,w4,w1,w2,w3,w0],[w30,w4,w1,w2,w0,w10],[w30,w4,w1,w2,w0],[w133,w4,w1,w2,w3,w0],[w11,w4,w1,w41,w2,w3,w0],[w4,w1,w41,w2,w3,w0],[w11,w4,w397,w1,w2,w3,w0],[w4,w1,w15,w2,w3,w0],[w4,w1,w2,w3,w145,w0],[w4,w1,w2,w3,w0,w10],[w11,w23,w4,w1,w2,w3,w0],[w11,w23,w4,w1,w2,w3],[w11,w23,w4,w1,w3,w0],[w11,w4,w1,w2,w3,w0,w13],[w11,w7,w4,w1,w2,w3,w0],[w23,w78,w4,w1,w2,w3,w0],[w78,w4,w1,w2,w3,w0],[w23,w4,w29,w2,w3,w0],[w4,w1,w29,w2,w3,w0],[w4,w29,w2,w3,w0],[w23,w4,w37,w2,w3,w0],[w4,w37,w2,w3,w0],[w4,w1,w2,w3,w90,w0],[w23,w4,w1,w2,w3,w0,w13],[w7,w23,w4,w1,w2,w3,w0],[w4,w165,w1,w2,w3,w0,w13],[w4,w1,w2,w3,w0,w13,w43],[w166,w4,w1,w2,w3,w0,w13],[w56,w4,w1,w2,w3,w0,w13],[w56,w4,w1,w2,w3,w0],[w4,w1,w49,w2,w3,w0,w13],[w4,w1,w49,w2,w3,w0],[w4,w1,w2,w3,w0,w13,w110],[w86,w4,w1,w2,w3,w0,w13],[w122,w4,w1,w2,w3,w0,w13],[w122,w4,w1,w2,w3,w0],[w7,w4,w1,w2,w0,w13],[w163,w7,w4,w1,w2,w3,w0],[w7,w4,w1,w54,w2,w3,w0],[w4,w1,w54,w2,w3,w0],[w44,w7,w4,w1,w2,w3,w0],[w7,w4,w113,w1,w2,w3,w0],[w102,w7,w4,w1,w2,w3,w0],[w7,w4,w1,w2,w103,w3,w0],[w4,w1,w2,w103,w3,w0],[w121,w7,w4,w1,w2,w3,w0],[w7,w4,w1,w74,w2,w3,w0],[w4,w1,w74,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6_6 : LevelN true s8_T 6 s8_d_6_6 := levelStep_fast (nl := 927) (nx := s8_x_5) (decHints s8_P 1083 [1246781881098714615,4465182551110972811,9502477540495363976,8463850155371755705,17388778883812618975,9502403040774268733,13946334727033315162,1689939566868406649,1785745358993102366,17522927188799931919,17304804122644918385,17397822690392143730,9745210579952828205,16074054622456987127,1315370145050238307,9502346801988112792,4463372861636546846,4463374067840586182,10655352358009631190,6043604282563752720,7196588943698491672,17414105957358886706,1258564188491880509,16074787552520770839,6072341653494010195,5985619337604685648,6741706928270521650,4464497787012787703,17515929781990716697,1236306207157645698,17397712226420126123,4463586466263586621,6094460647697014569,7196559882170130263,17817641691123015509,2160245137755279685,17843030789442743101,2126788727985386557,12430819262477598754,17918840137245268035,802404060763449629,17924123172908818312,12829386120487358357,17500897089991925536,17428687857368841722,10655475134269229831,18249675371137929272,16111977291816318525,685818325017691666,3644294099370250975,11155302077142266386,3310317949462168728,10655272842366718170,11247939431190565786,16079283337683014676,16074808532315221091,18128078353451852115,1307578668739119421,18344251831350821393,1267250895102392125,17339948232825764879,4196777213414808125,18177055616603669471,17497643382312511805,18321733091815934525,17700236225751015382,11808157978561833533,2538970484255535607,12930361457892256580,16734806062150069758,8167908979689624543,1535854874901942544,8912355865514676503,1289188319615983431,3312212782978920727,3310991322822604758,9961382688839907083,16122025495181223415,921019065997062928,11808287664778826207,6531309614240068985,5888806093181546833,16076193310004978655,9502333406201452195,1537822540248192287,13780453713134032759,11677267451596611865,15122996847047627231,17372422194266497189,5848555221115992125,6036334933480154079,12046554249691222495,17659479528928128496,2537209109104638525,3596399018193429471,4466625108806332722,3827482711310983146,4464283148879126347,12899399747654311707,4464109426738853383,6133324013131521867,12889131837818617328,12992804333649870334,13020787309319761407,16090230394510848052,2584820161604532049,16075688889917764795,16727640226312169395,17440668802484395921,10462745019153515565,2159673794133310962,16075515167071526821,3426981658085200275,17421363662160638943,3535351012430822205,5868565332791333653,11485940344584551921,3731787217684348411,17351030110523940683,1004439253858639846,4676622874326523902,16103796896546534507,16347814978229498882,3580840133361155578,18353259039194886147,18103898493449626685,14114122575533686639,16081296478015835376,6873582740585789362,4340892732204762079,7367323632638615329,14114029107588513267,8606396580305649989,17658949620759220961,17781301095762695485,10105498806840687677,3886852271848431311,10989425491026246815,2482941287517142512,810069766744257171]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6 : List (List Nat) := ((s8_d_6_0 ++ (s8_d_6_1 ++ s8_d_6_2)) ++ ((s8_d_6_3 ++ s8_d_6_4) ++ (s8_d_6_5 ++ s8_d_6_6)))
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append (LevelN_append s8_l_6_0 (LevelN_append s8_l_6_1 s8_l_6_2)) (LevelN_append (LevelN_append s8_l_6_3 s8_l_6_4) (LevelN_append s8_l_6_5 s8_l_6_6)))
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 404 = s8_d_6.length := by decide +kernel
def s8_d_7_0 : List (List Nat) := [[w87,w4,w1,w2,w3,w0],[w27,w4,w1,w2,w3,w0],[w21,w4,w1,w2,w3,w0],[w48,w4,w1,w2,w3,w0],[w1,w2,w3,w9,w0],[w5,w1,w2,w3,w0],[w12,w4,w1,w2,w3,w0],[w22,w4,w1,w2,w3,w0],[w4,w34,w1,w2,w3,w0],[w4,w1,w2,w16,w3,w0],[w35,w4,w1,w2,w3,w0],[w17,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w8,w0],[w64,w4,w1,w2,w3,w0],[w4,w36,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 404) (nx := s8_x_6) (decHints s8_P 895 [11812942771780707332,18230587578115089974,16581694058043539940,13580536394946101249,14613055929823010407,16588572781346347508,12664421136161742642,5057050553796808607,7799955343108518900,1008312692703883294,360076194176165460,17304010592816283871,4903646899222957889,17585977854463468388,16441220636965097695,2181183973125009909,4247546407723273714,14199275332360139238,7706734774263423974,1589198927836430822,17380207032723869121,6200885537599584385,5075067631657742820,8207288018930702382,9659966382080489759,12319332094485861199,17676552610529557279,2290911521556668260,8427047730976643837,18383445619942253028,17524608905313275776,17429801431257291924,17690384652898792356,17587387995673015042,18122730813420247053,5700132981709942050,15344537445232255228,2253123577974023734,3671631267109428805,18324898853961266223,14487501546565545787,1365750005052600671,3887346309823224820,5041154981141471228,3419068499072884959,3683494105200943976,17996153493496556772,6902876827257913259,17715523891861885687,17311907336866586546,9953483219817853147,3673514524922935954,17294678397943454714,14262900239429754859,13798479704326795264,6854706723311190031,2376686772378007934,13518382299964837360,13063743781837664623,18137173654597497083,17829029697460157355,375752407823445413,6084104711599754799,8003405703786860607,17516135983390593878,16086010210326470444,89883767089339088,418603908420862976,562668491329949443,11607200236189048576,11902917397721034661,823877973888248767,12464221149184988494,10142708849572125807,1635444019135524,17453475998829770546,14769545026489677798,2472344507200061312,12752027290997301129,751820132825219320,17360529729257664735,17473700434531016461,16101065693245968141,16383639694933465840,7234580242343064418,17356792634357043230,251964016676576818,134882589440733407,16082387194590737201,16083468082663060481,9176071593969710593,2159615857678055414,17600049880393441232,7295603926048563095,2157224441466348646,848140579110993,6802706886618976735,3674941071212569571,2175239341306229507,531592697052031,11866736545875746564,5740206184875084711,58861203416203182,17294667047703347904,8985209099997667543,14660379930774175359,150781823]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := [[w4,w1,w2,w3,w0,w6],[w18,w4,w1,w2,w3,w0],[w14,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w45,w0],[w24,w4,w1,w2,w3,w0],[w4,w1,w15,w2,w3,w0],[w4,w1,w2,w3,w0,w10],[w11,w4,w1,w2,w3,w0],[w23,w4,w1,w2,w3,w0],[w4,w1,w2,w3,w0,w13],[w7,w4,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 404) (nx := s8_x_6) (decHints s8_P 805 [4255071787738707648,11271195898059929887,2440734900843953979,4322357179618303479,1067314563868770052,16068873878561616511,13679678215337017633,17550276135728832283,17451975304237387592,17668148901694267240,16076569867350826998,11753817901825636401,14059669803337102399,16128267607240623328,16169047676855127601,17294669475971603953,14388227446092829,12080254051214559375,11974983102962662011,16068947983971952943,8831409033155842032,17851582258500041615,6576859489912206365,18148062022952295924,17316868225434247048,5899492439819752733,16097305382583502580,10745011791657301841,16155737049649533407,6612706953716954545,16139706950655261215,412184210451050880,5404321610399158063,2158554145261202688,18397731255357579205,5415048538765592093,7234579679609577951,1006295509102388326,17367906773555426175,13987607898205127030,10584431031996456439,16389710862924509425,16112016752709328785,2766446462033140321,2175330150812606288,17458755730452657983,3904117189054952793,16079262395966831183,18054694504671099120,2158670300289643273,8205327851916751383,5195731778553219011,12648685568369565176,17926875151468460508,2159088267883980962,10157147186764128375,1124632479066426866,16110486485442967806,7052402210056120689,10580958798892102557,2342399533662117778,10484907249795987775,17735033768507507167,13627764210574233969,2159675963617530330,9358295436378627896,5152644952117679126,6293771106810662135,15055823778627406071,16095600178397837057,9358470258796466545,9358227695803571696,2158834035339681563,4504126524699309512,16138682203618287089,2159900291499946129,17888940230556376983,5268634946930616605,16110486397770528498,10781379540422960785,9880328593229749747,2544402110733416636,2736033590693179273,18072695708504863480,2159952238548587206,17951455728475934530,2159826942283346563,10511288409341943704,2159978626881756666,16797850555849503193,2157402202541363679,11664173978362175258,2160463241378127619,3835361927034646921,16135120458876579871,2300036149385591104,13357653731269866446,9185919232446493054,5859921373679285623,2160463241428271601,2158835134803074969,3904117190984332650,18401504007515683087,16138633747099381580,9952377253739952177,17341706250019806704,9358231796461845021,7646545445799861745,18420250147540541919,12817061954830964253,3691577252885765617,7369655244998029791,7718595480682541535,16071290843016180191,2160234546205686193,18280637802619199419,6800966755351259933,500434051066181171,3713203811702272319,7052553582285883635,17474493441221008947,3709310218004322333,13744414195]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := (s8_d_7_0 ++ s8_d_7_1)
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append s8_l_7_0 s8_l_7_1)
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 26 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[w4,w1,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 26) (nx := s8_x_7) (decHints s8_P 42 [14138203645239620829,5533868476571352166,15270007800852237727,3508297461046247106,15272588128618085183,58355]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 4557501185602309132
def s9_R : List Nat := [0,1,2,3,4,5]
def s9_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,2,6),(3,6,14),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,9,[3,4,5,0,1],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,9,[3,4,5,0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,14,16,17,30,33,40,46,59,61],[0,1,6,15,22,31,32,62,63])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,16384,65536,131072,1073741824,8589934592,1099511627776,70368744177664,576460752303423488,2305843009213693952]
def s9_QM : List Nat := [1,2,64,32768,4194304,2147483648,4294967296,4611686018427387904,9223372036854775808]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_9 : List (List Nat) := [[w4,w1,w2,w3,w0,w398]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_9 : LevelN true s9_T 9 s9_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [192480]) s9_cfg (LevelN_nil true s9_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 10 := lowSearch s9_B s9_l_9 (by decide +kernel)

def T_raw : Nat := 4557501185602309132
def wit : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s9_T) (V := 12) (p0 := 2) (p1 := 6) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) s9_B (by change LowN true s9_R s9_T 10; exact s9_L) h hlt

end PEqualNP.Outside.V_meta_128601__k12

theorem PEqualNP.Outside.V_meta_128601__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557501185602309132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557501185602309132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128601__k12.upper, PEqualNP.Outside.V_meta_128601__k12.lower⟩
