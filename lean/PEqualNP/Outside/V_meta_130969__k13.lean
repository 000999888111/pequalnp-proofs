import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130969__k13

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
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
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
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 &&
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

def s1_T : Nat := 0x606060606060606
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[1,0]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 3 [1]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[1,0,2,3]]
def s1_D3 : List (List Nat) := decS s1_W 1 [531]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [1582850]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[1,0]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x1063105314031033]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 2 [16]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[2,3,1,0]]
def s2_D3 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0xe8e8e8e8e8e8e8e8
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,64,128]
def s3_QM : List Nat := [1,2,4,16]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P3 : List (List Nat) := []
def s3_D3 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_I3 (by decide +kernel)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P2 : List (List Nat) := []
def s4_D2 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_I2 (by decide +kernel)
def s5_T : Nat := 0x26e026e026e026e
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y1 : SliceProp true s5_R s5_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y2 : SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],true) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y3 : SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,s5_y1,s5_y2,s5_y3,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[(0,1,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,512]
def s5_QM : List Nat := [1,16,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 11 11 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0x2222222222222222,0xcc00cc00cc00cc,0xffccffccffccffcc,0xaa00aa00aa00aa,0xa0a0a0a0a0a0a0a,0x8888888888888888,0x4c4c4c4c4c4c4c4c,0xecececececececec,0xf0c0f0c0f0c0f0c0,0xec00ec00ec00ec,0xf000f000f000f0],[0xffa0ffa0ffa0ffa0,0xaa22aa22aa22aa22,0x5f4c5f4c5f4c5f4c,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xaa0aaa0aaa0aaa0a,0x8a8a8a8a8a8a8a8a,0xccfcccfcccfcccfc,0xf0c0f0c0f0c0f0c,0xff30ff30ff30ff30,0x2a2a2a2a2a2a2a2a,0xffc0ffc0ffc0ffc0,0x88008800880088,0xcc44cc44cc44cc44,0x22002200220022,0xcceecceecceeccee],[0xaa88aa88aa88aa88,0xcc0ccc0ccc0ccc0c,0xff22ff22ff22ff22,0xff88ff88ff88ff88,0xa2a0a2a0a2a0a2a,0xf5c4f5c4f5c4f5c4,0x22a222a222a222a2]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 2 [0x995345593]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_X2 := toC16 s5_D2
set_option maxHeartbeats 0 in
theorem s5_N2 : 2 = s5_D2.length := by decide +kernel
def s5_P3 : List (List Nat) := [[11,12]]
def s5_D3 : List (List Nat) := decS s5_W 15 [0x2594012994491264,0x540ca124012ba431,0x4704541245940394,0x456403295401894,0x968435684031da4,4363585]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 2) (nx := s5_X2) (decH s5_P3 3 [1]) s5_cfg s5_I2 s5_N2 rfl (by decide +kernel)
def s5_X3 := toC16 s5_D3
set_option maxHeartbeats 0 in
theorem s5_N3 : 15 = s5_D3.length := by decide +kernel
def s5_P4 : List (List Nat) := [[1,0,3,2,11,18,21,23,24,5,16,20,25,19,6,13],[4,17,14,10,8,12,7,15,22]]
def s5_D4x0 : List (List Nat) := decS s5_W 32 [0x9503391257901245,0x91250312d950312c,0x391245704912503e,0x257012f950491240,0x69650a0312579031,0x312295031455312,0x552a0312503121a5,0x145403123a503119,0x957312650314a250,0x2565032196503128,0x503158503125a503,0x24503127a5036a12,0x7012095010984701,3246629]
set_option maxHeartbeats 0 in
theorem s5_I4x0 : LevelN true s5_T 4 s5_D4x0 := levelStep_fast (nl := 15) (nx := s5_X3) (decH s5_P4 63 [0x1190420101693009,0xb90094a999089792,0x3653919120229029,0x2017302761349402,0x1e928d9591595c90,249]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_D4x1 : List (List Nat) := decS s5_W 8 [0x2557032195312685,0xa031250124295703,0x2501209650124659,696369]
set_option maxHeartbeats 0 in
theorem s5_I4x1 : LevelN true s5_T 4 s5_D4x1 := levelStep_fast (nl := 15) (nx := s5_X3) (decH s5_P4 14 [0x2086491392153871]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_D4 : List (List Nat) := (s5_D4x0 ++ s5_D4x1)
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := (LevelN_append s5_I4x0 s5_I4x1)
def s5_X4 := toC16 s5_D4
set_option maxHeartbeats 0 in
theorem s5_N4 : 40 = s5_D4.length := by decide +kernel
def s5_P5 : List (List Nat) := [[1,3,0,2,27,31,28,35,9,44,33,23,29,36,45,34],[4,39,48,40,41,49,6,43,8,22,25,26,50,47,17,46],[11,7,37,30,38,16,18,19,12,24,20,32,14,21,13,15],[42]]
def s5_D5 : List (List Nat) := decS s5_W 11 [0x550312195031a925,0x5012094012440312,0x3124570312503128,0x950312b950312650,12582]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 40) (nx := s5_X4) (decH s5_P5 151 [0x2410132a0101a20,0x10419094263a301,0x69594939292474a3,0x979392797a6a5a01,0xc9b98aa921212998,0x9d94920d90aa79a6,0xbab9895909e9323a,0x1ea808daca053872,0x129231b0bfa0153,0x350f9032b2610101,0xa53f9e9c9996919,0x20101034b0103b20,0x100a301017b6b05b]) s5_cfg s5_I4 s5_N4 rfl (by decide +kernel)
def s5_X5 := toC16 s5_D5
set_option maxHeartbeats 0 in
theorem s5_N5 : 11 = s5_D5.length := by decide +kernel
def s5_P6 : List (List Nat) := [[0,3,2,12,13,18,14,15,16,11,20,17,19,21]]
def s5_D6 : List (List Nat) := decS s5_W 1 [12580]
set_option maxHeartbeats 0 in
theorem s5_I6 : LevelN true s5_T 6 s5_D6 := levelStep_fast (nl := 11) (nx := s5_X5) (decH s5_P6 19 [0x1910980207165403,0x49139292]) s5_cfg s5_I5 s5_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_I6 (by decide +kernel)
def s6_T : Nat := 0xe8aae8aae8aae8aa
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s6_y0 : SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s6_B s3_B s3_L (by decide +kernel)
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_y0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,128,2048,8192,16384,32768]
def s6_QM : List Nat := [1,4,16,64,256,512,1024,4096]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x4444444444444444,0x5050505050505050,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0x3030303030303030,0xfafafafafafafafa],[0xecececececececec,0x7070707070707070,0xf8f8f8f8f8f8f8f8,0xe0e0e0e0e0e0e0e0,0x3232323232323232,0xf300f300f300f300,0x4c4c4c4c4c4c4c4c,0xfa00fa00fa00fa00,0xe0e0e0e0e0e0e0e,0x7700770077007700,0x5f005f005f005f00,0xcf00cf00cf00cf00,0xee00ee00ee00ee00,0xc8c8c8c8c8c8c8c8]]
def s6_P3 : List (List Nat) := []
def s6_D3 : List (List Nat) := decS s6_W 15 [0x9104310894327904,0x4320b943a910439,0xe92104320d94c921,0x100a435404310f94,0x10422a1042101a42,0x324a0423a]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_X3 := toC16 s6_D3
set_option maxHeartbeats 0 in
theorem s6_N3 : 15 = s6_D3.length := by decide +kernel
def s6_P4 : List (List Nat) := [[10,3,2,0,11,4,9,14,6,1,7,12,13,15,5,8]]
def s6_D4 : List (List Nat) := decS s6_W 12 [0x7105321065321405,0x5321009532108532,0x1053210295321019,0x2104953210395352,0x369210532105953]
set_option maxHeartbeats 0 in
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep_fast (nl := 15) (nx := s6_X3) (decH s6_P4 17 [0x2919090876543210,0x69594939]) s6_cfg s6_I3 s6_N3 rfl (by decide +kernel)
def s6_X4 := toC16 s6_D4
set_option maxHeartbeats 0 in
theorem s6_N4 : 12 = s6_D4.length := by decide +kernel
def s6_P5 : List (List Nat) := [[2,3,4,5,9,12,10,6,0,1,8,7,11]]
def s6_D5 : List (List Nat) := decS s6_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s6_I5 : LevelN true s6_T 5 s6_D5 := levelStep_fast (nl := 12) (nx := s6_X4) (decH s6_P5 13 [0x9291909876543210,3]) s6_cfg s6_I4 s6_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_I5 (by decide +kernel)
def s7_T : Nat := 0x2828282828282828
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32]
def s7_QM : List Nat := [1,2,4,16,64,128]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0x8888888888888888,0x2222222222222222]]
def s7_P1 : List (List Nat) := []
def s7_D1 : List (List Nat) := decS s7_W 2 [6562642]
set_option maxHeartbeats 0 in
theorem s7_I1 : LevelN true s7_T 1 s7_D1 := levelStep_fast (nl := 0) (nx := []) (decH s7_P1 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_X1 := toC16 s7_D1
set_option maxHeartbeats 0 in
theorem s7_N1 : 2 = s7_D1.length := by decide +kernel
def s7_P2 : List (List Nat) := [[1,0]]
def s7_D2 : List (List Nat) := decS s7_W 4 [0x2063205310431033]
set_option maxHeartbeats 0 in
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := levelStep_fast (nl := 2) (nx := s7_X1) (decH s7_P2 3 [1]) s7_cfg s7_I1 s7_N1 rfl (by decide +kernel)
def s7_X2 := toC16 s7_D2
set_option maxHeartbeats 0 in
theorem s7_N2 : 4 = s7_D2.length := by decide +kernel
def s7_P3 : List (List Nat) := [[2,3,0,1]]
def s7_D3 : List (List Nat) := decS s7_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 4) (nx := s7_X2) (decH s7_P3 4 [12816]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0x28ec28ec28ec28ec
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y1 : SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_y2 : SliceProp true s8_R s8_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,s8_y1,s8_y2,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,2048,8192]
def s8_QM : List Nat := [1,2,16,256,512,1024,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0x3030303030303030,0xcf00cf00cf00cf00,0x2a2a2a2a2a2a2a2a]]
def s8_P3 : List (List Nat) := []
def s8_D3 : List (List Nat) := decS s8_W 2 [0x3108417024]
set_option maxHeartbeats 0 in
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_X3 := toC16 s8_D3
set_option maxHeartbeats 0 in
theorem s8_N3 : 2 = s8_D3.length := by decide +kernel
def s8_P4 : List (List Nat) := [[2,5,3,0,4]]
def s8_D4 : List (List Nat) := decS s8_W 3 [0x1026510524310425,3]
set_option maxHeartbeats 0 in
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep_fast (nl := 2) (nx := s8_X3) (decH s8_P4 5 [274960]) s8_cfg s8_I3 s8_N3 rfl (by decide +kernel)
def s8_X4 := toC16 s8_D4
set_option maxHeartbeats 0 in
theorem s8_N4 : 3 = s8_D4.length := by decide +kernel
def s8_P5 : List (List Nat) := [[2,4,1,6,0,5]]
def s8_D5 : List (List Nat) := decS s8_W 1 [200740]
set_option maxHeartbeats 0 in
theorem s8_I5 : LevelN true s8_T 5 s8_D5 := levelStep_fast (nl := 3) (nx := s8_X4) (decH s8_P5 6 [5517840]) s8_cfg s8_I4 s8_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_I5 (by decide +kernel)
def s9_T : Nat := 0x24e024e024e024e
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_y1 : SliceProp true s9_R s9_T (0xff00ff00ff00ff,3,[1,0,2],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,s9_y1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,64,512]
def s9_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s9_P3 : List (List Nat) := []
def s9_D3 : List (List Nat) := decS s9_W 2 [0x2105431044]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_X3 := toC16 s9_D3
set_option maxHeartbeats 0 in
theorem s9_N3 : 2 = s9_D3.length := by decide +kernel
def s9_P4 : List (List Nat) := [[0,2,1,3]]
def s9_D4 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep_fast (nl := 2) (nx := s9_X3) (decH s9_P4 4 [12816]) s9_cfg s9_I3 s9_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_I4 (by decide +kernel)
def s10_T : Nat := 0x28002800280028
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32]
def s10_QM : List Nat := [1,2,4,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 16383 2 14 16384 16385 0xfffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s10_P4 : List (List Nat) := [[0]]
def s10_D4 : List (List Nat) := decS s10_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := levelStep_fast (nl := 0) (nx := []) (decH s10_P4 1 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_I4 (by decide +kernel)
def s11_T : Nat := 0x2aea2aea2aea2aea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s11_y0 : SliceProp true s11_R s11_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_y0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s11_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P3 : List (List Nat) := [[0]]
def s11_D3 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_I3 (by decide +kernel)
def s12_T : Nat := 0x284cec00284cec
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,5,13),(4,2,18)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false),(0xcccccccccccccccc,6,[4,2,3,0],true),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xffff0000ffff,4,[1,0,2,3],false),(0xf000f000f000f0,3,[0,1,4],false),(0xaaaa0000aaaa,3,[1,2,3],false),(0xf0f00000f0f0,3,[1,0,3],false),(0xff000000ff0000,4,[0,1,2],false),(0xaaaa0000aaaa0000,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0xcccccccccccccccc,6,[4,2,3,0],true) := mkSlice (w := 2) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y3 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y4 : SliceProp true s12_R s12_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y5 : SliceProp true s12_R s12_T (0xffff0000ffff,4,[1,0,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y6 : SliceProp true s12_R s12_T (0xf000f000f000f0,3,[0,1,4],false) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y7 : SliceProp true s12_R s12_T (0xaaaa0000aaaa,3,[1,2,3],false) := mkSlice (w := 1) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y8 : SliceProp true s12_R s12_T (0xf0f00000f0f0,3,[1,0,3],false) := mkSlice (w := 4) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y9 : SliceProp true s12_R s12_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y10 : SliceProp true s12_R s12_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s12_B s1_B s1_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,s12_y3,s12_y4,s12_y5,s12_y6,s12_y7,s12_y8,s12_y9,s12_y10,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(8,[]),(6,[]),(1,[]),(3,[]),(7,[]),(4,[]),(5,[]),(2,[]),(10,[]),(2,[(0,1,2)]),(1,[(2,1,2)]),(1,[(0,0,1)]),(3,[(2,1,3)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(0,[]),(2,[(0,1,3)]),(0,[(2,0,3),(3,4,1)]),(1,[(0,0,1),(1,4,2)]),(0,[(0,0,2),(3,4,1)]),(1,[(3,0,1)]),(0,[(2,0,3),(2,0,2)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(1,[(1,0,1)]),(0,[(0,0,2),(1,1,4),(3,3,5)]),(0,[(0,0,2)]),(0,[(0,0,1),(2,4,3)]),(1,[(1,1,2),(0,1,2)]),(2,[(3,1,2)]),(0,[(2,1,3),(3,4,0)]),(0,[(0,0,2),(1,1,4)]),(1,[(1,0,1),(0,4,3)]),(1,[(0,1,2)]),(0,[(0,0,2),(1,3,4)]),(1,[(0,0,1),(3,4,3)]),(0,[(0,1,2),(3,4,0)]),(0,[(0,0,2),(1,1,2)]),(1,[(3,0,2)]),(0,[(2,2,3)]),(1,[(2,0,2)]),(0,[(3,1,2),(3,4,0)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,1,3)]),(1,[(1,0,2),(0,4,1)]),(0,[(2,0,2),(2,1,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,4,0)]),(0,[(3,1,2),(1,4,3)]),(0,[(2,1,3)]),(0,[(2,2,3),(2,1,3)]),(0,[(0,1,2),(1,4,3)]),(0,[(3,1,2)]),(4,[(2,2,3)]),(0,[(2,0,1)]),(0,[(0,0,1),(1,4,3)]),(1,[(2,1,2),(3,4,3)]),(2,[(0,1,2),(3,4,0)]),(3,[(0,1,3)]),(0,[(1,1,3),(0,0,1)]),(1,[(3,1,2)]),(4,[(1,2,3)]),(0,[(0,0,1),(2,1,3)]),(0,[(0,0,2),(2,1,3)]),(0,[(2,0,1),(1,4,3)]),(0,[(2,0,1),(2,1,3)]),(0,[(2,0,3)]),(0,[(2,0,2),(2,1,3),(2,0,3)]),(0,[(2,1,3),(2,0,3)]),(0,[(2,0,2),(0,0,2)]),(0,[(0,0,2),(2,0,2),(2,5,1)]),(1,[(1,0,1),(2,4,2)]),(0,[(0,0,2),(1,1,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,10,11,14,19,21],[0,1,4,8,9,12,13,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,1024,2048,16384,524288,2097152]
def s12_QM : List Nat := [1,2,16,256,512,4096,8192,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 75 75 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccc0000cccc0000,0xcc00cc00cc00cc,0xf000f000f000f0,0xcccc0000cccc,0xc0c0c0c0c0c0c0c0,0xc000c000c000c0,0xf030f030f030f030,0xaa2aaa2aaa2aaa2a,0xf0f00000f0f00000,0xf0fcf0fcf0fcf0fc,0xffc0ffc0ffc0ffc0],[0xc0ccccc0c0ccccc,0xa0a8a0a8a0a8a0a8,0xf0f00000f0f0000,0xff000000ff0000,0xffffff00ffffff00,0xc0c00000c0c00000,0xffc0ff00ffc0ff00,0xa8a8a0a0a8a8a0a0,0xfff0fff0fff0fff0,0xc0c0ccccc0c0cccc,0x3030f0f03030f0f0,0xfff0ff00fff0ff00,0xc000c000c000c,0xf0f00000f0f0,0xc0c0c0c0c0c0c0c,0xffccff00ffccff00],[0xff0fff00ff0fff00,0xcc000000cc0000,0x3f3f00003f3f0000,0x2a2aaaaa2a2aaaaa,0xfffff0f0fffff0f0,0xf0f03030f0f03030,0xfcfcf0f0fcfcf0f0,0xc0c00000c0c0,0xf0000000f00000,0xff00f000ff00f0,0xaaaaa0a0aaaaa0a0,0xff330000ff330000,0xf0f0f000f0f0f000,0xffffc0c0ffffc0c0,0x3000f0003000f0,0xf0c0f000f0c0f000],[0xfc00f000fc00f0,0xf03cf03cf03cf03c,0x44444c4c44444c4c,0x2a002a002a002a,0xa020a020a020a020,0xa800a000a800a0,0xa028a028a028a028,0xcccc0c0ccccc0c0c,0xff0cff0cff0cff0c,0xf0f0fcfcf0f0fcfc,0xff0f0000ff0f0000,0xccc0ccc0ccc0ccc0,0xccccc0c0ccccc0c0,0xcc0ccc0ccc0ccc0c,0xcccccc00cccccc00,0xf3f30000f3f30000],[0xc0c00000c0c0000,0xfff00000fff00000,0xc000cc00c000cc,0xc0cccc00c0cccc,0xfcf00cc0fcf00cc,0xccfc00f0ccfc00f0,0xff0cffccff0cffcc,0xc00cc000c00cc,0xccccc000ccccc,0xc0c0ccc0c0c0ccc,0xffc0ffccffc0ffcc,0xc0c0c000c0c0c000,0xcc0ccccccc0ccccc,0xccc0cc00ccc0cc00,0xf0f0ccccf0f0cccc,0xff0cff00ff0cff00],[0xff3fff00ff3fff00,0xf3f3f300f3f3f300,0x3f3f3f003f3f3f00,0x303030f0303030f0,0xf0fc00ccf0fc00cc,0xfff3ff00fff3ff00,0x3f3fc0c03f3fc0c0,0xaa2aaa22aa2aaa22,0xa800a000a800a000]]
def s12_P2 : List (List Nat) := []
def s12_D2 : List (List Nat) := decS s12_W 1 [121731]
set_option maxHeartbeats 0 in
theorem s12_I2 : LevelN true s12_T 2 s12_D2 := levelStep_fast (nl := 0) (nx := []) (decH s12_P2 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_X2 := toC16 s12_D2
set_option maxHeartbeats 0 in
theorem s12_N2 : 1 = s12_D2.length := by decide +kernel
def s12_P3 : List (List Nat) := [[75]]
def s12_D3 : List (List Nat) := decS s12_W 7 [0x398418b284897684,0x410db440bbab4159,0x1891984359bcb4]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 1) (nx := s12_X2) (decH s12_P3 1 [0]) s12_cfg s12_I2 s12_N2 rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 7 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[79,76,75,81,77,80,78,72,27]]
def s12_D4 : List (List Nat) := decS s12_W 21 [0xb5418b0252927685,0x8541292795135e99,0xd51302d0d559276,0x395469303954130e,0x85305e9f0d541290,0x39543039ab513896,0x9754108919541590,0x968541039bb5105e,0x9219854089765133,0x5e9cb512923a8515,48]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 7) (nx := s12_X3) (decH s12_P4 21 [0x4246304062325710,545073]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 21 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[0,1,5,3,7,6,82,83,93,94,75,34,79,17,2,30],[37,87,91,76,88,80,9,89,85,23,69,20,78,92,81,90],[29,86,58,77,33,84,95,59,27,73,11,15,13]]
def s12_D5x0 : List (List Nat) := decS s12_W 32 [0x13029c6413092796,0x1302ac647a302664,0x1302bc6130525b64,0x30a2664d93009264,0x3039546930219641,0x30aa541290219641,0x30396613cc052641,0x23a641590219641,0x5264dc130264129,0xaea64d913026133b,0x2642a3027613029,0xec6132926864136b,0x2fc613051b541302,0x326861305e954130,0x27b64130200d6159,0xaa64130093961305,4272137]
set_option maxHeartbeats 0 in
theorem s12_I5x0 : LevelN true s12_T 5 s12_D5x0 := levelStep_fast (nl := 21) (nx := s12_X4) (decH s12_P5 61 [0xa69635940255a493,0x8917926979a8a7a6,0x9309a98b9a989997,0x29401d951930091c,0x9129129daca1baaa,0xea6530390af98e]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5x1 : List (List Nat) := decS s12_W 32 [0xda05276469009276,0xd1302610521a761,0x30d26413020d2641,0x7b54130391964130,0x2768530520b53052,0xb130c9264d930253,0xa130526413279664,0x902996413040d262,0x63a8641308966412,0x9861350d49026132,0x2660d13052613261,0x25413039767a1305,0x5261352795d9305,0x26470d13026136b,0x6b946930264180d3,0x64590276641021a7,0x4130290d]
set_option maxHeartbeats 0 in
theorem s12_I5x1 : LevelN true s12_T 5 s12_D5x1 := levelStep_fast (nl := 21) (nx := s12_X4) (decH s12_P5 40 [0x90b1fa67494040e9,0x92a21a019391a30d,0x91b4af959b943a0c,0x394a22a282b990a0]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5x2 : List (List Nat) := decS s12_W 12 [0x1302a0d6413025b6,0x9027664149290264,0xd302640092a97642,0xc9264693027641b0,0xa54c0d130261300a,0xa25d91305261305a,4944]
set_option maxHeartbeats 0 in
theorem s12_I5x2 : LevelN true s12_T 5 s12_D5x2 := levelStep_fast (nl := 21) (nx := s12_X4) (decH s12_P5 8 [0x27923b1903a1]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
def s12_D5 : List (List Nat) := (s12_D5x0 ++ (s12_D5x1 ++ s12_D5x2))
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := (LevelN_append s12_I5x0 (LevelN_append s12_I5x1 s12_I5x2))
def s12_X5 := toC16 s12_D5
set_option maxHeartbeats 0 in
theorem s12_N5 : 76 = s12_D5.length := by decide +kernel
def s12_P6 : List (List Nat) := [[0,1,5,9,2,4,11,10,13,7,12,16,6,3,15,8],[14,22,26,21,31,83,85,19,38,76,150,79,116,145,75,18],[143,67,131,139,98,95,111,70,24,35,82,109,47,122,77,135],[118,33,108,64,107,120,52,36,65,29,128,119,90,124,94,89],[126,92,32,39,99,115,137,142,136,141,71,102,97,23,105,43],[110,146,61,62,63,80,125,57,106,81,101,104,114,55,66,96],[87,113,84,78,50,45,91,86,93,117,60,49,88,40,140,74],[134,148,149,130,112,144,138,147,46,103,123,133,127,100,53,20],[121,132,129]]
def s12_D6x0 : List (List Nat) := decS s12_W 32 [0xca02864130092197,0x300a264130eb2613,0x521a64f910092641,0x299671302786130,0x4902713490286413,0x9274691302642a13,0x61da30526413009c,0x641025a764100927,0x64302a9761349052,0x646a130264fb1302,0x8641302196130527,0x646a13052710c302,0x647a1302641c1302,0x6f913028613052a9,0x741302796413028a,0x30263a7469130092,0x4130268a741]
set_option maxHeartbeats 0 in
theorem s12_I6x0 : LevelN true s12_T 6 s12_D6x0 := levelStep_fast (nl := 76) (nx := s12_X5) (decH s12_P6 323 [0x801907c90b450dfa,0x3149101310193080,0xd0a70d69560d101,0x291a091b29529098,0x595b0d5a0d7590d5,0x91a92a101891a957,0xb8063b0602b18918,0x94b0ac0d4083a063,0x1935d0d31905b1b4,0x97594a7597e0d020,0x89f0dfa0939096bc,0xb11d18b27b701d5a,0x21d16a9b19919918,0xbb75ab54676ab31d,0x48a4648a47a7641d,0x19119214648a4046,0xb101010db10cb9a1,0xb139146451d017ad,0xb0790aa61d10790e,0xb9b0fb1062a71d1f,0x9491d81d0c010612,0x60c0939097c9e9d,0x2101010293808029,0x5b4b1d20202a1d49,0x20202040401c0a49,0x59c1d01020202020,0x102012028080590,0x8bad1d69193909f9,0x199a092c195af919,0x4c3c46749bbc978,36985]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x1 : List (List Nat) := decS s12_W 32 [0x30092ea74130c926,0x303c2641302c2641,0x9027741302619741,0x4c26b91305264134,0x52641305c264130,0x7fa7ba130526f913,0x741300924a741302,0x4302766b9413025a,0x92774130092a97,0x20b541305277413,0x302fa61305c92643,0x301b541349026741,0x3026b94130092741,0xa026416c302642b1,0x52854133b026413c,0x300927130528a613,0x42b1302674b41]
set_option maxHeartbeats 0 in
theorem s12_I6x1 : LevelN true s12_T 6 s12_D6x1 := levelStep_fast (nl := 76) (nx := s12_X5) (decH s12_P6 246 [0xf1d2a92f9e1d2f92,0x3919112d1926902d,0x9093909759522d5c,0x3990599355975955,0x59432de950399599,0x42d03ca0107cd96c,0x9394649c4108c790,0x90379052d5da3640,0x610159159162d037,0x10199101acbc1ac1,0x1391391cacc016a0,0xdc0ea61672d39139,0x13a06ea046eaec1,0x1aa4154a44977a01,0x1cc35303101fc410,0xd92d19a1982d2a92,0x1b2d49211916aa2,0xc4900d5bac2d2021,0x2d2dda6bbc05302,0x3269e2d251920102,0x3df2dda38080319,0x2020110d010d038c,0x2009397b10202791,0]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6x2 : List (List Nat) := decS s12_W 17 [0x1329026415930267,0x13021a6413029a64,0x4900927130527c64,0x52996130524a6413,0x9026713029986130,0x8541349027974132,0x302648c130261326,0x2641300929a742a1,0x4130271976a1305]
set_option maxHeartbeats 0 in
theorem s12_I6x2 : LevelN true s12_T 6 s12_D6x2 := levelStep_fast (nl := 76) (nx := s12_X5) (decH s12_P6 156 [0x969dc20d13de946c,0x3909b97d90bb9e94,0x23d12924b00db909,0xa169189a91229269,0x11a292fc189a989a,0x491391391292033d,0x101313131313135a,0x201c11a291291292,0x8329838329383129,0xc496930d3cd94030,0x20d7c40d0809309e,0x923a040d49030d4c,0xd53d2020250243d4,0xc102ca0cbba73d63,0x2a83d17901010eb5,0x44ab993d9cb9]) s12_cfg s12_I5 s12_N5 rfl (by decide +kernel)
def s12_D6 : List (List Nat) := (s12_D6x0 ++ (s12_D6x1 ++ s12_D6x2))
theorem s12_I6 : LevelN true s12_T 6 s12_D6 := (LevelN_append s12_I6x0 (LevelN_append s12_I6x1 s12_I6x2))
def s12_X6 := toC16 s12_D6
set_option maxHeartbeats 0 in
theorem s12_N6 : 81 = s12_D6.length := by decide +kernel
def s12_P7 : List (List Nat) := [[4,0,3,9,8,1,7,135,18,11,12,25,16,95,102,2],[10,107,42,127,22,119,145,54,82,146,147,68,150,121,128,56],[6,89,120,83,79,123,88,144,130,122,28,124,90,117,113,100],[116,94,41,91,44,101,81,51,112,14,77,78,99,111,139,105],[148,140,106,138,131,92,132,133,24,104,85,75,86,137,108,153],[141,142,97,93,126,87,143,80,154,136,96,76,129,17,110,125],[155,114,118,98,48,109,151,149,103,84,152,115,134]]
def s12_D7 : List (List Nat) := decS s12_W 15 [0x41302996413024a6,0x6413025a64130266,0x2641300926413028,0x2a9613052541305,0xa413026130285413,0x4f9130264130276b,0xb941302641349026]
set_option maxHeartbeats 0 in
theorem s12_I7 : LevelN true s12_T 7 s12_D7 := levelStep_fast (nl := 81) (nx := s12_X6) (decH s12_P7 333 [0xb90c9313291c3b93,0x3c2c0390e9030d91,0x10a6f93910e92901,0x5c494c422a10391a,0xcac1599c28c7c6c0,0x15a4a423a12422ab,0xc07a04cc0206a0f9,0x235699a58a0206ad,0xaa127321231ec303,0xd10d00d79202fc1a,0xd7a40d8930d4920,0xaba07920270d60d5,0x21b0bfa79c9eadac,0xd90d180d50508951,0x3b2b5127121595a0,0x1b6b185b180ad94b,0xd8e0dd0dc0db0d72,0x919b18b7b8201df0,0x95990b9b10a91995,0x1d11d172bbab6b19,0xd31d3dbcb13a2bb2,0x303010251d4b1041,0x94971deb61d1341,0xd691a991d0481d69,0x4098a009dacaeba1,0xfb40409db18b2b4a,0xc1d04ba0b1dab401,0x404010405cb17b52,0xe1d198962901d1d0,0x3b65a191190eaf1d,0x1a9612d02d119aa1,0x49a0cfa3101fb010,0x43032d340c22d5b3,835]) s12_cfg s12_I6 s12_N6 rfl (by decide +kernel)
def s12_X7 := toC16 s12_D7
set_option maxHeartbeats 0 in
theorem s12_N7 : 15 = s12_D7.length := by decide +kernel
def s12_P8 : List (List Nat) := [[3,8,17,80,78,77,81,82,79,84,87,86,88,85,75,76],[89,83]]
def s12_D8 : List (List Nat) := decS s12_W 1 [4272165]
set_option maxHeartbeats 0 in
theorem s12_I8 : LevelN true s12_T 8 s12_D8 := levelStep_fast (nl := 15) (nx := s12_X7) (decH s12_P8 20 [0x9191098765014032,0x8979695949392]) s12_cfg s12_I7 s12_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_I8 (by decide +kernel)
def s13_T : Nat := 0xeae8eae8eae8eae8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P4 : List (List Nat) := [[0]]
def s13_D4 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_I4 (by decide +kernel)
def s14_T : Nat := 0xeae8eaaaeae8eaaa
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1),(2,4,2)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,1),(0,4,3)]),(0,[(1,0,2),(0,4,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(3,4,3)]),(0,[(0,0,1),(3,4,3)]),(0,[(2,1,2),(3,4,3)]),(0,[(1,0,2),(0,4,1)]),(0,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(3,4,2)]),(0,[(0,0,2),(3,4,1)]),(0,[(3,1,2),(3,4,3)]),(0,[(0,2,3)]),(0,[(0,1,3)]),(0,[(0,1,2),(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(3,2,3)]),(0,[(1,1,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(3,0,2)]),(0,[(3,0,1)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(1,0,1)]),(0,[(0,0,1)]),(1,[(1,1,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(0,0,1),(1,4,3)]),(0,[(3,0,3)]),(1,[(2,0,3)]),(0,[(0,0,3)]),(0,[(1,0,2),(2,4,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[1]],[1,3,5,7,9,11,13,14,15,19,21,22,23,25,27,29,30,31],[0,2,4,6,8,10,12,16,17,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,128,512,2048,8192,16384,32768,524288,2097152,4194304,8388608,33554432,0x8000000,0x20000000,0x40000000,0x80000000]
def s14_QM : List Nat := [1,4,16,64,256,1024,4096,65536,131072,262144,1048576,16777216,67108864,0x10000000]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 39 39 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xc8c8c8c8c8c8c8c8,0xff88ff88ff88ff88,0xfafafafafafafafa,0x8888888888888888,0x4444444444444444,0xfcfcfcfcfcfcfcfc,0xf8f8f8f8f8f8f8f8,0xf0f00000f0f0000,0xeeeeeeeeeeeeeeee],[0xffccff00ffccff00,0x7777000077770000,0xff0cff0cff0cff0c,0xcccc0000cccc0000,0xfa00fa00fa00fa,0xf3f30000f3f30000,0x2222222222222222,0x3232323232323232,0xfafa0000fafa0000,0x7070707070707070,0xaaaa0000aaaa0000,0x3333000033330000,0xff55ff00ff55ff00,0x5050505050505050,0x5555000055550000,0xffff8888ffff8888],[0xfafa0000fafa,0xf0f00000f0f00000,0xfff0ff00fff0ff00,0x3c3c3c3c3c3c3c3c,0xa0a0a0a0a0a0a0a0,0x303000003030000,0xffff0c0cffff0c0c,0x3030303030303030,0xeaeaeaeaeaeaeaea,0x4040404040404040,0xa0a0a0a0a0a0a0a,0xfcfcf0f0fcfcf0f0,0xfcfc0000fcfc0000,0x202020202020202,0xa8a8a8a8a8a8a8a8,0x5f5f00005f5f0000],[0x6666666666666666,0xcfcf0000cfcf0000,0xff30ff30ff30ff30,0xfffcff00fffcff00,0xffa8ffa8ffa8ffa8,0x5757000057570000,0xa0a00000a0a0000,0xa0a0aaaaa0a0aaaa,0xc0c00000c0c0000,0xc0c0ccccc0c0cccc,0xafafaaaaafafaaaa,0xcfcfcccccfcfcccc,0x1010101010101010,0x1111000011110000,0xdcdcdcdcdcdcdcdc,0xddddccccddddcccc],[0x5454545454545454,0x8080808080808080,0x808080808080808,0x8888000088880000,0xf2f2f2f2f2f2f2f2,0x4444cccc4444cccc,0x2a2a2a2a2a2a2a2a,0xa2a2a2a2a2a2a2a2,0x2222aaaa2222aaaa,0xaeaeaeaeaeaeaeae,0xfefefefefefefefe,0xd0d0d0d0d0d0d0d0,0xdddd0000dddd0000,0xeeeeaaaaeeeeaaaa,0x5050000050500000,0xc0c00000c0c00000],[0x8c8c8c8c8c8c8c8c,0x8888cccc8888cccc,0xfafaf0f0fafaf0f0,0xafaf0000afaf0000,0x3f3f00003f3f0000,0x3030f0f03030f0f0,0xececeeeeececeeee,0xffa0ffaaffa0ffaa,0xf200f200f200f2,0xfa000000fa,0xf8f8f0f0f8f8f0f0,0xe0e0f0f0e0e0f0f0,0xff11ff00ff11ff00,0xffffff0cffffff0c,0xff0cff00ff0cff00,0x4c4c44444c4c4444],[0xf1f1f0f0f1f1f0f0,0xff10ff10ff10ff10,0xecececececececec,0xf3000000f30000,0x2a2aaaaa2a2aaaaa,0xea00ea00ea00ea,0xffffff88ffffff88,0xff80ff80ff80ff80,0xff08ff08ff08ff08,0x7070f0f07070f0f0,0xff88ff00ff88ff00,0xe2e2e2e2e2e2e2e2,0xc8c8c0c0c8c8c0c0,0xcf00cc00cf00cc,0xaa000000aa0000,0x33000000330000],[0x77000000770000,0xffa0ffa0ffa0ffa0,0xfa000000fa0000,0x7373000073730000,0x7f7f00007f7f0000,0xff8cff8cff8cff8c,0xff50ff00ff50ff00,0xfe00fe00fe00fe,0xf2f20000f2f20000,0xeaeaaaaaeaeaaaaa,0xfefe0000fefe0000,0xacacacacacacacac,0xeaea0000eaea0000,0xffddff00ffddff00,0xffc0ff00ffc0ff00,0xf7f70000f7f70000],[0xefef0000efef0000,0x3232303032323030,0xfa00f000fa00f0,0xff3cff3cff3cff3c,0xe8e8e8e8e8e8e8e8,0xe0e0e0e0e0e0e0e0,0xc3c30000c3c30000]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 12 [0x5041a3d5043706b4,0x95059413b3d041ab,0x438b70418c3d047,0xd3d504350cb419a7,0x1bb50419b7043]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 12 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[43,42,50,47,16,46,41,56,39,44,49,45,32,51,61,57],[40,48]]
def s14_D4x0 : List (List Nat) := decS s14_W 32 [0x1e0d2405132d0d05,0x1240f0d56a349405,0x5320e97a53406b65,0x240b97a5240b901d,0x513701b51370ba5,0x690518202953c925,0x247b51311d405182,0x321d40513207b513,0x13504b5131d24051,0x51339fa051339705,0x541d99240513505b,0x5151d2405da99240,0x519a4065132061d,0x8951340aa51371d4,0x2405181d24053250,39369]
set_option maxHeartbeats 0 in
theorem s14_I4x0 : LevelN true s14_T 4 s14_D4x0 := levelStep_fast (nl := 12) (nx := s14_X3) (decH s14_P4 7 [0x43209871]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_D4x1 : List (List Nat) := decS s14_W 32 [0x1391d0656a3400a5,0x20e9b9599240a1d5,0x34902951324b1d51,0x1849405134969051,0x1240c1d5133900b5,0x56a82405d1d82405,0x51992505f9240b9,0x653a95059517925,0x927051370ea538b4,0x1d2405320892953f,0x8400a51f1d24051e,0x12d2405134002d51,0x132b50519a094051,0x513222d05182505,0xd53a2401a513232d,1196098]
set_option maxHeartbeats 0 in
theorem s14_I4x1 : LevelN true s14_T 4 s14_D4x1 := levelStep_fast (nl := 12) (nx := s14_X3) (decH s14_P4 7 [0x452919001]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_D4x2 : List (List Nat) := decS s14_W 32 [0x24062d53a24052d5,0x24072d5134970579,0xb992d5182d40658,0x40b2d53240a2d524,0x2690895824089532,0x1c2d24051270b953,0x5133b5051d2d2405,0x51240e2d5792402a,0x4532707a53f2d240,0x5313d240513203d,0x5792401a513423d,0x653233d40513495,0x6905340890a519b4,0x295143d24051992,0x2405179202951992,0x138a705153d]
set_option maxHeartbeats 0 in
theorem s14_I4x2 : LevelN true s14_T 4 s14_D4x2 := levelStep_fast (nl := 12) (nx := s14_X3) (decH s14_P4 5 [0x55964939]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_D4x3 : List (List Nat) := decS s14_W 17 [0x3a2402a53f920e95,0x3c9202953c926905,0x5349408951350aa5,0x53273d405363d240,0x513390aa5132083d,0x51350ca5124093d,0x240513705951ab24,0x2405953240cb51bb,121]
set_option maxHeartbeats 0 in
theorem s14_I4x3 : LevelN true s14_T 4 s14_D4x3 := levelStep_fast (nl := 12) (nx := s14_X3) (decH s14_P4 7 [0x326897969]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
def s14_D4 : List (List Nat) := ((s14_D4x0 ++ s14_D4x1) ++ (s14_D4x2 ++ s14_D4x3))
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := (LevelN_append (LevelN_append s14_I4x0 s14_I4x1) (LevelN_append s14_I4x2 s14_I4x3))
def s14_X4 := toC16 s14_D4
set_option maxHeartbeats 0 in
theorem s14_N4 : 113 = s14_D4.length := by decide +kernel
def s14_P5 : List (List Nat) := [[0,12,11,4,9,13,10,6,49,18,84,76,50,90,1,117],[79,146,5,101,57,14,2,74,135,44,67,70,123,51,98,78],[93,82,111,53,54,77,112,134,16,15,3,58,140,128,89,83],[105,185,41,113,46,62,59,60,116,71,136,97,85,86,124,125],[68,99,132,88,129,137,131,138,48,148,120,32,151,22,39,64],[40,8,72,107,43,63,220,81,106,160,161,96,102,69,142,66],[55,56,139,144,33,34,127,87,108,45,91,110,92,141,52,94],[95,42,119,201,118,122,130,156,36,249,103,65,47,80,126,115],[121,75,133,38,114,109,240,61,73,209,178,17,104,200,100,143],[145,199,147,7,149,150]]
def s14_D5x0 : List (List Nat) := decS s14_W 32 [0x3240db6130920e96,0xc924066133945061,0x132506613240eb63,0x13240fb61340ba66,0x32419d9613240c06,0x1824051320192961,0x3269419618240196,0x690d961326901961,0x9d96132429d96132,0x613098a40613202,0x513241c0617924a9,0x61339404a61320e9,0x61322c40613240ca,0x6132404c6132403c,0x13240e9613390940,0x1326c4061325c406,0x132407c6]
set_option maxHeartbeats 0 in
theorem s14_I5x0 : LevelN true s14_T 5 s14_D5x0 := levelStep_fast (nl := 113) (nx := s14_X4) (decH s14_P5 70 [0xd62a081a0af9e932,0x190980d70d060d50,0x6c0db0da0d90d3a8,0xdd0d5a394a493929,0xa9a8a7a6a39f0de0,0xa11d01dda4acabaa,0x369590fa21deabaa,0x1d1b31d0b0893a79,0x9981d71d61d51d04,299]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
def s14_D5x1 : List (List Nat) := decS s14_W 32 [0x4019896324a902a6,0x94066309f9240632,0x9401961349405133,0x5a6109240b96134,0x5051992406613a24,0x196da3240661339,0x632405a2a66a324,0x951340ea66132a95,0xc6324a901a61240b,0xa5132409c6132408,0x40613240ac613400,0xdc613240cc613bc2,0xfc613240ec613240,0xd961325019613240,0x6132a9029613250,0x66132400d0613247,1255056]
set_option maxHeartbeats 0 in
theorem s14_I5x1 : LevelN true s14_T 5 s14_D5x1 := levelStep_fast (nl := 113) (nx := s14_X4) (decH s14_P5 97 [0xf95b49a4b3b49690,0x918b7b29ca096b70,0xb6be9ab3b9b16a52,0x9eb79db2acb19a9b,0xdcb89fb09a1d91db,0x1c4c1d8a0c9b6b1,0x1de1dd1d1a4c3c2c,0xd012d5c95c9902df,0x2d52d542d032d122,0xc9092d82d3472d6,0xb19c0b98c7c5a6c2,0xa2dccbc8cd9ac2]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
def s14_D5x2 : List (List Nat) := decS s14_W 32 [0x310d240613202966,0x30d40613220d4061,0x3a24053240895132,0x8a406632401a5a61,0x190a61309244a613,0x327053f924051340,0x240d406132fa4061,0x60d061324050d613,0x7a6132400b61324,0xd61324070d630924,0x519924051324080,0x27063c9240517924,0x2406134061b61309,0x896132400a61349,0x5961309405961324,0x61390d240613404a,20746816]
set_option maxHeartbeats 0 in
theorem s14_I5x2 : LevelN true s14_T 5 s14_D5x2 := levelStep_fast (nl := 113) (nx := s14_X4) (decH s14_P5 97 [0xc2db2dd93ecdcc9,0x9e2d7c49da459d2d,0xfaa913d03d1cf2da,0x33d74b0c57a123d0,0x1bdb00dea2ac7bfc,0xd73d63d99053d43d,0xa3d0a10d77993d83,0x9dcbc4c3d0b3d5bb,0xc9c04df3de3dd3d1,0x920d24d14d3c20d5,0x644d8eccc34d30d6,0xb6cd910d5bab2fc3,0xd64d54d40d00d028,1908]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
def s14_D5x3 : List (List Nat) := decS s14_W 11 [0x13f92406132b2406,0x324a0d06132502a6,0x3405966133b24061,0x32405b6132404b61,0x40b0d6324a905961,0x13240c0d6132]
set_option maxHeartbeats 0 in
theorem s14_I5x3 : LevelN true s14_T 5 s14_D5x3 := levelStep_fast (nl := 113) (nx := s14_X4) (decH s14_P5 19 [0x5994dfb84d8902c,0xc4d0b4d1a4db940d,0x4c30d0beb]) s14_cfg s14_I4 s14_N4 rfl (by decide +kernel)
def s14_D5 : List (List Nat) := ((s14_D5x0 ++ s14_D5x1) ++ (s14_D5x2 ++ s14_D5x3))
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := (LevelN_append (LevelN_append s14_I5x0 s14_I5x1) (LevelN_append s14_I5x2 s14_I5x3))
def s14_X5 := toC16 s14_D5
set_option maxHeartbeats 0 in
theorem s14_N5 : 107 = s14_D5.length := by decide +kernel
def s14_P6 : List (List Nat) := [[0,111,44,74,20,109,48,26,29,172,46,22,21,23,25,91],[17,161,66,104,171,131,40,62,178,132,190,244,140,143,89,119],[156,117,61,224,35,49,88,31,97,54,141,147,98,151,19,118],[41,148,80,84,87,71,181,37,160,159,209,100,126,114,67,39],[60,28,57,77,86,73,136,113,120,59,43,63,47,101,95,79],[123,81,42,134,125,102,103,45,127,85,192,110,68,64,121,24],[138,163,162,210,206,69,65,122,176,229,78,108,83,27,76,128],[75,112,129,90,51,50,82,72,130,107,53,52,152,30,196,92],[105,106,56,55,234,115,94,204,205,144,137,191,116,96,164,99],[135,145,58,124,217,173,168,142,70,139,240,93,198,133,200,194]]
def s14_D6 : List (List Nat) := decS s14_W 11 [0x1324059613092406,0x6132404a61324066,0x613240196132405a,0x6132450613240d9,0xa6133924061324a9,1254401]
set_option maxHeartbeats 0 in
theorem s14_I6 : LevelN true s14_T 6 s14_D6 := levelStep_fast (nl := 107) (nx := s14_X5) (decH s14_P6 253 [0xc2c1c99171890cfb,0x98c7c6c5cb9a94c3,0xecdcccbcacc99c88,0x10d0900dd9809fc0,0xf929030de920d19,0xf9294a3a2a1a0ac9,0x39250db940d5a290,0x80d1970d460d493,0xdd0dc0db0da0d90d,0x1d411d01d32f0de0,0x51d41d31d6a813a2,0xd17a71d08a761d7a,0xab1d7a1d9a91d81,0x1d8ae1dd1dc1daa0,0x522d12dba02d09f,0x42dca596ba1a32d5,0x82d5a72d62d52dda,0x69c2deab2da2d92d,0x13d03df2de2d0d2d,0xb6ea33dfaca623d,0x5973d1b63d53d43d,0xba3d93d0b683d02b,0x6ad3dc3dda59b3d3,0x5b4b42f3de3d3bfa,0xb29b8b7b04d06b39,0xd692a24d14dab394,0xbb64d54daa44d34,0xd94d7984d1974d6b,0xacb079b4dab0cba4,0xe4d9a99d4dc4d794,0xdb39b8b7bf4d1ba9,0x49e9005d4934db5b,0x5d35d25d2b15d690,0x65dbb505eb55dd94,235]) s14_cfg s14_I5 s14_N5 rfl (by decide +kernel)
def s14_X6 := toC16 s14_D6
set_option maxHeartbeats 0 in
theorem s14_N6 : 11 = s14_D6.length := by decide +kernel
def s14_P7 : List (List Nat) := [[1,0,44,50,45,53,55,39,56,42,49,43,46,48,41,52],[47,51,58,40]]
def s14_D7 : List (List Nat) := decS s14_W 1 [1254405]
set_option maxHeartbeats 0 in
theorem s14_I7 : LevelN true s14_T 7 s14_D7 := levelStep_fast (nl := 11) (nx := s14_X6) (decH s14_P7 25 [0x9291190098765432,0x9908917906959493,2705]) s14_cfg s14_I6 s14_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_I7 (by decide +kernel)
def s15_T : Nat := 0xa52fa000a52fa
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0x3333333333333333,7,[0,2,3,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,12,14,17,19],[0,2,8,10,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,4096,16384,131072,524288]
def s15_QM : List Nat := [1,4,256,1024,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s15_P7 : List (List Nat) := [[0]]
def s15_D7 : List (List Nat) := decS s15_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s15_I7 : LevelN true s15_T 7 s15_D7 := levelStep_fast (nl := 0) (nx := []) (decH s15_P7 1 [0]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_I7 (by decide +kernel)
def s16_T : Nat := 0x1a1a1a1a1a1a1a1a
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16]
def s16_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s16_P1 : List (List Nat) := []
def s16_D1 : List (List Nat) := decS s16_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s16_I1 : LevelN true s16_T 1 s16_D1 := levelStep_fast (nl := 0) (nx := []) (decH s16_P1 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_X1 := toC16 s16_D1
set_option maxHeartbeats 0 in
theorem s16_N1 : 2 = s16_D1.length := by decide +kernel
def s16_P2 : List (List Nat) := [[0,1]]
def s16_D2 : List (List Nat) := decS s16_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s16_I2 : LevelN true s16_T 2 s16_D2 := levelStep_fast (nl := 2) (nx := s16_X1) (decH s16_P2 2 [16]) s16_cfg s16_I1 s16_N1 rfl (by decide +kernel)
def s16_X2 := toC16 s16_D2
set_option maxHeartbeats 0 in
theorem s16_N2 : 4 = s16_D2.length := by decide +kernel
def s16_P3 : List (List Nat) := [[2,3,0,1]]
def s16_D3 : List (List Nat) := decS s16_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 4) (nx := s16_X2) (decH s16_P3 4 [12816]) s16_cfg s16_I2 s16_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0x2c802c802c802c8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y1 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,s17_y1,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 4095 4 12 4096 0x1001001001 0xffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0x3300330033003300,0xcc00cc00cc00cc,0xffccffccffccffcc,0xcc00cc00cc00cc00,0x22aa22aa22aa22aa,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c,0xaa88aa88aa88aa88]]
def s17_P3 : List (List Nat) := []
def s17_D3 : List (List Nat) := decS s17_W 5 [0x1090243245413084,0x130294102194]
set_option maxHeartbeats 0 in
theorem s17_I3 : LevelN true s17_T 3 s17_D3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P3 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_X3 := toC16 s17_D3
set_option maxHeartbeats 0 in
theorem s17_N3 : 5 = s17_D3.length := by decide +kernel
def s17_P4 : List (List Nat) := [[0,1,3,6,5,2,4]]
def s17_D4 : List (List Nat) := decS s17_W 4 [0x725130245613025,0x13025513]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 5) (nx := s17_X3) (decH s17_P4 10 [0x2165024103]) s17_cfg s17_I3 s17_N3 rfl (by decide +kernel)
def s17_X4 := toC16 s17_D4
set_option maxHeartbeats 0 in
theorem s17_N4 : 4 = s17_D4.length := by decide +kernel
def s17_P5 : List (List Nat) := [[0,1,4,2,5,3]]
def s17_D5 : List (List Nat) := decS s17_W 1 [77860]
set_option maxHeartbeats 0 in
theorem s17_I5 : LevelN true s17_T 5 s17_D5 := levelStep_fast (nl := 4) (nx := s17_X4) (decH s17_P5 8 [0x54321010]) s17_cfg s17_I4 s17_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_I5 (by decide +kernel)
def s18_T : Nat := 0x1afa1afa1afa1afa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s18_QM : List Nat := [1,4,256,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P4 : List (List Nat) := [[0]]
def s18_D4 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_I4 : LevelN true s18_T 4 s18_D4 := levelStep_fast (nl := 0) (nx := []) (decH s18_P4 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_I4 (by decide +kernel)
def s19_T : Nat := 0x8f808f808f808f8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s19_B s4_B s4_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,16,32,64,128,2048]
def s19_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P3 : List (List Nat) := [[0]]
def s19_D3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_I3 : LevelN true s19_T 3 s19_D3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_I3 (by decide +kernel)
def s20_T : Nat := 0x2c8ffc802c8ffc8
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0x5050505050505050,3,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y1 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false) := mkSlice (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y2 : SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y3 : SliceProp true s20_R s20_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y4 : SliceProp true s20_R s20_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y5 : SliceProp true s20_R s20_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false) := mkSlice (w := 5) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_y6 : SliceProp true s20_R s20_T (0x5050505050505050,3,[1,3,4],false) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,s20_y1,s20_y2,s20_y3,s20_y4,s20_y5,s20_y6,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(0,[]),(5,[]),(3,[]),(1,[(0,1,3)]),(1,[]),(6,[]),(2,[(0,2,3)]),(0,[(2,1,3)]),(1,[(0,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(1,[(1,1,2),(0,4,3)]),(1,[(1,1,2)]),(0,[(1,1,3),(0,4,0)]),(0,[(1,1,3),(2,4,2)]),(1,[(3,1,2),(3,4,3)]),(0,[(3,0,3)]),(1,[(3,1,2)]),(0,[(2,1,3),(3,1,3)]),(0,[(2,0,1)]),(1,[(2,1,2)]),(0,[(0,1,3),(1,4,2)]),(1,[(0,1,2),(3,4,0)]),(0,[(0,1,3),(3,4,0)]),(1,[(0,1,2),(1,4,0)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(1,[(2,0,1),(3,4,3)]),(0,[(2,0,3),(1,4,2)]),(0,[(0,0,3)]),(1,[(2,0,2)]),(0,[(0,0,1)]),(0,[(0,0,1),(1,4,2)]),(1,[(0,0,2)]),(2,[(1,0,1)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,22,23,25],[0,1,2,4,5,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432]
def s20_QM : List Nat := [1,2,4,16,32,65536,131072,262144,1048576,2097152,16777216,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 38 38 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff000000ff000000,0xcc00cc00cc00cc,0xcc00cc00cc00cc00,0xfcf0fcf0fcf0fcf0,0xffccffccffccffcc,0x22aa22aa22aa22aa,0x3300330033003300,0x8888888888888888,0x2222222222222222,0xf8f8f8f8f8f8f8f8,0xaa00aa00aa00aa00],[0xaa00aa00aa00aa,0x7700770077007700,0xaa88aa88aa88aa88,0xff330000ff330000,0xff88ff88ff88ff88,0xf0c0f0c0f0c0f0c,0xf0faf0faf0faf0fa,0xeeaaeeaaeeaaeeaa,0xdd00dd00dd00dd00,0xff22ff22ff22ff22,0xffcc0000ffcc0000,0xff550000ff550000,0xffccccccffcccccc,0xaa000000aa000000,0xaaaaaa00aaaaaa,0xcc000000cc000000],[0xcccccc00cccccc,0x3300000033000000,0xf0c0c0c0f0c0c0c,0xff220000ff220000,0x33cc33cc33cc33cc,0xf0fafafaf0fafafa,0xfcf0f0f0fcf0f0f0,0xaa888888aa888888,0xff880000ff880000,0x22aaaaaa22aaaaaa]]
def s20_P4 : List (List Nat) := []
def s20_D4 : List (List Nat) := decS s20_W 20 [0x1540319654059165,0x19a50521c9540908,0xaa03215408165052,0x1505d92154031ba5,0xda21505821505ca2,0x532995055921505,0x15fa032150532ea5,0x20b50532195b9532,0x5321895053]
set_option maxHeartbeats 0 in
theorem s20_I4 : LevelN true s20_T 4 s20_D4 := levelStep_fast (nl := 0) (nx := []) (decH s20_P4 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_X4 := toC16 s20_D4
set_option maxHeartbeats 0 in
theorem s20_N4 : 20 = s20_D4.length := by decide +kernel
def s20_P5 : List (List Nat) := [[0,3,5,7,2,8,39,43,37,57,38,40,48,51,55,6],[4,45,50,54,41,46,1,25,24,16,27,26,21,35,44,53],[18,17,14,30,31,9,52,42,28,19,47,13,56,49,12,11]]
def s20_D5x0 : List (List Nat) := decS s20_W 32 [0x4031396640321896,0x4032719640314966,0x2764032995408215,0x71664032195403e9,0x3f92164082716403,0x592154031296640,0x903216640a032164,0x9037164b903216a,0x54021c95a9032154,0x2152a032151a0321,0x32160905321640d9,0x1796053216963a05,0x15a6053214a60532,0x3216605327160532,0x3217a605326a1605,5]
set_option maxHeartbeats 0 in
theorem s20_I5x0 : LevelN true s20_T 5 s20_D5x0 := levelStep_fast (nl := 20) (nx := s20_X4) (decH s20_P5 94 [0x397293e9361909d9,0x596011a100a493f9,0x896917969731762a,0xa4a991908080803a,0x47a8929046aa9795,0x1014aa49a8ab910,0xacab92549bac9101,0x9521b0bfac9ea25d,0x5b24b3b52b2395]) s20_cfg s20_I4 s20_N4 rfl (by decide +kernel)
def s20_D5x1 : List (List Nat) := decS s20_W 4 [0x53218a605321296,0x532149605321396]
set_option maxHeartbeats 0 in
theorem s20_I5x1 : LevelN true s20_T 5 s20_D5x1 := levelStep_fast (nl := 20) (nx := s20_X4) (decH s20_P5 5 [0x9a92996b]) s20_cfg s20_I4 s20_N4 rfl (by decide +kernel)
def s20_D5 : List (List Nat) := (s20_D5x0 ++ s20_D5x1)
theorem s20_I5 : LevelN true s20_T 5 s20_D5 := (LevelN_append s20_I5x0 s20_I5x1)
def s20_X5 := toC16 s20_D5
set_option maxHeartbeats 0 in
theorem s20_N5 : 36 = s20_D5.length := by decide +kernel
def s20_P6 : List (List Nat) := [[0,1,10,46,9,29,36,34,33,15,13,3,6,32,62,63],[11,54,66,20,39,40,49,67,23,12,70,72,22,73,8,5],[60,59,58,44,41,45,47,42,52,55,50,53,38,51,48,64],[65,68,61,69,71,2,43,56,57]]
def s20_D6 : List (List Nat) := decS s20_W 9 [0x4032179640321696,0x9640321664032716,0x9640321396403212,0x3216053215403214,16528]
set_option maxHeartbeats 0 in
theorem s20_I6 : LevelN true s20_T 6 s20_D6 := levelStep_fast (nl := 36) (nx := s20_X5) (decH s20_P6 155 [0x9010104901039290,0x50103908a290495,0xaa105691010109a5,0x90eada24321caba0,0xa923010799938907,0xd903a9c9b90bfa40,0xd90f90a020f90e94,0x6073b2b01b600a1a,0x4b08072ab9067010,0x3a4ac90801803a5b,0x597b5a6b6a4a5a2a,0x7a99bbab9b8b6a69,0x901db0090cb1ae9,0x197a04eb00919890,1028496]) s20_cfg s20_I5 s20_N5 rfl (by decide +kernel)
def s20_X6 := toC16 s20_D6
set_option maxHeartbeats 0 in
theorem s20_N6 : 9 = s20_D6.length := by decide +kernel
def s20_P7 : List (List Nat) := [[6,2,1,43,44,38,39,40,46,41,42,45]]
def s20_D7 : List (List Nat) := decS s20_W 1 [4207125]
set_option maxHeartbeats 0 in
theorem s20_I7 : LevelN true s20_T 7 s20_D7 := levelStep_fast (nl := 9) (nx := s20_X6) (decH s20_P7 17 [0x1190987016250423,10512]) s20_cfg s20_I6 s20_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_I7 (by decide +kernel)
def s21_T : Nat := 0x1a001a001a001a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16]
def s21_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 3 13 8192 67117057 0x7fffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P4 : List (List Nat) := [[0]]
def s21_D4 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_I4 : LevelN true s21_T 4 s21_D4 := levelStep_fast (nl := 0) (nx := []) (decH s21_P4 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_I4 (by decide +kernel)
def s22_T : Nat := 0xefe0efe0efe0efe
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s22_y0 : SliceProp true s22_R s22_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨s22_y0,by simp⟩
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s22_QM : List Nat := [1,256,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P3 : List (List Nat) := [[0]]
def s22_D3 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P3 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_I3 (by decide +kernel)
def s23_T : Nat := 0x2fe02fe02fe02fe
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s23_y0 : SliceProp true s23_R s23_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
theorem s23_Y : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨s23_y0,by simp⟩
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Y (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,512]
def s23_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s23_PM s23_QM (toC16 s23_t.cuts) (toC16 (s23_t.kws.map mkKwM)) := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P3 : List (List Nat) := [[0]]
def s23_D3 : List (List Nat) := decS s23_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s23_I3 : LevelN true s23_T 3 s23_D3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P3 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_I3 (by decide +kernel)
def stop_T : Nat := 0x717070f44444400
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,32,36),(3,2,10),(4,2,18),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff,9,[4,5,1,0,2],false),(0xffffffff00000000,8,[2,0,1,3,4],true),(0xffff0000ffff0000,8,[5,3,1,2,0],false),(0x5555555555555555,8,[4,1,3,5,2],false),(0x5050505050505050,6,[4,1,3,5],false),(0xcccc0000cccc,5,[3,5,0,2],false),(0xff000000ff00,5,[1,5,0,2],false),(0x5050000050500000,4,[1,3,5],false),(0xff000000ff0000,7,[5,1,2,0],false),(0xcc00cc00cc00cc,5,[4,5,0,2],false),(0xf0f00000f0f00000,5,[1,3,5,0],false),(0xffff000000000000,5,[2,0,1,3],true),(0xff00ff00000000,6,[2,0,1,4],true),(0xff000000000000,4,[0,1,2],true),(0x55000000550000,4,[1,5,2],false),(0xf0000000f0000,3,[5,1,0],false),(0x550000005500,3,[1,5,2],false),(0xf000f000f000f0,5,[4,1,5,0],false),(0x5555000055550000,5,[1,3,5,2],false),(0xff000000ff000000,5,[1,5,0,2],false),(0x444400004444,3,[3,5,2],false),(0xc0c00000c0c,3,[5,3,0],false),(0xf0000000f00,3,[5,1,0],false),(0xf0f00000f0f,4,[5,1,3,0],false),(0x4444444444444444,4,[3,4,5,2],false),(0xc0c0c0c0c0c0c0c,4,[5,3,4,0],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[4,5,1,0,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xffffffff00000000,8,[2,0,1,3,4],true) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[5,3,1,2,0],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0x5555555555555555,8,[4,1,3,5,2],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0x5050505050505050,6,[4,1,3,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xcccc0000cccc,5,[3,5,0,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0xff000000ff00,5,[1,5,0,2],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (0x5050000050500000,4,[1,3,5],false) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (0xff000000ff0000,7,[5,1,2,0],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[4,5,0,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[1,3,5,0],false) := mkSlice (w := 20) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xffff000000000000,5,[2,0,1,3],true) := mkSlice (w := 48) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xff00ff00000000,6,[2,0,1,4],true) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0x55000000550000,4,[1,5,2],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (0xf0000000f0000,3,[5,1,0],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0x550000005500,3,[1,5,2],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0xf000f000f000f0,5,[4,1,5,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0x5555000055550000,5,[1,3,5,2],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0xff000000ff000000,5,[1,5,0,2],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0x444400004444,3,[3,5,2],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xc0c00000c0c,3,[5,3,0],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0xf0000000f00,3,[5,1,0],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (0xf0f00000f0f,4,[5,1,3,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0x4444444444444444,4,[3,4,5,2],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[5,3,4,0],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(25,[]),(23,[]),(22,[]),(5,[]),(15,[]),(4,[]),(20,[]),(24,[]),(7,[]),(21,[]),(6,[]),(10,[]),(11,[]),(4,[(0,1,3)]),(5,[(2,1,3)]),(9,[]),(1,[]),(16,[]),(13,[]),(18,[]),(2,[]),(19,[]),(0,[]),(8,[]),(12,[]),(1,[(0,0,2)]),(1,[(1,1,2),(3,1,2)]),(4,[(2,1,3)]),(4,[(3,1,3)]),(1,[(0,0,2),(1,5,1)]),(3,[(0,1,3)]),(3,[]),(4,[(1,1,3)]),(4,[(0,0,1),(1,4,2)]),(6,[(2,1,3)]),(1,[(1,1,2),(0,1,2)]),(3,[(0,3,4),(2,1,5)]),(14,[]),(1,[(2,0,2)]),(2,[(0,0,3)]),(1,[(1,1,2),(1,0,1)]),(1,[(3,1,2),(3,5,4)]),(1,[(3,1,2)]),(0,[(2,2,3),(0,5,1)]),(2,[(2,2,4),(0,5,0)]),(4,[(0,1,3),(1,4,2)]),(3,[(2,1,3)]),(1,[(0,2,4),(1,5,3)]),(3,[(0,3,4),(0,1,5)]),(8,[(2,0,3),(3,4,1)]),(4,[(1,1,3),(0,4,0)]),(1,[(1,1,2)]),(1,[(0,0,2),(3,5,4)]),(1,[(0,0,2),(2,0,2)]),(0,[(2,2,3),(2,1,3)]),(2,[(2,0,4),(3,5,2)]),(1,[(3,1,2),(2,1,2)]),(1,[(1,0,2),(2,5,1)]),(9,[(0,1,3)]),(4,[(2,1,3),(3,1,3)]),(4,[(0,1,3),(3,4,0)]),(0,[(0,1,4),(1,3,5),(1,2,3)]),(2,[(2,0,4),(1,5,2)]),(3,[(0,0,1),(3,5,3)]),(1,[(3,1,2),(2,5,0)]),(4,[(1,1,3),(2,4,2)]),(10,[(1,0,1)]),(3,[(2,0,1),(3,5,3)]),(1,[(3,2,4)]),(1,[(3,1,2),(0,5,0)]),(3,[(0,3,4),(1,5,1)]),(3,[(0,3,4)]),(1,[(0,2,4)]),(1,[(1,0,2),(0,5,4)]),(1,[(3,0,2),(2,0,2)]),(1,[(3,2,4),(3,5,0)]),(2,[(0,2,3)]),(1,[(0,2,4),(3,5,0)]),(3,[(3,1,3)]),(2,[(0,0,2)]),(1,[(0,0,4)]),(1,[(0,0,2),(1,0,2)]),(1,[(0,2,4),(2,5,1)]),(1,[(0,2,4),(1,5,1)]),(1,[(3,0,2)]),(1,[(1,0,2)]),(0,[(2,2,3),(2,1,3),(2,1,4)]),(4,[(2,0,3),(1,4,2)]),(3,[(0,3,4),(3,1,5)]),(1,[(1,0,1),(0,5,2)]),(2,[(0,0,3),(1,4,5)]),(0,[(2,2,3),(0,1,4),(1,2,3)]),(1,[(3,2,4),(1,5,1)]),(1,[(2,0,2),(1,5,1)]),(1,[(1,0,1)]),(3,[(2,1,3),(0,1,3),(3,6,0)]),(2,[(2,2,4),(0,0,3)]),(1,[(0,2,4),(0,5,0)]),(7,[(1,0,1)]),(1,[(2,1,2)]),(1,[(3,1,2),(2,0,1)]),(2,[(1,1,2),(2,0,3)]),(4,[(0,0,1)]),(1,[(1,1,2),(0,5,0)]),(1,[(1,1,2),(3,0,2)]),(3,[(0,1,4),(3,5,3)]),(2,[(2,2,4)]),(6,[(2,0,2)]),(0,[(2,2,3),(0,5,1),(1,3,6)]),(2,[(1,2,4),(2,2,4)]),(6,[(0,1,3)]),(17,[]),(1,[(3,1,4)]),(1,[(2,0,2),(2,1,2)]),(2,[(0,0,3),(2,2,5)]),(2,[(1,2,4),(3,5,0)]),(2,[(2,0,4)]),(3,[(1,1,3),(0,5,0)]),(1,[(3,1,2),(1,5,3)]),(0,[(0,1,4),(3,5,2)]),(1,[(0,0,2),(1,5,3)]),(2,[(0,2,3),(3,5,0)]),(1,[(1,0,2),(2,5,3)]),(1,[(0,0,4),(2,5,2)]),(3,[(0,1,3),(3,5,0)]),(0,[(2,2,3),(0,5,4),(1,3,6)]),(2,[(0,0,2),(1,5,4)]),(3,[(0,1,4),(2,1,3)]),(3,[(0,1,4),(3,5,3),(2,1,3)]),(5,[(0,1,3)]),(1,[(3,1,2),(0,1,2)]),(1,[(3,0,4)]),(0,[(2,2,3),(0,1,2),(1,2,3)]),(0,[(2,1,3),(3,5,2),(0,2,5)]),(3,[(0,0,1),(1,5,2)]),(0,[(1,3,4),(0,5,2)]),(4,[(2,0,1)]),(3,[(0,3,4),(0,0,5)]),(3,[(0,1,3),(1,5,2)]),(0,[(2,2,3),(0,5,1),(1,3,6),(2,0,6)]),(2,[(2,0,3)]),(1,[(1,0,1),(2,5,2)]),(1,[(3,0,4),(1,5,3)]),(0,[(0,1,4),(2,2,5),(2,2,3)]),(3,[(0,0,1)]),(0,[(0,1,4),(1,2,5),(2,2,3)]),(2,[(0,0,3),(1,2,5)]),(1,[(1,1,2),(3,5,4)]),(2,[(1,1,2),(0,0,3)]),(1,[(2,1,2),(1,5,3)]),(1,[(2,1,2),(3,5,4)]),(1,[(3,1,2),(3,1,4)]),(0,[(0,1,4),(1,2,5),(3,3,6)]),(1,[(0,0,2),(1,0,2),(3,5,6)]),(0,[(1,3,4),(0,5,2),(0,1,4)]),(3,[(2,1,3),(3,1,3)]),(8,[(0,0,1),(2,4,3)]),(1,[(2,0,1)]),(3,[(0,3,4),(1,1,5),(0,0,6)]),(1,[(0,2,4),(0,0,4)]),(3,[(0,3,4),(1,1,5),(3,2,6)]),(1,[(0,1,2)]),(0,[(2,2,3),(0,5,1),(2,0,6)]),(0,[(2,2,3),(2,1,4),(1,2,3)]),(1,[(2,0,2),(2,5,1)]),(3,[(0,0,1),(1,5,2),(0,3,4)]),(3,[(2,0,1)]),(3,[(3,1,3),(3,5,4)]),(1,[(3,1,2),(3,5,0)]),(1,[(3,1,2),(1,5,0)]),(0,[(0,0,2),(1,5,3)]),(3,[(3,1,4),(2,1,3)]),(0,[(1,2,3),(2,2,3)]),(1,[(3,1,2),(1,0,2)]),(3,[(0,1,4),(1,1,3)]),(0,[(0,0,2),(2,1,4),(1,5,6)]),(1,[(0,1,2),(2,0,2)]),(1,[(0,0,2),(1,5,3),(2,1,2)]),(0,[(2,1,3),(0,2,4),(3,6,1)]),(3,[(1,1,3)]),(1,[(3,0,1)]),(2,[(1,2,4)]),(0,[(1,2,3),(0,2,4)]),(0,[(0,1,4),(0,0,2),(1,6,3)]),(1,[(3,1,4),(3,5,0)]),(1,[(0,0,2),(1,5,1),(2,1,2)]),(2,[(2,2,4),(0,0,2)]),(3,[(0,0,3)]),(1,[(0,0,4),(1,5,1)]),(3,[(0,0,1),(0,3,4)]),(1,[(3,1,4),(0,2,4)]),(2,[(2,2,4),(2,0,4)]),(1,[(1,0,2),(1,1,2)]),(2,[(2,0,2)]),(1,[(0,1,2),(3,1,2),(1,6,3)]),(3,[(2,0,1),(2,1,3)]),(1,[(3,0,2),(0,2,4)]),(1,[(3,0,2),(3,2,4)]),(3,[(0,1,3),(1,1,3),(3,5,6)]),(0,[(0,1,4),(0,2,5),(1,3,6)]),(1,[(2,0,2),(3,5,4)]),(1,[(1,0,2),(3,0,2)]),(2,[(3,2,3),(3,5,0)]),(3,[(0,0,1),(2,1,3)]),(3,[(1,1,3),(0,1,3)]),(0,[(1,3,4),(0,5,1)]),(1,[(0,2,4),(1,5,3),(3,2,4)]),(0,[(2,2,3),(0,5,1),(1,0,6)]),(1,[(3,0,2),(0,0,2)]),(0,[(0,2,4),(0,5,1),(1,3,6)]),(0,[(0,0,2),(3,5,4)]),(1,[(0,2,4),(1,5,3),(0,0,4)]),(1,[(0,2,4),(1,5,3),(2,4,6)]),(1,[(0,2,4),(3,2,4)]),(3,[(0,1,3),(1,5,2),(1,1,3)]),(0,[(2,1,4),(2,1,3),(3,6,0)]),(3,[(0,3,4),(0,1,5),(1,2,6)]),(1,[(3,1,4),(0,2,4),(1,6,3)]),(1,[(2,0,1),(3,5,2)]),(1,[(1,0,2),(1,5,1)]),(1,[(0,0,4),(1,5,2)]),(1,[(3,0,4),(1,5,2)]),(11,[(1,2,3)]),(0,[(0,1,4),(1,3,5)]),(1,[(3,0,2),(3,1,2)]),(1,[(0,1,2),(0,0,2),(1,6,1)]),(1,[(1,1,2),(0,5,4)]),(1,[(3,0,2),(0,2,4),(1,6,3)]),(4,[(2,0,2)]),(2,[(3,2,3)]),(3,[(0,1,4),(3,5,3),(0,3,4)]),(0,[(3,2,4),(2,1,4),(3,6,2)]),(1,[(0,2,4),(1,5,0)]),(0,[(0,2,4),(2,1,4)]),(0,[(3,2,4)]),(0,[(0,2,4)]),(3,[(0,0,1),(3,5,3),(0,3,4)]),(2,[(2,0,2),(0,0,3)]),(1,[(0,0,2),(2,1,2)]),(1,[(0,0,2),(3,5,1)]),(0,[(2,1,3),(1,5,2)]),(7,[(3,1,2)]),(2,[(2,0,4),(3,1,5)]),(1,[(3,2,4),(1,5,0)]),(1,[(3,2,4),(3,5,0),(1,1,6)]),(1,[(0,0,1)]),(1,[(0,1,2),(3,2,4)]),(1,[(0,1,2),(1,1,2),(3,6,4)]),(1,[(0,1,2),(0,2,4),(1,6,3)]),(1,[(0,1,2),(2,0,2),(2,6,1)]),(0,[(2,1,3),(1,5,2),(0,0,6)]),(0,[(2,1,3),(2,1,4),(0,0,2)]),(2,[(1,2,4),(0,5,0)]),(3,[(1,1,3),(2,5,2)]),(2,[(2,2,4),(3,5,3)]),(2,[(2,3,4),(0,5,2)]),(1,[(3,1,2),(2,5,4)]),(0,[(2,2,3),(2,1,3),(1,2,6)]),(2,[(2,2,4),(1,5,1),(0,0,3)]),(0,[(2,2,3),(3,5,1),(0,1,2)]),(3,[(0,3,4),(0,1,5),(2,0,6)]),(3,[(0,0,1),(1,5,2),(2,1,3)]),(1,[(0,0,2),(0,1,2)]),(3,[(0,3,4),(2,0,5)]),(2,[(2,2,4),(2,0,3)]),(1,[(3,1,2),(3,5,3)]),(0,[(0,1,2),(1,5,3)]),(0,[(2,1,3),(1,2,5),(0,0,6),(2,1,4)]),(0,[(2,1,4),(2,0,2)]),(1,[(3,0,2),(1,5,1)]),(0,[(1,2,3),(0,1,2)]),(2,[(1,2,4),(0,0,2)]),(0,[(2,1,3),(2,0,2),(2,1,4)]),(0,[(0,1,4),(1,2,5),(0,0,6)]),(2,[(2,0,4),(1,5,2),(1,1,2)]),(0,[(2,0,2),(2,1,4),(1,5,6)]),(0,[(0,1,4),(2,0,2),(1,6,3)]),(0,[(1,2,3),(0,5,1)]),(0,[(0,0,2),(3,5,4),(2,1,6)]),(0,[(2,2,3),(0,0,5)]),(0,[(2,1,3),(1,5,2),(0,2,5)]),(0,[(2,1,3),(1,5,2),(0,0,6),(0,2,5)]),(0,[(0,0,2),(3,5,4),(1,3,6)]),(0,[(2,1,2),(2,5,3),(2,4,6)]),(0,[(0,2,4),(3,5,1)]),(0,[(2,1,2),(2,2,3)]),(0,[(2,1,3),(0,2,5),(2,0,6)]),(0,[(2,1,3),(0,2,5),(2,0,6),(2,1,4)]),(1,[(0,0,2),(1,4,5)]),(0,[(0,1,4),(1,2,5)]),(1,[(3,1,2),(2,1,2),(1,5,6)]),(0,[(0,1,2),(3,3,5),(2,0,6)]),(1,[(2,1,2),(1,1,2)]),(0,[(0,0,2),(3,5,4),(2,1,4)]),(3,[(2,1,3),(0,1,3)]),(1,[(1,2,4),(2,5,1)]),(2,[(2,2,4),(2,3,4)]),(1,[(0,1,4),(1,5,3)]),(3,[(0,1,3),(1,5,0)]),(1,[(0,0,2),(1,5,3),(1,0,2)]),(0,[(3,2,4),(3,5,1),(0,2,4),(3,7,1)]),(0,[(2,1,3),(3,5,4)]),(1,[(0,2,4),(0,5,0),(1,3,6)]),(1,[(0,1,4),(1,5,3),(1,1,4)]),(1,[(3,1,2),(1,4,5)]),(0,[(2,2,3),(2,4,5),(3,3,4)]),(1,[(0,0,2),(1,5,1),(3,0,2)]),(1,[(0,1,4)]),(0,[(2,2,3),(2,1,5),(2,1,3)]),(0,[(2,1,4),(0,0,2)]),(12,[(0,1,3)]),(2,[(1,1,2),(0,0,3),(2,2,6)]),(3,[(0,3,4),(2,0,5),(1,2,6)]),(0,[(2,2,3),(3,3,4)]),(3,[(3,0,1)]),(1,[(1,0,1),(0,0,1)]),(1,[(0,0,2),(1,5,1),(1,3,5)]),(1,[(0,0,2),(1,5,1),(1,4,5)]),(1,[(0,0,2),(1,5,1),(2,4,5)]),(1,[(0,1,2),(0,2,4)]),(3,[(3,1,3),(2,3,4),(2,1,3)]),(0,[(2,2,3),(2,1,3),(1,2,6),(0,0,7)]),(0,[(2,2,3),(3,5,1)]),(0,[(0,1,4),(2,2,5),(1,3,6)]),(1,[(3,0,2),(0,0,2),(1,6,3)]),(3,[(2,0,1),(0,3,4)]),(0,[(2,1,3),(3,5,2)]),(1,[(3,0,2),(0,0,2),(3,6,4)]),(0,[(0,2,4),(3,5,1),(0,1,2)]),(0,[(2,2,3),(2,0,3)]),(2,[(2,0,2),(0,0,2)]),(0,[(2,0,4),(0,1,4)]),(0,[(2,2,3),(0,1,4),(2,5,6)]),(0,[(2,2,3),(0,1,4),(1,5,6)]),(2,[(2,2,4),(1,5,1),(2,0,3)]),(1,[(3,0,4),(0,0,4)]),(1,[(3,0,4),(1,5,3),(0,0,4)]),(0,[(0,0,2),(3,5,1),(1,3,6)]),(1,[(1,1,2),(0,5,4),(1,3,6)]),(0,[(2,2,3),(0,5,1),(2,2,6),(2,0,6)]),(0,[(0,1,4),(0,2,5),(2,0,6)]),(0,[(1,2,3),(0,1,4),(2,5,6)]),(1,[(1,1,2),(2,5,0)]),(0,[(2,1,4)]),(0,[(2,2,3),(3,5,0)]),(2,[(2,2,4),(1,5,1)]),(0,[(2,1,4),(2,2,5)]),(0,[(0,2,4),(1,5,3)]),(1,[(0,1,2),(0,2,4),(1,6,1)]),(1,[(0,0,2),(1,5,1),(1,0,2)]),(0,[(2,2,3),(0,5,4)]),(0,[(2,2,3),(0,5,4),(2,4,5)]),(0,[(0,1,4)]),(0,[(1,2,3),(0,5,4)]),(1,[(0,1,2),(1,5,0)]),(1,[(0,1,2),(2,5,0)]),(0,[(0,0,2),(3,5,1)]),(0,[(2,1,3),(0,0,2),(3,6,1)]),(0,[(0,1,4),(1,3,5),(0,2,6)]),(0,[(0,1,4),(2,2,3)]),(0,[(1,3,4),(0,0,2),(3,6,4)]),(0,[(1,3,4),(0,0,2),(2,5,6)]),(0,[(1,3,4),(0,0,2)]),(2,[(1,3,4),(1,1,2)]),(0,[(1,2,4),(2,5,3),(0,1,4)]),(0,[(0,1,2),(0,4,5),(1,3,6)]),(0,[(0,2,4),(3,5,1),(0,1,4)]),(0,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(0,1,2),(0,4,5),(2,0,6)]),(0,[(0,1,2),(1,5,4)]),(0,[(0,1,2),(3,4,5)]),(0,[(0,0,2),(3,5,1),(0,1,4)]),(2,[(0,0,3),(1,4,5),(3,1,6)]),(0,[(0,1,4),(2,2,5),(1,2,3)]),(0,[(0,1,2),(3,5,4)]),(0,[(0,0,2),(1,5,3),(2,1,4)]),(2,[(0,0,3),(1,2,5),(3,4,6)]),(3,[(3,0,3),(0,0,1),(1,6,2)]),(3,[(0,0,1),(1,5,2),(2,3,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(2,2,3),(3,5,4)]),(5,[(2,0,2)]),(3,[(2,3,4),(3,0,1)]),(2,[(2,0,4),(1,1,2)]),(0,[(2,2,3),(1,2,3),(0,6,1)]),(0,[(2,1,3),(0,0,2),(2,5,6)]),(0,[(2,1,3),(0,0,2),(1,5,6)]),(0,[(2,2,3),(2,1,3),(3,6,2)]),(1,[(3,1,4),(1,5,2)]),(0,[(2,2,3),(0,1,2)]),(1,[(0,2,4),(2,5,0)]),(1,[(1,0,2),(2,0,2)]),(2,[(0,0,3),(3,1,5)]),(2,[(2,0,2),(0,0,3),(2,2,6)]),(3,[(3,0,3),(0,5,1)]),(0,[(2,0,2),(3,5,4),(0,0,2)]),(0,[(2,0,2),(1,5,3),(0,0,2)]),(0,[(0,1,4),(2,0,2),(1,6,3),(0,0,2)]),(0,[(2,0,2),(3,5,1),(1,3,6),(0,0,2)]),(1,[(3,0,4),(1,5,3),(2,4,6)]),(0,[(2,0,2),(3,5,4),(2,1,6),(0,0,2)]),(0,[(2,0,2),(3,5,4),(2,1,4)]),(0,[(3,2,4),(3,5,1),(0,1,4)]),(0,[(2,1,4),(2,0,5)]),(0,[(2,2,4),(0,0,2)]),(0,[(0,1,2),(1,5,3),(2,1,3),(3,7,2)]),(0,[(0,1,2),(2,2,4)]),(0,[(2,2,4),(0,1,2),(3,6,4)]),(0,[(0,1,4),(2,2,4)]),(0,[(2,2,4),(0,0,1)]),(0,[(3,2,4),(1,5,3)]),(0,[(3,2,4),(1,5,3),(0,1,6)]),(0,[(3,2,4),(1,5,3),(0,1,4)]),(0,[(1,2,3),(2,1,2)]),(1,[(2,0,2),(3,5,4),(1,3,6)]),(0,[(3,2,4),(3,5,1),(1,3,6)]),(0,[(3,2,4),(3,5,1)]),(0,[(3,2,4),(3,5,1),(0,4,6)]),(2,[(1,1,2),(0,0,3),(1,2,6)]),(0,[(0,1,4),(3,2,4)]),(0,[(3,2,4),(0,1,4),(3,6,2)]),(0,[(3,2,4),(2,1,4),(1,5,6)]),(0,[(2,1,4),(3,2,4)]),(2,[(1,2,4),(1,1,2)]),(0,[(0,0,2),(1,5,4)]),(2,[(3,2,3),(1,1,2)]),(0,[(0,0,2),(3,3,5),(0,1,4)]),(0,[(2,1,4),(1,2,5)]),(2,[(1,1,2),(0,0,2)]),(0,[(2,1,4),(1,5,2),(2,2,5)]),(0,[(0,0,2),(0,4,5)]),(0,[(0,0,2),(0,4,5),(2,1,6)]),(0,[(0,1,4),(2,1,4)]),(0,[(0,1,4),(2,0,5)]),(0,[(0,1,2),(2,0,5)]),(0,[(2,1,2),(3,5,4)]),(0,[(2,1,2),(3,5,4),(1,3,6)]),(2,[(2,0,2),(1,5,4)]),(0,[(2,1,2),(1,5,3)]),(0,[(0,1,2),(2,0,4)]),(1,[(1,0,2),(0,1,5)]),(2,[(0,0,2),(3,1,3)]),(0,[(0,1,2),(0,0,4)]),(0,[(0,1,4),(1,2,5),(0,3,6)]),(0,[(2,2,3),(1,2,3),(0,6,4)]),(0,[(0,1,2),(0,0,5)]),(2,[(0,0,2),(1,1,5)]),(0,[(0,1,4),(1,2,5),(3,3,6),(2,1,4)]),(0,[(0,1,2),(3,5,4),(1,3,6)]),(0,[(0,1,2),(0,4,5)]),(1,[(1,0,2),(2,5,1),(3,3,5)]),(0,[(0,1,2),(0,1,4),(3,6,2)]),(0,[(0,1,2),(0,4,5),(2,3,6)]),(0,[(0,1,2)]),(0,[(2,1,4),(0,0,4)]),(0,[(0,1,4),(0,2,5)]),(0,[(0,1,4),(0,2,5),(2,3,6)]),(1,[(0,0,2),(1,5,3),(1,4,5)]),(0,[(0,1,4),(3,3,5)]),(0,[(0,1,4),(3,3,5),(2,2,6)]),(0,[(0,1,4),(3,3,5),(1,2,6)]),(1,[(2,0,1),(1,5,2)]),(0,[(0,1,4),(1,3,5),(3,2,6)]),(0,[(2,0,4),(3,5,1)]),(1,[(0,0,2),(3,5,4),(0,1,2)]),(0,[(0,1,4),(0,0,4)]),(0,[(0,0,4),(3,5,1)]),(0,[(0,0,4),(3,5,1),(0,1,4)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,0,4),(1,5,3),(0,1,4)]),(1,[(0,0,4),(1,5,1),(0,2,6)]),(0,[(2,1,2)]),(1,[(1,0,2),(0,2,4)]),(0,[(0,1,4),(3,2,5)]),(0,[(2,0,2),(3,5,4),(2,1,6)]),(0,[(0,1,4),(0,0,5),(1,3,6)]),(1,[(0,0,4),(1,5,2),(3,1,6)]),(0,[(2,0,2),(3,5,4),(1,3,6)]),(1,[(0,0,4),(3,5,2)]),(0,[(2,0,2),(1,5,3),(2,1,4)]),(0,[(0,1,4),(0,0,5)]),(1,[(3,0,4),(1,5,1)]),(0,[(2,0,2),(3,5,4)]),(0,[(0,1,4),(0,0,2)]),(2,[(0,0,3),(2,2,5),(1,1,6)]),(0,[(0,1,2),(0,0,2)]),(2,[(2,0,2),(0,0,3),(1,2,6)]),(0,[(0,1,4),(2,0,5),(3,3,6)]),(2,[(1,1,2),(2,0,2),(0,0,3)]),(2,[(1,1,2),(2,0,2)]),(0,[(0,0,2),(0,5,1)]),(0,[(0,0,2),(0,5,1),(1,3,6)]),(1,[(3,0,4),(3,2,4)]),(1,[(1,0,2),(2,5,1),(0,4,5)]),(1,[(0,0,2),(1,5,3),(0,1,2)]),(1,[(1,0,2),(2,5,1),(3,4,5)]),(0,[(0,1,2),(3,3,5)]),(0,[(0,1,2),(2,1,3),(3,6,2)]),(3,[(2,1,3),(0,1,3),(1,6,2)]),(0,[(0,1,4),(1,2,5),(2,1,4)]),(2,[(0,0,3),(1,2,5),(3,1,6)]),(1,[(1,0,2),(3,4,5)]),(0,[(2,0,2),(3,5,1),(0,0,2)]),(1,[(3,0,4),(1,5,3),(3,2,4)]),(1,[(1,0,2),(3,2,4)]),(0,[(0,1,4),(2,0,2)]),(0,[(2,0,2),(3,5,1)]),(0,[(2,0,2),(3,5,1),(1,3,6)]),(0,[(0,1,4),(3,5,2),(2,1,4)]),(0,[(0,1,4),(3,2,5),(1,3,6)]),(0,[(1,2,3)]),(0,[(1,3,4),(0,1,2)]),(0,[(3,3,4),(0,5,1)]),(0,[(1,2,3),(0,1,4),(0,5,6)]),(0,[(3,3,4),(0,5,1),(2,2,6)]),(0,[(3,3,4)]),(0,[(1,3,4),(0,0,1)]),(0,[(1,2,3),(0,1,4),(1,5,6)]),(0,[(1,3,4),(0,5,1),(2,2,6)]),(0,[(1,3,4),(0,1,4)]),(0,[(1,3,4),(2,1,2)]),(0,[(1,3,4),(2,1,2),(2,5,6)]),(0,[(1,2,3),(0,1,4),(3,5,6)]),(2,[(2,3,4),(1,1,2)]),(0,[(1,3,4),(0,1,2),(2,5,6)]),(0,[(1,3,4),(0,1,2),(1,6,3)]),(0,[(1,3,4),(2,0,2)]),(0,[(1,3,4),(2,0,2),(2,5,6)]),(0,[(1,3,4),(2,0,2),(2,5,6),(0,0,2)]),(0,[(1,3,4),(0,0,2),(0,5,6)]),(0,[(1,3,4)]),(0,[(1,3,4),(2,5,2)]),(0,[(1,3,4),(2,5,2),(0,1,4)]),(0,[(1,3,4),(2,5,2),(2,1,6)]),(2,[(1,2,4),(0,0,3)]),(0,[(0,1,4),(1,2,5),(1,2,3)]),(0,[(1,2,3),(0,5,1),(2,4,6)]),(0,[(2,1,3),(0,2,5),(1,0,6),(2,1,4)]),(0,[(2,1,3),(0,2,5)]),(1,[(3,1,2),(1,5,3),(2,1,2)]),(0,[(2,1,3),(0,1,2),(1,6,3),(2,1,4)]),(0,[(2,1,3),(0,1,2),(1,6,3)]),(0,[(2,1,2),(2,5,3)]),(1,[(3,0,4),(3,1,4)]),(1,[(3,0,4),(1,5,3),(3,1,4)]),(1,[(1,0,1),(3,1,4)]),(0,[(0,1,4),(2,0,3)]),(0,[(1,2,3),(2,1,4)]),(0,[(0,1,2),(2,0,3)]),(0,[(2,0,3),(3,5,1)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,3),(3,5,4),(2,1,6)]),(1,[(3,1,4),(3,5,0),(2,2,6)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,0,3),(1,5,2)]),(0,[(0,1,4),(3,3,4)]),(0,[(3,3,4),(2,1,2)]),(0,[(3,3,4),(2,1,2),(1,6,3)]),(0,[(0,1,2),(3,3,4)]),(0,[(2,2,3),(0,1,2),(3,3,4)]),(2,[(2,2,4),(2,0,4),(2,0,3)]),(0,[(2,2,3),(2,1,3),(1,2,6),(2,1,4)]),(0,[(2,2,3),(2,1,3),(1,2,6),(0,0,7),(2,1,4)]),(0,[(2,2,3),(2,1,4),(2,0,3)]),(0,[(2,0,3),(2,1,4)]),(0,[(2,2,3),(0,1,4),(2,0,3)]),(0,[(2,2,3),(0,1,2),(2,0,3)]),(4,[(3,0,3)]),(0,[(2,2,3),(2,0,3),(3,6,4)]),(0,[(2,2,3),(3,3,4),(0,1,4)]),(0,[(2,2,3),(3,3,4),(2,1,2)]),(0,[(2,2,3),(2,1,3),(3,6,2),(2,1,4)]),(0,[(2,2,3),(3,3,4),(0,6,1)]),(0,[(2,2,3)]),(0,[(2,2,3),(0,0,2),(1,6,3)]),(0,[(2,2,3),(0,5,1),(2,1,5)]),(2,[(2,2,4),(3,5,0)]),(4,[(0,1,3),(1,4,0)]),(0,[(2,2,3),(0,5,1),(0,0,6)]),(1,[(0,2,4),(2,5,1),(1,3,6)]),(3,[(0,3,4),(3,0,1)]),(1,[(0,1,2),(3,1,2),(3,6,4)]),(2,[(2,2,4),(2,5,0)]),(0,[(2,2,3),(0,1,2),(2,1,2)]),(0,[(1,3,4),(0,5,2),(2,1,6)]),(0,[(1,3,4),(0,5,2),(0,1,6)]),(0,[(2,2,3),(0,0,1)]),(0,[(2,2,3),(0,5,4),(0,1,6)]),(0,[(2,1,4),(2,2,3)]),(0,[(2,2,3),(0,1,4),(1,2,6),(0,0,7)]),(0,[(2,2,3),(0,5,4),(2,1,6)]),(0,[(2,2,3),(0,1,4),(3,3,6)]),(0,[(2,2,3),(0,5,4),(0,1,4)]),(2,[(2,2,4),(2,0,2)]),(0,[(0,0,1),(2,5,3),(2,1,4)]),(0,[(2,2,3),(0,1,2),(1,3,6)]),(0,[(2,2,3),(2,0,2)]),(0,[(2,2,3),(3,5,4),(2,1,6)]),(2,[(2,2,4),(1,1,2)]),(0,[(2,2,3),(0,0,2)]),(0,[(0,0,2),(3,3,5)]),(0,[(2,2,3),(3,2,4)]),(0,[(2,2,3),(0,2,4)]),(3,[(2,3,4),(1,0,1)]),(0,[(2,2,3),(2,1,3),(3,6,4)]),(1,[(3,1,2),(0,0,1)]),(0,[(0,2,4),(0,5,1),(2,0,6)]),(0,[(0,2,4),(1,2,4)]),(0,[(0,2,4),(1,2,4),(3,5,6),(2,1,7)]),(0,[(0,1,4),(1,2,3),(0,6,4)]),(0,[(0,2,4),(3,5,1),(1,2,4)]),(0,[(0,2,4),(3,5,1),(1,2,4),(0,7,1)]),(0,[(0,2,4),(3,5,1),(1,2,4),(0,6,7)]),(0,[(0,2,4),(3,5,1),(0,4,6)]),(0,[(0,2,4),(3,5,1),(1,3,6)]),(0,[(0,2,4),(0,5,1),(1,2,4)]),(0,[(3,2,4),(2,5,3),(2,1,6),(0,1,4)]),(0,[(0,2,4),(0,5,1),(1,2,4),(3,6,7)]),(0,[(0,2,4),(1,2,4),(0,6,1)]),(0,[(0,2,4),(0,5,1)]),(0,[(3,2,4),(2,5,3),(2,1,6)]),(0,[(0,1,4),(3,2,4),(2,6,3)]),(0,[(3,2,4),(2,5,3)]),(1,[(0,2,4),(0,5,0),(1,1,6)]),(0,[(0,2,4),(3,2,4)]),(0,[(3,2,4),(0,2,4),(3,6,1)]),(0,[(0,2,4),(3,2,4),(3,6,1)]),(2,[(1,2,4),(1,5,1)]),(0,[(0,2,4),(1,5,3),(0,1,4)]),(0,[(0,2,4),(1,5,3),(0,1,6)]),(0,[(1,2,3),(0,5,4),(0,1,6)]),(0,[(2,2,4),(3,5,1)]),(0,[(2,2,4),(3,5,1),(3,2,4)]),(0,[(2,2,4),(3,5,1),(3,2,4),(3,7,1)]),(0,[(2,2,4)]),(0,[(1,2,4),(0,5,1)]),(0,[(1,2,4),(0,5,0)]),(0,[(0,1,4),(1,2,4),(0,6,0)]),(1,[(1,0,2),(2,5,3),(3,4,6)]),(0,[(1,2,4),(0,1,4)]),(0,[(1,2,4),(0,1,4),(3,6,2)]),(2,[(1,2,4),(0,5,3)]),(0,[(2,1,3),(2,1,4)]),(0,[(1,2,3),(0,5,4),(2,1,6),(0,1,4)]),(0,[(1,2,4),(0,1,2)]),(0,[(1,2,4)]),(0,[(1,2,4),(2,5,3),(0,1,2)]),(0,[(1,2,4),(2,5,3)]),(0,[(0,2,4),(2,1,4),(1,5,6)]),(0,[(0,1,4),(0,2,4)]),(0,[(2,1,2),(0,2,4)]),(0,[(1,2,3),(0,5,4),(2,1,6)]),(0,[(0,1,2),(0,2,4)]),(2,[(0,2,3),(1,1,2)]),(0,[(2,1,3),(3,5,2),(3,2,4)]),(3,[(2,0,3)]),(3,[(2,0,3),(1,5,2)]),(0,[(2,1,3),(3,5,0)]),(0,[(2,1,3),(2,1,4),(0,0,5)]),(3,[(2,0,3),(1,5,2),(3,0,3)]),(0,[(2,1,3),(0,0,5)]),(0,[(2,1,3)]),(0,[(2,1,3),(3,5,4),(2,2,6)]),(1,[(0,0,1),(3,5,2)]),(0,[(2,1,3),(0,4,5)]),(0,[(2,1,3),(3,5,2),(2,1,4)]),(0,[(2,1,3),(0,2,4),(1,5,6)]),(0,[(2,1,3),(3,5,2),(0,2,4),(3,7,1)]),(0,[(2,1,3),(3,5,2),(0,2,4)]),(0,[(2,1,3),(2,1,4),(3,2,5)]),(0,[(2,1,3),(3,5,2),(2,1,4),(3,2,5)]),(0,[(2,1,3),(3,5,2),(3,2,5)]),(0,[(2,0,2),(1,5,3)]),(0,[(2,1,3),(3,2,5)]),(0,[(2,1,3),(1,2,5),(2,1,4)]),(0,[(2,1,3),(1,2,5),(3,0,6),(2,1,4)]),(0,[(2,1,3),(1,5,2),(0,2,4)]),(0,[(2,1,3),(2,1,4),(0,2,5)]),(1,[(0,2,4),(3,5,1)]),(0,[(2,1,3),(0,0,4)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,1,3),(2,0,2),(1,6,3)]),(0,[(2,1,3),(2,0,2),(1,6,3),(2,1,4)]),(1,[(3,2,4),(3,5,1)]),(2,[(1,2,4),(1,5,1),(0,0,3)]),(0,[(2,1,3),(0,0,2)]),(0,[(2,1,3),(2,0,2),(1,6,3),(0,0,2)]),(2,[(1,2,4),(1,5,1),(2,0,3)]),(0,[(2,1,3),(0,0,2),(3,3,6)]),(0,[(2,2,4),(3,5,1),(0,1,2)]),(3,[(0,0,1),(1,5,3)]),(0,[(2,1,3),(3,2,4),(3,6,1)]),(0,[(2,1,3),(3,2,4)]),(0,[(2,1,3),(3,2,4),(1,6,3)]),(0,[(2,1,3),(3,2,4),(2,5,6),(2,0,7)]),(0,[(2,1,3),(3,2,4),(2,5,6)]),(0,[(2,1,3),(3,2,4),(1,5,6)]),(1,[(2,0,2),(3,5,1)]),(0,[(2,1,3),(0,2,4)]),(0,[(2,1,3),(0,2,4),(2,5,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,14,18,22,26,30,32,33,34,35,40,41,42,48,49,50,52,56,57,58],[0,1,2,3,4,5,6,7,8,9,11,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,36,37,38,39,43,44,45,46,47,51,53,54,55,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [1024,16384,262144,4194304,67108864,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x10000000000,0x20000000000,0x40000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x100000000000000,0x200000000000000,0x400000000000000]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,2048,4096,8192,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,0x8000000,0x10000000,0x20000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 701 701 0xfffffffffff 20 44 0x100000000000 0x100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xf0f0f0f000000000,0x5555555500000000,0x4444444444444444,0xf0f0f0f00000000,0xcccccccc00000000,0x88888888cccccccc,0xffccff00ffccff00,0xcccc0000cccc0000,0x4444444400000000,0x3f3f3f3f00000000],[0xc0c0c0c0c0c0c0c0,0x3333000033330000,0xc0c0c0ccccccccc,0xfafafafaaaaaaaaa,0xddddddddcccccccc,0xeaeaeaeaaaaaaaaa,0xc0c0c0c000000000,0xeeeeeeeeaaaaaaaa,0xff44ff44ff00ff00,0xfafafafafafafafa,0xcfcfcfcf00000000,0xfcfcfcfccccccccc,0x3333ffff00000000,0xffc0ffc0ff00ff00,0x3030303030303030,0xbbbbaaaabbbbaaaa],[0xeaeaeaeaeaeaeaea,0xbbbb0000ffff0000,0x3f3f0000ffff0000,0xeeeeeeeeeeeeeeee,0x5454545444444444,0xf0f00000f0f00000,0x3333333300000000,0xeeeeaaaaeeeeaaaa,0x3030f0f03030f0f0,0x5050505050505050,0x99999999cccccccc,0xbbbbbbbb00000000,0x1111111100000000,0x5555000055550000,0xfcfcfcfcf0f0f0f0,0xffaaff00ffffff00],[0xdd00dd00cc00cc,0xffff4444ffff0000,0x5555000000000000,0xdddd0000cccc0000,0xaaaa0000ffff0000,0xff0fff00ffffff00,0xc8c8c8c8c8c8c8c8,0x404040444444444,0xccccffff00000000,0x3030303000000000,0xffffc0c0ffff0000,0x30303030f0f0f0f0,0xc8c8c8c888888888,0xbabababababababa,0xc0c0f0f0c0c0f0f0,0xfafafafa00000000],[0xc0c0c0c0cccccccc,0xb0b0b0b0b0b0b0b0,0xf0f0000ffff0000,0x4040404040404040,0xfc00fc00cc00cc,0xfcfc0000cccc0000,0xc0c0c0c0c0c0c0c,0x5050505000000000,0x2a2a2a2aaaaaaaaa,0x4444555500000000,0xffff000000000000,0xeeeeeeee00000000,0xf0f0000000000000,0xbbbbbbbbaaaaaaaa,0x4f4f4f4f00000000,0xbfbfbfbf00000000],[0xcfcf0f0f00000000,0x1111555500000000,0x1f1f1f1f00000000,0xf4f4f4f444444444,0x4545454500000000,0xc0c0c0c00000000,0x1515151500000000,0xdddd5555cccc0000,0x3c3c3c3cf0f0f0f0,0xbbbb0000bbbb0000,0x4444000044440000,0xfafaaaaafafaaaaa,0x3f3f0f0f00000000,0xefefefefaaaaaaaa,0x4040404000000000,0xc8c8c8c800000000],[0xff44ff00ff44ff00,0xfcfcfcfcfcfcfcfc,0xa0a0a0a0f0f0f0f0,0xe0e0e0e0e0e0e0e0,0xf0fffff00000000,0x3f3f00003f3f0000,0xc0c00000c0c00000,0xdddd0000cccc,0xbfbfbfbfaaaaaaaa,0xcfcf0f0fcccc0000,0xeeeeffffaaaaaaaa,0x33000000330000,0xffc0ff00ffc0ff00,0x33330000ffff0000,0xcccc000000000000,0x3f3f0f0f33330000],[0xbbbbffffaaaaaaaa,0xbabababaaaaaaaaa,0xfafaaaaaaaaaaaaa,0xeaeafafaeaeafafa,0xffccff00ff00ff00,0xa0a0f0f0a0a0f0f0,0xfc00fc00fc00fc,0x3030f0f000000000,0x5f5f0f0f00000000,0xe0e0e0e0a0a0a0a0,0xbbbbffff00000000,0xff40ff40ff00ff00,0xffffff44ffffff00,0xbb000000ff0000,0xc0c0c0c0f0f0f0f0,0xb0b0b0b0f0f0f0f0],[0x3f3fffff00000000,0xbabafafababafafa,0xeaeaeaea00000000,0xeaeaeaeafafafafa,0xb0b0b0b000000000,0xfcfc0000cccc,0x5544550055445500,0xff45ff45ff00ff00,0xfcfc0000fcfc0000,0x3030000030300000,0xcfcf0000cfcf0000,0xfcfcfcfc00000000,0xffffaaaaaaaaaaaa,0xff0fff00ff0fff00,0xc0c0f0f000000000,0x7070707030303030],[0x7777000033330000,0xfefefefeeeeeeeee,0x3232323222222222,0x8c8c8c8ccccccccc,0xc8c8fafac8c8fafa,0x8888cccccccccccc,0xeeeeaaaaaaaaaaaa,0xddddcccccccccccc,0xffcfff00ffcfff00,0x5555444444444444,0xbfbf0000ffff0000,0x3c3c3c3c00000000,0xeaeafafaaaaaaaaa,0xaabbaaaaaabbaaaa,0xff44ff55ff00ff00,0xf0f00000ffff0000],[0xf0f0f0f0f0f0,0xaaaaffff00000000,0xf3f3f3f300000000,0xeeeeccccffffcccc,0xcfcfffff00000000,0xbabababafafafafa,0x3030f0f0f0f0f0f0,0xe0e0e0e000000000,0xfcfcf0f0cccc0000,0x3737373700000000,0x7777555533330000,0xdcdcdcdccccccccc,0xa8a8a8a888888888,0xeeee0000ffff0000,0x4040404cccccccc,0x3232fafa3232fafa],[0xaaaafafafafafafa,0x4c4c4c4c0c0c0c0c,0x1010101050505050,0x4444000000000000,0xd5d5d5d5c0c0c0c0,0x3030f0f00000000,0x1111000000000000,0x3c3c3c3c3c3c3c3c,0x88880000cccc0000,0xffeeff00ffffff00,0xff88ff00ffccff00,0xffffff00ffffff00,0xff000000ff0000,0xff44ff00ff00ff00,0x99990000cccc0000,0x99009900cc00cc],[0xf0f00000f0f0000,0xeeee0000eeee0000,0xfcfcf0f0fcfcf0f0,0xcfcfcfcfcccccccc,0x5454545454545454,0xffffcccccccccccc,0x1111000011110000,0xcccccccccccc,0x40404040f0f0f0f0,0xececececfcfcfcfc,0x30300000f0f0f0f0,0xafafaaaaffffaaaa,0xb0b0b0b0a0a0a0a0,0xefefefef00000000,0xe0e0e0e0f0f0f0f0,0x505000055550000],[0xffeeff00ffeeff00,0x3f3f000033330000,0xf3f3fffff0f0f0f0,0x7575757530303030,0xfafa0000aaaa0000,0x1010101000000000,0xc0c00000f0f0f0f0,0xbbbbaaaaffffaaaa,0x80808080c0c0c0c0,0xc0c0f0f00000f0f0,0xeaeaaaaaeaeaaaaa,0xc0c00000cccc0000,0x4444cccc0000cccc,0x3030f0f00000f0f0,0xbabaaaaababaaaaa,0xfefe0000eeee0000],[0xfefeaaaaeeeeaaaa,0xfe00fe00ee00ee,0xff05ff00ff55ff00,0x3c3c3c3ccccccccc,0xffe0ffe0ffa0ffa0,0xffc0ff00ffccff00,0xbaba0000ffff0000,0xf3f30000f3f30000,0xf0f0ffff00000000,0xfafa0000fafa0000,0xcccc0000ffff0000,0xfcfcccccfcfccccc,0xc0ccccc0c0ccccc,0x8888cccc8888cccc,0x5050000050500000,0xf3f3f0f0f3f3f0f0],[0x3333000000000000,0xcfcfcccccfcfcccc,0x1010101010101010,0x3232323232323232,0xddddccccddddcccc,0xc0c0ccccc0c0cccc,0xafaf0000ffff0000,0x4444ffff00000000,0xb0b0f0f0b0b0f0f0,0xa0a0f0f0f0f0f0f0,0x10101010f0f0f0f0,0xffccff0000000000,0xfcfcfffff0f0f0f0,0xe0e0e0eeeeeeeee,0xfcfccccccccccccc,0x5050000000000000],[0xc0ccccccccccccc,0xaeaeaeaeeeeeeeee,0xc0c0000cccccccc,0xc8c8c8c8fafafafa,0xfc00cc00fc00cc,0xff00cc00cc00cc,0x2222000033330000,0xf3f3f0f033330000,0xfc000000fc0000,0xd0d0d0d0c0c0c0c0,0x4040404050505050,0x4040f0f04040f0f0,0x32323232fafafafa,0xcfcfcccc0f0f0000,0x4040505040405050,0xdd00cc00dd00cc],[0xc8c88888c8c88888,0x1010505010105050,0xf0000000f00000,0xddddcccc55550000,0xfc000000fc,0xfefefefecccccccc,0xc0c0f0f00000000,0x3232323200000000,0xffccff00ffffff00,0xc0c00000cccccccc,0xcccc0c0c0c0c0c0c,0x5050f0f00000f0f0,0xc0c0cccc00000000,0xf0c0f000f0c0f000,0x5454444454544444,0xffafff00ffffff00],[0xfefefafaeeeeaaaa,0xffffffc0ffffff00,0xdcdc0000cccc0000,0xececfcfca0a0f0f0,0xc3c3c3c300000000,0xc8c8fafa8888aaaa,0xf0c0f0f0f0c0f0f0,0xff22ff00ff33ff00,0xdc00dc00cc00cc,0xb8b8b8b888888888,0xfbfbfafabbbbaaaa,0xeaeaaaaaaaaaaaaa,0x5454444444444444,0xbabafafaaaaaaaaa,0xababaaaabbbbaaaa,0x3f000000ff0000],[0x3232fafa2222aaaa,0xdd000000cc,0xdd000000cc0000,0x3f003f00ff00ff00,0xffe0ffe0ff00ff00,0x3c3c3c3cfcfcfcfc,0xf0c0f000ffccff00,0x7070f0f03030f0f0,0x9999999988888888,0xaa88aa00ffccff00,0x303ffff00000000,0xdd00cc00cc00cc,0x55000000000000,0xf3f0f0f00330000,0x3636363666666666,0xbb00bb00ff00ff00],[0x99009900cc00cc00,0xf3f3f3f3f0f0f0f0,0x3f3f000000000000,0xe0e0f0f0e0e0f0f0,0x3030ffff00000000,0xb0b0a0a0b0b0a0a0,0xfafa000000000000,0xf5f5f0f055550000,0xbabababa00000000,0xe0e0a0a0e0e0a0a0,0xc0c0000cccc0000,0xbbbbaaaa00000000,0xeeeeffff00000000,0xfcfcccccf0f00000,0xeaea0000eaea0000,0x1111ffff00000000],[0xc0c0cccc0000cccc,0xfafaaaaa00000000,0xc0c0f0f0f0f0f0f0,0xeeee0000aaaa0000,0xc0c0000000000000,0x3030000000000000,0xa0a0f0f000000000,0xeeeeaaaa00000000,0xc0c0ffff00000000,0xf0f0a0a0a0a0a0a0,0x3030000033330000,0x3737000037370000,0x2020202030303030,0xa0a00000f0f00000,0xddddcccc00000000,0xcfcfcccc00000000],[0xcfcf0000ffff0000,0x3f3f3f3f30303030,0x44440000cccccccc,0x5f5f00000f0f0000,0xcdcdcdcd00000000,0xf0f0c0c0c0c0c0c0,0x1515000015150000,0xf3f3000033330000,0xefefaaaaefefaaaa,0xf0c0f000f0c0f00,0xeeeeaaaaffffaaaa,0x1111000055550000,0x303000033330000,0xfcfccccc00000000,0x4c4c0c0c4c4c0c0c,0xcfcfccccffffcccc],[0x5050000ffff0000,0xcfcf0000cccc0000,0xcfcfcfcfc0c0c0c0,0xbbbbaaaaaaaaaaaa,0x1010f0f01010f0f0,0xbfbfaaaabfbfaaaa,0xcccc888888888888,0x8888cccc00000000,0xc0c00000ffff0000,0x22222222eeeeeeee,0xc8c80000c8c80000,0xc0ccccc00000000,0xdfdf0000cfcf0000,0xffa0ff00fff0ff00,0xffc0fff0ff00ff00,0x1f1f0f0f00000000],[0x4f4f0f0f00000000,0x32320000fafafafa,0xcacacacafafafafa,0xefefafaf00000000,0xffc0ff00ff00ff00,0xffcfff00ffffff00,0xc8c8fafa0000fafa,0xbabafafa00000000,0x1f1f5f5f00000000,0xaeaeaaaaeeeeaaaa,0x4f4f5f5f00000000,0xefef0f0f00000000,0xc8c8fafa00000000,0xfc000000cc,0x8c8c8888cccc8888,0xe0e0a0aeeeeaaaa],[0x1f1f00005f5f0000,0xa0afafafafafafa,0x3a3a3a3afafafafa,0xff20ff20ff30ff30,0x7575555530300000,0xfefefafacccc0000,0x404040404040404,0x7575f5f53030f0f0,0x3737777700000000,0xf4f4444444444444,0xeaeafafa00000000,0x404444444444444,0xffc0ff00ffffff00,0xff0cff00ffccff00,0xbabaaaaaaaaaaaaa,0xff03ff00ff33ff00],[0xc8c8888888888888,0x1f1f0000ffff0000,0x4c4c0c0ccccccccc,0x2222ffff00000000,0xcc0ccc00cccccc00,0x3232fafa00000000,0xc8c80000fafafafa,0xfe00fe00cc00cc,0xbfbfafaf00000000,0xececfcfccccccccc,0xb0b0a0abbbbaaaa,0xffccffff00000000,0xfbfbaaaabbbbaaaa,0x4545444455554444,0xf0000000000000,0xbfbf0f0f00000000],[0x3232fafa0000fafa,0xff05ff00ffffff00,0x5505550055555500,0xffeaff00ffeaff00,0xffeeff00ffaaff00,0xb8b8b8b8fcfcfcfc,0xbbbb8888ffffcccc,0xc8c8fafafafafafa,0x3030f0f030303030,0xfefe0000cccc0000,0xbfbfffffaaaaaaaa,0xbabafafafafafafa,0x3f3fffff3030f0f0,0x4c4c0c0c00000000,0x8080c0c0cccccccc,0xf4f4f4f4f4f4f4f4],[0x2e2e2e2eeeeeeeee,0xfac8fa00fac8fa00,0xbabaffffaaaaaaaa,0xbfbfafafaaaaaaaa,0xbabaaaaafafafafa,0x5544550000000000,0x3232fafafafafafa,0x1515555500000000,0x4545555500000000,0xefefffffaaaaaaaa,0xeaeafafafafafafa,0x3737050500000000,0x505040404040404,0xcdcd050500000000,0xeaeaffffaaaaaaaa,0xefefafafaaaaaaaa],[0xeaeaaaaafafafafa,0x4444040404040404,0xfaeafaaafaeafaaa,0xfc00cc00cc00cc,0xffcfff00ffccff00,0x8888c8c8c8c8c8c8,0xfbfbfafa33330000,0x4545050500000000,0x1515050500000000,0xffc8ff00ffc8ff00,0xd5d5f5f5c0c0f0f0,0xd5d55555c0c00000,0xffff4545ffff0000,0x3c3c3c3c30303030,0xf3f0fff00000000,0xffeeffaaaaaaaaaa],[0xfc000000cc0000,0xcfcf0f0fc0c00000,0xcfcfffffc0c0f0f0,0xbabafafaaaaafafa,0xffa0fff0ff00ff00,0xeaeafafaaaaafafa,0xfafaeaeaeaeaeaea,0xfafac8c8c8c8c8c8,0xf3f3ffff00000000,0xb800b800fc00fc,0xff0fffff00000000,0x36363636cccccccc,0xbb008800ff00cc,0x8f8f0f0fcccc0000,0x5544555500000000,0xf3f0f0f00000000],[0x33f333ff00000000,0xb4b4b4b444444444,0x3c3c0f0ff0f0f0f0,0xc3c30f0ff0f0f0f0,0xfaeafafafaeafafa,0x99990000cccc,0xffeeffffaaaaaaaa,0x98989898cccccccc,0x99998888cccccccc,0xaafaaaaaaaaaaaaa,0xdd00dd00cc00cc00,0xfac8fafafac8fafa,0x1111111144444444,0xb8b80000fcfc0000,0x99999900cccccc00,0xdddddd44cccccc00]]
def stop_P4 : List (List Nat) := [[98]]
def stop_D4 : List (List Nat) := decS stop_W 14 [0x4505be52298097b5,0x56be056b36a70951,0xfd520290967d51f9,0x26b29809515057d7,0x989095390299b095,0x95207d0290956b02,0x9345d70954ab2980,0xd290953936a70953,16471]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 1 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 14 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[701,711,713,707,708,709,6,712,66,1,98,710,703,320,706,714],[9,156,705,49,23,687,400,274,35,303,281,17,398,18,241,251],[704,702,222,563,2,21,397,3,529,139,215]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0xd7809624b9298096,0x96f938a0709624c4,0x29709624029d6d0,0xa761250290ae648a,0x139512d306139536,0x1b57d62f9b907096,0xd613953000d61450,0xfed7096243f1d050,0x964e938a709624b9,0xd293b09624b96a70,0x6145057d2962440,0xaecb63051395a2d3,0xd78096126b529861,0x96124502ae624e4,0xb98a070968b4e937,0xb3b09624301b0964,0x761250293ae62401,0x55d30709624304ae,0x9eb62441d3090d62,0x242983b096243ba0]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 11 [0x796949b965921049,3]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x99b8096145ab2986,0xae614501be1d6242,0x395345d761395305,0x8909623902970961,0x613953062d639307,0x5306ae61395304fd,0xd862cb6307ae6139,0x39345d00961245ad,0xdbba6217d3070961,0xb613936a00961246,0x937d3d096145ab01,0x99b61395376d0623,0x145e0d36a6139502,0x8ae06393070922d6,0x962401b290961243,0x4fd0961393062d0,0x962378097b61393,0x24a0dc936247d307,0x97b612460edba61,0x23029097b623059]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 23 [0x9709d98247c98961,0x86999f91974e921,0]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0xd3062402980d096,0x62f9029709624a97,0x4309ae66b3079b09,0xcba624029690c612,0x96124605fd612463,0xb9d51986271d3780,0x70962f9e93709612,0xbf930709633df930,0x390d6246a2970968,0x62401b7096240ae9,0x35c00961207d5029,0x6139ddd30096139,0xb978097b61243aae,0x98961f95b90e1d62,0x2307092fd616b502,0xae53061f95b9ab06,0x614501bcae6139b,0x6abb70961dae3953,0x966b307093fd643,0x239b907096239378]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 14 [0x93a2a191a508290a,0x6a5a4a390]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x78096f93070943d6,0xd6125b9067d64ab3,0x97be1d6307097b8e,0xd624519f2d863070,0x4c91a36307097b9e,0x9613953b4d0611c,0xab30290964ab3059,0x5b90612e3d502964,0x18bf95b906133df9,0xd4501b612f9501b6,0xfae612450eae6127,0x6207d30709612450,0xab78096393079b09,0x2961256fd01b64b9,0x90299b0961255d50,0x9a99639630b1d544,0x24a5d029096145b0,0x1b7fd643496a7096,0x61c41a306961250,0x298909615b98a6fd,16571]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 14 [0x794aa149a298a7a1,5608122]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 32 [0x30f0d6124c93f0d6,0xd618b45e929611c4,0x95ca02961245db05,0xf0d6139636a0613,0x243050d696127d43,0x4d6961f9502943d6,0x16b53000d6240296,0xbc999613992d6306,0x611c45bc9361245,0xb630be061cb21d63,0x6a7624029695a61c,0x117d502989616b53,0x98a2961396345d06,0x1b61252987b6145e,0x13950298961245e9,0x61dba61251be01b6,0x6139502974d61245,0x4d502961232d5029,0x30614309af0d612f,0x9502922d61392be5,19]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 9 [0xa989faea0da39ca6]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x5 : List (List Nat) := decS stop_W 32 [0xe92961430f0d37d6,0x6ab307097b612f95,0xac91a362edd30709,0xbe624519890d6124,0x45bc9369612451b3,0x890961247d502962,0x624c91a36966b307,0xb636a06241a369fc,0xfd61230aedf0d61c,0x23d50296479d6301,0x1b61f95b9043d612,0x24502931d61458a0,0xfd22d6145d9d0296,0x6241a06999615300,0x453cba6124a30f0d,0x50d6124505fd612,0x24bb29809624360d,0xb98a06139530f2d6,0x9612502967d61f95,0x953031d624a1a306,19]
set_option maxHeartbeats 0 in
theorem stop_I5x5 : LevelN true stop_T 5 stop_D5x5 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 7 [0x99093a90b539]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x6 : List (List Nat) := decS stop_W 24 [0x5d5b90618b4501b6,0x6d61454be0296125,0x958a02962403a99c,0xb7b612501b67d61f,0x614515d029612501,0x3d5b90626b305909,0x962446d02909612e,0xb630b1d526b30290,0x296133df950296c,0x14501b37d618bf95,0x780964b97809e1d6,0xd6246c70d30626b3,0x921d630624502973,0x996124a5bc93613,0x1cb92d6306124a5b]
set_option maxHeartbeats 0 in
theorem stop_I5x6 : LevelN true stop_T 5 stop_D5x6 := levelStep_fast (nl := 14) (nx := stop_X4) (decH stop_P5 5 [55781659]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := ((stop_D5x0 ++ (stop_D5x1 ++ stop_D5x2)) ++ ((stop_D5x3 ++ stop_D5x4) ++ (stop_D5x5 ++ stop_D5x6)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append stop_I5x0 (LevelN_append stop_I5x1 stop_I5x2)) (LevelN_append (LevelN_append stop_I5x3 stop_I5x4) (LevelN_append stop_I5x5 stop_I5x6)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 216 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[2,9,4,0,14,6,10,1,8,5,18,21,34,33,17,66],[12,13,3,50,59,45,65,15,98,35,11,16,86,60,7,23],[49,58,95,20,87,110,41,22,701,32,311,688,128,101,824,739],[704,732,866,211,206,212,217,831,862,849,139,37,28,705,733,807],[767,764,768,820,821,795,711,241,828,56,177,336,734,129,761,771],[886,27,887,845,884,850,198,852,248,897,907,773,780,709,724,896],[714,703,377,752,816,765,418,782,716,903,715,778,793,747,130,817],[148,806,785,909,863,801,775,777,901,720,787,904,910,707,796,489],[913,836,823,798,225,870,721,766,905,702,372,485,153,731,725,834],[759,763,736,802,723,748,249,247,738,750,754,832,813,814,868,835],[165,861,822,833,842,194,906,837,876,900,869,156,810,889,808,819],[880,841,914,915,799,261,214,393,873,299,287,222,740,327,722,726],[756,671,24,321,62,316,324,916,713,118,776,797,735,786,227,149],[770,718,892,757,751,774,265,729,769,753,504,258,744,378,911,749],[789,708,839,846,783,864,746,755,788,843,762,784,306,317,318,447],[477,854,760,29,772,349,781,26,111,399,803,800,848,244,488,737],[745,815,426,334,847,874,885,155,865,804,871,545,860,881,290,858],[494,339,107,779,888,150,267,158,348,530,160,811,902,894,300,891],[878,912,840,829,830,899,855,879,450,496,805,857,851,893,875,809],[207,431,856,794,883,838,872,540,877,43,310,882,826,382,292,82],[683,457,562,30,147,639,251,613,612,338,281,176,174,55,790,395],[742,728,230,644,295,256,617,572,83,743,561,595,741,487,792,503],[228,844,719,541,538,92,706,895,727,396,46,250,405,685,383,867],[825,898,710,791,812,908,272,730,758,185,381,689,215,676,604,827],[618,590,19,695,853,303,660,464,162,257,115,818,890,717,73,634],[492,609,859,363,242,499,712,280,582,495,274,69,668]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x15d062437811d097,0x97146315d0871463,0x33e307724b907590,0x77126dd53077145,0x2460699961243e53,0x3a99624a961a307,0xfc614636a09c7246,0x6124a2a60614639a,0x6360d087246360d0,0x3d087246313d0624,0x7124508d78724631,0x3079b7438a075909,0x72430780d0971395,0x967a374349078909,0x724593d30697124a,0x51a3071243069e6d,0x6124a96ea3712e3d,0x495c009712392a60,0xa7145349062d7143,0x53e63062498d6303,18]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 73 [0x31d5fd423a21d4fd,0xb93ba295a951d41d,0xaf6d01e6d61d1092,0x1d3c5a0123207d34,0x1d27d17d81d4c797,0xc1d796fdb1da1d59,0xd180393420936b5b,0xd1d1d1d1190141d1,0x393037de1d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0x609a996246369fc6,0x6c9371469d630614,0x2450ecd56d71240a,0x93b096438a070961,0x6972436a70962402,0x247dd630724a9630,0x9630724a96303a71,0x712453063e7124aa,0x6328d8712453073e,0x2d71242a6db07124,0x396c53071240a30e,0x49d712453083e712,0x2cb0a63071240a30,0x7a072402973b0971,0x7242a61a061242a6,0x9a963071242a6ea0,0x93714a96309a7123,0x5b9ab787124520dc,0x3087243297809714,0x1463089a712396]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 66 [0xab957dca4347d232,0x917dda4a4c51dda4,0xd7b87df1d77d67db,0x12d97d887d0ab902,0x90097fd5b32d822d,0x6a74942d7097c900,0x490230a52d31d21,0xfa0a62da7d5c4a19,1518987]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x393e071240a63ba7,0x971245a3e3071246,0x5ab30297145ab305,0xd63061232d630614,0x93612b3e630612f4,0x124a6c9307124a6c,0xa60996246c930697,0x30618dd4a6306124,0x712c3e630611c4a6,0x9780961492d6309c,0x83a724630869724b,0x7124a6308724630,0xf930709612453d3e,0xe07145b9059e1d72,0x12396099612453e3,0x309a71469da96307,0xd7124a63fc6146c9,0x7097b7120a530cb,0xc71459dd30772b93,0x24307690]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 91 [0x2da7d6b7d27942d0,0x2412120406c5c998,0x20d7d32c7d30421,0x24121208fd020392,0xa52df7d3c0be7d21,0xc91a2d62d92d9fdf,0x18d08dc97c41d08d,0x1b11b148d38d528d,0xa0c90a91b11b58d1,0x2db2d68dd992d8c3,7920284]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x535c06124530f3e7,0x714349062d097139,0x4976d071246304e0,0x712453014e71453,0x453890d712479d63,0x1987124524e30712,0x245334e07124503d,0x5972f9307590971,0x126b530297126b53,0xd097430bb79b097,0x24d3790697243070,0x71243018ddcd724,0xc09996124637cd,0xd6306126b5378724,0xd71223d630871223,0x5029fa71245029c1,0x77145490299b7124,0x53496a77241a3790,0x8961630d2dbcd614,0x2b2d5b53071cb630,0x24a6306961]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 81 [0xe998d76e9788d21a,0xb371ab8da8de1d76,0xd79b99c8dafd32a9,0x7a681de2dd8d7cd2,0x23d13d03d529f2d5,0x97de8d79bfd9c798,0x3d52b92b93f8dda,0x8aca1db7d039033d,0xcfd01805b43d09d,0x219d0119d01f6d8]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0xbcc3d61630bc44e6,0x612463054e71630,0x271d630871271d63,0x307110d390a53071,0xb949070971245add,0x306961243025d624,0x1241a3bdd072424d,0x602d3062396303a6,0x3009614a6309a624,0x71246db09971278d,0x9ab05971246c30fa,0x72430739d097145b,0x619d30712467a099,0x972461a30b0d7124,0x463064e71246ea09,0xcdd071396ca30612,0x9712467a38712453,0x246ea38712438c06,0x8097145b978e1d71,0x24ab307097243497]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 79 [0x14103908a08a08a0,0xd53d39d27d129d04,0x163d14ffdefd38df,0xb3921818163d163d,0x9d00e42b392b4742,0x9d559d02b42b42b4,0x2020e3da10e79d6,0x95a3ab1bcab0173d,0x3acca2d83d0]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0xd0697145349000d7,0x45a2d34907124338,0x84e7145e93074e71,0x24502904d7124630,0x297124508d02971,0x63069d0d71245a5d,0xd714512d3490724,0x4a630096246303a8,0xb378712457a8da72,0x71245a3d8da7145a,0x4e5307712463094e,0x97145e0d309b712a,0xb5ca307716b53078,0xa097124530b4e716,0x239630096123930f,0x4e53071395ddd306,0x9712edd53077124c,0x530d3d71450bb298,0x7134d395306122bd,0x2d307123902d3009,0x24f5da9307123950,1]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 72 [0x93d88d83d2adc6aa,0xe0c90c979189d3c3,0xed92b3da3d5c5a30,0xcc3d13da9d99d540,0x95950e010149194e,0x9d7670e76e960e6e,0x62959fc13d9ac9db,0x7419591959195929,0x804019419]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x303a712463bad4e7,0x2430f6d7097246c5,0xa2d307124530e4e7,0xd6124530f4e71246,0x43b3d0eb72463090,0x608712405e630712,0x40297590971245bd,0x709724b9073b0972,0x24a51a30724e4d30,0x70d3062461a09961,0x371239570d307246,0xb6ca306124535dfb,0x3b09712630fdd61c,0x724379b809724378,0xa0d63ba72461a308,0xb71242a60ed07124,0xe0dab30715ab3077,0x697241a3d9077145,0x46ea303a72467a30,0x3071243d8d0c6d72,19144406]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 57 [0xad9d0980e790942d,0x3e9da0e390e31a63,0xd790a00d4c7c0a09,0x10da9f9d3a79a9d3,0xd00ad14119e3d23,0x8b00d43020d1f3d2,0xd30d04dd3dc0eb0e,0x2ad190b2d1a]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x3089d6124515e307,0x97124563d0297126,0xd3051d712458a02,0x7124a0d3d907124a,0xd30eb7124a0d3099,0x124a0d08997124a0,0xd0899712463c0eb7,0x71242a6ba87124b3,0x63025e71242a0899,0x871246087bd7124,0x140a6309a712cb63,0xd73b0971299d6306,0x2430299b09724340,0xd06971232d530697,0x235e5306972463f1,0x25d712395306971,0x1242a64c07124379,0xd1a3071246359d07,0x1395308909724641,0x2ed36246372d03a7,0x12462ed3071246]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 37 [0xde9d50d43ca40d7,0x4d114d412091ad35,0x24ac30d7bf1d00d1,0x1d437d7197190294,9230]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x2a66a071245e6306,0x3061246355e07124,0x6124635dd61265e6,0xa963ba74630b1d9c,0x3c712463c0997124,0x246c93eb71246c93,0x46c9361246c99961,0x997146c939a611c,0x11c46c93071246c9,0x63ba09612430a9d6,0xe071242a682d0724,0x124633ed61246375,0x48d3061246303ed7,0x8c071463085e6246,0x242978096124360d,0xa6303a71246c9387,0x5e61246c53ba7240,0x430593b097124609,0xa5e724307a6d0972,73052935]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 63 [0x104024d124d4124d,0xd50d30b60df3d218,0xa34d15ad24ad323a,0x17ad16ad44d16ad8,0x70d43cad0e38a7ad,0xe0efa00d8b52d80d,0x20b8ad50d390d30d,0x5da3a9adf0e0a28]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x73d62430293b097,0xd071396308962463,0x6c936961243bd354,0x3069611c463fc624,0xe074630699a61c46,0xb937809712cb63b5,0x9097124530c5e724,0x93490709724309b5,0x3d072461a34c0723,0x124634ed07124638,0x94deb71242a63c07,0x71242a6c9612460,0x42a609a61242a6c9,0x82d0712463baeb71,0x245a1d19872461a3,0xba87124a0d3ec871,0x712453d5e0712463,0x3f5e07126c530e5e,0x297124606e061245,0x546d0297124558d0,292]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 63 [0x1bb0164d28b0a54d,0x120823aad2f8dbb0,0x4d3afa3c10101e19,0xd16b1921e11ea3d7,0x23232cad3b9bad60,0x939b0944d60d3243,0x2ddad3b08382d]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x922d7242a60696,0x2498d30e2d713953,0x3016e7242a603a61,0xd07124635ed61246,0x21d6309c7124635e,0x937124a96aa3c714,0x24593d387124a96c,0x6307124f5d0a3071,0x1246c5c937124a0a,0x6cd6124ccd561d07,0x9724630f2d612630,0x302909724b930590,0x62430c4d709724b9,0x6e395306246b5d30,0x9cd62463031d612,0x2a963089d7144d63,0xe630714a6306ed61,0x612463046e712436,0xb63056e62cb63009,0x50d872463050d61c,149040]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 79 [0x2ad74bb9d4731e23,0x891890ad040141e1,0xd23283838057d8ad,0xc0afa82d84dead54,0x4d51e20204d796c8,0x2026cb7e961e6e99,0x912d9fad0fad071e,0x1e0bd0181e21ba13,0x308900bd19]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x3f2d871245366e07,0xe712390a63071245,0x6e6c530712453076,0x9724e93759097128,0x7097b68b4307590,0x99724307d6d09723,0x403d1a30712464c0,0x22d61245c91a3712,0x24a930e2d7139630,0x35d3612466a09971,0x7124635d3071246,0xba9630712484d63c,0x961299da9630712c,0x46309a096246c930,0xc630bc612460a9d6,0x6e7124682d09971c,0x30bb709712cb6309,0x3a712396ea30726b,0xd3090d724570d30,0xa72451a306972452,0x1243069f]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 81 [0x97ba772d1a4d3709,0xd71db4da1ed2d0a2,0x2bd1bddab1ee2db4,0xe74dd98c84d68dd9,0x1cb013bd28947bc1,0x4bd202e3dcb172d0,0xd0ba20ba0bad60d2,0x324a24a089308914,0x5bd05bdb9040234d,0x1a01909c19]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0x3025d7245fb30697,0x2b9d5e930712424d,0x709714cca953071,0x2a6e57a30724e0d3,0x9307143496a00971,0xb9d53190712b6e5e,0x29724520d3069712,0x5d6e02971245c6e0,0xd0613921d5306124,0x430f0d2c71395345,0x7ed712463066d712,0x139304b096124630,0x3070961207d53077,0x2987139536a06239,0x245bb2987124591d,0xe1d7153077b8ed71,0x39630d3d7153077b,0xed7124519c2d8712,0x90297097153077b9,0xc7245fb3031d7244,0xaa19069712a9530b,581]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 107 [0xd529c4d5b029a937,0x1ee4de1ed1ed4dc8,0xd6959695969599af,0xd59759e959695973,0x59e994d59759e96b,0x4db497bd3bd5902e,0x394939494db39449,0x53d19f98bd29dad5,0x91905dccf9b1df4d,0xd59759e95915d6bf,0x4d64ddc59759e943,0xd6a690d03d12e09c,0x939d9bd09bdc2d2b,0xacc1d1bd622ea4d9,0x3bd90f4d79]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 32 [0x45db071271d30096,0x718b45e93771c7d2,0x7695a71217d53029,0xa712437c0fa72430,0x53192b0724a95303,0xd7145c93199a72f9,0x90f0d7125b3d90ae,0x2430d5dc0d712431,0x53c0714cc630ba71,0x299da9530712484d,0xd630612cba953071,0x7124a95aa3c712be,0x3d53087124a95c93,0x9724301d78097122,0x5b929871245e9295,0x8d712453e6e07124,0x5029d6d71245029c,0xd72436a789097124,0x91a3d971243190ce,0x7245c9319697124c,0x2cc0d71c45319069,19387440]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 51 [0x4deb25dabd3949d1,0xcbd61a0d8bbd529b,0x1ba1290ba0dbdb0d,0x32efb89789ca3932,0x5dfa5cc0debd0ceb,0xdfbd895b7b45db93,0x65d355d1cd0c]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x14 : List (List Nat) := decS stop_W 32 [0x630712430dd0f6e7,0x14a95309a714cca9,0x90d7245aa19090d7,0x1278d63062453190,0x13d787245360d787,0x7145e938a5972453,0xa4d7871245acd198,0x971245c4d7871245,0x519083a724519086,0x29771cb6304b624,0x24307dbd0971458a,0x89096139530722d7,0x71463496a0713930,0xd90697246303ac6d,0x302cc0d37d7245b3,0x87124360db3d0714,0x519089a712f9530b,0x53071245376d8714,0x7124501b61407e6c,0x49029724b9078909,0x123950297712395]
set_option maxHeartbeats 0 in
theorem stop_I6x14 : LevelN true stop_T 6 stop_D6x14 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 92 [0x40d9b3b9b4a2a91a,0xdca740d75dca75d7,0x1c50c0942eca4740,0xcd01219904d80d99,0xc9da92a4c52cd012,0xd63cd6bd94d5a93a,0xc4d74a8d15d52e4c,0xa17964d396bbb394,0x970d85db955d61d1,0x2e72e62ed0da975c,0xc2eb2e5cda2e92e8,0xf0de0d6ad2e7912d,0xf4d7aa1d5]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x15 : List (List Nat) := decS stop_W 32 [0xd7097145cae0d307,0x34d2457a37243016,0x30dc71245317e071,0x1245327e0712470d,0x63ba6145b3d909a7,0x961242a53c0714cc,0x242a5c9071242a5c,0x89972451960d0871,0x451913d0871248c0,0xc3d71458a0295972,0x14cc63087142a608,0x490297124501b3b7,0x71217d53077145ca,0xd30724593d30d0d,0x441d03d30712395e,0x971243037efa712,0xed3009712394dd30,0x139300922d61239d,0xc919711c45c93197,0x2430b50d871245aa,0x3087133df9530871,1621909]
set_option maxHeartbeats 0 in
theorem stop_I6x15 : LevelN true stop_T 6 stop_D6x15 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 53 [0xcd6cd95d32a0092a,0x32cadb0d18a7cd17,0xa5d67d801d0c8cd2,0x9469e2e195d9d295,0xcb44b7bd4f2e6946,0x3e3b5d44b415dcb0,0x9cd6a9cd10]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x16 : List (List Nat) := decS stop_W 32 [0x6d787245e93192b7,0x71245e4d78712452,0x903d37123953066d,0x12453047e71240ae,0xa0297712453057e7,0x7713953078972451,0x41ed53071395ca30,0x96145b3d9037d712,0x2f950298712f9502,0x361d712451dd0871,0x453490f2d71245e9,0x8a772453190f2d71,0x74ab307096145e93,0x7d3d7124540d293b,0x41a3790697123953,0x5d71232d37900972,0x379009712430e6d2,0x7145349031d71239,0x190997245319031d,0x453190699a711c45,0x953ba714cc6336d6,4682]
set_option maxHeartbeats 0 in
theorem stop_I6x16 : LevelN true stop_T 6 stop_D6x16 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 51 [0xdc579acd6a0d3d0b,0x5d0f9a5d6be0d43d,0xbcd095e5dd5dc5d8,0x2dccda971d0ca4d7,0xe6f1ddcda3da96c8,0x98d4193405d23e13,0xbb0d18a41ecd17]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x17 : List (List Nat) := decS stop_W 32 [0x77e712467e63ba7,0x8b45e93597124519,0xa6d7124502951d71,0x3987e53071245029,0xe07124306925d712,0x3937c00971245397,0x7e0712453a7e0712,0x45192b029712453b,0xc3d7124519fc9972,0x9d37c009714630ba,0xd7124538d0d712c,0x24529ec871245388,0x6d71245299b871,0x430bb59097245319,0xc7e72430bb290972,0x26336dbc61239530,0xd7e7146336dc3d61,0x2f95b90597124530,0x6d05971245301b71,0x1245e4d059712452,0x1a0771245b90b0d7,148921]
set_option maxHeartbeats 0 in
theorem stop_I6x17 : LevelN true stop_T 6 stop_D6x17 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 55 [0xb06df5db3d09aaeb,0xd00dd9a16dfcdaa3,0xd80d46932a41930d,0xd23d93df2d833e30,0x8a126d77a26dfc90,0x46d36d2dd81411dd,0xd035d54dd0daa6ea,0x53dd35d45]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x18 : List (List Nat) := decS stop_W 32 [0x9e1d71245b9000d7,0x43029eed74b93070,0xb0d7124530e7e712,0x4530f7e712e3d530,0x30771245359d7712,0x7241a306961255d5,0xa3d90712470d3790,0x71245a2d387124a1,0x2983b7245192b0b8,0x71245b9fed771245,0xd0a5307243788909,0x612fcd0a530712b2,0x315d077139530c2d,0x77145b98a0597145,0x45b96a771245b94c,0x8972446d30709712,0x30773d7145029f6d,0xa7145e0d30897245,0x57a340d712457a36,0x34c712430ced6124,0x245e934c7124541d,1]
set_option maxHeartbeats 0 in
theorem stop_I6x18 : LevelN true stop_T 6 stop_D6x18 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 67 [0x798a2da9994dd45d,0x9ea56dc91ac2d43e,0x966d4dd87ea61a02,0x10dfbd095dde8d02,0x53ef7debd8b5a6dd,0x499949bcd7699295,0x46d7dd4a06d54976,0x3a8bd02d12d0b63e,0xe14109d8dd8bbd9a,115]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x19 : List (List Nat) := decS stop_W 32 [0x383d07124508e307,0x124512d36a712395,0x18e3071245e936a7,0x71245b309d071245,0xc60871245a3d340d,0x1240a512d37142ac,0x385d06120a630bc7,0x771f9538a0771395,0xd9d0b0d78b4532b0,0xd71247a30fa71453,0xd3d0971245ea383,0x18b4519029712393,0x541d38712430f0d6,0x597124512d387124,0xf95e9387145315d0,0x28e71245a3d38712,0x145b98a077124530,0x9073a7245b907697,0xa7245e930697245b,0x2d634907245e9303,0x1245a2d36a7149]
set_option maxHeartbeats 0 in
theorem stop_I6x19 : LevelN true stop_T 6 stop_D6x19 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 42 [0x991d083eecd2c52a,0x1d46ddb679991d69,0x9a3e676d593e81d0,0xd65d34ebf905d39f,0xd9a095a6206d6285,0x9dd3b51]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x20 : List (List Nat) := decS stop_W 32 [0xd306127d45b3d907,0x245305d38e71469d,0x597245360d05971,0xb45029597245313d,0x59714538a029718,0x4532b05971f9538a,0x7d71f9530843d78b,0x4548e3071245db0e,0xd71245e9c93712,0x453d9d07714538a0,0x8e3071457a309a71,0x71245ea099712455,0x578e307124568e30,0x9a712463cdd07124,0x45bc93d97145e930,0x9071245bd9099712,0xf953029711c45b3d,0x93a7245305969712,0x7245378697245305,0xe9198da72453783a,0x12453088e7245]
set_option maxHeartbeats 0 in
theorem stop_I6x20 : LevelN true stop_T 6 stop_D6x20 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 38 [0xdebaa3b25d40365d,0x61aaa1c01d299a11,0x4a76d51c69a509ea,0x55db5d96dadd86d0,0xddb5db995da6d86d,155]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x21 : List (List Nat) := decS stop_W 32 [0xd300b71243db0fa7,0x712f95b907712470,0x2974d71245b901b,0x7245302969714549,0x53079b724530293a,0xd712e3d5307716b,0x30731d71255d5300,0x9361232d30096245,0x7245c93696124a5c,0x4a50996124a5c930,0x530712f4d3009612,0x2c9d30096123998e,0x9eb7245e93090d71,0x45c9199971245c91,0xbabc612630bbd612,0x9612630a8e61263,0x24530c8e712b8e30,0x35971243050dac71,0x2450a4d5971245c9,0xd5971245d4d35971,19157188]
set_option maxHeartbeats 0 in
theorem stop_I6x21 : LevelN true stop_T 6 stop_D6x21 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 92 [0xd99b6d41dc5d209,0x38d69dcddb3e5cdd,0xd9cd3ec3ea0d3ddd,0x29ea66d29c956d3d,0x7d33949349edd090,0x97690d7d323aad2c,0x9693969396949396,0xacd693969491f91f,0x1fdd8a1808086d89,0x9493969769430fdd,0x9b3d70d693969396,0x6fcd0208]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x22 : List (List Nat) := decS stop_W 32 [0x5c91987124a53087,0xb71245d4d1987124,0x4d8e53071245c93d,0xd71245b90d0d712,0x490298971245b908,0x8e7124530e8e7145,0x145c939a6124530f,0xea30097124a53fc6,0x96139630d3061239,0x421d5e9371239509,0x9fc714530599a712,0x531906ed711c4531,0xd71463bac3d614a,0x52b2978712437905,0x4d07124a51908724,0xb9ab30709712463b,0x2977243074d70974,0x12456a297712454c,0xfd74349079b097,0x124a930fa7123953,0x12395ded307]
set_option maxHeartbeats 0 in
theorem stop_I6x22 : LevelN true stop_T 6 stop_D6x22 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 70 [0xea609e0daa092a89,0x1940c905ad209609,0x101ab1bcab019dd4,0x6e3e6251b058d11b,0x5a83d0ed10ed8a12,0xd79ccda962d6c10d,0x922d80d0979b2ddc,0x3d4cd67ab1daca97,6882974]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x23 : List (List Nat) := decS stop_W 32 [0x300968b453192b07,0x718bf95305974cc6,0x896d7133df953059,0x1239519087124519,0x3db0712b2d519087,0x123953db071209e5,0x3950296124501b77,0xd0d7125307fdd712,0x372d80d712453f1d,0x724570d30771245,0xf9531907124519e3,0x718bf9531907133d,0x630bc7124a519099,0x8718b45e938712a9,0x45e0d3871245b6d3,0x2b77123930809712,0x1247d53077245e93,0x297b712530597b7,0x724a5d3070971253,0x529e30714536abb7,0x124a5c93197124]
set_option maxHeartbeats 0 in
theorem stop_I6x23 : LevelN true stop_T 6 stop_D6x23 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 62 [0xd6211d030a90a979,0xa529995995f3e2d5,0xdddd7a26d7a31d56,0xd3cd7af0d7aa5dc6,0xad9a6d319093d9f0,0x4e9ad16dcc44b5a,0x3d8cc0d5a84d6296,0x396d32da9dead799]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x24 : List (List Nat) := decS stop_W 32 [0x2959712630babc7,0x2452b02959712f95,0x530897122a608bc7,0x71223d530771390a,0x5c0297124514d029,0x71245029b0d71245,0xbb00d7124502900d,0x71245307ed714530,0xd30712b2d530c0d,0x531960d0712bed52,0x5971271d53059724,0x7d530597245e932b,0xd7245e9192b87124,0x96304b61245c9361,0xb297124501b59713,0x9e4530b0d7124501,0x307124319049e713,0x953198a071239a95,0x99724531969fc71f,0xc6301fd61451909a,0x9871223d5305974c,19160722]
set_option maxHeartbeats 0 in
theorem stop_I6x24 : LevelN true stop_T 6 stop_D6x24 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 72 [0x1ed51dd01d11dfb6,0xdd4dedd2edc9f5d3,0xe9a66de4d5a76d56,0x8d6c6d12999d6514,0x15a629ea16d629dd,0xdd3eddb01db0175d,0xe0ad0d7dd4ed24e2,0x9152291a77d44e34,0x15ed54e195d32c14,0xa62f5d0]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x25 : List (List Nat) := decS stop_W 32 [0x530771223d531907,0x18bf953077133df9,0x40d7718b45b90597,0x57902969724520d3,0x77245490293a724,0x245e97a37245b5d3,0xa3061630d2dfbd61,0x23953059e72495d1,0xafc71269e3953071,0x5190699971453199,0xc79e6263009bc624,0x7124aa953071630b,0x29d0d71245d1d029,0x124502980d712450,0x3bdd062451a34c77,0xd07124a95ea37124,0x3490b1d612395372,0x78724a5319069746,0x7126308bc7123953,0x29771390a53022d,0x125b90597b712f95]
set_option maxHeartbeats 0 in
theorem stop_I6x25 : LevelN true stop_T 6 stop_D6x25 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 68 [0x36d18d07edd5d6ed,0xa0d536d4ede2d11d,0xed1971964e81072a,0x3b9591974e8ed78,0xed8c9041030d90d9,0x4e418c1d5b938dd9,0x4ecc5bc0802c5808,0x9cddb6d7cd6da4e9,9]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x26 : List (List Nat) := decS stop_W 32 [0x73fd71253072fd7,0x243190692c716b53,0xa029712f95190297,0x95319043d7145198,0xd714a531909a71f,0x24a2a5061243d90f,0x1908712438c0eb71,0x5361d006d71271d5,0xd37145349b4d0724,0xf95e93771240a5d4,0xa71247902964d712,0x5c9309a723953073,0x7c071247dd530714,0x25b9787b712402d3,0x4b3a61245786d871,0x7124790295a74630,0xe3790712457a3f1d,0x7245c93069712489,0x379071243f1d38d0,0x245ea372d712402d,0x35c07124534ed071,1198494]
set_option maxHeartbeats 0 in
theorem stop_I6x26 : LevelN true stop_T 6 stop_D6x26 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 44 [0xaedb4e2c19f9d529,0x89add9a0c99fbc4e,0x7d36cdbddcbdbed,0xdd2d6fb1ed589202,0x79189192dc0d80ce,0xd4e8a0d010]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x27 : List (List Nat) := decS stop_W 32 [0x3e8d71245e93c5d7,0x12453a9e071245e9,0xbaeb71245094deb7,0xf95305943d712453,0x9b959712b9e63061,0x724502976971245e,0xb78909724502973a,0x7123953080d7430b,0x354d07245b319069,0x241a3d9fc7124b5d,0x35d3612456a09971,0xa7124535d3071245,0x5c9e3072f953190d,0xd612a953089d7124,0x4582d099712450a9,0x9712448de5d30712,0xe938a871271d3080,0x3b714cc0a6307145,0x12f95b90612f9530,0x32b07712f95b9307,0x26b3070962f95]
set_option maxHeartbeats 0 in
theorem stop_I6x27 : LevelN true stop_T 6 stop_D6x27 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 65 [0x7ed44d3b0db9dbd7,0x2dda3ed08381ce5d,0xd0946a56a5c3dfc3,0x34d3d90624bd20de,0xedd6d21d4abd4b92,0xeed48d79db6de4ee,0xfdc5dd6dfed6ed,0xcec23df2d1fdec29,0xaedc3dec1fd33d9]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x28 : List (List Nat) := decS stop_W 32 [0xd530771232d53077,0x724541d1a37712f4,0xa3d9071241ad9099,0x124a5aa190711c41,0xea380971245c9387,0x29871458a0296124,0x71253787b71458a0,0x1d056d7243bb7809,0x62438a0709712456,0x5d30096139ca3009,0x971239537c071396,0xa5319fc7124a5305,0xc071cb630d306124,0x4d9e530712c9d537,0x51d712f95aa38712,0x532b05971243050d,0xeb712395305972f9,0x40a70d30712453c0,0x3d712390a30fa712,0x395b90771f953074,0x123953029712]
set_option maxHeartbeats 0 in
theorem stop_I6x28 : LevelN true stop_T 6 stop_D6x28 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 71 [0x949292ed5499ed99,0x910d3fd1a0cd2fd8,0xd74dc0d5af4e8cd8,0x4497494493a33d90,0x194b394497494b39,0xd20d01e7d62605e1,0xd2a0fd429420d1f3,0x6e5dfed59d57a670,0x3d7a15e5c6d28d1c,920917]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x29 : List (List Nat) := decS stop_W 32 [0x78909712430eed77,0x2453f1d769724029,0x933c7245372d73a7,0x61245c93eb71245c,0x1c45c9361245c999,0xc93071245c909971,0x6139530b1d611c45,0xd53059713953075d,0x18dd4a53190712b2,0xc099711c4a531907,0x71271d5378712453,0xd0293b718b450298,0x724502969624520,0x2d57a307123957a3,0x999614539afc6123,0x124306949d724506,0xfb306241a3d90697,0x9612395e93071395,0x21d63490724503a9,0x30712b2d5e930714,0x1479dcc6]
set_option maxHeartbeats 0 in
theorem stop_I6x29 : LevelN true stop_T 6 stop_D6x29 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 74 [0xd18925efc22d7b09,0x96f999f924ad323a,0x9919b8dbcabf999f,0x3195292c29f0d196,0x5ecedb978daa21d5,0xcd2a2b92b94a06a3,0x3fd5dd6dd2fdded1,0xabb67e9bb6dc89d4,0x2973d01e6d61d156,24277]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x30 : List (List Nat) := decS stop_W 25 [0xa19871469da95307,0x124198c0b8712457,0xea19872453750d87,0x712f95e935971245,0x51a37871f9538a08,0xd5d71245e93db724,0x40a5305d71240a30,0x86d7124e9e530712,0x4502939d71245029,0xd7124541d3b0d712,0x57a307124512d300,0x1243073de2d7124a,0xd534c0714509a996,0x7141a3d909a712e3,0x5e930724f9e6303a,0x6124a5b3d907124a,0x126dd630]
set_option maxHeartbeats 0 in
theorem stop_I6x30 : LevelN true stop_T 6 stop_D6x30 := levelStep_fast (nl := 216) (nx := stop_X5) (decH stop_P6 33 [0x956fb89189109a90,0x234e4dd4d9a25d50,0xbeda6d96d091447d,34750753]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := ((((stop_D6x0 ++ (stop_D6x1 ++ stop_D6x2)) ++ ((stop_D6x3 ++ stop_D6x4) ++ (stop_D6x5 ++ stop_D6x6))) ++ (((stop_D6x7 ++ stop_D6x8) ++ (stop_D6x9 ++ stop_D6x10)) ++ ((stop_D6x11 ++ stop_D6x12) ++ (stop_D6x13 ++ stop_D6x14)))) ++ ((((stop_D6x15 ++ stop_D6x16) ++ (stop_D6x17 ++ stop_D6x18)) ++ ((stop_D6x19 ++ stop_D6x20) ++ (stop_D6x21 ++ stop_D6x22))) ++ (((stop_D6x23 ++ stop_D6x24) ++ (stop_D6x25 ++ stop_D6x26)) ++ ((stop_D6x27 ++ stop_D6x28) ++ (stop_D6x29 ++ stop_D6x30)))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x0 (LevelN_append stop_I6x1 stop_I6x2)) (LevelN_append (LevelN_append stop_I6x3 stop_I6x4) (LevelN_append stop_I6x5 stop_I6x6))) (LevelN_append (LevelN_append (LevelN_append stop_I6x7 stop_I6x8) (LevelN_append stop_I6x9 stop_I6x10)) (LevelN_append (LevelN_append stop_I6x11 stop_I6x12) (LevelN_append stop_I6x13 stop_I6x14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I6x15 stop_I6x16) (LevelN_append stop_I6x17 stop_I6x18)) (LevelN_append (LevelN_append stop_I6x19 stop_I6x20) (LevelN_append stop_I6x21 stop_I6x22))) (LevelN_append (LevelN_append (LevelN_append stop_I6x23 stop_I6x24) (LevelN_append stop_I6x25 stop_I6x26)) (LevelN_append (LevelN_append stop_I6x27 stop_I6x28) (LevelN_append stop_I6x29 stop_I6x30)))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 985 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[9,2,0,8,4,3,5,1,13,6,10,14,7,11,12,17],[27,33,15,26,29,28,32,21,18,47,19,16,36,24,34,53],[48,44,57,41,52,70,40,73,20,30,25,77,58,122,69,62],[75,35,63,74,81,96,49,92,120,64,43,66,101,88,97,61],[55,82,45,54,123,31,102,89,83,118,46,136,142,93,56,129],[67,91,105,148,103,152,145,141,22,114,90,151,104,108,143,169],[23,115,60,138,164,147,208,137,146,109,237,199,173,133,132,121],[117,125,162,232,201,264,273,127,297,242,168,366,226,134,113,190],[126,224,110,1248,1249,186,428,154,100,184,150,165,175,167,163,135],[213,183,39,189,159,158,722,342,1260,1261,371,391,392,332,358,218],[107,333,228,259,191,130,160,42,200,1039,903,883,216,260,340,986],[196,171,1556,1412,192,904,220,402,1353,236,111,937,312,1030,239,1014],[1367,1368,219,811,243,861,1135,345,330,204,1139,124,149,363,599,156],[1012,87,1083,638,197,913,86,859,1292,855,857,99,895,1449,1675,991],[1450,1676,708,500,335,962,176,246,915,37,816,987,202,1168,180,782],[866,195,823,1526,1441,1141,1142,729,1544,178,425,341,1165,188,1201,756],[1576,490,288,373,934,932,467,323,1116,1161,873,1162,364,221,749,1061],[460,953,509,1285,1121,1609,238,824,1091,65,1519,1213,1138,1471,1535,1473],[1221,1167,1623,172,275,319,390,1604,1290,253,1652,1662,1665,1622,203,207],[367,1485,1371,524,383,209,446,1380,1516,927,928,1307,1522,1002,1081,1311],[799,1073,872,1074,1051,1400,1328,1052,1329,736,741,742,1114,701,1137,998],[781,762,981,914,1608,1218,1037,769,50,250,1282,1041,1414,1239,1240,1043],[482,715,754,989,739,666,944,1266,1113,1630,763,1489,776,973,1438,1616],[780,804,384,978,283,1111,856,1280,990,1523,734,1082,1668,1102,1557,724],[921,1562,922,1565,1566,1153,899,980,678,704,1038,1000,1265,1413,278,908],[1658,714,783,822,1433,1267,491,1106,1107,882,293,834,853,1477,1478,887],[1575,1235,863,1264,836,251,1001,1104,1084,1625,999,205,1021,473,1483,1344],[1345,1332,1178,949,837,974,938,709,907,1315,963,936,1549,840,1169,1555],[967,970,964,931,479,1049,982,459,269,1372,1369,1370,544,924,276,376],[518,1055,983,659,730,461,440,1238,1611,807,1673,1674,841,1289,1080,174],[1340,1324,1223,1143,1552,870,1663,1545,1199,1122,155,308,1402,1404,1337,1577],[328,1306,1338,1323,231,368,1644,1288,257,1464,1551,337,480,740,291,1157],[361,1619,1621,1222,365,502,1262,1263,1386,1559,262,1401,1403,1209,1417,272],[1410,1411,385,282,1460,1592,1531,1366,1225,280,386,1303,1164,1347,1605,286],[1388,185,575,1346,1195,294,1666,1470,1528,1442,1373,696,302,1583,298,1247],[215,387,1349,304,679,375,584,1679,1244,1635,1637,601,588,1603,515,576],[654,631,423,1152,809,810,310,657,817,879,880,1596,1115,1318,1610,1023],[38,598,1425,1210,1664,1033,941,355,844,723,727,892,1066,758,743,992],[566,552,1054,1229,1230,768,919,874,1232,787,858,1109,1278,1430,867,718],[868,1465,1508,771,475,1383,263,747,833,717,1631,946,411,1599,952,1110],[728,789,1418,1065,1632,954,891,774,773,792,778,842,828,775,993,230],[733,995,996,444,621,569,1302,1511,1670,784,744,713,791,969,712,843],[252,354,748,752,1294,1295,1319,846,761,918,1429,652,537,51,1058,808],[786,1059,719,738,848,1624,1374,1451,1286,1185,851,710,815,1028,470,593],[832,716,546,878,720,888,1554,655,1475,1476,1301,849,770,628,1154,1580],[765,1591,755,757,897,806,1088,1431,1220,1432,1479,1466,889,1640,798,731],[585,1089,721,945,1310,909,1128,1132,845,750,894,698,697,684,948,1024],[514,591,1155,1192,1156,394,1194,675,794,1060,860,813,838,1011,1339,476],[902,850,1217,1070,1006,1396,1188,1424,939,1182,869,1525,871,1044,968,971],[994,972,1469,1129,1258,940,1071,1163,826,351,583,929,900,930,764,933],[935,1005,1456,1150,965,1007,1008,759,1009,1013,592,1175,1227,1075,1094,536],[605,916,1472,1316,1196,1529,1197,412,950,1062,958,1067,711,1077,622,523],[533,1032,1100,1036,388,905,1040,1031,630,725,890,1029,462,1268,1243,1269],[943,670,1300,1613,1205,1022,1317,522,1019,1020,1097,1395,793,737,820,821],[827,1275,1298,1276,1277,1299,1420,1304,1305,1510,1308,1561,1312,875,528,1428],[1283,1085,1105,1035,1548,1377,1134,1117,1484,1645,1543,1589,1547,1119,1231,1461],[1572,1595,1321,1159,1160,1655,206,360,1177,1233,672,1647,1356,1183,1639,1612],[801,1362,1421,1174,1327,1130,1568,1518,1151,1228,1272,1594,1463,615,1524,1358],[1537,1495,448,1216,525,1273,1274,1202,1179,1191,1190,1586,1541,1542,1193,1331],[1226,1212,1667,753,1181,1530,212,1166,1207,1394,1468,1208,1125,1146,1363,830],[610,1590,1606,78,1553,1214,256,1215,663,1506,1507,357,1614,1641,1488,1406],[1407,534,1493,1257,1455,1241,1497,1515,1364,911,1427,1443,812,1419,1657,1505],[1520,1573,1521,1180,1574,700,690,814,1158,1375,1593,1271,1504,1297,1532,677],[647,923,1445,825,1494,244,478,1314,501,1669,1354,1334,796,1335,1378,1648],[1336,1379,1076,1503,694,682,1144,415,508,1684,1365,1187,1170,1348,1677,624],[641,1683,1659,1536,1326,1256,1127,1481,305,1439,1607,315,1597,1384,1387,1385],[1416,414,1598,1389,1253,1325,1293,1454,1437,1422,1643,1147,441,961,1602,579],[847,1079,1405,1615,1514,1496,1426,1627,1446,692,920,430,1527,1242,1628,1124],[1539,586,1320,1458,667,1459,1003,1435,493,1487,1123,505,519,553,153,1500],[1457,1649,1509,951,1656,240,669,1447,1650,401,560,1546,1351,1550,1415,1651],[161,1189,573,233,417,1587,1173,1234,1236,1671,1646,1118,1633,564,1636,1638],[596,211,706,1534,1620,876,1101,910,745,570,865,1219,988,1309,1578,1252],[802,1254,1255,831,581,766,862,1063,797,800,957,1588,746,1184,1678,633],[1186,777,1046,760,1482,1056,1090,1064,906,1359,1072,1513,1095,1096,803,338],[571,629,852,942,1093,885,1133,979,1172,1086,619,975,977,976,1397,1313],[1087,864,1392,1092,1045,790,901,1682,956,955,772,959,331,1078,997,1050],[254,344,818,702,819,703,966,456,1018,985,1571,1004,568,606,917,1025],[1010,510,926,735,912,1342,443,1357,1436,1360,1069,1068,732,751,1103,626],[1015,785,835,896,369,877,705,886,1251,611,707,854,1333,881,726,1034],[1204,580,542,407,1198,1491,59,1680,1099,1148,1171,1560,839,779,1399,421],[1098,884,1042,1660,1498,1291,295,664,1393,382,1448,795,1533,451,1618,471],[898,1474,1296,1462,627,1047,1017,1502,1626,1490,1376,1408,362,1250,420,925],[1517,829,1053,526,984,1016,1176,558,1203,1540,1126,1341,1224,436,616,1361],[498,370,1440,1570,1409,1281,1492,1322,1382,1206,1453,1538,1149,1246,271,1499],[1330,1486,1501,452,1390,1512,1391,578,170,1617,265,1381,1355,691,1284,227],[1352,1452,1027,1026,960,1131,255,279,292,1480,1048,1057,1467,1112,1108,1564],[1398,567,1270,607,1237,649,1585,1661,429,1343,805,1629,1200,788,1563,1567],[767,1145,1579,1600,1287,1601,1681,1654,1582,1581,1584,1259,314,296,329,1434],[1558,381,1136,1634,1642,1423,1211,1350,1279,1120,1653,947,1569,1245,893,1444],[1140,1672,614,1685]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x781245aaa1d1908,0x26b5307712453dad,0x6306124530690c81,0x24630d3009714f3d,0x300b3a8125630bc7,0x81245304b6981245,0x38a0781245363d07,0x124530699fd81245,0xae2d812451a34c08,0x45fb36a081245303,0x71243062d8909812,0x53050d72463d9009,0xd712453050d88124,0x530ead88124530ea,0x908124530f7d7124,0xa6309981240a63d,0x8124a9637908124,0xb354d08124a96349,0x71245afd3071245f,0x24634b87124630b8,0x630d308243780961,74762]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 333 [0x93afea96e2d678d,0x9bfef2d3ac922f3,0xed03ddfe788d7cfe,0xdfeffeefe0903d5e,0xf03df2defe03d,0xff2d88df2d100f,0x98dbbf2da22f03d2,0xaa8d74972ea76229,0xa8d49eaa8d6a8d7e,0xd5d300f121315913,0x14b124b1d5d400f1,0x11a06060fed4b14b,0x98a0980fd2811a16,0x462d500f098a1fd0,0x3fd392fd72962d29,0xfd5954fd8398392a,0xd692a696fd0600f5,0x700f187fd3296970,0x4a9fd12188fd1818,0x22f10d812afd1491,0xd900f87fa7800f8b,0x7800fbfd13d83913,0xf8dfd39cfd82a8,0x67570defd39b00fa,0x8a58aaa58a58a197,0x5ffd398a5392a8a5,0xc900e15b125b1b91,0xf49e3dc00fc22f,0xff00f262e00fc9d,0xf610e4cda1da601,0x2f20e310f210f011,0x3510fda6c410fd2,0x96b8d9970de22ff9,0xd7610f30e1959991,0x1975720d720d7520,0x920d720d7f22f2a7,0x60f3d06060396061,0xcb710f060cb032f,0xcb6021d021d0710f,0xed8d6c8de5d6cb0,0x8d70e60ee5d50e34,0xe3a0ed8d90e80ec,0x2fd8df8d3e8dd8db,787]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0xab3077124530f2d7,0x8145b9307e1d8145,0x74d7812453064d7,0x124508d307812453,0x5d3071245a5d3078,0x7124530bfd71245b,0x53cfd07124614d30,0x8d712453031d7124,0x246328d071245301,0x811d81246308ac81,0x240a6300c8124630,0x3071246cdfd53081,0x430297097124efd6,0xd0712453f1d06982,0x541d1a30812453ff,0x306124500e307124,0x245372d03a812396,0x3490812463010e71,0x245320e07124502d,0x2c8124512dfb3081,0x5338d0712453c5d0,292]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 356 [0x3810f3232f29c0e3,0x304db10fa10f910f,0xf14d3810f3d0e04d,0x76bd10f7e0e39c10,0xe10f72d3901e7f0e,0xf0e332f14d01e14d,0xfdb09020ff10f14d,0x20f220fdb591a120,0xc097c79da2792793,0x520f5420f1a59097,0xf39c9a9620fc9a9,0x39820fa91a39a972,0xf99920fbc11e432f,0x21ebc71999bc7532,0x45454cc632f41999,0xa20f4040404f5d45,0x2a1313404340404a,0x1e832f613131732f,0x9629b20f7b296293,0x62d41e29c20f7b72,0x20f61e7b7297b51e,0xbc2bc424cc932f4b,0xf4e20fd20f4d20f4,0x71e471e471e40a32,0x2f19dcb81e3909d6,0xb030fa980df20fb3,0x303037378c32f0c,0xb06d29d793030303,0xb1ea1e91e06d16d8,0xd798b79e1ed1ec1e,0x9420f5939dc1e816,0x2ef1ec1e90e80e7,0xd32f130f5b49d90d,0x30f09c909230f71b,0x59d8330fc94c8093,0x23530f39e32f430f,0x32f2a131f0d11913,0xd410f12e024d131f,0x2ea0d630f124d024,0xa0d830f730f00a2,0x930f100a69da0df9,0xaa30fa0d26d0aa0d,0xc30f69b30f79d9b0,0xa04a142f106042f0,0x29301d129001d604,0x96912932934dd30f,0xd69eb3969eb69763,0x1c91c939cc789d70,0x1c913918]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0xd90697124a63d907,0xc7242a6300972463,0xd30b1d714630d309,0x71245a1d38724630,0x548d307124520d38,0x307124530e307124,0x2453fad07124558d,0x2d8712453fad0881,0x1245300bd712453c,0x73d7124530ac698,0x12495d305a712453,0x592c8124530d5d7,0x245305942d812453,0xad712440e5319081,0x7124a63061246303,0x7d300971463d909a,0x24520de5d3081248,0xb308812451a30881,0x812463db071245f,0x5304b61240a531ad,0x145b9ab3078139]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 383 [0x40f136df30fe30f1,0x40f140f14a132e20,0x1b41b1fb2340ffb2,0xf4640f540f440f4,0xf423d340f499d274,0x2d92d9242940f840,0xda9d2a9d21a9d42e,0x2a9d2494252e12fe,0xb9d4272e62e4b9d4,0x6c9d12131b9d4c9d,0x82e252a40f78d262,0xa985a939a98a40f6,0xf585892ea9592e25,0xa2eb1d85b40f8242,0x9767570dc1d5b40f,0x2e75744d7519c1d1,0x97dc7dc7b2eb0d7b,0x19dc7dc7342f2a71,0xf252639dc2dc2dc2,0x626c2e910f262c40,0x434535345434c40f,0x5e2e442fcc2d2ed9,0x5d40f5c195c7542f,0xfab03e019f2e5c7,0x46742f0642fab0e4,0x642b454f40f2b645,0x9f919e9d1a141d9d,0x36d0303030303030,0x141436d150f050f2,0x141432e250f2fb14,0xf842f49fdfb4fb14,0x50f350f4594fb942,0xf413e2550f446d4,0x9ba2940fba456d24,0xf5a29dc2933ddc2,0xf33d5a33d2954d65,0xf92eb42f831d8a42,0x9a939a92823e5750,0xf9da939a933edfd3,0xf7639a9ffd39a939,0xc7497e3d7e00f850,0xf6e3d49f00f950fe,0x64db50fc42f61a50,0x9c50f51943d19591,0x9543d1943d5d50f1,0x43e8978922e71951,0xdf50fe0e39e50f19,0xf060f01e1a14d72,22]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x69812457a50e308,0x45ea303a812457a3,0x2d81245e9302c812,0x300c0971245e9304,0xe712453090d7246,0x245301bd71245306,0x5981245360d0ac81,0x38a05981245363d0,0x9724307590971245,0x51a3d90812467909,0x897124570d307124,0x2464909971463490,0x68d812421d63071,0x124630ac7124a963,0x37908812463011d7,0xb712463490881246,0x46304ad7124a9630,0x79b8124a9634b712,0x1a3d905a81453490,0x712392bd5307124,0x14cc53061246370e]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 368 [0xb9653e0382dd42f3,0xd9bf90983e73e63e,0x78a3e93e09f9190a,0xc95909590959b3e8,0xd24c9424c94c91b4,0xfb0d29629690d41a,0x82e90d229fa29260,0xfd3eb0d2b0dc3e29,0x3d9b51976759b260,0x8287360f78787193,0xfd8767e3e2a360f,0x992d191fd8a14184,0xd560f460f66d88a0,0xd760f660ff3e7916,0xf500f960f3860f2a,0xd66d14e04ee5da60,0xee5d834e24ef3e16,0x9dd1d4b60f2d1df3,0x42fab8e42f4d1d49,0x2fcc2898d53ad99f,0xf2bd60fc60f44e05,0xff60f29592959e60,0x9229592954e2b070,0x4d14ad54e64e2b22,0xd69d159174d15917,0x1d170f01001d074,0x6d0270f76d830f10,0x74e2370f49601d17,0xf470f495ad49249,0xf495ad49e1d4957,0x211d136c152f3457,0x5b25b72670f25b26,0x1084d0670f5b284e,0x70f8c08c084d770f,0x39609d3968c18c08,0xe0619d094d3606ad,0x26464694ea980d12,0x303030303030346,0x11d16060970f111d,0xa70f1a72d59970f0,0x253db4eb70fa4e09,0x19c4e252f892953d,0xd4ef9d4e19e9c70f,0xe91989789719e919,0x90a19d4e19e9190a,0x290404ba40404e91,0x1999ea19f0e99404,1677802]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0xbb7881245391d788,0x71246305ad712453,0x502989712450295a,0xfa812463d1d07124,0x4cc63071245383d0,0x75a81278d530612,0x3790c1d0982451a3,0x98124505a997124,0xd5fb3081243490fa,0x812450899971243b,0xb8da712437c08909,0xd40a53490812450,0x3071242a0a630811,0x437908909812467a,0x349071246ea30712,0x437c088d098146ca,0x2d8124519082c812,0x63068d7124519084,0x7124593d37908124,0x3d31908124635c0,0xfa814cc563071245,19157768]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 294 [0xe096d70f620fe4e2,0x313131b0eacffef4,0x6d352f8132313131,0xf7ade70fe2d96d8,0xf8ae70fd9d8d9df7,0xddb080f7ad8ad452,0xdbe9d180fdbe9da6,0xa380f15c213280f1,0x2315c1f2e5c15c14,0x290f1d06552f023,0xd0f1d0f1d04902a1,0x9519543d1943d5f1,0x89652f580f7480f1,0x83fd7480f195650f,0xb17922949859ad2a,0xf15e05e4929491a,0xb8d680f121274961,0x90c90c90b0d90491,0xda25e752fc90c90c,0xf2950f780f65909,0x9880f400fe3d6285,0xf6b96010f409d64,0x14145adda4b60f98,0x9da4d49852f6b914,0xf3a4d0a4d110f01,0x4d952f20e0170fa8,0x74efc84d3fc0a4d8,0xaadb4d1235e16131,0x405095bad8492931,0x130603080da52f10,0xb80f163eb96b911d,0x1261e7b17b17b213,0xf31d808b9c80f17b,0x80f1c3e85594ab52,0x2ea1c4d880f1c4dd,0x323152eea1ea1ea1,562]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x97898124502975a8,0x4530bb7898124502,0x95a8145ca30bb781,0xd39530612437906,0x3a81453495c0711,0x4f5d630712498d53,0x98124535c031d812,0x1d009712435c0890,0x812453006d712430,0x4b09712453db006d,0x2434907097143490,0x6981245379073d8,0xd45ea30712453d1d,0x9071239530fa7110,0x3190d5d8134d4534,0x8124a95309c81245,0x98c081245aa1902c,0x2453792b08124531,0xa8d71246c5349081,0x12453016d7124530,0x903a812453490698,0x1242a67907124537]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 288 [0x95f80fe80f45ecad,0xe7c39090f55edad7,0x90faa190f0902e65,0x375e000f65e09592,0x695485e1b4100f37,0x51950a390f19725e,0x95e0a1950a490f19,0x590f9979941e7997,0x19690f76600fead7,0x2d0f1d0620e210f7,0xd16a2d0a2d0ea10a,0xa20dead4922932a2,0x5a29aa5a2920d29a,0x5790f565ec690daa,0xeca5e90decfad5fa,0x29363d3fadec790f,0xa2935a3293293293,0xf2ad5935a63d43e5,0xf1eb5e39d990f890,0xe5ed5ec5ee8d3b4e,0xb2c5ed4d3c5e3d4d,0xda90ff5e35921b21,0xf7fc19fc190970b,0xf971bd719750adb9,0xd19571bd706ec90f,0x691bd1905e71971b,0x26f969f9390f69f9,0xce90f3da4d90f259,0xb0b6d053d30306,0x19f90f49396390c6,0xda26e0a0f16ec52f,0xa0f6491949591a0f,0xa73a0f76710d61c2,0xc4a0f73a0f2a0f7f,0x90db4a0fdb767db1,0x5a0ff5ec95905905,0x980f7d97f9d900bd,0x424bb2436ebb42]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0xe5d3071242a64907,0x71246304bd71246,0x5360d0881245360d,0x881245313d07124,0x45363d071245313d,0x7d81245363d08812,0xb93070971245308f,0xd37907126b530624,0x712480e530712424,0x82d00c81243d900c,0x812492d630712463,0x630712492d630d30,0x1245ca37881245bd,0xd2d712457a93d308,0x72461a3061253190,0x903d3081245390e0,0x245e9a0e3081245e,0x81245353d40d081,0x963081245a3d353d,0xa963094d812484da,0x3871242a63ba7124,1197738]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 362 [0x6e730f10f1d0a80f,0x1d0f91046e06a0f4,0x7a27ab927a246e0f,0x7294d72d52f7a0f2,0xfb0d2d3eb0de52f,0x4d294d272bd23a7a,0x5b2bde4d2e4d23ae,0xa0f5b7f52f5b690d,0x84e5b75b56e7fa78,0x66ee3ec939c98a0f,0xeaa0fc99a0ff4d5b,0xf8c751976759b81,0x6e0902d0902d1987,0xca0fba0f05d098c7,0x181818030fda0f09,0x986e639828281818,0xd14e04e29dd93963,0xe60ed906d7906dc6,0xea0fc6d460f29d70,0xf0b0ffa0f96eb5e,0xd320f3f10f1b0f16,0xf2d5e988d5ea0f3b,0x6e95e95f2de95e95,0x2b0fb6e062fa6ebb,0x3e1d309162f53b0f,0x216a216a10936909,0xe1d124b0fc6e616a,0xd5b0fd6e2262f4bd,0x6b0f372e11de1d11,0x2e376b0f3e1d1e1d,0x2f362f06067b0f07,0x104a0d6d0d6d0146,0x30f1dd6d0ea0562f,0xb54b584b8995bdb9,0xe8b0f530f8f9d284,0x248700f148e6d4e6,0x8e6d241e6df6e6bd,0x6662f4e6d141e6d4,0xf6d47b4997b64994,0x41d762f831d9b0f8,0x73d7962f8862f73d,0x607e0973d41da62f,0xab0f17e39439239,0xc62fb62f6c3ad93a,0x27ec9bb0f07a011d,0xd3b09a09a03b0ca0,0xfdb0f0cb0f3b0c0,0xd80d2a9263b9aeb,0x80d62a96]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x6bd7124630d3088,0x124530a8d7812463,0x3069612453016d78,0x3a612395303a7246,0x712463b0e0724630,0x44d6306124630c0e,0xd97124a96300c812,0x46c93d9081246c93,0xd9071246d9099712,0x1242a3d90711c463,0x309971242a630ba8,0x81242a600c71242a,0xc99712463099eb,0x61246307bd71243,0x1246aa099712cb63,0xc0598124532b0ac8,0x45301d0598124538,0x51d812463051d712,0x124630eb71246308,0x3d90881246308eb8,4678]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 388 [0xfb0f7b0fd6ed62f2,0x792a1323121e1d13,0x230fc90c0fcc2a39,0x3d4c923d41b21c0f,0x4c910e6ad2c91412,0x3d99d36e214c923d,0xc0f8923d423d2412,0xbd50a19789757bd2,0xa78bd58bd37e0a58,0xf07d0a1958bd47e0,0xf012d012d3c0fc30,0x7d12d15d057e6e62,0x15d007d510f94e00,0xd270f6a0f067e12d,0xf415d12d15d12d15,0x72f424646072ff62,0x45c4f2e5c4ba44a1,0xc2121ebc1216272f,0x61030d01017d061b,0xa230d4c0f0372f10,0xf17a77e21c9e6e7,0xb9450f5c0f122df3,0x7a87e47a1b92540f,0xf350f6c0f22de30f,0xe477e87e2d1d2440,0x4d1d499dd1d13e32,0x427c0f435c0f6c0f,0x40f9bd4ba4f9140f,0xbb0bb8c0f049bd28,0xca27e2ca2ca3bbb0,0xbc0fac0f9c0fc0d2,0xd0b2d03b27d0b2d0,0x25d125d21c6e3bb2,0xa7e97e61225d26bd,0xe063bab3bab8c0f0,0x1fb0f0b7e0104ad6,0xf037d001db7e0b7e,0xf137d037ddc0fcc0,0x2f030dec0f35d472,0xd030dfc0f35d0157,0x2f35dc7e30d62e35,0xabd251d626230d67,0xd390cabd31d231d7,0x772f0d0f16186d61,0x872f198ad1d0f0b1,0x972f121b91191d0f,0x4e5ba72f194d180d,0xdb72fd7e3a15b18,0xd22d0f81ec72fcb8,0x4045d61dcbd7abb,0xa245d790c045d00c,0x24d0f3a3d0fcbd27,0xfcb80d050f3ad7e,437597]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x6308998124608997,0xad0724630b1d6124,0x124a963ec712463c,0x33c071242aa96308,0x36124630a4d71246,0x71246c93071246c9,0x46309a612463d9fc,0x3ec87124638bd071,0x7124530875d81246,0x45ab306124630d0e,0xe2d71245fb30dc81,0xf9d5309bd8124630,0xc71242a6d907124,0xa9b8d53082461a30,0x71245aa30698124,0x45385d871242a6aa,0x86981245391d8712,0x2457908da8124530,0x83a8124519085a81,0x2451908898124530,1]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 383 [0x83dd0d27d606060,0x83d051d7d0f6d0f,0xe03a51d7983d051d,0xd3dbd23dbd327da7,0x404dbdc9d3dbdaa,0x3a01626162460404,0xc3a03ad908d0f17e,0xf7a11dad0f9d0f6,0x7a55d07a07ab9bd,0x55d07a3abbdec7a,0xd897e8d0fec7a049,0x3a065d0e7e03a55,0xfe7e65d065d0e7e,0x2d77ecd0fd72f2bd,0x22d47a47d4b92412,0x2d8fdb9422db9141,0xd47a47dd7e27ab92,0xf3a7ab97a147a22,0x7a14122d47a87edd,0xf121b917a22d8b9,0xd550f7c0f1e72f04,0x47474157d2740f57,0xf5d0f246dba56d42,0xd0f2ba56d446ded0,0xfdba56dba56d13ef,0xdf7e0f7e0ebd03aa,0xf00e0f609a067deb,0x21e0f60f3d0601e0,0x9313e0f2e0f08e09,0x82f1082ff72f2315,0x323d0e04d16180d1,0x914d19572d513131,0xb159216282f24924,0x7912b121310f64e2,0xf4dd0f7901d5454,0xfd0f250f44e0f2cd,0x4b0f424bb2436ebb,0x131292153d6bd218,0xd21b5e0ffbd62626,0x2b6d76e0f26262d0,0x1a51a096e0f62b6d,0x51a21d5382f575d0,0x482f607e0f050639,0xef4dc939c97e0f60,0x6ad0cd18e1b77dd2,0x91a3932d51cd39d9,0x28e58c87d505d1a3,0x3994e2cd]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0xd630712453082c8,0x7124a0d63088124a,0x42a630881242a608,0xb7d6146304b9c712,0x7124634c0712463,0x2468ad307124636a,0x6382d0712463ba61,0x7d71246309ad7124,0x2484d6307124630d,0x8098124630c8d71,0x45ca19088124301d,0xd071245353d08812,0x463b3d08812463b3,0xaad712463080c812,0x240a634908124630,0x9b0971246bad3071,0x8124593d30724307,0xe30712481d379069,0x23997d53071245e0,0x9812453190fa81,0x12402d349]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 410 [0xfca0ca0a962a962,0xf61dca0ca85d9a8e,0xbd3a61d0caa7e4d0,0x85d61d049085dd9c,0xf67d0e0fcbd2d0f2,0xd582f4c06d0d6d0,0xd0d27eca0ca32d0d,0xd927d51d32dca0ca,0xdbe0fae0f9e0fd0d,0x27d67d4c04cd0d32,0x60cbde0fce0f80d,0xe1059038eec0f103,0xd9a03cd0638e1038,0xd612169a03cd603c,0x31ee0f15adda1640,0xe0f60f0ffe0f40d1,0x82f48e1cb3eb121e,0x2f0f1f0febcb58e6,0x658ecb33f0fcb4ad,0xf0ca067d4604cd40,0xa068e0c0d782f8e0,0x2e9a0c0d9a0c0d09,0xd4c1214c9a0c0d4,0xd4c14141414c24c4,0xd882fc94f0fc6e40,0xf0f260db1d60d660,0xa2eb1d60db1d60d5,0xd58e93d5f0f6260d,0x93dc1d2c1d93d293,0x8e297d297d29a29a,0x82f93d2982f78e27,0x24c278e97d294d2a,0xb1d2a2eb1d726f0f,0xe29c2d29c2d6f0f,0x14c686e396393535,0x113d21bfd13d14c2,0xfefd6d0d3d0f061d,0xf0f06f9dca0ca7d0,0xf0f60e0d060e0d07,0x8e9f0f315cd8f0f7,0x303059198edae3d8,0xf060af0f1080d059,0xcf0f2ad593030bf0,0x593a7da8edf0f6cd,0xa0ea7d3a8ed1e24e,0xb98b9ef0f8a8eb4e,0xbd19fa19ff0f83a8,0xf001f2a6eff0fb95,0x9f0d190976092b0,0x2c72c72c09750ffc,0x2c72c752c72c72c7,0xc72c71d2c52c72c7,0x492592b6d2c72c72,0x29334d101f3729]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x89812453062d898,0x24503d307124537c,0x812453042dc0d81,0x9630998124a963d9,0x8124a9633c08124a,0x3094d7124a9630eb,0xd7124626d3071246,0x4630ba71242a6336,0x371245aa3090d812,0x3073b097124a96aa,0xadc812453f0e0724,0x2395300971245303,0xd071453490890981,0x246354d0712453d8,0x997124a9630d3081,0x463009997124600c,0x307124537c088d82,0x40a5fb308124501e,0x307812453abd0712,0x4546d3078124558d,0xd09712430695a712,19148804]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 357 [0x8b9182849b8e2949,0x81191fa1f0d11912,0xf4c47df9041b0d1,0x810eed0f11d6c15,0xf247d7997e03a03a,0xd2ca28bbdab0f201,0x301f04c79bb0fbb,0xe0d0e0d04c0e0d4c,0xcd09a0ca0ca0301f,0x82f7cd07cd0c8e07,0xc8e0c8e059c82f0b,0xd8e03b09a0ca07cd,0x1f3b0d82f3b0d8e0,0x3bd8e601f501f040,0xa068e0c0d3aca0ca,0xdca0ca17e67d0ca9,0xdd99aca068ecac0,0xafe2982e6296296c,0x7d2da201f2b0d23e,0xdc96c62da76c2b94,0xf29dc6d701fe5d66,0x66da9901f36cd801,0x8dc9b1ea1e91ec6d,0x5454cce82f4801fc,0x4904904904954ba4,0xf5a89a01f589076d,0xa8953c893c89f82,0x8cd3cf93c29e8e89,0x9f8e3c895a89b01f,0x8e0ac01f3c26d0a8,0x92f78cdead2937b,0x2f192f45c425c4cc,0x392f424592464629,0x47b4261e7b4ba44a,0xf6eab44f0f4e0f23,0x7909cd07941adab4,0xd09cd09cd1ad0790,0x313131213490499c,0x44d492f09e6d01f1,0xfa7e01f3944d6ec2,0x7c97f01f5e01fec7,0x81d0981d011f09c9,0x296a29901fac592f,0xf29bcd6a129acd6a,0xbc5a293bc3293692,2699923]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x4907123953490098,0x43011e0971421d53,0x98245b53190da812,0xbb59812453091d5,0x2453091d29812453,0x97124530bb2981,0x612530bbd6246349,0x4538c78812530cbd,0xb881245301d78812,0x30889098124532b0,0x812453db021e8124,0x3042d81240a5303a,0x12396349071240a5,0xb0da812453db0898,0x46c53056d812453d,0x2d81245fb300b812,0x300bd7812453190c,0x81245307c1d81245,0x7a379081245307fa,0x12453069d0d81246,0xa80d81246ea34908,0x45fb35c081245303,18]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 230 [0x5e892973c7d30f89,0x6936973c298cdf90,0x2936974e3693111f,0x293293bc5a293bc3,0xb1981d0b141c9b6d,0x7676734e1cbfe09d,0x909e4e10d19e520f,0xfe29e720f0959095,0x30e1e65ef4e42dc,0x104a26d1030339e,0x919211f399399303,0x199959192311f699,0x5396b00fa9623959,0x29349e392cc3950e,0xf16e5cd490949f8d,0x4909591a0f98e792,0x24d59e05909892f,0xa00a69d04a10a0d,0xd0a0d0a0a0d047e,0xccd5da7969e0c49a,0x92f26262793a411f,0x73c2eb10f595c0e9,0x3511f09409409373,0x60f4a44ea92f7309,0x973eb96437611f5e,0xfb949d63ec9dcdc,0x993efc84d59e311c,0xf9b79d695956915,0x24930e594924923c]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x2d081245a2d30898,0x20d379081245b535,0x1245a1d319081245,0x37889812453785a8,0x81245b9075a81245,0x731e81245b90789,0x1245307dbd812453,0x69712457a30c1d8,0x46379069712481d3,0x3a71245ea30fa82,0x124ebd5307246349,0x64d71245cae9308,0x12453041e7812453,0xa7898124534c75a8,0x2457a30898124536,0xfbd612457a30da81,0x541d305a81530d2d,0x971245e9305a8124,0x502d30712402d300,0x8124512d30898124,0x5308981245e93089,0x245a3d30da8124a9,1]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 219 [0xb92f711f495e379e,0x26278d5e0fa96262,0x3ea96396c3e2a526,0xf811ff8d091a6393,0x9d986da11fd9911,0x96bdb6bc11fb11f,0xcc92fd92a7996edb,0xd2a7cd979d92f1aa,0x343bd72dace92f72,0xbb292b6e29f92f30,0x1b0a2f3b0fbb29c9,0x7389e424640f73e4,0xd007d93e012d0593,0x9e101015d47e1012,0x1b7d1b7d1b7d2169,0x91790949090bd11f,0xf317917917917917,0x93fd40d6393ac1a2,0x1fa9e09ecd1a0963,0x91cd6390cf11f3e1,0x21f95d9995d99193,0x7d121f8782a82fd0,0xe2b329b9e3670b69,0x32b34d32b334d339,0x2b32b334d329221f,0x970d6fd2b34d339e,0x590b321fc9e59695,0x7e32a2f99e75909,0x421f44d39644d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x8c088124508acda8,0x451901d088124519,0x898124530595a812,0x453b4d0712453059,0x898124530295a812,0x30b0d5a812453029,0x8124530704d81245,0x60d0812453000d89,0x451a379081245379,0xd81245fb3790812,0x3496a0712451a30b,0x812436a089098145,0x63d081245fb3000d,0x812530bc61245319,0x361d081245ca3059,0x45302964d81246c5,0x981245302974d812,0xc1d0971245ca302,0x812430fa0971243,0x88d097124570d349,0x6124a95aa3712430,0x71d530871271d530,18]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 246 [0xb32dd9e50b1cdd9,0x71d197c141795396,0xa2f2a09e3521f319,0x6d8521f621f3e9e3,0xf14179a6d7c098a9,0x20f4a3721f11e4a2,0x19c7d7c3737ad399,0x3d82821b21b0971d,0x21ff9492492898d5,0x53ad995a2f8d9d88,0x9739698b0f859d39,0x6939c7d69739ecd6,0xfcd329fcd4ad921f,0x59991939e9d99a9e,0x91982870d89d3919,0x94b19994b190dd9,0x86a2f0971d190949,0x9a3d87accda21fc9,0xc09b3d7cb21f7977,0x1dd49094909c21f7,0x5a3ba5a3baf9e7ad,0x2b0ae7a2f35a35a3,0x9492915e32b315e3,0xfd2b54ec90f29492,0xa3ba5a3ba3129495,0xd2dad21f25a35a35,0x56c626da76c2b9d7,0x89789770f719543d,0x909009e7d195e21f,0x1f509e7d09e7d098,0x975d0098a2f09f2,0xf20f09131f89031f,0xe7d09e7d231f]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x4d08982453192b07,0x245e93759812453b,0x4d7824532b075981,0x4530c4d78124530a,0xcdc7245319069712,0x7139530896124302,0x530d30824531903a,0x240a3490fa8124a9,0xcd307124551e3071,0x712450293b712450,0x37909a71243790fa,0x8134d24537908145,0xc05a7124534c0b0d,0x1453490b1d712437,0x9009714ca3490097,0x5349075d71465d34,0xa7124536a000d814,0x302cc0d714531909,0x1245340d01cd8124,0x533c0824630099c7,0x124a9530eb8124a9,0x124a953d908]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 301 [0x9a5da909a5d2dd09,0x1f9a2f331f8be9e4,0xdd731f631f531f43,0x1f1ae631f560f1c3,0xd391c09931f2ae83,0xf0c7923ae792794d,0x94ae10d095979a31,0x1bdf0fb31f5910d0,0xcdfbd77d5ae1b29,0x8ae07ae2945dd6ae,0x90f921f99aa2f808,0x976dd6999c31f195,0x9919997ddd31f691,0x8dd8cdd31f69d719,0x2cd587d9aef7d519,0x25f7d5f7d7f95f7d,0x53537e31f06e7323,0x53bf0f3f0d19f0d3,0x4d94d94d94d94d94,0x41ff31fca2fba2f,0xad141ff01fcad1ae,0xbda2f8b241f011fd,0xef60f151141fb1e8,0x45409341ff5e15aa,0x9f973441fba45ba,0x99ea2f86d392a2fd,0xae6a66a296293953,0x3541f1931935193b,0xe5a2937329aadb4d,0x93b4d32935a293f8,0x35a293b4d641f5a2,0x90ff97f957f9741f,0x99698ad396fdf974,0xf841f91dcae5691a,0xae791dbaa41f5941,0xb41ffa2f8ba5ba5c,0x1b2f0b2f8298286a,0x4344ac7e4033907e,0x1f2d21f7ad7d4043,0xdd2da79287a9ddc4,0x1fc9d7d793ad41f9,0x81c9f41f36ce4]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x82cd8124a9530998,0x124a0d5307124530,0x1961d081242a5087,0x1245b93059812453,0x902c71245b930298,0x712453f1d071243d,0x56ea3081241a30dc,0x971245372d07124,0x3198a059812436a0,0xd0712453c5d07145,0x430d7d09712453e8,0xd71245349066d812,0x530ec5981245303c,0x781245309b598124,0x54cd307123953490,0x307124561e307124,0x242a5d907124671e,0x8d0712492d563081,0x1245376d07124532,0x380971245aa38598,0x124638c07124aa]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 337 [0x3979dae079079da0,0x85d509239639eae6,0x61d09661d0961d09,0x3923985d61d0985d,0xd3963923932d5d0d,0xd0d39632d39539d0,0x51fb9d0d32d3932d,0x51f151feca5e0c80,0x1f1ca908d56bfae2,0x50d3914e8ac10f35,0x7ce0e0be42d8b18d,0xb916a216a26a106d,0x5b392b2f5b65b49d,0x451f5b19fa19451f,0x40fab03e3b2f8998,0x651f093551f5998e,0x1a8c79d9b30301be,0xb32be8c72be7678c,0xbe34beeb33be293e,0xf09593be3fcdeb33,0xd6be095be851f751,0xd747951f88b4828,0x95697669569951f4,0xeb69eb698a569eb6,0xa2920d29c1d20d29,0x3135a2920d29c1d5,0xb51f8e0d87bea51f,0x51fe0d8e0d19fa19,0x83aec51f1414848b,0xd51f09db1909db09,0x51f7bde51f24e4ae,0x5e37e0a7ddf971df,0x998998484845848d,0x4b2f404040994cd5,0xf061f4042940404a,0xb45361f4261f2161,0x569373753424bb2b,0xf34693469469469,0xf9308e095b2ff92e,0x2dadd8be10d741f,0x2954d29a96a961c5,0x113d113d16154da9,0x1621bfd13d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 32 [0x301d07124638c088,0x81246301d0881246,0x6309c812f9530859,0x145ca3490781240a,0x22d61243081e5a7,0x24536a05cd813953,0x3071245c9319d981,0x24b8d630712492d5,0x630c3d714cc63061,0x71246a1d307142a,0x38a08598124687d3,0xec881245b9787145,0x1245379b88124537,0x56088124a0d56308,0x2453abd0da81242a,0xf8d712453091e71,0x812453086d712453,0x907698124530a1e7,0x245349073a824537,0x37971247a37905a8,0x245c9379081245c9,1]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 309 [0x561fefda96461f26,0xcbaa0aa10cb0cb0,0x661f00d0cb0cb0cb,0xd961f861fadd761f,0xe3da61f47479be00,0x29abe3f9e5b61f47,0xb2f196b2f66a296a,0x9999b2f198b2f997,0x1fd61f69197c61f6,0xf7199971d1999e6,0x19f61fc01fd61fa3,0xe171f071f837379e,0x1f471f371f271fbb,0xbd3695694bd69257,0x1d1030e1d0693694,0xfde0f0c4d011d13e,0xd0c4dab2f0c4dad0,0xead2d0ead2d0ead2,0xea0bb2fead2d52e,0xbc0f601f03be0f3b,0x3b0cbe0cbe3beb0f,0x6262cbe671f3b0f9,0x60d94d2771f2b0d2,0x71f62d3eb0d2b0d2,0xd760da4d7a4d60d7,0x60d84d580f93d760,0x33d93d33d760d33d,0x61f971f02d871faa,0xcb2fa71f09aa92d9,0xffaed93918d10d39,0xd950d120ff50fb71,0x1f20c9afae70e50d,0xdb2f62dbe6a31fc7,0x1ab31fe71f09d71f,0x903a0a0e09b5debe,0xd3ecd951dd90d90d,0x94538c353f0d19f0,0xf0847947942a4247,0xf71feb2f08080f71,0x9bcd081f462a373,0x6281f37e181f0959,0x92fbeb91b918b921,0xceb984848b91b]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x17 : List (List Nat) := decS stop_W 32 [0xd9059812453062d7,0x245352d059812453,0x319081245c931971,0x45d4d319081245c9,0x9a71245309bd712,0x812cb6309c712463,0xc0ac7124a953094d,0x2430811d09812438,0x1e30712453783b81,0xb6125306cd61245b,0x24526d3078125307,0x79081245e4d30781,0x934900971245b319,0x9814349089097123,0xa309c7124519d909,0x7124a95300c8146c,0x8c050d81245c1e30,0x24532b0f7d812453,0xd088124519d90881,0x46ca308812451952,0x75a8124a953ec712,19150736]
set_option maxHeartbeats 0 in
theorem stop_I7x17 : LevelN true stop_T 7 stop_D7x17 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 314 [0xb8e2937b3bdd3293,0x141481ce8bdd37b3,0xf8a1c381f83d82ce,0x919cdd09f977d941,0x7d1c481f0b3ce09f,0xe28b98f6d581fb98,0x2b9fb2f4ce2747bb,0xf4ce2cef6d8bbeb9,0xa9781f3ce090c681,0x4ddd794795950959,0x1dddd5ddd795419,0x2904040404040405,0x2e44a40404040404,0x1f08040429040406,0xd0fcfde3e262c9d4,0xd231f0c2feddc2d0,0x90b50d40e29c2d54,0xd58e0d58c8dfdd3,0x3881fe0d5881f85e,0x19af0f3531935319,0x5c51f38d50ed50ed,0xc2fac9ac71f10dd9,0xb39d51fd91a2c2f1,0x5910de71f56b10d6,0x1f8cf0f72d3c2fac,0x2989101f2926ae98,0x3c29895ce297293c,0x8dd29f929d5e0a29,0x97fd3c293c293c0a,0x4d5a2974d29fcd72,0x1f2ab8dd5a29d4d7,0x4c2fb81faba81f07,0xf81fe81fd81fc81f,0xd42470f091f45942,0x5c2fc928234c9db9,0x83961cfd81f91991,0x3d52d191f681f80c,0x9d71f0b0cda41fc,0xcd52d291f50b781f,0xd616162616230302,0xbcd96d59a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x18 : List (List Nat) := decS stop_W 32 [0x7909972430789097,0x712454909971245,0x453096d7124537cd,0x6d8124530751d812,0x340d73b81245307a,0x8124579029781245,0x30d0d71245490297,0xe812453080d71245,0xa3790712457a30d1,0x82495d5319071241,0x303a81245ea308cd,0x534983d0812497d5,0x61245fb3018d8124,0x1e6307144d5309cd,0x9812463085a8124e,0x535c088124349080,0xcd71246308898124,0x5acd319081245305,0x59712f953077124,0x1245b979071245b9,0x3790812453076bd8,19159917]
set_option maxHeartbeats 0 in
theorem stop_I7x18 : LevelN true stop_T 7 stop_D7x18 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 287 [0xe391f3bd0c0f6cd3,0x6e593d4d6ce4bea9,0x4d6cef8d75e302e9,0x1d4794794796ce3d,0x651f01001d041edd,0x591f76d491f1001d,0xc2f6936901d176d0,0x8181693370f7c2f6,0xf1aac8c2fb918281,0xffc9b8a3d290d9c2,0xadb3d099baaacac2,0x1f041f39691f50d2,0x891f79791fa3d570,0x1f7ca4e991fb3d09,0xcec949df1eb91fa9,0x95bd5fa5c91fc957,0xb79dc91fb9f4dc9b,0xe76781d098ce81d9,0x1dfc05d9b0981d9c,0xe6a89ad6a3149ce8,0x31d805bc2f5acd85,0x89ed91f0d91f0808,0xf30389e757676093,0x995de91f26aceb90,0xf95d51995d1995d1,0x129216cc2f1194c0,0x293f9da96061492a,0x354dbcee8d293edd,0x31dc2f2a1323eae2,0x1f00d51a5f91f131,0xdcecce1a1f251f0a,0x11c11c19c1fceece,0xd9c00da1d9c1e9,0xc2fec2f760f00d9c,0x1d2f0d2f08d731ff,0x1a1f0de2a1f2f31f,0xd08d394a1f3a1f5,0x20fe50f5a1f0de5,0x526a1f269e0de50d,0x4bd36a1fdcd2dcd2,0x65b9373]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x19 : List (List Nat) := decS stop_W 32 [0x6981245e0d34908,0x53796a0824531979,0x7124537940d08124,0x194c081245319b7d,0x245303ac6d812453,0x1d0812453196a081,0x390a530712453db6,0x9b812453029ec812,0x2630d2d612453029,0x5a9971245f1e3071,0x123953002e712430,0x5a2d307123956307,0x2453190dac0d8124,0xbc6124531909d08,0x371245302cd71263,0x5304b3a71240a5e9,0x77124530593b814,0x245b9073b814538a,0x7697124530293b81,0xd62453073a724530,0xacc63071530d2dbc,322]
set_option maxHeartbeats 0 in
theorem stop_I7x19 : LevelN true stop_T 7 stop_D7x19 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 367 [0x49092de1dee51f9b,0xf3e11f22922a4909,0x89a8392390c39f11,0x7a1f9a59a5857a1f,0xa93997d39539121f,0x21f57e8a1f675597,0x792d2fa959395393,0x48d099a1f89fadec,0xf88e896dd48d3d2f,0x48d891948d8914d2,0x61f48d890a890a0f,0x9dbecada3dd925ec,0xebe6b09dadb3d6b7,0x21f13cd216d1ea4e,0x149124b164baa1f0,0x4094094094b1614b,0xd2fab2ab8ae24093,0x9189191e91891895,0x1f0e91891e918918,0xa0d024d88e024dba,0xa0d05101491f050,0xa00a0a0d35e100a,0x3ca1f2eae30a126d,0xca1f6d2f3da1f95e,0x1d1bda1f3b80f31e,0x2ea1f51e59565923,0xb8d2f7d2f13b13b1,0xd9d0f1ce0f3bd5d4,0xb124b14b1fa1f1d5,0xd7fed4b14b1fa1f3,0x9d2f2a719720d720,0x80b1f1920d75720d,0xad2fda8b9f6d9b0f,0x959b199b19659b19,0x8b50d67e63d759b1,0x9aa66d581db2ecce,0x92b1faa091b1f8a0,0x791d75de4de3de50,0xdeaa09aa28d096de,0xd50da60faa91daa6,0x1efdd151fc6d8b08,0x1b3b1f130fc94c9a,0xf5b1f891f4b1f77d,0x9b0bdbcd18ec96b1,0x1f87df96b30f9b19,0x28e9b78b1fb91f7b,0x919993993993281f,0x4dae0f0aa1f39939,0x2ddb0fac0f501f0c,0xd2d0d2d590ea0ead,0xea9b1fd2d0]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x20 : List (List Nat) := decS stop_W 32 [0xd3090d8124a56307,0x520d301bd81245a1,0xa38712457a387124,0x81245e93871245e,0x36a0b7124ccd6c53,0x81245340d0b71245,0x534c7718b4530759,0xcdc8124536a77124,0x4541d30712431902,0xdcd8124512d30712,0xe93195981245fb30,0x71245b3d9071245,0x4512e3071245a3d3,0x89814538a059712,0x53190da8140a5349,0x81245307c8d8240a,0x6d30781245307d6d,0x1245e0d30781245b,0x9d30712457a3d908,0x12481d3d90712451,0x309971245ca30698,1198109]
set_option maxHeartbeats 0 in
theorem stop_I7x20 : LevelN true stop_T 7 stop_D7x20 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 315 [0x36dc00f136de41f1,0x1fb1fb17de361f21,0x22990d622a19fdfb,0xcd2ed68de6396828,0x609df4def0f582d1,0x93eddc099de0982d,0xedd19d05d099de20,0x39a98a9802d099de,0x1da975d41d2a98a9,0xd9da2a21fbd2fd94,0x149dd2fcd2f26e3a,0xc90c901313131313,0x81ded2fc90c90c90,0x931faadbab1f431f,0xf40d5860fade3a1f,0x965bb1f6e80f5911,0xeb5bb1f640d640d3,0x5dcb1f7090f5c11f,0xecdeb39b5d3290fb,0x1fb5d4beeb3ebb5d,0xd59ddfd828db1fcb,0x9fa19eb1ffd2f8b1,0xdffd70deb1fb1d81,0x3dc9e1ac1dd01f89,0xfb1fc1d7fb1f7677,0xf0b2dd8b0be91f67,0xf80e2f79f81f8571,0xf1c1f1e2f0c1fb41,0x2e2fbb2bb3c1f2c1,0x396b9486e44d3e2f,0xb919419419464396,0x9fc6976695694e2f,0xdebde8a28d6befc6,0x4c1f92d791d75de4,0xe249aa92d0992d19,0xad39840d8cc6dde9,0xdad0970deb70dc9c,0x9d9757d6cd0981d,0x90f092a72d6ba70f,0x41f382d5c1f79b98,0x919093096c1f3093,0x93280fe2e6c1f0,0x74975e2fbb0bb8ae,0x7c1f0790b2d0749,0x7c1fb2d0b2d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x21 : List (List Nat) := decS stop_W 32 [0x5a997124a96305a8,0x246ad5fb30812460,0x9997124a96308981,0x245e93d908124608,0x5981245e9352d081,0x2cc0d8124519029,0x5352d0c0d8124319,0x712421d531908124,0x38c0b871245aa198,0x78812f9530597124,0x1239530871245b93,0x5308981240a30fa7,0x246c530ecd81246c,0xd7ec81245301cd71,0x24530b0d71243091,0xd530612453000d71,0xa6124a53d9071232,0x612f4d5306145309,0x2b2d530612393009,0x1907124535c6a081,0xb45319059812f953,24]
set_option maxHeartbeats 0 in
theorem stop_I7x21 : LevelN true stop_T 7 stop_D7x21 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 346 [0xf0f26e6e7ada2da2,0x497494ab4f6eab40,0xf0f121236e2f48e7,0x1d0bf6d1b8d1b8d2,0x841f73d41d8c1f63,0x99ae41d9c1f1a5ae,0x7e2fac1f8bcde09f,0xdcdecc1f751fbc1f,0xf90f9626a2dc1f3d,0x1f8e2fec1fd90f60,0xd39a952d094909d1,0x2da9552d78d56550,0x1fd9ea00f0603905,0xceeceedea1dddefc,0x1fe90d1f11c19c1f,0xf9e2f00d9be1914c,0xac18d39a71f39ae2,0x960eb5de10f1d1f,0x958d0958d0989090,0x975d0090a094ed50,0xee0958d89fde0950,0x358d09bce12e58d0,0x90f1ee3c60f5cd09,0x5909ebe2f19e31ff,0x121b91c9411f2849,0x45e859d62d1f615b,0x2ee19ce2f2ee810d,0x3919ee2ffade2f19,0xe68d70d89d2ee40d,0x9fe2f68d76710d55,0xdc7d39191b1f68d1,0xee89e989568deb68,0xe89380f7e953d1f3,0x5d1f1e954d1f893e,0x17de27d1f19c6d1f,0x1fb2fb1191e91f0d,0x5ba195ba1991d519,0x59d1f8d1f895e989,0xf89a20f7e95e95e9,0x9e95e95ad1f898d1,0xc0f2f5a89bd1f298,0xce298926d0a641f3,0xa43e3ccd1f5a89b,0xa8dd3cf9293ce5e,0x7dd1f6950af61f3c,0x79ee950ae950a5e9,0xa1d19c100da1d373,0xf4ee00d4ee1e911c,0x1fbc1f5ee2f2f1f2,0x5ee6eefd1f5f9ed]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x22 : List (List Nat) := decS stop_W 32 [0x190711c45319d908,0x12fcd53061244d53,0x30dd071242ad6307,0x8124531dd071245,0xa1d3081245aa19d9,0x5305951d8124520d,0x712453059a6d8124,0x19051d8124300bfa,0x1245029759812453,0xb709712453072dd8,0x5a8124a53062430b,0x30d34907124634c0,0x7124636a0898146,0x319d9fc8124ebd63,0x124319d902c81245,0x529787124533dd07,0x781453490c2d7124,0xb9490781245b9790,0x8124502973b81245,0x1a3077126b530bb7,0x71243d1d0097245,0x123954dd3]
set_option maxHeartbeats 0 in
theorem stop_I7x22 : LevelN true stop_T 7 stop_D7x22 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 337 [0x1fc81f490e1f271f,0xd821c1f2e1f5f91e,0x3e1f517d1917d830,0x6953e1f30d8530d5,0xe95e950a5e97b50f,0x30630e95e950ae95,0x60211f104a304e1f,0x19f0d3f2f303d6d0,0x8e209535c353f0d,0xf60b4cef92f93e0f,0xd55f2f52d5e1f4f2,0x623ea962625dcdfb,0x8a1c6f2f3ae2ce82,0x8a1418a3d66e7f2f,0xaa6e1f8f2f4ae3ce,0x98a6e1f19b3d76e,0x1231313d60f13131,0xe55952d9f2f65db9,0x50d1ae3dedce8b56,0xeee1e34e5937316d,0xf3bd820f39d3a7d7,0x7d200f8e1f7ee7e1,0x1f29c7ee75eb0e3a,0x9fb1929cfb199c9e,0xb0f4fd40d6219fb1,0xb4d12930f1ea1215,0x148e4ad37b4d1aad,0x81f8b91b7d1b7d12,0xe1f0e1faf2fae1fa,0x4845ddab808ce1fb,0xde1ffddc5d484545,0xe8eee4edbe18d50d,0xec5d79c5d79f4eeb,0xa10f31921938ee90,0x2d7ce232c50f1932,0x95ed8ce09d94b1fe,0xb5edb7b1fee1f6b0,0x1e8b39cdefe1fc5d,0x1feedf903d0903d9,0x58f80f5a11f53d8e,0xad430f33e850f1f8,0x35c32930f1f1f1f9,0x935c294a4d1f5a29,0x1fe90e9069bf2f02,0xcf2ff90190e902f,0xe902f1fe9b01f0e9]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x23 : List (List Nat) := decS stop_W 32 [0x97c08124329d0097,0x243062d097124534,0xd08245319d906981,0xa19790812453193d,0x12453190ac81245a,0x79059818b4530597,0x1245349059812453,0x4985d0724532b787,0x9814634904b71453,0x3490298124537902,0x814530bb79b81245,0x909a812f95319059,0x537c29d08145319d,0x8981245361d07124,0x953075981240a630,0x714538a0759812f,0x5307b0d81245b6d3,0xd81245e0d307124,0x7a30d0d812453070,0xc8124630c1d71245,0x530dc71243790690,0x2461a305a71239]
set_option maxHeartbeats 0 in
theorem stop_I7x23 : LevelN true stop_T 7 stop_D7x23 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 326 [0xadf2f5a2935c3293,0xf0ae49732935c294,0xbdd37b3293baea01,0x1f27aebdd7fd37b3,0xf1f5dde81fce1f47,0x3c1f4f1f2e1f7ae3,0x2dfbda96545ddd52,0x5ee6ee56e2a6262e,0xd0d1f4ef2f47cade,0x9eeaa8aaa6ede96e,0x4146e2d4646edaee,0x95ed09fa0977da91,0xa91c4ed09faff2f1,0x1f092ae09a90987d,0x5319353532aec9de,0x106059063dd50f19,0xe63d22e10103063d,0x1f8b7676763d1067,0xf094909490996d5b,0xaa6d8b1f8b42d5f1,0x1fa1da7deed1a591,0x6f1f851fed1f4aac,0xbe1f371f59a1ddde,0x1fcae7f1fd81f91d,0xd003f0ae302c1f4f,0xaccd8b9581f80317,0xcfad19fa198f1f83,0xfcce621f4928f1fe,0x1fab1f103fdce331,0x60fede2a1f831f9f,0x9f1f3de1a531f096,0x960fbde4a1f096de,0x1fd95d957daf1fd9,0xdbf1f57dd95fa5bf,0x9303f1a4a203f8b1,0xf1f403f845e811f3,0x1de7672de6b096bc,0xb61fbee6b56bd10f,0xd39bee1de6bbee6b,0x1f39aa4a503f1ac1,0xe391f190f8a55eb1,0x40405bdb9669e53,0x9485e1b043040404,0x895071d08908908,0x890603f02c089089,0x153d184fd12c02c]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x24 : List (List Nat) := decS stop_W 32 [0xfa71245ea3080d8,0x2453031d89812463,0x96d814630899c71,0x5e93022e81245e93,0x6d71245029597124,0x24535c0781245306,0xe530712463032e71,0x8122a630bc712442,0x59ac8124a953068d,0x1243798c07124530,0x95981245305911d8,0x45192b0871245302,0x73b81245b9075982,0x437902c724520d30,0x49071242a605a712,0x24a9534908145fb3,0x98a071242a608971,0x24553d08da814531,0x52e712453056d71,0x210d457a30812453,0xfa81243790e6d71,0x124570d3]
set_option maxHeartbeats 0 in
theorem stop_I7x24 : LevelN true stop_T 7 stop_D7x24 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 322 [0xdf1f1092a1a0983e,0x1f64e2b12b12b213,0x2949294912b121ef,0xf121ba730e7b41e,0xf1f1ff1f123f0ffc,0xd0973db3e878a3ef,0xfda3d8b3dd42d73,0xeadeb3dfce42dede,0x2dc5d4dd5de1fdbd,0x3703f2a16e37be34,0x531e803f77be9f0f,0x3f13c20f4a73080f,0x4ab03f1416a03f90,0xd3993129164a1ea1,0xf3b04a3b993993d6,0xf9c0f401f0d5d9e0,0x71f9b1f04b04bcb0,0x376cc03f3da344b6,0x16e2d66ea9616137,0xf161391d03f82d,0xf02d1902dd2e1399,0xf195ed76ea91cf21,0x42dece8b1902de03,0xe002f09a9394de7c,0x9a5d09a5d09a5d49,0xb1f0a1ffe1ff03f3,0x8d691f04e42d392,0x6a21515151241f39,0x6bd25d125d2fe0f1,0xf195c7dc9e1225d2,0x51f74d1975195c31,0x13f1be0ef1f3035,0x3030102fda6cba1f,0x2f2202f1f9211f0f,0x5be528d121f91220,0xaa5aa55be791d7aa,0x8ccd7939421f61ce,0x7919fa19302f0c79,0x2c0e321243302f0c,0xf532402f2432402f,0x26a6e20959093441,0xed001f502f2527ed,0x2492292a7]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x25 : List (List Nat) := decS stop_W 32 [0xe3071245a2d35c08,0x2457a38ac8124662,0x79881245e9385981,0x45e93198812457a3,0xd81246c53072e812,0x90d0d81245319096,0x2453d1d078124537,0x9081245349080d81,0x57a3190812457a34,0x98124530695a8124,0xea37908124530698,0x71245e9379081245,0x63004d712430fadc,0x81245ea31908124,0xf5d53071245e9349,0x5982463089097124,0x53297882453192b0,0x8812451979088124,0x5e93198124519490,0x971253077b71240a,0x4549029712457902,0x1245307d0d812]
set_option maxHeartbeats 0 in
theorem stop_I7x25 : LevelN true stop_T 7 stop_D7x25 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 243 [0x4cd04cd4113f0323,0x661fa9602f263964,0xda939871f702f41d,0xa39ed2dd0ba9628e,0xbad373726e213f3d,0xf1dd5e2e313f19d9,0x6b096b3d40f4a3d1,0x2d802faae39ce7bd,0x2850d2ed8902f738,0x7492292698d1b626,0x2f53749821f1b49,0x23235aea96a970b9,0xc13a02f153070f23,0xd1bc2121ebc1bc1b,0xf1a091a5091a593e,0xf091a9aea941db02,0xa2d0f1d061be08f0,0xa2d1a2d01910a2d0,0xfa5d2dd131313131,0x8ed09fd1f6f1fcc1,0xb80efdd18d398b1c,0xa0b0cda960b2ed60,0xd52d0ee1a50b3ed1,0x9c02f19b9051f82c,0x38d513f413fc02f1,0xe91920dd0be2351f,0xd38d1d1f0ed0dd19,0x1fa3d790b0f38d0d,0x511f1ddd02f96db2,0xbd02f6b1f081f1ce,0x1f1dd5edc21fb3dd,0xda6de02fdbf51f61,0xdbcdddbf9e181fcd,0x1f7ce8de8c95bcdd,51577]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x26 : List (List Nat) := decS stop_W 32 [0xd1d08124530780d8,0x243d905a712457a3,0x1d8124519d379081,0xd53190712453069c,0x812414d3009714f3,0x3afa8124ea349009,0x2453195c08124530,0x3009712435c00971,0x1245190b8712482e,0x908da71245194b87,0x981245630eb82451,0xa5352d0812456089,0x1240a530e7d81240,0x30e6d61453d909a7,0x712492e37907124,0x45382d07124e9d63,0x9da812453a2e0712,0x4da9530824531905,0x371245633c081248,0x2456c930812456c9,0x7d37c0712453ba61,4682]
set_option maxHeartbeats 0 in
theorem stop_I7x26 : LevelN true stop_T 7 stop_D7x26 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 319 [0xf991f8ce091a8c09,0xa182df02faae3990,0x94045316a216a216,0x9ea99ea9958ea804,0x4aad1f5a293f5d39,0xe5ce3293293f5d29,0x5fd59497497293ce,0x24951e5949249749,0x3012f37b399613f3,0x93f5d3012f3ead7b,0x93f5d294a713f5a2,0xd849ef3dd9e85832,0xff3d28f3d5112fba,0xd5c3d621d5c3d112,0x813fc2ef91f50921,0x1d5c3d5c3d5621d5,0x939dee39c3d5c3d2,0xdee539dee2399eda,0x2f79079579079039,0xd1f913f609f40f21,0x312f0959095964dd,0xf409512f412f4fa4,0x4a13f4194eee2612,0x6eb13f57ed6ba2ba,0x57ed56503e2502fb,0x491491c13f6a66a6,0x2391491491491491,0x92cc3940d3953999,0x2699940d39539993,0xeb6926699969eb69,0x2f0b712f69eb9969,0x1ffee5f7d4a4ee71,0xfd13f6c3ad9da2c4,0xdae812f080803e13,0xe48d7d0fe161f248,0x8fdb94b94b947a00,0x61f27a00e28d7d4,0x939d9299828281fe,0x5999a5999a999a59,0xf13f6a296a6]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x27 : List (List Nat) := decS stop_W 32 [0x530b2e71245305d6,0x89c812453ec87124,0x124630c2d7124630,0xf6d78124530f8d78,0x24530786d8124530,0x739d81245302dd71,0x12453c2e07124530,0x383d072453d90697,0xd8124530e2d71245,0x3049d71245b53042,0xcd712cb563071245,0x5b93077b81245308,0x981245379f1d0812,0xa3d9071243497900,0x124534972d081241,0x9c5d081245354d07,0x1245309d07124531,0x19081245319e8d08,0x4500c99712454cd3,0x812437c29d009812,0x53b3d071245378ac,292]
set_option maxHeartbeats 0 in
theorem stop_I7x27 : LevelN true stop_T 7 stop_D7x27 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 320 [0x9995999023f39299,0xa2192dc599959995,0x50519dc2192123f2,0x2f60f3d60912f060,0xdcc0f6e20f404091,0x4d16104d2160480,0x916121626d0e04d1,0x3f223f67c096b79d,0xf19e2839d62aac32,0xa434345345438d70,0x8a29e09aa098a098,0x4094094094097e1f,0x2fbe40ce1b41b093,0xe2a423f3ace341ed,0xc523f4ace3df1f44,0x4245cd3ad43ad24c,0x90590590ea1f642b,0x50f2b424cc623f45,0xf037de90f42b424a,0x35d05404037da61,0x30d035d091f4030d,0x3f2a13404c7e30d0,0xbe095a1fac132372,0xf060f38d0edb71f0,0xd2a90d53efa0f220,0xfe8e293221f63990,0xf1f6a923f823fa12,0x12fb23f6aaba23f1,0xd6ae23fd23fc23fb,0xb2a9b83e7b12f2ac,0x23f42be2c0f1a699,0x462d24cc4cc033ff,0x262d4194f0d41942,0x5454133f8a3e47b4,0x8a69b3e47b4562d4,0x12f261f258a58a69,0xf3b9e41adab4ab4c,0x96f4da929317d233,0x39181c939609a0fa,7313]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x28 : List (List Nat) := decS stop_W 32 [0xb8598124537811d8,0x24534b8598124530,0x978812453190b881,0x1245349788124537,0x3cd812390a534908,0x3091dec712453190,0x4b712395300b7124,0x123953077124a953,0x3d7124379d1d0098,0x497c00981239530d,0x71242aa953081243,0x453005d7124530ba,0x51d71245aa099712,0x24530851d8124530,0x908818b453085981,0x8124530eb712453d,0x45089971245308eb,0xdb08124530899812,0x4530a4d71210d453,0x9361453490789812,0x1245c93071245c]
set_option maxHeartbeats 0 in
theorem stop_I7x28 : LevelN true stop_T 7 stop_D7x28 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 392 [0x9ac031f333f05da9,0x810d0840e09ba0fa,0xa80433ffc1fd12f0,0x98a533f75d10d098,0x6f4daf1f050658a0,0xe05dcf1f09618ea9,0x6e89e8d28ea9acfd,0xd76dd64da51f8970,0x9089126161e0d671,0x890890aed0508908,0xaed890aed891890,0xa303130303030aed,0xf1fa91f5ee1f4ed0,0x3f19c4e7897e02f5,0xffde43dbedb70f63,0x7ddbedf9bed0ae12,0xfbede5e0a890aabe,0x2ff12f3733f0ae61,0x89691692fe6929a1,0x9f969c4e1969e969,0x2f691969169833f6,0x9698969e9692fee1,0xf692fecd1f630fe,0xaebd1f293b9ee9c7,0xd9da0812ffeed90b,0x9393d80f300f6c3a,0x3999d9399ad9599d,0x999396392999a395,0x593999392022f395,0x251d31d262995939,0xe2b982abd31d7abd,0xd2192fa23fe2193f,0x933f4fe3a3fe8290,0x702faee28502dadd,0xaee096ed861f122f,0x1f3a84fe283a89ee,0xc7989dd051aadd9e,0x45d00c790fa045d0,0x92a98245d0c79079,0x9083d790790461f7,0x1d7983d051d561f7,0x907951d83d790795,0x222f09590979079a,0x65d05fe03a0312f,0xd395fe65d05fe03a,0x6d39192de59ecdc7,0xa33f2322fd4d7dda,0x14141484b9141414,0x4fe28b9ced4b94b9,0x41483a8b98148418,0xcedb98141]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x29 : List (List Nat) := decS stop_W 32 [0x53790712453d9fc7,0x1243197902c8124a,0xd4d307124ea30097,0x8124a5319071245,0x533c07124a9b8d63,0xd071245630ba8124,0x2453d2e07124538b,0x32b059712f953061,0x809712f953087245,0x245349db0812434b,0x63071245319db081,0x2450cd30781240ad,0x37ec81245ab30781,0x232d537907124a95,0x3d9081245c93d971,0x1245d909971245c9,0x53790711c453d907,0x71242a579071239,0x4561a3071245359d,0x9d90812395319072,19178801]
set_option maxHeartbeats 0 in
theorem stop_I7x29 : LevelN true stop_T 7 stop_D7x29 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 377 [0xd10ad7d1f121b918,0x1f181890d612f10a,0x8281fb2fb1219c5c,0xcee329edd3fc35dd,0x212f569fccee3fc3,0x9fc697669569fc69,0x91f5e1f381f8c1f6,0xb26946946949cfb1,0x1d31c33fb33ffb2f,0x855d808b9322f811,0xfa055d83a9ddec80,0xe2d923ad955dec80,0x3ad92ca780f2d9fe,0x9f909ebdf7e0ebd0,0x1919c1a1df909060,0x8ed1900d1900da1d,0x6fe9be094dd6fe09,0xc1a1d8be6fe099ee,0x1d00d1e911c00d19,0x9c00d75dd12f8bea,0xd21d6e33fd33f00d,0x2f29c2d422f629c2,0x9c2d21d2921d2942,0xd9a1f1ee3093c2d2,0xda5e2a82a80b1f64,0x90490490490490e2,0xd97d904904904904,0xf1a59096b096bd97,0x9f02f16762d1f1b0,0xa90f3ee151e91510,0x6d1f180fe2f12f15,0xbeb9512f522f1ced,0xd5d1f81fe481b92f,0x1d20ce412f622fce,0xdeee7de40fe1fe2d,0x1a522f622f41edd1,0x419471d4e94241a4,0x109802f149bd29bd,0xff91517fe1517fe,0x42d97fee8e15155a,0x19339424d94d94bb,0x1911e2a3919721f3,0xf8948482819a02f3,0xa5d3d0ee54edb02,0x3d5d3d5f9d3d7897,0x3d5d3d0ad3d50a5d,0xab81f9cae1f171fd,0xc1f3f1f7f1f1e1f4,32]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x30 : List (List Nat) := decS stop_W 32 [0x35dd612b2d531907,0x8124a96309c81245,0xcb530612453099eb,0x4bd71245e5d30712,0x2451908ac8124530,0x11d81243011d0971,0x5029859812451908,0x812453190e2e8124,0x9f6d812453029f8d,0x530a8d5a81245302,0x812453016d898124,0x3069712453f2e069,0x2481d319d9082456,0x307124319d905a81,0x53d8d03a812395ea,0x6a082456303a7124,0x24a96ca308124563,0x382d08124563ba71,0x45aa19003e812456,0x359712457a3ac712,0x8714538a061245e9,21313696]
set_option maxHeartbeats 0 in
theorem stop_I7x30 : LevelN true stop_T 7 stop_D7x30 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 301 [0xd291f5481f9c1f69,0xedec1f711f70a5de,0xded0a50a5ded5f9d,0x4043994e1f39935,0xdae7940306cdc0f4,0x9530d5e988d500c0,0x282e95e9530de95e,0xfa28fe2198fe28b9,0xe4d23a8feb0d2192,0xd23ae4d2fa2192bd,0x6aa0fa962ed2bde4,0xe21f5a29dc298cdc,0x3ed8c5adc8c2954d,0xfa952d131fca0fa9,0x8ee761f602f09da0,0x4ddc5d39971f122f,0x7c7798b19e7958c5,0x42d043ff33f7929e,0x86d8180f097c798b,0x962d09498ad0970d,0xbd243f143f1b62d2,0x41ed24c94c94c970,0x9abbb6a29db1fb2d,0x9091909190919092,0x919099fe09190978,0xce59e9fe097bdf90,0x60198a1f069fe095,0x8e102f0657e690f0,0x9e1591f012d007d9,0x3193680f39131399,0x3f0343f390373737,0x9a0c0d09a543f44,0x2c0d42e9a09a0c0d,0xdc9c12f992c92c9,0x3dd82d628de26255,0xbe6ee41ddde8a98b,0x928d51941da98ed6,0x991d09009aa1951,0xa0992d009aa0992d,0xaa91d0992da]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x31 : List (List Nat) := decS stop_W 14 [0xb13e081245e91987,0x40a5307ad812453d,0x781c7d240a530812,0x30690c7124514d30,0xd8124f3d6307124,0x5ca30612431905ac,0x8245e93190da8139,0x23e81245b319d90,0x2463dad071245319,0x1456309a71]
set_option maxHeartbeats 0 in
theorem stop_I7x31 : LevelN true stop_T 7 stop_D7x31 := levelStep_fast (nl := 985) (nx := stop_X6) (decH stop_P7 139 [0xfa99ed8002fa98a9,0x22fa95722fbadc80,0xf60364d643f1ee37,0x43f39222f022f743,0x70f09da311f64d68,0x6a2934a9d1f3094f,0x3b1f6a129acd6a29,0x490490490943f29,0x9049049049049049,0xf57926a2981f4904,0xabe822f891989111,0xe7541f19571d5195,0x919f8e89822f8935,0xedc1fb2da9399eda,0xa43f40404055c26a,0xf41f40430404044a,0xe252446dd00f446d,0xafdba4ba4ba4ee]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := (((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ stop_D7x3)) ++ ((stop_D7x4 ++ stop_D7x5) ++ (stop_D7x6 ++ stop_D7x7))) ++ (((stop_D7x8 ++ stop_D7x9) ++ (stop_D7x10 ++ stop_D7x11)) ++ ((stop_D7x12 ++ stop_D7x13) ++ (stop_D7x14 ++ stop_D7x15)))) ++ ((((stop_D7x16 ++ stop_D7x17) ++ (stop_D7x18 ++ stop_D7x19)) ++ ((stop_D7x20 ++ stop_D7x21) ++ (stop_D7x22 ++ stop_D7x23))) ++ (((stop_D7x24 ++ stop_D7x25) ++ (stop_D7x26 ++ stop_D7x27)) ++ ((stop_D7x28 ++ stop_D7x29) ++ (stop_D7x30 ++ stop_D7x31)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 stop_I7x3)) (LevelN_append (LevelN_append stop_I7x4 stop_I7x5) (LevelN_append stop_I7x6 stop_I7x7))) (LevelN_append (LevelN_append (LevelN_append stop_I7x8 stop_I7x9) (LevelN_append stop_I7x10 stop_I7x11)) (LevelN_append (LevelN_append stop_I7x12 stop_I7x13) (LevelN_append stop_I7x14 stop_I7x15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x16 stop_I7x17) (LevelN_append stop_I7x18 stop_I7x19)) (LevelN_append (LevelN_append stop_I7x20 stop_I7x21) (LevelN_append stop_I7x22 stop_I7x23))) (LevelN_append (LevelN_append (LevelN_append stop_I7x24 stop_I7x25) (LevelN_append stop_I7x26 stop_I7x27)) (LevelN_append (LevelN_append stop_I7x28 stop_I7x29) (LevelN_append stop_I7x30 stop_I7x31)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 1006 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[3,8,5,9,2,10,0,4,13,15,1,7,6,25,42,11],[38,28,39,72,12,51,30,68,84,80,85,94,79,23,116,76],[112,14,106,78,20,131,71,18,119,140,19,157,223,99,16,144],[27,307,161,181,289,166,193,309,285,359,229,268,389,136,356,102],[210,46,43,240,22,322,284,187,179,88,270,44,326,380,374,170],[277,26,379,36,70,1535,100,350,29,266,1616,47,301,245,353,75],[129,96,90,182,186,347,134,346,111,168,121,63,124,416,484,813],[1061,325,1523,1362,1363,92,1039,597,1547,547,17,263,924,481,48,455],[77,1276,1626,21,1265,32,313,54,1384,1211,69,255,433,465,640,83],[126,55,506,438,620,1605,1370,645,520,1255,254,344,1641,1576,408,1188],[1435,1052,103,67,507,1137,817,650,834,189,818,1519,527,1695,93,602],[1120,1121,1001,556,831,1002,1426,137,768,938,907,942,114,331,943,474],[52,432,961,458,1126,681,1510,1564,1393,1452,1197,625,1275,1567,329,191],[279,589,1669,1550,1335,1187,362,483,1689,1690,1333,1443,1485,1475,1445,1446],[603,1619,600,97,1417,1357,419,549,686,565,410,673,1653,172,1237,1012],[1457,369,1056,1596,1483,1149,1287,1514,1051,1155,1678,929,1288,1578,1158,1281],[1489,454,1170,1427,463,1437,1055,403,770,642,1666,771,643,731,876,1277],[466,959,1394,202,1129,1290,1658,915,1395,1491,1588,912,1006,1274,819,820],[1449,932,759,521,1125,1132,1127,1585,1089,986,1298,1090,988,1301,1067,985],[729,926,855,730,875,846,1509,865,1511,1508,434,867,24,1177,1003,1004],[952,954,933,706,717,1044,551,550,767,1478,802,1392,435,1456,205,849],[651,1302,845,1364,1093,693,1365,1094,1307,1103,680,1218,632,1291,123,1582],[1164,427,1570,658,1571,1168,422,442,1242,1620,1278,851,296,1600,1545,1546],[1643,1257,1601,1602,587,200,1442,548,1344,1617,1345,1346,1210,1299,135,89],[1548,1372,439,512,1282,665,1283,661,674,1526,31,1527,637,1157,1416,449],[653,233,486,497,1558,539,1702,559,699,636,513,1327,543,555,469,370],[406,983,1313,1679,914,1538,1555,723,847,724,749,793,1011,732,1217,1646],[1703,1358,1086,1579,1263,885,1212,950,1385,1064,1118,1213,1214,872,951,41],[1065,1119,1215,1005,577,886,949,1066,1447,1486,980,984,709,1337,1096,890],[1515,1371,987,1069,708,1332,1338,891,1037,1683,931,989,1156,1070,1171,1088],[1227,1228,789,1087,252,809,903,1035,752,1014,1419,1699,1169,971,1172,791],[1434,1190,792,1047,1075,1130,974,107,1080,848,725,1465,1097,892,810,840],[1082,850,726,1071,757,1099,893,814,1422,1684,857,1115,843,40,1072,1390],[794,1073,713,1104,1421,1402,715,1105,1423,1133,919,1438,841,1143,1053,1038],[113,1300,1007,821,1013,822,823,994,1429,1448,795,197,879,881,866,798],[779,1240,878,1537,1016,1310,799,1241,1293,1541,930,800,783,884,853,1381],[1175,1631,1353,801,784,854,1024,1084,871,883,1267,1034,981,948,535,748],[970,956,993,992,958,957,1010,925,1568,1042,1025,940,977,1026,945,1043],[1377,701,1412,184,777,1076,1569,998,960,934,982,962,146,1493,935,1095],[839,1098,1160,880,887,1311,1106,1312,1107,1314,1110,1680,1700,1316,1542,1114],[1376,1663,1348,1349,557,1351,1697,838,1091,861,1123,832,1352,1477,1092,862],[1124,833,863,1141,864,781,1018,413,1495,1117,1078,1142,860,1389,1415,1079],[1518,1019,1470,1408,1057,1059,829,1058,1060,830,1321,1539,844,1193,1101,1383],[53,1146,1607,1492,1184,1656,1191,1325,1279,1598,1599,1595,1597,1387,1230,1525],[1428,1231,1232,742,109,1482,1668,747,1484,82,1670,1256,1624,1696,1551,517],[786,1472,1234,1612,1206,1490,1693,1272,1273,1644,1645,1487,1186,1305,62,1430],[1431,815,1685,1180,1181,1268,1373,1159,995,705,1406,1603,1318,1528,1331,1543],[1200,1319,1201,1320,824,1512,1513,1498,1516,1520,1632,1517,1521,1432,1336,1163],[1411,271,1505,1388,1506,1450,1530,1451,1531,1606,1608,1655,1467,1659,1701,1400],[1368,1378,1246,1379,1247,445,1382,167,1022,1534,1609,1611,1285,1286,1540,1264],[996,1468,1323,1374,997,1054,159,1375,1681,1306,1202,1166,905,1553,648,437],[1549,1593,1615,1623,1622,213,623,532,141,188,608,404,196,1238,1573,904],[180,1270,718,719,1330,720,1182,721,1271,722,902,753,1189,1081,704,1698],[712,1677,758,1192,1083,714,868,1315,1682,1040,763,1195,1196,1590,976,1251],[1342,803,1566,837,804,790,1343,805,1409,1208,1665,1209,1410,755,1354,1131],[811,1586,762,1355,1134,727,842,1356,1295,745,104,869,975,1100,1150,1122],[1235,1048,760,1112,751,972,1584,1466,1587,1589,1591,1328,1085,1471,1581,894],[895,953,991,990,955,1009,1008,910,909,911,946,769,937,966,936,965],[967,765,787,939,788,1252,968,766,969,944,1297,1033,1497,733,1236,1031],[941,1032,923,999,1480,1329,1340,836,1225,1226,908,1000,1205,978,1294,1144],[920,1359,1360,1580,1407,1138,1347,1074,1496,1391,750,1507,1027,963,921,1028],[922,1029,1635,1224,816,1030,964,1705,1675,927,888,1461,1676,928,889,1463],[1657,740,424,232,594,1575,1036,835,1577,1500,812,1662,1062,1479,1544,738],[1572,1239,739,1574,1418,1433,703,656,1108,1339,122,1219,716,1439,785,1704],[1178,1636,1559,1179,1254,979,1481,1613,1563,1136,828,1522,151,1322,1399,741],[1503,897,314,776,1148,899,1504,1671,901,1216,1642,1618,1229,1692,468,746],[1502,827,1253,947,1637,1686,707,859,1694,1068,1317,874,873,1647,1583,1529],[796,1648,734,735,1560,1592,1203,1441,1198,1476,1185,1604,1199,1501,1326,870],[744,1649,1261,1153,702,1262,1154,1077,797,1289,913,1015,1464,756,1292,1017],[1469,917,1023,1473,918,1474,1284,1049,1050,1488,115,1688,806,896,775,1147],[898,1413,807,900,1386,1640,1414,1444,808,1361,1691,554,1673,1139,1102,1674],[1140,73,1610,1436,1324,1220,826,1369,1396,780,1244,1243,1630,1165,1249,1222],[1248,1425,1266,1660,1634,1405,1454,1174,1440,1250,882,1661,1116,1455,1045,1536],[1650,877,1594,852,1145,736,737,1128,1554,1020,1111,1380,1135,1453,1403,1404],[1194,1494,1524,1151,710,1458,1304,1350,1459,711,1334,1152,1021,1245,1424,1041],[1109,825,243,1113,856,858,1303,1672,1366,1308,1460,1532,1367,1309,1462,1533],[57,754,1167,1556,743,1221,761,1173,1557,916,764,1176,1204,1562,1561,1341],[1706,1667,1233,1183,1621,1207,1614,1565,1269,1063,1625,778,1639,1046,772,728],[773,774,1258,1259,1161,1162,1260,973,1652,1628,1651,1627,1629,1397,1420,1654],[1552,1398,1633,782,1401,1638,1664,1280,906,1223,142,1296,1687,1499,81,409]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x530bb712453091d7,0x712481d531908124,0x40a6307124e9d530,0xc071245b53190812,0x124538c088124538,0x1d0881245301d07,0x88124532b0712453,0x24530697124532b0,0x5303a7124630dc71,0x42d71245302c7124,0x124ca30097124530,0xd30097124f9d5307,0x71245a1d30712465,0x520d307124587d30,0xd530724307096124,0x7124530b1d7124f3,0x453075d71245309c,0xfb30712451a30712,0x71245ca30881245,0x1240ad53]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 908 [0x4d4f0f607065ad72,0x207ba7ba70731d2c,0x1d241d671931d85e,0x105158b541d31d24,0x108b5bc6f0f5f0f5,0x88b58b5a508b55a5,0x9d4d8a5e1a95e8d9,0x1a801a080e4d7987,0xc5e08b5ee4d8e4d8,0xd5e2020e4d1a83a,0xef5ee5e250690695,0xadf4d36e26e16e06,0x4d27f0f22a7ad696,0x6e2f4d256e6946ef,0x6e1a82af4d2a2b96,0x96e8ad7987986e87,0x1a8b6e1a9ada6e69,0x9808ad1a89ad1a79,0x340d05d28ad1a8b,0xf0f02daad30315d3,0xc6e340dbad29f0f8,0xd02d340dd6e2302d,0x9340d05d22922915,0x922902de6e2915d2,0x2932940df6e22902,0x5d2940d29229207e,0x7e229af0f02d2901,0xc05cb540d227e291,0x950cf0f55bbf0f54,0x9a547e4c194c37e1,0x5d294c293299a295,0x7e2957e9a0290292,0x2925d3290290296,0x25d29df0f4c77e29,0x294c29ef0f67e029,0x909a25da7e97e87e,0xf89aad3959aa395,0xb7e39539cc001fff,0x98939c7e35d59539,0x8939cccad5939cc3,0x9593959cc5939b7e,0x5d5939cc3989d7e3,0xe5939cce7e390393,0x1f893959398939f7,0x3989395939cc3910,0x1f201f89cc08e59,0x1f501f49dad401f3,0xf12d0701fdc49060,0x8e18e8945d490801,0x48e4938e12d89dc2,0x68edcfadead58e89,0x88edc0bd4978e12d,0xc2bd1bd498912d89,0xb9255d21a249249d,0xd093f90932f9d5e2,0xdf955d2355df9355,0xbdb01fa01f901f22,0xd01f4bdc01fa9db3,0xb5c011ff01fe01f2,0x8e22d98e022d0a9d,0xd8ea9c8edb5cb8ea,0x5bda9db5cf8e0e8e,0xa95c19e09ea9db5c,0x6bd7211f111f87db,0x50d74965d7798798,0x9e687957ba7ba757,0x87bd779197850d82,0x791971950d77939e,0x2d311f57950d7797,0xe32d0e9411f52053,0x53a50e9532d51949,0xd75d6920a69e95e9,0xbd690a9bd698bd85,0xbd72698bd690a698,0xa99bbd611f511f0a,0x9299bbd29929920c,0xcbd6920a6999bbd9,0xd690a59e69ebddbd,0x20a69ebd690a69eb,0xd095d69e051d0fbd,0x1f95d1cd600cd051,0xcd051d79e2811f71,0x911f06c06b00cd00,0xb11f05b060da11f5,0x9e6c196c89e19ab5,0x9ed9c92cdd9ab509,0xdc11f0c9070d080a,0xe070de11fd11f81c,0x70dc90b9e070d0b9,0x9ee9ed9ec9e5b2c9,0xd4cd21ae10ae3cdf,0x20203cd6cd15cd3c,0x90695069069502ae,0xa17cd10af11f1016,0xcd0a10a3ae17cd10,0x99051021f517cd18,0x599510ca5bc121f5,0x21feaca5ca9950ca,0x1ea0321fea0ea12,0x85aeea0119ea14ae,0x21f521f421f86ae0,0xae790acd042d9cd6,0x2d798ae8ccdbcd07,0x949821f721f07904,0xcd8042d0acd042d7,0x7942decddcd790a,0x21fa5d9ae09a5d79,0xeaaefcdb21fa21f9,0x9cae3ae93ab5dba,0xc21f09e90dd3adae,0xf21fe21f2d21f1dd,0xb5d09e93ab5d031f,0x390393ae9b5de93a,0x5d39eae394a10391,0x9eae1390390390ac,0x3913dd3913912dd3,0x2394dd1391391391,0x6950690695066e20,0]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0xd3071248fd530da8,0x8124637907124565,0x463490712456305a,0x898124563089812,0x40a530da81240a53,0x898124534c05a812,0x340d0da8124536a0,0x8110d45304b71245,0x3085a81245349009,0xa812453088981245,0x246300b71245308d,0x4904b71246304b71,0x812453089dc81453,0x534907124530dadc,0x12453790698110d4,0x902c8124534903a8,0x45319042d8124531,0x9c8124535c089812,0x1246aa3071245630,0x456ca30812463087,0x124630d30712]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 1061 [0x8968009649606896,0x96896896896131f6,0x2020098968968968,0x469500a690695020,0x5dd62d5d40befae2,0x249474e5d42421be,0xb9f5d4e5d4790449,0x62bd3be492be4b94,0x9474e5d05be64be0,0x7942449e5d424944,0x4dcd794794494494,0x24242426be609642,0x6d16d38be7be06d4,0x952d306d9be6dd30,0x231f8dd399a97dd9,0xbbeabe52d331f9dd,0xbe319ecbea962d99,0x2da962d9952debed,0x52d9972da9fbe995,0x431f45410ce4a999,0x91ce424226d1dd45,0x96482d7ad412ce4e,0x4e9454ba4643ce60,0xf151291492de94e9,0x6d1a2d36d631f531,0x36d295ce1aae4ce4,0xb96ce136d7ad1a2d,0x890890892a8936d1,0x6946dadd831f731f,0x2d08ce892ab2d7ce,0x9b9890add2a892ab,0x2292290929add2a8,0x92299ce56d00929,0x2909292ace29029,0x9bce229bdd56d29,0xdcdd529cce129129,0x61ece295629dcec2,0xe5295dddc2d29529,0x892989290290defc,0x62902959009291de,0x5929029592902909,0x5929029092968929,0xa5ec505ec5095929,0x7a5150ec5ec0ec57,0xe010a31f931f17a5,0x8a1a91010b1eb12d,0xe5deeb4de3de75d1,0xeb8a1edda91d2d6d,0xda910b9bd1ebd2d1,0x229029229a9eb172,0xae80d02966d29229,0x7de2976d066d2296,0xd2fdd2902966d229,0x2912966d21ed290e,0x9e2d298de1290290,0x291296299ae80d02,0x2d629e92986d0e2d,0x29e2d12ed29029e,0xfc29e2d5ed4ed3ed,0xb299de8929029029,0xb29892962959029f,0x9029fb629029590f,0x90fb2989296ed592,0x22b96dd5d2fbf2d5,0x7ed22b2b9b6d2a6d,0x6d2b67619a6d6ade,0xe16d3992ba6d276a,0xdb31f8edcdec6dbd,0xa7ada9903dc31f9e,0x99da9903dddeaedd,0x3d7a7dd9903d37a,0x7a9903d17aede99,0xb0ee04afde06b04a,0x1ee4a0106b4a6b06,0x917dd194a04ac8e0,0x161616a614abed11,0xae2ee61096161616,0x9609162ee610961d,0x6896896896896894,0x968960689689689,0xd3ee009f96896f90,0xe50a94ee519ced13,0xa95ae5050a90a95e,0x949dedd31f89a950,0x70dc4907e31f498,0x898ee497ee6ee897,0x2d9eedcfadeadeed,0xd89bee45d497aee1,0xddc3be49749ceeee,0x69190a9fedf31f22,0xb022ddee0a905c19,0x5c0fefee0eeea90d,0xea919db05ca901fe,0x90fd041f8a905ccb,0xb9050d49d6d7987,0x95fe4fe3fe2fe879,0xd7fe6fe865d3d6d7,0x793799fe8fe37350,0x803a032d141f050d,0xfe32de901fd0241f,0x6e19e93acfe0bfea,0x3a0e903a01fddfea,0x91cce19e901fde90,0xe61d2fd190919091,0xd1909191341f19ef,0x309ffe1909441f61,0x541f7997ca713737,0x6e71000f737373fd,0xf7ca7997073723d5,0x374fdca7ca799100,0xf6200f33d33dda7,0xf6c971d90d400f30,0x90d6fd741f5fd641,0xc6d71d500f89e71d,0x971d500f71d90dc9,0xf33ddac971d90d2c,0x1fa41f941f7fd841,0xf0cd41fc41f8fdb4,0x937e97e81d16d600,0xedda0c700f33dda5,0xfa00f900f800f59a,0x6dd0cd00fc00fb00,0x1de00f0c594ed81d,0x4694590c259f00f8,0x694b946945646942,0x6942469454694694,0xe41fe6de00f6e6d4,0x6e6d010f8ed6f41f,0xf051f8dd60a9943d,0xafbe9943d9fd151,0x251f0af6d9943d99,0xafd0af6d9943d8cd,627773]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0x463099712463d907,0x81245aaa1d30812,0x30c2d71245aa20d3,0x712463077d71245,0x242a63071245385d,0x90c1d81246300c71,0x2453490fa8124537,0x1ad071245353d071,0x3072463009612453,0x24537905a81246c5,0xda8124537908981,0x4531905a81245379,0x3071245319089812,0x8124630ec7124a96,0xbda81245300b89,0x812453075a812453,0x5ca3078124530789,0x4d712495d5307124,0x97d5349081245300,0xda71245aa0da7124,1197320]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 1026 [0x551f451f351f53d7,0x3d7fd7da751f651f,0x3d753d110f800f65,0x7fa07d64919753d6,0x951f851f63d7917d,0x1f799799a51f8dd7,0xe51f49d51fc51fb5,0xd07d310f210f62bd,0x9763d49671963d17,0x51f3a0d4963dbfd4,0x907d3a0d8fd061ff,0x37d9dd3fa1a27d34,0xf400f3a0df9161f3,0xa3a0d410fc00fb00,0xf27d07d3f9337d3f,0x10febe3fa610f510,0x3fa3cfdf93fa3f97,0x2810f62fbd6262f9,0x26261f95d60651d6,0xd2695d910f051d06,0x9c92cd0d9c90d951,0xf070d686c90c980d,0xdc90c9070d08910,0xdfd1b2361f1b01b7,0xf461f1ba10f1b21b,0xc10ffde1bdfd2b10,0x1bd10f21b20a10f0,0xb9f10fe10f21bdfd,0x32ca2992020f47d2,0xd9929947dca9947d,0xd561f10120f19947,0x17a0ee1efd17a1ef,0xf300f3b0d1efd17a,0xd3b0d220fa00f900,0xfb0d5fd3da661fb0,0xba61f961f861f761,0xf210f31a3320f3b,0x3bb57d7957d27d31,0xb27dfa31a420fdbe,0x61fb61fbbffd1a3b,0xff61fe61fd61f3c,0xbb1a00e399071f32,0xd7271f171f00d71a,0x917d71a57d600d6f,0xf7b97b99fd767d74,0x600decd471f79371,0xd67d700d520fd00f,0xf57d617d77919700,0x9671967d7610f510,0x707967d710e7977,0x7071620f70707017,0x70aee77d76a7070,0xc191571f190720f7,0x71f73d191c195191,0x1c920f191820f196,0x7ca20f5195191c19,0x191c50190fe73d19,0x771f8971c53de195,0x79de098920e7871f,0x9789491978930e89,0x957ba7ba75730e70,0x9097190978909894,0x2971f54930e74974,0xa95db5197ce13d05,0x95bcb71fa71f5205,0xd287d2a95a9db50a,0x2d87d10ecfdffdbf,0xfd69afd87d92d697,0xd71f40ec71f287d4,0x50e081ff71fe71f0,0xe22a22a6ce69b20f,0xe20281f690181f50,0xe424bcd494242a50,0x1c20f424242ead7d,0x94041d20f4cae494,0xe20f660e404078eb,0x490670e60606f962,0x670e6ed629f20f6,0x8030f0970e496496,0xf87900949091a09,0x230f790ed0976d13,0x9792330f8c0d19,0x8430f09790979098,0xbe90090530f80b90,0x19e93ed086d630f1,0x9e90e90090091969,0xa3b97d97d200fda0,0xf220f110f2added,0x1f481f381f520f41,0x781f8fd681f5fd58,0x730f91d9be3b881f,0x30f91d010f3bda2a,0x1da81f981f3b22a8,0x2a3b2ada9edb81f9,0xdc81f67fd1997dda,0x8ed19a7ddad81f6f,0xa22be81f19b919b9,0x19a7d61997d700fd,0x7d22b19a7d2b1976,0x930f180e414542ba,0x414141414baed0d4,0xe38930341414161,0x3d93b30f3a30f892,0xe389389389389389,0xb30f893d0d38990,0xe191f091ff81fa0e,0xace29cd291fbddb0,0xf1b7dc0e83dc30f,0xf76d7aee30f79d3,0x2240f140f040f0f3,0x283d79fdd2010c0e,0x1f391fd0e0c0e279,0x691fddde0e591f49,0x7d5a340fececbfcd,0xe95a93dc7d440f1b,0x740f640f0540f86d,0xf5ac7d19119840f,0x93dc7de92edcb094,0xd0ac7d6cde91e95a,0x1001e1f0ea40f0c5,0xd0a2dd10b40f111e,0x10a111e21eb7d1d7,0xf9493c40f211e10a,0x31e2f9241ef9331e,0x69f931e25369353,0x1f051e506a01791f,0xd1950b7d51e15189,0x1015085d151e126,0x1f0991fd40f507c1,0xa1511910150feea9,0xaa0aa0101191191b,0xfc90aa0aa0c9020,0xc9b390e40f0c90e4,0xfbf40f890aa0aaf,0x3989050f0aaf2d59,0xaafb90eaa59390fb,0x90b91f890fb59aa0,368565]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x530fa7124530c1d7,0x971242ad5307124,0x45a7d307124a7d30,0xb7812453091d7812,0x12530d2d6124530b,0x89097124305a097,0x81245ca379081243,0x7905a71245ca3190,0x307124a953071243,0x12456379081242a5,0x530b871245634908,0x3787124534b87124,0x71210d4530881245,0xaa37908124514d30,0x71245aa319081245,0x5308ac8124aa3009,0x98124530811d8124,0x2430809712453085,0x4b81210d40a53081,0x245303ad71245630,1]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 1004 [0xf577d56a051c91f5,0x50f77d156a510d91,0xf177d12be196a501,0xf91fe91f156a5250,0x567c56ba626161e6,0xa1f0a1f73d4bd651,0x550f450f1350f611,0xf71e6650f73d17c,0x7c673d850f617c75,0xc4de161950f65151,0x91092a1f1215157,0x3a1f091bc09a50f1,0x7d210915b4a1f121,0x1e798a81e279e7de,0x79dbd8a695a1f8a8,0x979092092097981e,0x7909792097900920,0xf7dc50f6b50f41d2,0x1f91e247431d2c4d,0xe31df7d7a1fb0e6a,0x41dd50f28a1f1b01,0xf39e50f8b5a31d2,0x5a08da1e19119f5,0x9a1fb1e5a8b5a15a,0xeba1f101eaa1fe0e,0xb5a08dda1fca1fa1,0x40f5a8b060fea1f8,0xe5a1ae8b18bb40f9,0xffa1fa3d20928ba1,0x3d095209a3d090b1,0x60f2091b1fb5e09a,0x1e2b1f2a3d5a3d51,0x8a6985d8ad1e279c,0x1e798ad1e279260f,0xbd8a4b1f3b1f179d,0x2de90b2c360f8a1d,0xc118d8a460f0de19,0x2c5ed8a1e9b3d0b2,0xe9b3d0b2c6cde90b,0x70769707270b2c0b,0x27690788eb970769,0x560f872769769707,0xa08660f3dd0c5d,0x1981906b1f695b1f,0xa0e1e0b900a0e1e,0x2ccd028d0e1e0a08,0xd760f2028d019f1e,0x60fc0d19028d2083,0x60f2028d0fadeed7,0x1f22a960f23b38d8,0xab1f099b1f8b1f7b,0xce1a60f3bbb1f02e,0xf15cb1f3b23b22a2,0xdb60f092a3b25db1,0xfb1feb1f09209c3,0xc3d091a0c60f091a,0xc1f09bc091a009,0x4240091a09ba1c1f,0xbd49449479479449,0x242424212ec60f61,0x6ad31a60f31d60f4,0xd302c1f30399306d,0xf4950f3232f5d4b,0x309ea93a933fde6,0x3a939930434f60f3,0x472da93a939922e4,0x332e3d3df6e202a9,0xd3d202e7ed0d070f,0x52e42e3d3d48d202,0xe3d3d7ed290e3d0d,0xd3923209a032e332,0x3c1f39170f09a058,0x2120f058db10f039,0x2aed309a058d62e0,0x2e599a058d072e23,0x70fe3d07e270f208,0x470ff7e5977e68d3,0x770f670f82e0570f,0xd85ed50f248d870f,0x90060f68d0970fe3,0x8da2ee3dfdd92e25,0x68d22dde3d592ed6,0x3959e3d4cd592592,0xb939039b2e391393,0x95939b939039b939,0x39039039039b2e33,0x94ae139593913959,0xc1f0395939b2e395,0xd30fc2e101c51014,0x2e0bc5c1f501c010,0x1a70f191c56c1f0c,0x26261c50260f1c2e,0x618e80d606a1d626,0x1d2649a9e0a1dd2e,0xb04bc90d9f3d0d9a,0x10d08d2e010d6864,0xd9010d0869e0c90,0xe04d04d2c9210dc9,0xb99e8ae2ec98ae2,0xc9e2ec918d8a0b8a,0xf0e0d29f2e7c1f2,0x9238c1f14d03e0b7,0x70f324d3e0d05d22,0x232e0d232d7e14dc,0xe70f050fd70f270f,0x9c1f13e399a39e0d,0xc1f78d39ac1f6c39,0xc39339cc1f80d39b,0x70f0399a3978d396,0xf3978d339080f39f,0xf600f39180f6c370,0xdc1f599a3978d280,0xf803e8cec1f23ed9,0x1f01d1f0d1f9cfc1,0x4d1f03d1f9a20d2d,0xce6e8c70fd933e29,0x9295957e20df70f9,0x99c070f33ed935d5,0x25929c59859170fd,0x7e198d280f88d04d,0x2e288d04d25947ea,0x5ed143e88d4cd597,0x8d39380f15988d59,0x1ced46d580f480fa,0x2a1b915391680f2a,0x53135312a12a680f,0x13131d10f32b6d13,0x3143141960f31313,0x1013132321313135,0xf0780f1010101010,5585]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0x2a563081246309c7,0xdb07124519087124,0x71245b9307812453,0x4a9563081246ca30,0x77d812481d630712,0xa53490812453190,0x71240a531908124,0x245307ec8124535c,0x7a30712453079b81,0x3071245ea3071245,0x12453073b81245e9,0x530ac71245aa1907,0x59712453011d7124,0x1245379088124530,0x3190881245349088,0x971245304ad71245,0x14f3d53061245302,0x45305ad712395306,0xd90812453d1d0712,19157881]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 1104 [0x23d9ed36d1f723d3,0x98d1f00e7d1f9dd3,0x6d99ad1f9d1f34d9,0x830ff00f323dca3f,0xd3caede9934d323d,0xd9934dca880f9934,0xca9934d994fdcaf6,0xf5e3b0da80f980f3,0x1fbd1f323b0d3b0d,0xc80f4be309b80fcd,0x231a3bb3fa31a3bb,0x3bb3ffd1a31a3bb3,0x1a399ed1f3dd1fbb,0x8d70fd959f3dd9bb,0x987eb1d180f3c17e,0xc52ed80fd908e59d,0x5fe8e80f5962ed93,0x2d59cfeb1df80f3c,0x93c598b1d83dd3cf,0xe1f690fd1f53e25,0xf2e1f63e40e1e1f0,0x5ce69090f53e23e1,0x3e26e28ce63e190f,0xf4b6963e69380f5,0x8d0b8d490f390f29,0xf0ac6c3d6c8d8cc,0xc4b570f470ffc059,0xf30f690fb8dc94bf,0x4e1f4b540f790fac,0x6e1f5e1facb0ec3d,0x590f9e1f8e1f7e1f,0x4bc3d4be0e5aae1f,0x90f6924dd62acd9e,0x944d62990fb6d628,0xd780fa50ff5d60a9,0x4d990a22e9944d26,0x44d8cd0a690a2994,0x44d9920a100f990a,0x6ade2da238d6260a,0xfa80fa90f2a2423b,0xfd90f21bec90fb90,0xe90f3b22a73e6be1,0x90f3b22a2000f91d,0x491d43b22a291d29,0xed4d3f90f2da23b2,0xd2f921a354d27983,0x2160f54d254d2354,0xa54d1a2990a0f2ae,0xbdee1fde1fce1f81,0xa8ca081a0f93e80a,0xca080ca03a093e8c,0x5139450f920f193e,0x2a0fd8d0f1ffe1f1,0x8e4cea8d1a2d3a0f,0xda2d1d8d391090fa,0x9b20f1ba151d8d6a,0xf4a0f81cedd8d1b,0x2f1f40e1f1f82a5a,0xd49e69a8da3e3f1f,0x8b2d2a08190f2ab2,0x1a3e2a8b980a3e2a,0x9180e195f1f4f1f,0x40f61d16ae8d18de,0x1dd196ae8d0916a4,0x916a7f1f6f1f61d,0x1d09530f2fd6a091,0x1d11ce196ae8d096,0x1f26ae8d6a6a0f16,0x1fa0e9f1fb3e2a8f,0xf1f1f0ec3e2f7daf,0x7d28a0f67a0fd0db,0x70f219119c3ec4df,0x3eb91c3e2da2d0d8,0x1f0edf1fd0ecf1fd,0xfb915a08de3eef1f,0x3e19119aa0f399a0,0xb9970fec1008d5ae,0xae7a17a5aba0fb91,0xd2f0df8df2e2e3e0,0xdda0fd20f1ca0fc1,0x15ff1fc1d2f20ff0,0xf0d202f102f5002f,0xfc1d0be2dad302f,0xb6b013e6b1f0d1ea,0x60d01fa0f6bab6ba,0x402f39064d0b0fab,0x9ab6b60d61e502f1,0xd3bd702f64d602f3,0x164d18bed60fab60,0x3ed93eeab60d1b0f,0x2b0fd9c95a0f09d2,0xf74d3b0f01d130f8,0x8902f802fc9d9630,0xd5b02f01d6bda02f,0xf01dc9d95c02f74,0x19dc901dc9874d56,0x89a0e4bb8dd02f59,0xf02f1bd0ef3ee02f,0xb8d19dc9d9c9012f,0x8966b0f5b0f4b0f0,0x2eaa890112f0f3e6,0xdd9f3ee9ec989c98,0xe87b0f8c4b212ff3,0x8810f08b0f010d4f,0x8b0f010dc9010d0,0xd05df8d2c910dc9,0xd11d1951924d519e,0x19e0d2412f312f14,0xd5d2614d29d1924d,0x6b024d1924d19e0d,0x60d612f5512f06c0,0x6d19506b712f05b0,0xd99a5098d6c196c1,0xd812f8c49d39d09d,0x12f9ca12f912f811,0x12f20d5d12fc12fb,0xf5022ff12f20dbae,0x6d859dd935d59122,0x59d986d20d69d9c7,0x599c59820dc5d9c,0x59d01079dbad2292,0xd20f2e9b0f2c7e49,0xd01079d092e20279,0x6ed04e0228e80d89,0x390399a3979d25dd,0x399a3999d391393,0x4e13e39080f3969d,0x1a2e3903999d3391,0xd39ab0f99d39350f,0x24e3999d13998e80,0x95909a3943e6dd9a,0x90b1d03cc6e829dd,0x3ebb0fd9cad59295,0x90d93c42ed9f3d02,0xe0b1d03c29e889d5,0xedb1d24e3c0ed804,0x101013cf2d590593,0x222f0cde10101010,0x22f9c49d39d8c101,0xd522f422f7b5ad3,0x8c5722f84d5622f3,0xf7bdb0fcb0f8c9b,0xb0feb0f30d240f14,0xd9b840f740f84df,0xb30d9b7b84da40f3,0x20822f0c5e34e029,0x34e69069034e0a0f,0xf3a0fd1dab0f0d1d,0xd1d1ee4a922f50c0,0x3c0f02c0f1c0f21d,0x22f021d4c0f44e4a,0xe60f4a5c0fb22f5a,0xf4a6c0f6de21dbbe,0xa5ee521d5d22fc22,0x1015101515151514,0xa9d15101e22f5b6d,0xd07cf22f507c0d7d,0x9d1f5d195032f0a9,0x232f132f45075d1a,0x2e6449487c0f4248,0x46a4a1d332f47bd1,0x94494c0d6449432f,0x449645d4]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 32 [0x52d081245319d908,0x5353d0da81245319,0x1d08124537c07124,0x437c00971245379d,0x781210d45300b812,0x53790ac812453029,0x812453497908124,0x3790097124531979,0x9712453194908124,0x5319059812434900,0x981245307598124,0x246305a712453089,0xa305a81246308971,0x8145ca3490712451,0x308981246ad53089,0x2457a379081245fb,0x19081245ea349081,0x4534900b81245e93,0x4b8124531900b812,0x531904b812453790,0x781245379078124,19157833]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 1062 [0x32f732f632f532f8,0xf9c0f8c0f854ed98,0xd6df9932fe80f7b0,0x2f0b32fa32f64e79,0x32fe32f0d32f3ac3,0xd6d86e876e0bd49f,0x30fa5e37364e65d3,0x8042f064e493492,0xf80f0bc0fac0f13d,0xf0142f80b903a03a,0xe195bda90242fcc0,0xa903acc0fdc0f96,0x626ec0f1de03aa9,0xec0f342f64900906,0x94964960609f40f6,0xf695442fe1dc1e20,0x2dee1dc1e2495542,0x49e1d49249fc0f69,0x46a410d0f41642f4,0x494a1d742f71e410,0xea9d4046a404842f,0x9e7de7d21d0f409e,0x2f69cbd942fe1d24,0x92d0fe1d49b42fa4,0x131349e1d49360f6,0x3131313b93130313,0x9d9bc8d4b3143131,0xf4b0fc8d49d39db,0xc50f7b8a0f6b0f5b,0x7bf50f84daa0f30d,0x2f7b91ed9b9d7b9b,0xbd42f84db1e30dc4,0xd0f9b770f670f8c9,0x640f4d0f30d040f3,0xd42430df9e9b7b9b,0x42f8d424e42f49ba,0x41ca0f42427ee14d,0x4046a4046a41fa0f,0x240468eb94046a40,0x8e494a1d2c0f71e4,0xdda0f86aedd4040e,0x904ed2e59d2b0f29,0xdcee490b9074e084,0xe7bd198fe28b6e0b,0x74e4904908069074,0xd0f84e24920f42f2,0x49250f720f6975d1,0x84e4960e69edd84e,0xd3b0f1b080b0f049,0x803a03a03a24e069,0xa904c0f94e0850f,0xa094e1969195bda9,0x3aa93a0a9094e03,0xcbd8a152f052f13a,0xa959e0beb2d0f8a1,0x8d8a1b0f5d0f172d,0xa9bed0beb43e8a19,0xb6c0f6d0feb0b5cd,0xba9b3d0beba9b3d0,0x252fd9c9da90beb0,0x52fa4e352f854e9b,0x752f3a652f0552f4,0xd9cad59952f852f0,0x3fe89c0f5909dc9d,0xb4ebfe20dbc0fa4e,0x52fc919da4eb4e59,0x4eb52f8b3e8cb9da,0xe52fd3ed52fc52fc,0x2f162f062ff52f5a,0x390f290f59aa5926,0x49d39db9d19d490f,0x9a0fc4eb50f87a0f,0x859859d98e50f20d,0x62f362f1c4ec9e59,0x912c1fc0f8a158a4,0xc6a0fffe85d18a1e,0xd2c8a60e1e91d2d2,0x272c192de912c1d2,0xd779296d77d0fbce,0x97b926d7d9d749c0,0x2ecd8d0f79a70f7b,0x972d9d72d90f1ed6,0x9d0fc80f6c0d7791,0x97796719d9d7ad0f,0xffce82d679d9d727,0x9fd69982dc6d6bd0,0x9994d662f00e562f,0x730f4ed682de962d,0x420f6e99994d682d,0x4de962d9994d710f,0x4d9992de9880f999,0xd09790989ce09999,0xbdd762f8790ccdbc,0x9862f09809e30f79,0xd0f791900979c0d1,0xedd0f151cd0f0098,0xa0505c0f50102021,0xdd0f122e1953ae04,0x96a109109159bd1,0x91091ed0f962f091,0xdce0911911910911,0xd5efeed0f0e90a5d,0x50ddda62fa5de90d,0xf8d725e951969190,0xc1df1e2f0d79b0f2,0xf0d7c0f620f10d0f,0x19719c1d7f1e26ee,0x1d2faededf0db62f,0x139139539539539c,0x3960dfd0f539820f,0x3919139539dee64d,0xfed64d39539ab395,0x9ab395d0f7beab39,0xdd80fbb0f09dc9dd,0xe88c0fd9c94a0fc9,0xeafe74dac0f01d2f,0x8c62fd4ec9d9c9d4,0xdc9d9074d001d0fd,0x313161e313531301,0x550f3131313ba351,0x4b8ed0d3d3d0c0f4,0xbd0fd11d54e81313,0x2b8b980e4e8029d6,0x919e4e82b52e42e8,0x414e4e2b62b6196,0x4014141414140414,0x1414138eb9404141,0x62f01bd62f0d9014,0x7a0e9d0c10f801be,0x7ad90e9dd962e0d9,0x807a03a0e9d19819,0xd19b3e497a0e9d7a,0x2f172f072ff62f11,0x9d5ad91edadded27,0xf3d0f0e0f0690f5,0x219119f4e2db0fcb,0x1d7df4e83d24992e,0x83d248e8ee49150f,0x372f0d3ea9f4e249,0xdfed672f572f472f,0x4d0f790f69db1e3b,0xf9d19119fb0feb0f,0xa9a2e6b5a05aba0f,0xe0ff9d650f1d7d5a,0xeeeea95a93d1c0f1,0x1a921e93d5af9dd8,0xa9f9d5a5cda9]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x6 : List (List Nat) := decS stop_W 32 [0x53071210d4537908,0x124305adc712424d,0x53b7d6124304b097,0xc7124534c07124,0xd7124536a0712453,0x45340d071245307a,0xd90812458ad30712,0x1245630998124563,0x56308812456aa308,0x71245630d308124,0x24530ec71c7d2453,0x4908971245309b71,0x72453190da71453,0x45309ad7134d2453,0x3b7124530d7d712,0x7124530aad712453,0x45b93071245bad30,0x52d0712453d90712,0x712453cad0712453,0x12453099]
set_option maxHeartbeats 0 in
theorem stop_I8x6 : LevelN true stop_T 8 stop_D8x6 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 893 [0x46a412e0f41ea0f4,0x4049404b94b94040,0x1a3e0f244944940,0x5e21a21a201a005e,0xf092091a05e06900,0x8ae09c40f20924e0,0xad18d98d17a10092,0x10ad10ad72e17a10,0xe0f27a10ad17abed,0xff90f20772f95e05,0xad202026906905e0,0x290101adc30f2021,0xd29cd972f56d872f,0x7d0f2056d030f01a,0x989a72f0910101ad,0x9009890979009490,0xfcb09cb009790097,0x340fcb9acb2ad930,0x80ec72f1b72f299a,0xc2dd72f299acb2ad,0x9a091c20ffcde72f,0xa2ad09c2d430fcdd,0x60f1c2d1bd0f0ce9,0xf0202f72f09a2ad4,0x51946d13d0e95082,0xaa0aa0aa50e950e9,0xaa59aa0aaa4da30f,0xe282f89182f2959,0xf59aa06e0f0a4d2,0xa4d590a4d0890e2,0x959a4d5906e0f89,0x95b382f00920092,0x82f482f4009e10f2,0x3de5e48a90f42485,0x3fd682f479479645,0xf61bd49782f4994,0xfd4944944943adb8,0x23f930973e3a0d4b,0x90f7e0f3f93faf93,0xf3ad3a0d06e3a0db,0x3f93faad0f5be8e0,0xfdf93f93fa3f93fa,0x62860f626262fac,0xf601cd6c9629e0f6,0x90d96d6279e60882,0x70f690d6c9699619,0xd2626262626260b,0x982f2911d303e239,0xd302e73eb82fa82f,0xd6e27e2d5de70faa,0x48d323259381d30c,0x9d592320c7ed2da2,0xfae0fb60f980f298,0x591ed25ddbe0f7e0,0x1d24dd0c2081d00c,0xf41c82f40c25928,0xb94164e6d46e41e9,0x40a40a45499410a4,0x96480f29094afd0a,0x82fd82f092092b90,0xfb909b909b909b9e,0x92f09bc09b92f82,0x11d738d2b9095bb9,0x15e2c4d192f60706,0x5e48d207ba7ba707,0x2b15e22b22b67191,0xec07a292f5105ec5,0x4a2fd04acdd57a50,0xf294a19a2d290dd0,0x4a044e4a093dce0,0x3dd2dce0f62d194a,0x4ed4e29095b094ab,0xb0096b2d29f2d09b,0x900900925e9ad65,0x12e0fea0ea13901,0x492fea0392f4eeea,0x5b0de0f02020ea1,0xde0f096d202592f,0x2f05b5692f04c0cb,0xc194cc6d1950cb79,0x892f020aa05018d4,0xc9035e0aa0c9035e,0xfe0f0ee0f02035e0,0x36e20fe0f02992f0,0x5e101ba1010ee0f0,0x2f114e1a92f45e14,0xfc0145e0bde15bb9,0xac0e0f0fc4b0fc0,0x2fac0ac02c92f04b,0xc4b0fc0bae92f0d9,0x2ff92f870ac04b0a,0x4e3a2f2a2f1a2f0a,0x78b4d889d6811d71,0x7965d7fa3ad64919,0x2f7575a2f4a2fb4d,0xa2f57a2f7ba7ba6a,0x4dc0d7d4d845d498,0x4d497b4d4919719b,0xa8d13d029a2f049b,0x5aa2f020a903a519,0x50a950a90bcba2f,0x205babd050f1d02,0xf1d5f1d06a0f10f2,0x2eda2fca2f37b05,0x7b83e3f9493ad37b,0x7bf95337d353faf9,0xa7bbe0fae0f9e0f3,0xf83e12e3f9337d3f,0x3cef60f3fa6be9d0,0xf9faf93faf9]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x7 : List (List Nat) := decS stop_W 13 [0x5aa387124530e7d7,0x3071239534907124,0x24530d30712421d5,0x630ec81244d53061,0x12453190c0d81245,0xd3790712456300c8,0x12453490dc812481,0x30dc812453190dc8,18943301]
set_option maxHeartbeats 0 in
theorem stop_I8x7 : LevelN true stop_T 8 stop_D8x7 := levelStep_fast (nl := 1006) (nx := stop_X7) (decH stop_P8 325 [0x90ea0ea0ea0ea0ea,0x20ea0ea0ea3580f3,0x2980d33e04ad626,0xd2cd04adfbdf3d02,0xad004d26233d604a,0xa0fd1d0d1dfd0f04,0xe0f21dd1d04a5192,0x4e04a5a20fd40f01,0xe194a5051fe021d4,0x4a506d0f5de21dab,0x5e0ea2f692692692,0xf0f0660fcd0f695,0xfa2f6955e890f690,0xb2f06955e690f0f,0xa50a50b900a5101,0xb2f1a0f050f1d250,0xf1d2b2f4a020f201,0x41d4264244a5f1d5,0x4242464238d42624,0xb9865e849849842,0x7fe6fe8f9841ef98,0x925edfe69dc0f65e,0xf465e25ef9330f8f,0x794494496400d3b2,0xd16e400dc90f4dcd,0x947948e0f6096400,0xe0f4b2f2410e7947,0xee5b2fd4d601f0f4,0x3101f0f3e0f058eb,0x103ba313130313ba,0xc0f2f0f750f31313,0xf32f0f3f8e3f0f33,0x498498f9813133f0,0x1ef98f980b9875e8,0x9075e39e9fe8f984,0x13175ef90f980806,0x131310313b931313,0x3136b2f313]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := (((stop_D8x0 ++ stop_D8x1) ++ (stop_D8x2 ++ stop_D8x3)) ++ ((stop_D8x4 ++ stop_D8x5) ++ (stop_D8x6 ++ stop_D8x7)))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append (LevelN_append stop_I8x0 stop_I8x1) (LevelN_append stop_I8x2 stop_I8x3)) (LevelN_append (LevelN_append stop_I8x4 stop_I8x5) (LevelN_append stop_I8x6 stop_I8x7)))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 237 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[5,3,16,23,31,11,15,352,343,235,234,39,140,76,229,166],[472,25,453,574,106,780,809,38,912,68,78,913,71,778,646,20],[80,144,72,79,662,187,926,511,51,42,915,793,899,916,901,917],[193,858,859,929,635,84,848,921,849,922,850,516,910,157,8,911],[112,116,12,531,94,181,746,789,895,783,736,878,805,747,739,787],[790,781,752,784,738,879,877,806,795,748,796,740,788,782,753,761],[762,750,737,872,745,718,934,703,85,836,731,791,807,881,808,763],[834,935,936,714,937,819,851,889,891,870,871,812,735,893,852,838],[887,751,892,873,813,874,754,30,820,847,853,831,839,888,890,837],[814,749,867,19,815,827,896,744,816,724,817,826,705,131,770,906],[907,821,825,741,898,818,880,729,742,900,882,759,840,883,730,743],[902,733,863,776,777,785,786,765,772,766,773,764,829,801,864,734],[897,804,725,856,894,928,799,828,726,704,792,884,843,869,865,774],[797,860,755,713,885,844,794,775,798,927,857,756,715,886,845,875],[861,706,932,757,716,862,758,717,919,854,769,771,876,833,920,846],[868,855,841,802,701,842,803,702,914,909,925,728,832,918,732,779],[903,923,930,719,835,810,931,904,830,811,905,924,933,908,760,727],[767,721,722,768,723,822,708,707,823,710,709,824,712,711,800,866],[720]]
def stop_D9 : List (List Nat) := decS stop_W 21 [0x45308971245305a7,0x46306124530da712,0xd530712453009712,0xc71245ca30712481,0x124537907124530d,0x4531907124534907,0x304b71245300b712,0x5307124530771245,0x71240a53071210d4,0x245630712453077d,0x4530871245aa3071,0x1243009612]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 237) (nx := stop_X8) (decH stop_P9 849 [0xd9c901b1b5da5d01,0x93bc5d1592b11909,0x91190dc10e5dd5de,0x9fc01d9c9ece9015,0xd15901191e900d11,0x911930d0e9020d10,0x4b606df5d6965915,0xd26d06016d2b6369,0x56d46d0a5b6f9336,0x9360d50d6940d669,0xf9390d680d70d0a6,0xac0db0d360a6a0d,0x76d66d1a13e0dd0d,0xd01086d3b121a6b1,0xb6d17b5b179a6d96,0xa11d01df0d11a2a2,0x1d217b17931d21d1,0x7b1792a217951d14,0xc6d71d61d3a27921,0xde6d281d293a7d6d,0xd2991d717d07df6,0x274a237d2927d72c,0x267d0390857d47d0,0xd0d39b1d830da1d0,0x284a2039c1d0802,0x1d15a019d1d77d04,0x7d5a05a02d01f1de,0x1db7d06aa7d97d08,0xd5012d1051515a0f,0xb122d7a0308b10c7,0xd31032d2be7dd7d9,0x7aab10317a152d42,0xd07a72d62d03f7d5,0x8d06a0bb00903c1,0xd582dbbfc18d0cb,0xdbba2d051dcb92d9,0x48d38d28d05cb5b2,0xe2d49009d2dc2ddb,0xd0919d9c90f2d890,0xb88d78d68d499b58,0x9c9d1d0a8d98d89e,0x8913d80d4903d09d,0xd23d049032d0941d,0x94943d09a1d08933,0xafb1c8db8d8a1498,0x3d373d63d8a53d18,0xd8d9b1393d9a8a8,0x919d09d3f8de8d01,0x103d39d29d9a0c1f,0x2d319a1a3df9382d,0x3c3db1d9a91db3d4,0xc69d59d49de3dd3d,0x34d24d14d04df3d1,0x9d254daae3d9944d,0xb9da9d99d089deb7,0x2e9dd9daa0cc9d99,0x9900d92de1d13d2a,0x52d992a2a0daaa3d,0x2c1bdb0299264daa,0x2c74d04c3c06a8b0,0x31d4c44d60d5c73d,0x35c4c5c94d2c84d0,0x4d08b0ad4bf9dfb1,0xada4d7c6c1431ada,0x3101e2d4343b4d42,0xdc4d0317c154d83d,0xad24e4d3d4d07c81,0xad6b6ad5ad4ad1c3,0xbadaad03c9ad8ad7,0x4eaddad8c6ccadba,0xc93dbaec0f2d2f4d,0x208c022dba270d8,0xdca15d1ca2ba05d2,0xcafad9cca1394d25,0x3b2d143d2e4d36c1,0x23d3d5b1bd0bd0c1,0x23012bd9c09cab13,0x3dac4bd3bd032323,0x5d021dbc34d50d56,0xbc6bd06a5bd0ac3,0x8bd7bd05bc525dac,0xd3abd045d0309bd3,0xd0355d030145d164,0x3cdbdcbdbbd75d65,0x290784d03a35d03a,0xd0cdfbdebebd2c4d,0x33d23d3b3cd2cd1c,0x3d720d10da2d02d0,0xd29ab4cd72b0d29b,0x9072d62d7026cd5c,0xada4274a20255d02,0x4df3d1ea101c2dd,0x1b108cd7cdf0d1fa,0xcdacd4b1cc9cd1ea,0x65d1cc01ea6b1fab,0xcfa1ea85d0fa061d,0xecddcd0dbccdda4c,0xd1dd0ddb9fbfcda9,0xdda44dd3dd0b1c2d,0xc0d2df4db4d4a974,0x4d14d40db953da9d,0xb912da911d01d0b2,0xda995d00b71d75d0,0x86dd5dd0b90bb915,0x95d85d04a27dd390,0x9c3d805d2d4d3908,42131667]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 21 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[20,22,16,31,719,720,716,712,713,714,709,706,708,701,710,702],[711,703,707,717,718,704,705,721,715]]
def stop_D10 : List (List Nat) := decS stop_W 1 [19157766]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 21) (nx := stop_X9) (decH stop_P10 37 [0x9190923803176543,0x8927969059149392,0x1e9d92c9b9a90991,8441]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 17935859228828482559
def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [5]⟩, ⟨.not, [10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 36) (p3 := 52) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130969__k13
theorem PEqualNP.Outside.V_meta_130969__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17935859228828482559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17935859228828482559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130969__k13.upper, PEqualNP.Outside.V_meta_130969__k13.lower⟩
