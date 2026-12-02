import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128661__k13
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
def w0 : Nat := 17361641481138401520
def w1 : Nat := 18374966859414961920
def w2 : Nat := 12297829382473034410
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18432388630850633676
def w6 : Nat := 12288259087233755784
def w7 : Nat := 18374686483949813760
def w8 : Nat := 3674993371882992384
def w9 : Nat := 17361376567555522560
def w10 : Nat := 18432332555757604044
def w11 : Nat := 6144129543616877892
def w12 : Nat := 17307597460963651632
def w13 : Nat := 57421771435671756
def w14 : Nat := 12249977906276641280
def w15 : Nat := 4919131752989213764
def w16 : Nat := 17294086455919964160
def w17 : Nat := 17361588498421825728
def w18 : Nat := 67555025218437360
def w19 : Nat := 18432107379212156928
def w20 : Nat := 17207390840222969548
def w21 : Nat := 17216961135462248174
def w22 : Nat := 47851476196393130
def w23 : Nat := 14699973487531969536
def w24 : Nat := 71776119077928960
def w25 : Nat := 18229723555195321596
def w26 : Nat := 3732415143318664140
def w27 : Nat := 18442521884633399280
def w28 : Nat := 57646071807790284
def w29 : Nat := 18378344610675883788
def w30 : Nat := 17361640450346250240
def w31 : Nat := 6124988953138320640
def w32 : Nat := 17307333372014493696
def w33 : Nat := 18446687779573189836
def w34 : Nat := 225176545447116
def w35 : Nat := 280375465148160
def w36 : Nat := 13513256877861419912
def w37 : Nat := 18422818335611355050
def w38 : Nat := 868082074056920076
def w39 : Nat := 66992066674950382
def w40 : Nat := 3472328296227680304
def w41 : Nat := 17149969068787297792
def w42 : Nat := 18085043209519168250
def w43 : Nat := 1084258154755919628
def w44 : Nat := 1080880403494997760
def w45 : Nat := 3689292520605548544
def w46 : Nat := 17348130476094714048
def w47 : Nat := 14771525306237779968
def w48 : Nat := 9838263505978427528
def w49 : Nat := 2459565876494606882
def w50 : Nat := 13889313184910721216
def w51 : Nat := 18432163454305186560
def w52 : Nat := 14757170082422194176
def w53 : Nat := 48038393173158570
def w54 : Nat := 18389041707765399552
def w55 : Nat := 6076574518398440532
def w56 : Nat := 281251638476748
def w57 : Nat := 18374910784321932288
def w58 : Nat := 18446742978492890880
def w59 : Nat := 723401728380766730
def w60 : Nat := 18394107449893519172
def w61 : Nat := 264913582878960
def w62 : Nat := 5787213827046133840
def w63 : Nat := 12250071364765024000
def w64 : Nat := 14355223815585792
def w65 : Nat := 12297641735351828480
def w66 : Nat := 18398892232440938240
def w67 : Nat := 18432369939152957132
def w68 : Nat := 13474975696904305408
def w69 : Nat := 3675217672255110912
def w70 : Nat := 11574427654092267680
def w71 : Nat := 13522827173100698538
def w72 : Nat := 17307597254805221376
def w73 : Nat := 18446463479201071308
def w74 : Nat := 18398611856975790080
def w75 : Nat := 18374742559042843392
def w76 : Nat := 18216212550151634124
def w77 : Nat := 67818908009165040
def w78 : Nat := 12288352837779914700
def w79 : Nat := 9847833801217706154
def w80 : Nat := 14771750482783227084
def w81 : Nat := 3688504376926679856
def w82 : Nat := 70932776479359228
def w83 : Nat := 18432294880304474760
def w84 : Nat := 18229670572478745804
def w85 : Nat := 67817877217013760
def w86 : Nat := 71776995251257548
def w87 : Nat := 18432108255385485516
def w88 : Nat := 72056494543077120
def w89 : Nat := 12153149036796881064
def w90 : Nat := 17365019232399323388
def w91 : Nat := 14766965554206919918
def w92 : Nat := 3684563667122271010
def w93 : Nat := 13511005043687472
def w94 : Nat := 13848780169779658800
def w95 : Nat := 8598835140628919040
def w96 : Nat := 67765925292589248
def w97 : Nat := 18413248040372076424
def w98 : Nat := 6144110851919201348
def w99 : Nat := 3689348595698578176
def w100 : Nat := 17339123139398922400
def w101 : Nat := 17510262536618963712
def w102 : Nat := 18445899635894321148
def w103 : Nat := 18388477864458649392
def w104 : Nat := 12307399677712313036
def w105 : Nat := 17294033679361818624
def w106 : Nat := 759607134463371946
def w107 : Nat := 67253750442421998
def w108 : Nat := 18374873400926579200
def w109 : Nat := 4957412933946328268
def w110 : Nat := 18432387754677305088
def w111 : Nat := 6148820867675914240
def w112 : Nat := 1012762419733073422
def w113 : Nat := 1083695196212432650
def w114 : Nat := 4340410370284600380
def w115 : Nat := 13722935909990640
def w116 : Nat := 18393901841219077188
def w117 : Nat := 48131851661541290
def w118 : Nat := 18374779942438196480
def w119 : Nat := 6158391016886304768
def w120 : Nat := 9570295239278626
def w121 : Nat := 18422724877122972330
def w122 : Nat := 1224997790627664128
def w123 : Nat := 3617008641903833650
def w124 : Nat := 17651002172490708212
def w125 : Nat := 16927600444109941482
def w126 : Nat := 14770906264011328764
def w127 : Nat := 70369817935872250
def w128 : Nat := 15982393049595305420
def w129 : Nat := 17316604454062059520
def w130 : Nat := 17361429550272098352
def w131 : Nat := 13775712468136176
def w132 : Nat := 1081144286285725440
def w133 : Nat := 17293822573129236480
def w134 : Nat := 11574392332281217152
def w135 : Nat := 16208702384077070576
def w136 : Nat := 6148895926524396612
def w137 : Nat := 6196671613727866880
def w138 : Nat := 6172840429334713770
def w139 : Nat := 12288221703838402696
def w140 : Nat := 17361464872083148880
def w141 : Nat := 18446518678120772352
def w142 : Nat := 187647121205930
def w143 : Nat := 3674937296789962752
def w144 : Nat := 12731870419501494448
def w145 : Nat := 16204198715729174752
def w146 : Nat := 18062524867779689130
def w147 : Nat := 14973571339666640844
def w148 : Nat := 17294087486712115440
def w149 : Nat := 264088949157936
def w150 : Nat := 13774887834415152
def w151 : Nat := 18066940506477865642
def w152 : Nat := 13902823983795978432
def w153 : Nat := 723437050191817258
def w154 : Nat := 18413117198488340616
def w155 : Nat := 6125175870115086080
def w156 : Nat := 12302426809957023744
def w157 : Nat := 6158484767432463684
def w158 : Nat := 17361641274979971264
def w159 : Nat := 8574984534393648896
def w160 : Nat := 12321754755499010730
def w161 : Nat := 18389322083230547712
def w162 : Nat := 18446650250148948650
def w163 : Nat := 18441958926089912302
def w164 : Nat := 18446743854666219468
def w165 : Nat := 17072280789786094828
def w166 : Nat := 15914838024376868060
def w167 : Nat := 1151813179974356988
def w168 : Nat := 14754017507706719424
def w169 : Nat := 922126094231669964
def w170 : Nat := 18397485201154441040
def w171 : Nat := 17721934948970067440
def w172 : Nat := 18158790778715962368
def w173 : Nat := 18226345803934399728
def w174 : Nat := 13902824189954408688
def w175 : Nat := 768473596231821994
def w176 : Nat := 3472487244377407680
def w177 : Nat := 13532397468339977164
def w178 : Nat := 4643282066680594544
def w179 : Nat := 11529478931543552000
def w180 : Nat := 13902823159162257408
def w181 : Nat := 12250052673067347456
def w182 : Nat := 11574426966897500160
def w183 : Nat := 723402415575534250
def w184 : Nat := 4899991162510656512
def w185 : Nat := 17207128280282169344
def w186 : Nat := 13527593556008217258
def w187 : Nat := 18446481294725419264
def w188 : Nat := 17221483504097755136
def w189 : Nat := 67554819060007104
def w190 : Nat := 14771675569963632810
def w191 : Nat := 18432201129758315844
def w192 : Nat := 9838338564826909900
def w193 : Nat := 12297904441321516782
def w194 : Nat := 3675218548428439500
def w195 : Nat := 14757394382794312704
def w196 : Nat := 17361588704580255984
def w197 : Nat := 72001295623376076
def w198 : Nat := 8594125124872206148
def w199 : Nat := 17216698429492559872
def w200 : Nat := 18384537154654240546
def w201 : Nat := 14738254668489084040
def w202 : Nat := 17197820544983690922
def w203 : Nat := 14757451334060670924
def w204 : Nat := 18422537230001766400
def w205 : Nat := 17216923606038006988
def w206 : Nat := 18374967589559402410
def w207 : Nat := 14699974363705298124
def w208 : Nat := 56075093029632
def w209 : Nat := 17506321826814554866
def w210 : Nat := 12252229740450589192
def w211 : Nat := 6126114870225294596
def w212 : Nat := 1075813776603614958
def w213 : Nat := 18172301783759649840
def w214 : Nat := 935637099275357436
def w215 : Nat := 18162168529976884236
def w216 : Nat := 12297266423929547432
def w217 : Nat := 6148633211964773716
def w218 : Nat := 4923635421337109588
def w219 : Nat := 14756269341880667336
def w220 : Nat := 11596945995831746800
def w221 : Nat := 18429010879589711808
def w222 : Nat := 3526372316402430192
def w223 : Nat := 14703351238792891404
def w224 : Nat := 17577817561837401072
def w225 : Nat := 1148435428713435120
def w226 : Nat := 3377751260921868
def w227 : Nat := 16900015475479079560
def w228 : Nat := 4597119466114662348
def w229 : Nat := 13736181589134588
def w230 : Nat := 16141147358858633216
def w231 : Nat := 63297647475220704
def w232 : Nat := 17311907615265013824
def w233 : Nat := 4679310657549516864
def w234 : Nat := 5778206490350342192
def w235 : Nat := 17298590124267859984
def w236 : Nat := 5769375212953989168
def w237 : Nat := 13599240851837040
def w238 : Nat := 8594050066023723776
def w239 : Nat := 11565508553204625600
def w240 : Nat := 9268620172311183600
def w241 : Nat := 13835269164735971328
def w242 : Nat := 17347918545228410880
def w243 : Nat := 17361376773713952816
def w244 : Nat := 17361464803363672128
def w245 : Nat := 13774681675984896
def w246 : Nat := 17294086662078394416
def w247 : Nat := 17072245467975044300
def w248 : Nat := 18216159773593488588
def w249 : Nat := 13510798885257216
def w250 : Nat := 17348077699536568512
def w251 : Nat := 17361377598347673840
def w252 : Nat := 17149970090989514478
def w253 : Nat := 18384294162584445474
def w254 : Nat := 4971767573646361668
def w255 : Nat := 17207129156455497932
def w256 : Nat := 6196765072216249600
def w257 : Nat := 67553994426286080
def w258 : Nat := 14747824963728362666
def w259 : Nat := 48076068626287854
def w260 : Nat := 17149931685391944704
def w261 : Nat := 14771749606609898496
def w262 : Nat := 18441677528422547456
def w263 : Nat := 6158466075734787140
def w264 : Nat := 12288334146082238156
def w265 : Nat := 18446650104120060552
def w266 : Nat := 17347865768670265344
def w267 : Nat := 18436892453817352192
def w268 : Nat := 18446556353573901636
def w269 : Nat := 14636475454062540
def w270 : Nat := 8598779065535889408
def w271 : Nat := 14767002937602273006
def w272 : Nat := 12317044739742297838
def w273 : Nat := 19140590478557252
def w274 : Nat := 18394107157835742976
def w275 : Nat := 13475050463695011584
def w276 : Nat := 12249978636421081770
def w277 : Nat := 262559940800204
def w278 : Nat := 12297922840961417130
def w279 : Nat := 14719114078010526788
def w280 : Nat := 12316969972951591662
def w281 : Nat := 6148914326164296960
def w282 : Nat := 9857404096456984780
def w283 : Nat := 12321567108377804800
def w284 : Nat := 4919281870686178508
def w285 : Nat := 14757320200119158920
def w286 : Nat := 3689330050029789730
def w287 : Nat := 57496538226377932
def w288 : Nat := 14757432788391882478
def w289 : Nat := 14757245141270676548
def w290 : Nat := 18432351247455280588
def w291 : Nat := 15987159432502824140
def w292 : Nat := 17207409531920646092
def w293 : Nat := 12302614457078229674
def w294 : Nat := 2449995581255328256
def w295 : Nat := 14757170958595522764
def w296 : Nat := 18441940234392235758
def w297 : Nat := 9607678634631714
def w298 : Nat := 3038287259199220266
def w299 : Nat := 17646498504142812388
def w300 : Nat := 16493559407081481444
def w301 : Nat := 13526767882905107384
def w302 : Nat := 16782920098433788136
def w303 : Nat := 2893606913523066920
def w304 : Nat := 1446803456761533460
def w305 : Nat := 768438411859724970
def w306 : Nat := 14902075604643794638
def w307 : Nat := 1084821113299406606
def w308 : Nat := 18377781652132396810
def w309 : Nat := 12295014589755599520
def w310 : Nat := 3691882128187601724
def w311 : Nat := 18438018216285503456
def w312 : Nat := 18378907569219370766
def w313 : Nat := 3940709804408846
def w314 : Nat := 17365582190942810366
def w315 : Nat := 17213020425657839328
def w316 : Nat := 17153909778591706638
def w317 : Nat := 16208139425533583598
def w318 : Nat := 18443647801720373236
def w319 : Nat := 68680942305411316
def w320 : Nat := 18424507211241815984
def w321 : Nat := 1082006320581971716
def w322 : Nat := 13310591802206107832
def w323 : Nat := 17601461820663854148
def w324 : Nat := 13524516048731159472
def w325 : Nat := 4968672104816067828
def w326 : Nat := 5711777382218878788
def w327 : Nat := 18389040823002136370
def w328 : Nat := 3673304496252531450
def w329 : Nat := 18070969245931993800
def w330 : Nat := 18028747355170470450
def w331 : Nat := 14482108531202509050
def w332 : Nat := 61925439783567580
def w333 : Nat := 15875430926332779600
def w334 : Nat := 12649678472152395660
def w335 : Nat := 5826620925090222300
def w336 : Nat := 8309268101867795280
def w337 : Nat := 4551519824092217130
def w338 : Nat := 18206079296368868520
def w339 : Nat := 17555862178641408930
def w340 : Nat := 14954993707731570570
def w341 : Nat := 17578380520380888050
def w342 : Nat := 18225219886847425772
def w343 : Nat := 940140767623253260
def w344 : Nat := 15402545749803718080
def w345 : Nat := 12176793295623334140
def w346 : Nat := 6704836252929907980
def w347 : Nat := 8444378152304670000
def w348 : Nat := 4553208699722678064
def w349 : Nat := 14970193588405718976
def w350 : Nat := 18423944252698329006
def w351 : Nat := 45599642022445218
def w352 : Nat := 17564306556793713600
def w353 : Nat := 1138302174930669516
def w354 : Nat := 18080539541171272426
def w355 : Nat := 3742548397101429744
def w356 : Nat := 12144141700101089416
def w357 : Nat := 6072070850050544708
def w358 : Nat := 3689067335470166834
def w359 : Nat := 13455272147882261178
def w360 : Nat := 14916149568230969088
def w361 : Nat := 18445336677350834170
def w362 : Nat := 6147507294877799760
def w363 : Nat := 12320347724212513530
def w364 : Nat := 45247927150493888
def w365 : Nat := 45299879074918400
def w366 : Nat := 3065309269286595210
def w367 : Nat := 6867003497826254668
def w368 : Nat := 17307421401664213008
def w369 : Nat := 17307544478247075840
def w370 : Nat := 768614333720210090
def w371 : Nat := 12288822183216196266
def w372 : Nat := 14770906057852898508
def w373 : Nat := 11595784756933722316
def w374 : Nat := 17364755143450165452
def w375 : Nat := 13902612877563396288
def w376 : Nat := 18377547593594579498
def w377 : Nat := 18377512958978296490
def w378 : Nat := 8594069049779176516
def w379 : Nat := 1220494122279768304
def w380 : Nat := 9832855180078830
def w381 : Nat := 17298343833663180816
def w382 : Nat := 17506320933461357090
def w383 : Nat := 15046755056966750208
def w384 : Nat := 12269118496755198532
def w385 : Nat := 12718359414457806976
def w386 : Nat := 4933486976804799556
def w387 : Nat := 49733865873387696
def w388 : Nat := 13513200802768390280
def w389 : Nat := 17361623682793922752
def w390 : Nat := 18374948167717285376
def w391 : Nat := 57683455203143372
def w392 : Nat := 6172746240701890560
def w393 : Nat := 12273716362325852160
def w394 : Nat := 12264333130092227072
def w395 : Nat := 5832232712180613312
def w396 : Nat := 6139344176953906432
def w397 : Nat := 6182392032876315852
def w398 : Nat := 12307474444503019212
def w399 : Nat := 5832249479732940800
def w400 : Nat := 18436893329990680780
def w401 : Nat := 17316551952381820992
def w402 : Nat := 12307362294316959948
def w403 : Nat := 13513106760164455168
def w404 : Nat := 17348042240286564480
def w405 : Nat := 13902753477612830880
def w406 : Nat := 5832162549594849520
def w407 : Nat := 5796132927933775920
def w408 : Nat := 8093021308827217920
def w409 : Nat := 9809552620260591650
def w410 : Nat := 14714104410975436800
def w411 : Nat := 6153699838856156518
def w412 : Nat := 12302614311049341576
def w413 : Nat := 9851546877755374
def w414 : Nat := 9795471784725742
def w415 : Nat := 12288277778931432328
def w416 : Nat := 67607801776582896
def w417 : Nat := 14580400361032908
def w418 : Nat := 17348129651460993024
def w419 : Nat := 14635599280733952
def w420 : Nat := 17347866593303986368
def w421 : Nat := 6908240355018080256
def w422 : Nat := 12288822045777242762
def w423 : Nat := 18432951804142485504
def w424 : Nat := 11538222248009662464
def w425 : Nat := 18388477658300219136
def w426 : Nat := 11072831591845370282
def w427 : Nat := 9847889876310735786
def w428 : Nat := 14771581381330809600
def w429 : Nat := 9982979173465631402
def w430 : Nat := 14973624116224786380
def w431 : Nat := 11538398169870147584
def w432 : Nat := 18067028467408108202
def w433 : Nat := 759431212602886826
def w434 : Nat := 5769199084935073792
def w435 : Nat := 11578948914626212016
def w436 : Nat := 48037663028718080
def w437 : Nat := 17293823603921387760
def w438 : Nat := 17072280652347141324
def w439 : Nat := 18412967080791375872
def w440 : Nat := 7378697629483820646
def w441 : Nat := 9871759028214794376
def w442 : Nat := 18379471558555009024
def w443 : Nat := 18379751934020157184
def w444 : Nat := 17149987760484974336
def w445 : Nat := 18437172829282500352
def w446 : Nat := 2450238573325123328
def w447 : Nat := 18393826782370594816
def w448 : Nat := 17343626807746818224
def w449 : Nat := 18427322304606961664
def w450 : Nat := 12731941063123595504
def w451 : Nat := 17169109659265855044
def w452 : Nat := 18446725162968542924
def w453 : Nat := 1239334322745573376
def w454 : Nat := 15996729581713214668
def w455 : Nat := 17207315197258934784
def w456 : Nat := 6196747256691901644
def w457 : Nat := 12250053549240676044
def w458 : Nat := 14766740231632584704
def w459 : Nat := 225322574335214
def w460 : Nat := 18437117630362799308
def w461 : Nat := 14766740961777025194
def w462 : Nat := 18398836449405684804
def w463 : Nat := 15982374357897628876
def w464 : Nat := 9857478863247690956
def w465 : Nat := 11597033956761989360
def w466 : Nat := 66991920646062284
def w467 : Nat := 18394108034009071564
def w468 : Nat := 13474826163322893056
def w469 : Nat := 3684563521093382912
def w470 : Nat := 15982430432990658508
def w471 : Nat := 6144317044709195724
def w472 : Nat := 13522676909374845696
def w473 : Nat := 14355369844473890
def w474 : Nat := 3674974680185315840
def w475 : Nat := 18432388338792857480
def w476 : Nat := 3675068138673698560
def w477 : Nat := 14771750628812115182
def w478 : Nat := 18432388776879521774
def w479 : Nat := 3674955988487639296
def w480 : Nat := 18432388046735081284
def w481 : Nat := 3675142905464404736
def w482 : Nat := 3674993517911880482
def w483 : Nat := 3675143635608845226
def w484 : Nat := 18437173705455828940
def w485 : Nat := 2450014272953004800
def w486 : Nat := 18413248332429852620
def w487 : Nat := 8574909767602942720
def w488 : Nat := 3679778446488187648
def w489 : Nat := 12297829236444146312
def w490 : Nat := 6148914618222073156
def w491 : Nat := 12288259233262643882
def w492 : Nat := 11538398307309101088
def w493 : Nat := 17307598285597372656
def w494 : Nat := 13522620834281816064
def w495 : Nat := 17149894301996591616
def w496 : Nat := 66991774617174186
def w497 : Nat := 12288258503118203392
def w498 : Nat := 9847684267636293802
def w499 : Nat := 3689517697150995660
def w500 : Nat := 18398892524498714436
def w501 : Nat := 12249996597974317824
def w502 : Nat := 3472275313511104512
def w503 : Nat := 18442521678474969024
def w504 : Nat := 1080933180053143296
def w505 : Nat := 47851768254169326
def w506 : Nat := 48001009777805482
def w507 : Nat := 13474957005206628864
def w508 : Nat := 52636550801588394
def w509 : Nat := 3684544975424594466
def w510 : Nat := 12259398667934507554
def w511 : Nat := 18229723349036891340
def w512 : Nat := 3472328090069250048
def w513 : Nat := 9847833655188818056
def w514 : Nat := 4923916827594409028
def w515 : Nat := 8608349214746279936
def w516 : Nat := 1229764173535182848
def w517 : Nat := 15924971278159633664
def w518 : Nat := 15986934255957377024
def w519 : Nat := 4919056694140731392
def w520 : Nat := 13527405908887011328
def w521 : Nat := 23925373025976320
def w522 : Nat := 6124895494649937920
def w523 : Nat := 18422817605466914560
def w524 : Nat := 71776849222369450
def w525 : Nat := 14699749187159851008
def w526 : Nat := 3746713415867891712
def w527 : Nat := 57420895262343168
def w528 : Nat := 17216886076613765802
def w529 : Nat := 18374967735588290508
def w530 : Nat := 14700029562624999168
def w531 : Nat := 18446744069414584320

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
def s0_d_2 : List (List Nat) := [[w2,w3,w0]]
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
def s1_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w3,w209]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w21,w0],[w59,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,2,5]]
def s3_d_1 : List (List Nat) := [[w2,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w2,w50,w3],[w2,w50],[w38,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1736164148113840152
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16]
def s4_QM : List Nat := [1,2,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s4_d_2 : List (List Nat) := [[w48,w21,w0],[w2,w3,w209],[w2,w144,w3],[w2,w165,w0],[w298,w3,w0],[w89,w3,w0],[w123,w2,w0],[w59,w62,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 8 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w48,w2,w3,w0],[w2,w3,w21,w0],[w49,w2,w3,w0],[w70,w2,w3,w0],[w2,w3,w0,w42],[w59,w2,w3,w0],[w40,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 8) (nx := s4_x_2) (decHints s4_P 10 [581519483136]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 7 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 7) (nx := s4_x_3) (decHints s4_P 12 [451118976617130256]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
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
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w3,w145],[w166,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w3,w21,w0],[w49,w3,w0],[w70,w3,w0],[w62,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16782920098433788136
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128]
def s6_QM : List Nat := [1,2,4,16]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3080509149960743616
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [64,128,512,2048,8192]
def s7_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1248]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 3092331279373970154
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s8_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 180146733915832960
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,512]
def s9_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 16383 2 14 16384 16385 268435455 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [53216]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 12304021926451391168
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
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
def s10_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 4534631067787607790
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s11_QM : List Nat := [1,16,256,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1248]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 772379121664133816
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,3,[0,2,1],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,512,2048]
def s12_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,2,0,5,1,4,6]]
def s12_d_3 : List (List Nat) := [[w6,w0,w1,w5],[w18,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w2,w0,w1,w5],[w2,w3,w0,w1,w27],[w18,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 9 [13173409090]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 12 [10751098067229152]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 16764905425042204840
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [992]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 857948820274154472
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(1085102592571150095,3,[0,3,1],false),(14757395258967641292,3,[0,2,3],false),(6148914691236517205,5,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,1)]),(1,[]),(2,[]),(3,[]),(0,[]),(4,[]),(5,[]),(5,[(1,0,1)]),(5,[(2,0,2)]),(5,[(1,0,2)]),(0,[(3,0,2)]),(5,[(2,0,1)]),(0,[(1,0,1)]),(3,[(1,0,1)]),(3,[(0,1,2)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(1,0,2)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(3,0,1)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(3,[(1,1,2)]),(3,[(3,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5,6,7,8,9,11],[0,1,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,64,128,256,512,2048]
def s14_QM : List Nat := [1,2,4,16,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 26 26 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[5,7,6,4,3,2,8,14,9,54,24,12,26,10,11,165],[27,33,34,35,41,43,17,18,22,23,28,29,30,32,36,37],[40,42,51,52,15,53,60,63,67,133,167,31,39,45,49,57],[66,73,16,20,98,160,168,199,38,44,46,48,50,55,56,58],[59,64,68,70,21,91,92,106,117,122,140,159,162,173,13,47],[62,65,69,71,72,75,77,78,84,85,89,93,99,103,109,114],[116,118,124,130,131,132,139,141,145,150,151,155,156,157,163,166],[1,61,19,74,76,80,82,86,87,88,90,94,96,97,100,101],[102,104,107,111,112,113,115,25,120,123,125,128,129,134,136,137],[142,143,144,146,147,148,149,152,153,154,158,161,164,171,172,187],[188,190,192,201,203,215,220,235,0,79,81,83,95,105,108,110],[119,121,126,127,135,138,174,182,185,189,191,193,202,204,205,206],[207,208,209,210,216,217,218,219,227,229,232,234,238,169,170,175],[176,177,178,179,180,181,183,184,186,194,195,196,197,198,200,211],[212,213,214,221,222,223,224,225,226,228,230,231,233,236,237,239]]
def s14_d_1 : List (List Nat) := [[w299,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w43,w300,w1],[w15,w100,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [27]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w21,w0,w42,w29],[w59,w21,w0,w29],[w210,w21,w0,w29],[w211,w21,w0,w29],[w112,w2,w16,w5],[w212,w2,w0,w5],[w18,w43,w2,w21],[w59,w43,w21,w1],[w21,w90,w42,w1],[w18,w2,w124,w5],[w2,w301,w0,w1],[w18,w43,w15,w2],[w43,w15,w70,w1],[w123,w2,w0,w101],[w2,w3,w100,w29],[w113,w2,w3,w29],[w302,w0,w25,w1],[w44,w125,w25,w1],[w114,w89,w0,w1],[w114,w55,w0,w1],[w303,w114,w0,w1],[w304,w114,w0,w1],[w89,w0,w213,w1],[w55,w16,w0,w5],[w18,w55,w0,w5],[w214,w2,w0,w5],[w2,w0,w215,w5],[w167,w2,w3,w0],[w18,w43,w2,w3],[w2,w20,w0,w29],[w2,w91,w0,w29],[w3,w0,w146,w29],[w305,w3,w0,w29],[w2,w0,w76,w29],[w81,w2,w0,w29],[w2,w165,w0,w29],[w2,w306,w0,w29],[w307,w2,w3,w29],[w216,w3,w0,w29],[w217,w3,w0,w29],[w2,w165,w0,w101],[w18,w218,w0,w5],[w18,w167,w2,w3],[w43,w167,w2,w3],[w43,w2,w3,w308],[w309,w219,w0,w1],[w216,w168,w0,w1],[w310,w2,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 5 [100171980733807]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 48 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w2,w145,w25,w1],[w39,w2,w0,w25,w1],[w82,w2,w21,w0,w1],[w2,w21,w0,w1,w29],[w2,w21,w0,w29],[w39,w38,w2,w0,w1],[w112,w2,w0,w1,w5],[w2,w21,w16,w0,w5],[w18,w2,w21,w0,w5],[w43,w2,w21,w0,w1],[w2,w21,w0,w90,w1],[w13,w112,w2,w0,w1],[w2,w3,w0,w1,w311],[w44,w2,w3,w145,w1],[w2,w3,w0,w1,w312],[w313,w2,w3,w0,w1],[w112,w2,w3,w16,w1],[w112,w44,w2,w3,w1],[w2,w3,w0,w314,w1],[w39,w2,w3,w0,w27],[w39,w44,w2,w3,w0],[w212,w2,w3,w0,w1],[w2,w3,w315,w0,w1],[w2,w3,w316,w0,w1],[w2,w3,w317,w0,w1],[w2,w0,w124,w1,w5],[w2,w3,w124,w1,w27],[w18,w2,w3,w124,w1],[w2,w3,w0,w1,w318],[w319,w2,w3,w0,w1],[w2,w3,w0,w1,w320],[w2,w144,w3,w1,w27],[w2,w0,w25,w1,w60],[w2,w3,w16,w0,w60],[w18,w2,w3,w0,w60],[w321,w2,w3,w0,w1],[w2,w322,w0,w25,w1],[w15,w2,w0,w1,w102],[w82,w15,w2,w0,w1],[w2,w36,w0,w1,w5],[w15,w2,w16,w0,w5],[w18,w15,w2,w0,w5],[w43,w15,w2,w0,w1],[w2,w3,w0,w323,w1],[w15,w2,w0,w76,w1],[w2,w324,w3,w0,w1],[w325,w2,w3,w0,w1],[w15,w2,w126,w0,w1],[w326,w2,w3,w0,w1],[w15,w2,w147,w0,w1],[w2,w3,w0,w42,w29],[w2,w3,w0,w101,w42],[w38,w123,w2,w0,w1],[w2,w3,w0,w1,w327],[w123,w2,w23,w0,w1],[w328,w2,w3,w0,w1],[w127,w2,w3,w0,w5],[w2,w3,w0,w329,w1],[w2,w3,w90,w42,w1],[w2,w3,w12,w42,w1],[w2,w3,w0,w330,w1],[w2,w331,w3,w0,w1],[w127,w8,w2,w3,w0],[w2,w0,w42,w76,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 48) (nx := s14_x_3) (decHints s14_P 78 [14967064306162943061,14316999016096537632,3517365261350016946,3730688038683744436,2543650902174073891,1346999725601174291,19937202]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w169,w2,w0,w42,w1],[w2,w3,w16,w42,w27],[w127,w2,w3,w0,w27],[w127,w44,w2,w3,w0],[w13,w2,w166,w0,w1],[w332,w2,w3,w0,w1],[w2,w23,w3,w0,w170],[w13,w2,w3,w0,w170],[w62,w2,w3,w0,w29],[w62,w2,w3,w0,w101],[w2,w3,w333,w0,w1],[w2,w334,w3,w0,w1],[w335,w2,w3,w0,w1],[w62,w2,w3,w90,w1],[w336,w2,w3,w0,w1],[w337,w2,w3,w0,w1],[w92,w2,w50,w0,w1],[w113,w2,w50,w3,w1],[w2,w3,w0,w338,w1],[w2,w3,w0,w29,w37],[w2,w3,w0,w339,w1],[w38,w2,w3,w100,w1],[w38,w113,w2,w3,w1],[w2,w3,w340,w0,w1],[w13,w92,w2,w0,w1],[w2,w3,w0,w341,w1],[w2,w3,w100,w1,w27],[w113,w2,w3,w1,w27],[w18,w113,w2,w3,w1],[w2,w0,w342,w1],[w38,w2,w128,w0,w1],[w343,w2,w3,w0,w1],[w2,w3,w171,w25,w1],[w40,w2,w3,w171,w1],[w220,w2,w3,w25,w1],[w2,w3,w344,w0,w1],[w345,w2,w3,w0,w1],[w346,w2,w3,w0,w1],[w31,w2,w3,w0,w29],[w347,w2,w3,w0,w1],[w125,w0,w25,w1],[w3,w125,w0,w1,w27],[w44,w3,w125,w0,w1],[w2,w3,w0,w1,w103],[w2,w0,w25,w1,w221],[w59,w2,w50,w25,w1],[w89,w50,w0,w25,w1],[w55,w50,w0,w25,w1],[w114,w2,w0,w25,w1],[w114,w2,w0,w1],[w44,w2,w50,w25,w1],[w348,w2,w3,w0,w1],[w2,w3,w349,w0,w1],[w13,w89,w0,w25,w1],[w89,w3,w0,w172,w1],[w82,w89,w3,w0,w1],[w13,w55,w0,w25,w1],[w55,w3,w0,w172,w1],[w82,w55,w3,w0,w1],[w55,w0,w1,w5],[w13,w55,w0,w1],[w55,w3,w16,w0,w1],[w55,w3,w0,w1,w27],[w18,w55,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 48) (nx := s14_x_3) (decHints s14_P 85 [3895907467317182851,13096749275581002228,152635660181287232,13453659903253033745,15194817683416073802,5208488285863363071,4269826431204265789,69437]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w44,w55,w3,w0,w1],[w2,w0,w25,w1,w103],[w2,w16,w0,w25,w5],[w18,w2,w0,w25,w5],[w2,w46,w25,w1],[w2,w0,w213,w25,w1],[w3,w0,w146,w25,w1],[w214,w2,w3,w0,w1],[w2,w3,w16,w0,w102],[w82,w2,w3,w0,w27],[w2,w3,w0,w215,w1],[w18,w2,w3,w0,w102],[w82,w44,w2,w3,w0],[w82,w2,w3,w0,w1],[w43,w2,w3,w0,w1],[w14,w2,w3,w0,w29],[w22,w2,w3,w0,w29],[w2,w3,w16,w0,w29],[w2,w3,w0,w29,w27],[w18,w2,w3,w0,w29],[w44,w2,w3,w0,w29],[w70,w2,w3,w0,w29],[w59,w2,w3,w0,w29],[w210,w2,w3,w0,w29],[w2,w3,w0,w29,w350],[w351,w2,w3,w0,w29],[w211,w2,w3,w0,w29],[w2,w3,w0,w29,w102],[w43,w2,w3,w0,w29],[w70,w2,w3,w0,w101],[w59,w2,w3,w0,w101],[w38,w2,w0,w1,w103],[w2,w0,w352,w1,w5],[w38,w2,w16,w0,w5],[w18,w38,w2,w0,w5],[w38,w3,w0,w146,w1],[w38,w2,w0,w76,w1],[w38,w81,w2,w0,w1],[w18,w38,w44,w2,w3],[w38,w2,w147,w0,w1],[w14,w2,w3,w0,w103],[w22,w2,w3,w0,w103],[w70,w2,w3,w173,w1],[w59,w2,w3,w173,w1],[w59,w222,w2,w3,w1],[w18,w2,w3,w0,w5],[w353,w2,w3,w0,w5],[w43,w2,w3,w16,w0],[w2,w3,w46,w1,w27],[w43,w2,w3,w1,w27],[w18,w43,w2,w3,w1],[w18,w2,w126,w0,w5],[w18,w2,w223,w0,w5],[w18,w2,w3,w46,w5],[w18,w43,w2,w3,w0],[w18,w43,w2,w3,w5],[w18,w43,w2,w3],[w3,w0,w354,w1,w5],[w59,w2,w3,w46,w1],[w43,w70,w2,w3,w1],[w59,w43,w2,w3,w1],[w2,w3,w90,w1,w27],[w18,w2,w3,w90,w1],[w2,w3,w12,w1,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 48) (nx := s14_x_3) (decHints s14_P 103 [4923860428288938932,12428809153672122181,17303103593074691107,364581515134177328,12705214677076906940,1138386175630778613,11224693622484320003,5832809664718483549,4107441258912455618,5488887351791623625,53238282968385]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w13,w81,w2,w0,w1],[w13,w2,w126,w0,w1],[w18,w2,w3,w0,w224],[w18,w355,w2,w3,w0],[w48,w2,w0,w76,w1],[w59,w2,w0,w76,w1],[w356,w2,w0,w76,w1],[w357,w2,w0,w76,w1],[w59,w169,w2,w0,w1],[w81,w2,w3,w16,w0],[w225,w2,w3,w0,w27],[w225,w2,w3,w0],[w2,w219,w0,w1,w27],[w358,w2,w0,w1,w27],[w2,w168,w0,w1,w102],[w217,w3,w0,w1,w27],[w226,w81,w2,w0,w1],[w18,w81,w2,w3,w0],[w81,w48,w2,w0,w1],[w18,w218,w3,w0,w1],[w18,w2,w3,w147,w0],[w18,w59,w44,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 48) (nx := s14_x_3) (decHints s14_P 11 [14683659863106002696,40387]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := ((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ s14_d_4_3))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 s14_l_4_3))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 214 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w2,w21,w0,w25,w1],[w38,w2,w21,w0,w1],[w2,w21,w0,w1,w5],[w13,w2,w21,w0,w1],[w2,w3,w145,w0,w1],[w112,w2,w3,w0,w1],[w39,w2,w3,w0,w1],[w2,w3,w21,w16,w0,w1],[w2,w3,w21,w0,w1,w27],[w18,w2,w3,w21,w0,w1],[w44,w2,w3,w21,w0,w1],[w2,w3,w0,w124,w1],[w2,w144,w3,w0,w1],[w2,w3,w0,w1,w60],[w15,w2,w0,w25,w1],[w15,w2,w0,w1,w5],[w15,w2,w3,w16,w0,w1],[w15,w2,w3,w0,w1,w27],[w18,w15,w2,w3,w0,w1],[w44,w15,w2,w3,w0,w1],[w2,w50,w3,w0,w42,w1],[w2,w3,w0,w42,w25,w1],[w38,w2,w3,w0,w42,w1],[w40,w2,w3,w0,w42,w1],[w123,w2,w3,w0,w1],[w2,w23,w3,w0,w42,w1],[w2,w3,w0,w42,w1,w5],[w13,w2,w3,w0,w42,w1],[w8,w2,w3,w0,w42,w1],[w2,w3,w16,w0,w42,w1],[w2,w3,w0,w42,w1,w27],[w18,w2,w3,w0,w42,w1],[w44,w2,w3,w0,w42,w1],[w127,w2,w3,w0,w1],[w2,w3,w166,w0,w1],[w2,w3,w0,w1,w170],[w62,w2,w3,w0,w25,w1],[w38,w62,w2,w3,w0,w1],[w62,w2,w23,w3,w0,w1],[w62,w2,w3,w0,w1,w5],[w13,w62,w2,w3,w0,w1],[w8,w62,w2,w3,w0,w1],[w62,w2,w3,w0,w1,w27],[w44,w62,w2,w3,w0,w1],[w2,w50,w3,w0,w1,w37],[w2,w3,w0,w25,w1,w37],[w38,w2,w3,w0,w1,w37],[w40,w2,w3,w0,w1,w37],[w2,w3,w0,w1,w37,w5],[w13,w2,w3,w0,w1,w37],[w92,w2,w3,w0,w1],[w2,w3,w0,w1,w37,w27],[w18,w2,w3,w0,w1,w37],[w2,w3,w100,w0,w1],[w113,w2,w3,w0,w1],[w2,w3,w128,w0,w1],[w2,w3,w0,w171,w1],[w220,w2,w3,w0,w1],[w31,w2,w50,w3,w0,w1],[w31,w2,w3,w0,w25,w1],[w38,w31,w2,w3,w0,w1],[w40,w31,w2,w3,w0,w1],[w3,w125,w0,w1],[w40,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 214) (nx := s14_x_4) (decHints s14_P 864 [4847029147677193728,217034472818426931,13477899302713966717,3694019504918825813,13164640886780603460,17015974087658311,1375799266610348036,3819988174060475153,2112854332004440916,3005521704663396627,3536358614038758417,1264686147512369968,3602085047271362957,2325762947794758404,1247570839676653357,12330029982385732413,2167101345208737746,12433331396249923591,23381196690034578,14989389490531930928,216177244904821076,78319696549842691,3978490745121080580,559578918617642595,4885045687909216288,2238296779246034243,14254034602100322839,17369470309645227224,14032190321489810833,17514677016180834077,1239353225480582800,15076959740529447923,5651771460806709559,1225846218117038354,4548709371357368175,1017762882705754107,15272007813196168977,13780999420183310912,3547445804800385277,3399851655164444977,2166850584391651632,1230611875505634111,356986211696456003,1270325301066477571,6142980419144848147,1400961136950584099,17299257526835031965,1239251099212333588,2661632830675682639,3577524075010257282,3924031384358220048,158454142840860737,10734416576220790545,4617081599630054449,3760233220746056467,3676427474584158689,4824564731433050432,3679776508858266131,5985586381172200209,6054251318497858017,1239988472603809871,8426536388594254851,1238825343864863055,14750997837336385,1031290169966276883,221014078680798212,2698484191228661828,3450021485389762322,17368271674876564503,16497038786594927109,6188313160039013909,2305916750483380527,4203756]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w2,w3,w0,w1,w221],[w2,w50,w0,w25,w1],[w2,w50,w3,w0,w1,w27],[w44,w2,w50,w3,w0,w1],[w89,w3,w0,w25,w1],[w55,w2,w3,w0,w25,w1],[w55,w3,w0,w25,w1],[w55,w3,w0,w1],[w40,w2,w0,w25,w1],[w2,w0,w25,w1,w5],[w13,w2,w0,w25,w1],[w2,w3,w16,w0,w25,w1],[w2,w3,w0,w25,w1,w27],[w18,w2,w3,w0,w25,w1],[w44,w2,w3,w0,w25,w1],[w2,w3,w0,w172,w25,w1],[w2,w3,w0,w1,w102],[w82,w2,w3,w0,w25,w1],[w82,w2,w3,w0,w1],[w2,w3,w0,w25,w1],[w2,w3,w0,w1,w29],[w2,w3,w0,w29],[w2,w3,w0,w101],[w38,w40,w2,w0,w1],[w38,w2,w0,w1,w5],[w38,w2,w3,w16,w0,w1],[w38,w2,w3,w0,w1,w27],[w18,w38,w2,w3,w0,w1],[w38,w44,w2,w3,w0,w1],[w40,w2,w359,w3,w0,w1],[w40,w2,w3,w0,w1,w103],[w2,w3,w0,w1,w103],[w93,w2,w3,w0,w1],[w40,w2,w3,w360,w0,w1],[w40,w2,w3,w0,w1,w27],[w44,w40,w2,w3,w0,w1],[w2,w3,w0,w173,w1],[w222,w2,w3,w0,w1],[w11,w2,w3,w0,w1,w5],[w2,w3,w16,w0,w5],[w2,w3,w0,w1,w5,w27],[w18,w2,w3,w0,w1,w5],[w18,w2,w3,w0,w5],[w2,w3,w46,w0,w1,w5],[w2,w3,w46,w0,w1],[w43,w2,w3,w0,w1,w5],[w43,w2,w3,w0,w1],[w2,w3,w0,w90,w1],[w2,w3,w12,w0,w1],[w2,w3,w0,w1,w5],[w13,w2,w3,w0,w1,w27],[w13,w18,w2,w3,w0,w1],[w71,w3,w0,w1],[w2,w3,w0,w224,w1],[w2,w174,w3,w0,w1],[w18,w8,w2,w3,w0],[w3,w0,w146,w1],[w2,w3,w0,w76,w1],[w2,w0,w76,w1],[w169,w2,w0,w1],[w18,w2,w3,w0,w1],[w2,w3,w16,w0,w27],[w2,w3,w0,w1,w27,w361],[w362,w2,w3,w0,w1,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 214) (nx := s14_x_4) (decHints s14_P 842 [2604581753039295251,3889279734922544640,171052099805906015,6195879591055258880,17587813587068303919,17615254603236041781,3779756038898844882,10805326852460398068,4270455039825585652,14267174157379417588,4629473781292072287,28347557973590084,4775028775520039231,139699575150879298,2309835911334354752,17383701387704826578,3743125459347513094,4599861532946341952,18329627403317683378,14124579221028467440,4905566867576078927,3396845500594696479,2324986680056260093,17527803458146812416,4611708090587481155,11457371840725386304,16146270005336421106,2606316593158760181,10661321040271106237,11495991787889743263,14407612972688956937,2391352007563276768,3409258040709603390,3124793355795432459,795969384546829312,2806146090050974831,3959912045800581106,2256311107729884162,13254669643281690402,4629527881506097394,17311576469154996004,4908959144356103383,3370186501290995987,3544806843432785396,221014902473637377,2315446155302003262,17302865100325732675,2250377926680014611,4669554352887727857,17305351094620128320,9557711553597240,13082713199361383547,3221392636280531188,3553679054340948544,6063255024630190389,367309452053077855,2319656467880497666,12864233271775609858,17901602338736402680,2234850357299023766,10351231136299164413,26492814597538857,12173879338907020805,15141139194269741125,4659249169175495772,6453448242315071168,2252679002383486925,2595203963317379651,3470990121085136702,2612125176401494321,3129945864035011314,2166761514586340053,1405391681047368162,2323949639032587539,4952540855020769792,424014514243906735,1240146164422276542,16308146482494587907,2678954660595081457,864602180268129967,692356971791]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w2,w168,w3,w0,w1,w27],[w2,w3,w0,w1,w27,w102],[w226,w2,w3,w0,w1,w27],[w81,w2,w3,w0,w1,w27],[w81,w2,w3,w0,w1],[w18,w2,w3,w0,w1,w27],[w18,w2,w3,w0,w27],[w18,w2,w363,w3,w0,w1],[w18,w2,w3,w126,w0,w1],[w2,w3,w126,w0,w1],[w18,w2,w223,w3,w0,w1],[w2,w3,w0,w1,w27],[w18,w44,w2,w3,w0],[w2,w3,w147,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 214) (nx := s14_x_4) (decHints s14_P 139 [10877592717192394996,11458343801169592139,307108150849958912,17866979009874362402,5419487070895716596,4322805028572245103,4697593296416191375,14123851572769477697,1374522516067124239,16785572349123641408,8571840982786613026,2452478424289354228,456443356560704]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ (s14_d_5_1 ++ s14_d_5_2))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 (LevelN_append s14_l_5_1 s14_l_5_2))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 142 = s14_d_5.length := by decide +kernel
def s14_d_6 : List (List Nat) := [[w2,w3,w21,w0,w1],[w15,w2,w3,w0,w1],[w2,w3,w0,w42,w1],[w62,w2,w3,w0,w1],[w2,w3,w0,w1,w37],[w31,w2,w3,w0,w1],[w2,w50,w3,w0,w1],[w2,w3,w0,w25,w1],[w38,w2,w3,w0,w1],[w40,w2,w3,w0,w1],[w2,w23,w3,w0,w1],[w2,w3,w0,w1,w5],[w13,w2,w3,w0,w1],[w8,w2,w3,w0,w1],[w2,w3,w16,w0,w1],[w2,w3,w0,w1,w27],[w18,w2,w3,w0,w1],[w44,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 142) (nx := s14_x_5) (decHints s14_P 792 [12972586923233317859,2023255394180422401,1237382766913442065,1230013845008513899,2382717637207593292,14409319292539699,17125900755424960604,3545198434693755693,16213307207815527731,1095282547635261682,1085668862538363122,3463580104455696661,1360967870970925363,1106976346785125171,8211593696846373366,1086266284468015843,11671147870414668280,13977800130488569874,3539330400190885650,12966163498470404369,15128491768133710097,1166535851925306911,18253617124841939952,3318343124337022333,17294385584537603871,12970418994972844192,17542962507096113217,5698444513698202372,45299939721879410,17299157441918749140,17451260489358115892,4032779681481785188,3671243143292923940,10732673883015999968,14752386085371796224,11886090973907328955,1104221175380455168,4111527067373560573,9211253494574676436,4418106013672935238,954641035903850767,3410355260147932480,2162012598995734359,16149387161609160511,4468134364152100851,13380282127462047234,12883536236072712396,85357357004231740,17392688593121592367,17592747631304060802,3593931848350233792,17293899482843320336,10160121584169189543,17294541245751594412,3615317312772956212,3396333290420302114,2163802746252108331,135913677336670276,3255871770621641732,9651796959188249500,3325235565247476274,3125252032775675680,16291193470846259026,8908932545960403698,12330617252877413050,12750207262430458786,17363680208671143247,17299447735081035250,3085000032264347427,1184224247974731566,1104295679914924821,13022950104630302462,2244441114664614077,10588627993493843388,14996743573578381871,158208806271336234,16943145095583117250,8214200750833527612,3409052252969824738,2375534]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 18 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 18) (nx := s14_x_6) (decHints s14_P 24 [3585723196048617907,15946186950380825613,736261528605]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 786453085251308266
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,128,512,2048]
def s15_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 772625206110382728
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,4,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (17361641481138401520,8,[0,1,3,4],false) := mkSlice (w := 4) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(67555025218437360,3,[0,4,1],false),(13889313184910721216,3,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(2459565876494606882,4,[3,2,4],false),(5787213827046133840,5,[1,3,4],false),(12297641735351828480,4,[1,2,3],false),(3472328296227680304,4,[0,4,3],false),(71776119077928960,3,[0,2,1],false),(264913582878960,4,[0,1,3],false),(3689292520605548544,4,[0,2,3],false),(3689348814741910323,5,[0,2,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(6148914691236517205,6,[2,1,3,4],false),(71777214294589695,4,[0,2,4,1],false),(12297829382473034410,5,[1,3,2,4],false),(14699973487531969536,3,[0,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(281470681808895,5,[0,1,3,2],false),(17361641481138401520,8,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(3,[(0,1,2)]),(4,[(2,0,1),(3,3,2)]),(3,[]),(4,[]),(5,[(1,0,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(5,[]),(4,[(1,1,2)]),(19,[]),(2,[]),(4,[(2,0,1)]),(9,[(0,0,2)]),(4,[(0,1,2),(1,3,0)]),(4,[(2,0,1),(1,3,2)]),(4,[(1,0,2)]),(12,[(0,2,3),(3,4,1)]),(4,[(1,0,2),(0,3,1)]),(6,[(0,0,2)]),(16,[(1,1,3),(0,4,0)]),(2,[(2,0,2)]),(4,[(0,1,2),(3,3,0)]),(12,[(1,1,2)]),(9,[(1,0,1)]),(6,[(2,0,1)]),(9,[(2,0,1)]),(3,[(2,1,2)]),(16,[(1,1,3)]),(5,[(1,0,1)]),(12,[(0,2,3)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(4,[(0,0,1)]),(12,[(3,1,2)]),(12,[(0,1,3)]),(4,[(2,0,2)]),(12,[(0,1,2),(1,1,2)]),(4,[(2,1,2)]),(4,[(1,0,1)]),(12,[(2,1,2)]),(12,[(3,2,3)]),(4,[(0,0,2)]),(12,[(2,1,2),(3,4,3)]),(12,[(0,1,3),(1,4,2)]),(4,[(0,0,2),(1,3,1)]),(4,[(1,0,2),(2,3,1)]),(12,[(3,1,3)]),(18,[(1,2,3)]),(4,[(0,0,1),(1,0,1)]),(12,[(0,1,3),(3,4,2)]),(4,[(0,0,2),(3,3,1)]),(5,[(2,0,2)]),(18,[(1,2,3),(1,4,0)]),(4,[(3,1,2),(2,1,2)]),(4,[(3,0,1)]),(12,[(1,2,3),(2,4,1)]),(9,[(3,0,2)]),(18,[(1,1,2),(1,1,3)]),(18,[(1,1,2),(1,2,3)]),(18,[(1,2,3),(3,4,1)]),(18,[(2,1,2),(1,0,1)]),(18,[(2,1,2),(3,0,2)]),(18,[(2,1,2),(3,1,2)]),(18,[(2,1,2),(1,1,3)]),(18,[(0,2,3),(2,1,2)]),(18,[(2,1,2),(2,2,3)]),(18,[(2,1,2),(3,4,3)]),(12,[(3,1,2),(1,4,3)]),(12,[(3,1,2),(3,4,3)]),(18,[(1,2,3),(3,1,2)]),(18,[(1,1,3)]),(18,[(0,2,3),(1,1,3)]),(18,[(1,1,3),(0,4,2)]),(18,[(1,1,3),(2,4,2)]),(16,[(2,2,3)]),(18,[(2,2,3),(2,4,1)]),(18,[(3,1,3),(1,4,2)]),(18,[(0,2,3),(1,2,3)]),(18,[(1,2,3),(1,4,1)]),(18,[(1,2,3),(2,4,1)]),(18,[(1,1,2)]),(18,[(3,1,2)]),(18,[(1,1,2),(3,0,1)]),(18,[(1,1,2),(1,0,1)]),(18,[(1,0,1),(2,4,2)]),(18,[(1,0,1),(0,4,2)]),(18,[(1,1,2),(2,4,0)]),(18,[(0,2,3),(1,0,1)]),(18,[(1,0,1),(3,2,3)]),(18,[(3,0,1),(3,4,2)]),(18,[(3,0,1),(1,4,2)]),(18,[(0,2,3),(3,0,1)]),(18,[(3,0,1),(3,2,3)]),(18,[(3,0,3),(3,4,2)]),(4,[(3,0,2)]),(18,[(1,0,2),(1,1,2)]),(18,[(1,0,2),(3,1,2)]),(18,[(1,0,2),(2,4,1)]),(18,[(1,0,2),(3,1,3)]),(18,[(1,0,2),(0,2,3)]),(18,[(1,0,2),(3,2,3)]),(18,[(3,0,3),(1,4,2)]),(18,[(3,0,2),(1,4,1)]),(18,[(1,1,2),(3,0,2)]),(18,[(3,0,2),(3,1,3)]),(18,[(3,0,2),(3,2,3)]),(18,[(1,1,2),(1,0,3)]),(18,[(1,0,3),(3,1,2)]),(18,[(1,0,3),(2,4,1)]),(18,[(1,0,3),(0,4,2)]),(18,[(1,0,3),(2,4,2)]),(18,[(3,0,3),(1,4,1)]),(18,[(1,1,2),(3,0,3)]),(18,[(3,0,3),(3,1,2)]),(18,[(0,1,2),(1,1,2)]),(18,[(0,2,3),(3,4,1)]),(18,[(0,1,3),(3,4,2)]),(18,[(1,1,2),(3,1,2)]),(18,[(3,2,3),(0,1,2)]),(18,[(1,1,2),(0,4,0)]),(18,[(0,2,3),(1,4,1)]),(18,[(1,1,2),(2,1,3)]),(18,[(0,2,3),(1,1,2)]),(18,[(0,1,3),(1,4,2)]),(18,[(1,1,2),(2,2,3)]),(18,[(1,1,2),(3,2,3)]),(18,[(1,1,2),(0,4,3)]),(18,[(1,1,2),(2,4,3)]),(18,[(3,2,3),(1,4,1)]),(18,[(2,1,2)]),(18,[(2,1,2),(1,4,3)]),(18,[(3,2,3),(2,1,2)]),(18,[(3,1,2),(1,4,0)]),(18,[(3,1,2),(1,4,3)]),(18,[(3,1,2),(3,4,3)]),(18,[(3,2,3),(3,1,2)]),(18,[(2,1,3),(1,4,2)]),(18,[(2,1,3),(3,4,2)]),(18,[(3,1,3),(3,4,2)]),(18,[(3,1,3),(2,2,3)]),(18,[(2,2,3),(1,4,1)]),(18,[(3,2,3),(2,2,3)]),(18,[(3,0,1)]),(18,[(1,0,1)]),(18,[(3,0,2)]),(18,[(1,0,2)]),(18,[(3,0,3)]),(18,[(1,0,3)]),(18,[(0,1,2)]),(18,[(0,1,3)]),(18,[(3,1,3)]),(18,[(2,1,3)]),(18,[(0,2,3)]),(18,[(3,2,3)]),(18,[(2,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,7,9,11,13,14,15,19,20,21,23,25,27],[1,2,4,5,6,8,10,12,16,17,18,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,128,512,2048,8192,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s16_QM : List Nat := [2,4,16,32,64,256,1024,4096,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 169 169 262143 13 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,68719738881]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,12,11,14,16,19,18,21,13,8,6,17,1,23,15,24],[10,9,20,0,7,41,36,26,52,25,3,43,22,94,95,51],[33,47,55,27,44,49,100,29,45,2,68,134,53,96,48,174],[46,61,136,4,173,169,188,206,84,178,30,205,54,98,104,133],[137,143,172,97,115,128,140,175,176,177,181,190,193,216,247,60],[76,80,99,103,107,108,130,166,167,170,171,179,180,183,189,260],[38,280,131,142,164,215,230,245,256,258,261,283,295,305,307,129],[157,158,159,162,168,186,28,197,198,199,209,217,220,221,231,240],[243,244,246,249,35,259,262,270,285,286,293,302,303,306,58,335],[355,374,425,141,156,160,163,182,191,192,194,212,218,219,223,227],[228,229,232,237,241,257,265,269,273,274,276,279,284,297,299,304],[308,324,332,357,411,530,531,615,85,637,117,126,135,185,187,195],[196,200,201,202,203,204,207,210,211,214,222,225,226,233,234,235],[236,238,242,248,263,266,268,271,272,275,277,281,282,287,288,292],[294,59,325,326,327,331,334,336,343,368,384,398,403,463,510,78],[618,623,91,120,127,138,146,184,31,208,213,224,32,239,250,251],[252,253,254,255,264,289,290,291,296,298,300]]
def s16_d_3 : List (List Nat) := [[w227,w9,w1,w5],[w228,w6,w9,w1],[w6,w94,w16,w4],[w6,w94,w9,w1],[w26,w6,w16,w9],[w115,w6,w16,w4],[w6,w16,w9,w51],[w115,w6,w9,w1],[w229,w6,w16,w4],[w175,w176,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 10 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w6,w41,w0,w19,w4],[w2,w230,w9,w5],[w39,w77,w2,w3,w9],[w39,w2,w3,w148,w9],[w231,w2,w3,w9,w1],[w6,w177,w0,w1,w4],[w104,w36,w0,w1,w4],[w178,w2,w16,w5,w4],[w178,w2,w9,w1,w5],[w93,w2,w36,w16,w4],[w2,w36,w16,w9,w5],[w18,w2,w36,w46,w4],[w2,w36,w46,w9,w1],[w2,w3,w232,w9,w1],[w233,w2,w3,w9,w1],[w2,w20,w32,w12,w1],[w149,w2,w20,w12,w1],[w2,w20,w12,w7,w4],[w234,w2,w3,w32,w1],[w14,w2,w12,w10,w4],[w2,w100,w9,w1,w10],[w364,w2,w3,w17,w1],[w365,w2,w3,w30,w1],[w2,w3,w235,w32,w1],[w236,w2,w3,w32,w1],[w40,w2,w16,w83,w4],[w2,w3,w16,w9,w83],[w237,w2,w3,w9,w1],[w2,w16,w9,w67],[w238,w6,w0,w1,w4],[w2,w3,w129,w9,w5],[w2,w3,w46,w9,w66],[w2,w174,w3,w9,w66],[w8,w2,w3,w129,w9],[w40,w179,w2,w5,w4],[w179,w2,w3,w9,w5],[w63,w2,w3,w46,w9],[w239,w2,w3,w9,w1],[w40,w78,w2,w16,w4],[w78,w2,w3,w16,w9],[w240,w2,w3,w9,w1],[w95,w2,w3,w16,w9],[w227,w0,w1,w5,w4],[w228,w6,w0,w1,w4],[w6,w241,w9,w1,w5],[w6,w94,w0,w1,w4],[w26,w6,w16,w0,w4],[w26,w6,w9,w0,w1],[w61,w26,w6,w0,w1],[w6,w23,w16,w9,w5],[w6,w23,w46,w9,w1],[w26,w11,w9,w0,w1],[w61,w26,w11,w0,w1],[w11,w23,w16,w9,w5],[w2,w94,w16,w5,w4],[w2,w94,w9,w1,w5],[w26,w2,w16,w9,w5],[w26,w2,w46,w9,w1],[w366,w26,w0,w1,w4],[w26,w2,w94,w9,w1],[w2,w180,w3,w9,w1],[w181,w6,w0,w5,w4],[w6,w242,w0,w1,w4],[w6,w16,w130,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 37 [18152914482292820875,2169481075089866893,18383660671534345642,2278150095073386352,17290891426239]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w6,w46,w130,w1,w4],[w6,w16,w0,w51,w4],[w18,w6,w0,w51,w4],[w115,w6,w0,w1,w4],[w6,w9,w0,w1,w51],[w34,w93,w6,w16,w4],[w34,w6,w16,w9,w5],[w34,w18,w6,w46,w4],[w34,w6,w46,w9,w1],[w229,w6,w0,w1,w4],[w6,w50,w9,w1,w19],[w40,w6,w16,w19,w4],[w131,w6,w3,w16,w4],[w6,w3,w16,w9,w19],[w131,w6,w3,w9,w1],[w6,w3,w16,w243,w4],[w56,w40,w6,w16,w4],[w56,w6,w3,w16,w9],[w11,w3,w244,w1,w19],[w11,w16,w130,w5,w4],[w34,w11,w16,w9,w5],[w131,w11,w3,w9,w1],[w77,w11,w3,w9,w1],[w11,w3,w148,w9,w1],[w367,w2,w17,w1,w4],[w2,w105,w9,w5],[w96,w2,w17,w1,w5],[w77,w2,w17,w1,w5],[w115,w2,w16,w5,w4],[w2,w16,w9,w51,w5],[w115,w2,w9,w1,w5],[w245,w2,w3,w30,w1],[w150,w2,w3,w9,w1],[w12,w151,w84,w1,w4],[w106,w12,w84,w1,w4],[w2,w32,w12,w1,w10],[w150,w2,w3,w32,w1],[w2,w3,w246,w32,w1],[w24,w132,w2,w3,w12],[w2,w247,w32,w12,w1],[w32,w12,w151,w84,w1],[w106,w3,w32,w368,w1],[w106,w32,w12,w84,w1],[w2,w133,w12,w84,w1],[w132,w2,w12,w84,w1],[w2,w32,w369,w84,w1],[w370,w3,w32,w12,w1],[w2,w32,w12,w248,w1],[w371,w3,w32,w12,w1],[w2,w372,w32,w12,w1],[w249,w132,w2,w3,w12],[w373,w2,w17,w1,w4],[w13,w96,w2,w17,w1],[w13,w77,w2,w17,w1],[w2,w12,w9,w1,w10],[w13,w2,w250,w9,w1],[w2,w0,w374,w1,w10],[w13,w2,w152,w9,w1],[w2,w375,w3,w17,w1],[w176,w2,w3,w105,w1],[w175,w52,w3,w17,w1],[w96,w134,w2,w3,w1],[w2,w3,w17,w1,w376],[w96,w153,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 31 [15058928644155772749,10061289773970030095,1102655249817738123,17103382318971343100,27629]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w53,w28,w2,w17,w1],[w96,w2,w17,w1,w10],[w28,w96,w2,w17,w1],[w132,w2,w3,w72,w1],[w245,w2,w3,w72,w1],[w53,w28,w2,w30,w1],[w85,w2,w30,w1,w10],[w28,w85,w2,w30,w1],[w85,w182,w2,w3,w1],[w2,w3,w30,w1,w377],[w85,w183,w2,w3,w1],[w85,w70,w2,w3,w1],[w2,w152,w3,w251,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 0 []) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := (s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 141 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w31,w3,w0,w7,w97,w4],[w2,w0,w7,w97,w10,w4],[w31,w3,w0,w1,w154,w4],[w31,w48,w0,w1,w10,w4],[w2,w36,w0,w1,w5,w4],[w2,w0,w1,w154,w10,w4],[w378,w2,w0,w1,w10,w4],[w2,w3,w41,w0,w19,w4],[w39,w2,w3,w0,w19,w4],[w6,w41,w0,w5,w4],[w6,w21,w0,w1,w19,w4],[w11,w41,w0,w5,w4],[w11,w20,w0,w1,w4],[w2,w230,w0,w5,w4],[w379,w2,w0,w5,w4],[w2,w41,w9,w0,w5,w4],[w2,w41,w9,w0,w5],[w61,w2,w41,w0,w5],[w2,w41,w0,w19,w5,w4],[w2,w41,w0,w5,w4],[w2,w135,w1,w5,w4],[w2,w20,w0,w1,w19,w4],[w107,w2,w0,w1,w5,w4],[w380,w2,w0,w1,w5,w4],[w13,w107,w2,w0,w1,w4],[w39,w2,w3,w47,w0,w4],[w2,w41,w0,w10,w4],[w24,w2,w3,w41,w9,w0],[w39,w2,w0,w7,w10,w4],[w39,w2,w0,w10,w4],[w28,w39,w2,w0,w7,w4],[w39,w2,w3,w133,w0,w4],[w39,w77,w2,w3,w0,w4],[w39,w2,w3,w9,w0,w7],[w39,w2,w3,w148,w0,w4],[w39,w24,w2,w3,w9,w0],[w107,w2,w0,w1,w10,w4],[w28,w107,w2,w0,w1,w4],[w231,w2,w3,w0,w1,w4],[w2,w3,w381,w0,w1,w4],[w107,w2,w3,w9,w0,w1],[w2,w3,w252,w9,w0,w1],[w2,w0,w1,w253,w10,w4],[w2,w3,w30,w382,w1,w4],[w2,w3,w383,w30,w1,w4],[w2,w177,w0,w1,w5,w4],[w2,w177,w0,w1,w4],[w184,w6,w0,w1,w5,w4],[w2,w36,w0,w1,w60,w4],[w384,w3,w0,w1,w4],[w15,w68,w20,w0,w1,w4],[w6,w68,w0,w1,w5,w4],[w11,w68,w0,w1,w5,w4],[w15,w185,w20,w0,w1,w4],[w15,w20,w0,w7,w1,w4],[w14,w36,w0,w1,w5,w4],[w15,w104,w0,w1,w4],[w14,w3,w0,w1,w116,w4],[w15,w14,w0,w1,w10,w4],[w31,w36,w0,w1,w5,w4],[w15,w104,w0,w1,w5,w4],[w6,w36,w0,w1,w5,w4],[w11,w36,w0,w1,w5,w4],[w11,w36,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 163 [1945584841811034400,1953296346241937848,4259871985210432256,2169392633650813755,12683178551378059115,12804219388516807649,7717915334977647032,12473716623077477915,4253679650831285000,1953155448047668763,1948917312431790955,1413312731514208031,13092464496405952981,15125626116193936818,3674940917850091524,869136516697221888,170488391470095]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w2,w385,w0,w1,w5,w4],[w178,w2,w0,w1,w5,w4],[w2,w36,w16,w0,w5,w4],[w18,w2,w36,w0,w5,w4],[w2,w36,w46,w0,w1,w4],[w93,w2,w36,w0,w1,w4],[w2,w36,w9,w0,w1,w5],[w61,w2,w36,w0,w1,w5],[w2,w36,w0,w1,w19,w4],[w64,w2,w36,w0,w1,w4],[w15,w6,w0,w1,w19,w4],[w64,w15,w6,w0,w1,w4],[w2,w0,w1,w116,w5,w4],[w386,w2,w0,w1,w5,w4],[w2,w0,w1,w116,w10,w4],[w2,w3,w232,w0,w1,w4],[w387,w2,w3,w0,w1,w4],[w2,w3,w9,w0,w1,w116],[w2,w144,w0,w1,w10,w4],[w2,w388,w0,w1,w10,w4],[w15,w2,w9,w0,w1,w10],[w233,w2,w3,w0,w1,w4],[w254,w2,w3,w9,w0,w1],[w2,w20,w12,w1,w4],[w2,w20,w0,w1,w73],[w2,w20,w0,w1,w54,w4],[w2,w20,w0,w1,w54],[w13,w2,w20,w0,w7,w4],[w71,w20,w0,w1,w4],[w136,w20,w0,w1,w4],[w2,w20,w17,w1,w4],[w2,w20,w0,w57,w4],[w86,w2,w20,w0,w4],[w186,w20,w0,w1,w4],[w2,w3,w255,w0,w1,w4],[w2,w135,w20,w1,w4],[w2,w20,w0,w1,w187],[w2,w20,w188,w0,w1],[w2,w20,w389,w1,w4],[w2,w20,w0,w390,w4],[w391,w2,w20,w0,w1,w4],[w2,w20,w30,w1,w4],[w2,w255,w20,w0,w1,w4],[w137,w2,w3,w12,w1,w4],[w392,w138,w3,w0,w1,w4],[w138,w393,w3,w0,w1,w4],[w26,w14,w2,w0,w5,w4],[w256,w2,w3,w0,w5,w4],[w14,w2,w3,w30,w5,w4],[w14,w2,w3,w0,w87,w4],[w35,w64,w14,w2,w3,w0],[w394,w2,w3,w0,w1,w4],[w2,w104,w3,w0,w7,w4],[w24,w2,w104,w3,w0,w4],[w234,w2,w3,w12,w1,w4],[w93,w14,w2,w3,w12,w4],[w14,w2,w3,w32,w12,w1],[w149,w14,w2,w3,w12,w1],[w14,w2,w3,w12,w7,w4],[w24,w14,w2,w3,w12,w4],[w13,w14,w2,w0,w10,w4],[w395,w2,w3,w17,w1,w4],[w189,w14,w2,w3,w17,w4],[w396,w2,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 193 [215852892628778255,17072318319848140780,14465590311495335439,17449122399027942184,2165861987940183842,12734560341615123435,2357272370307885824,10199821431852761266,3678907886681373247,801108057106423323,795780453652137995,9669758034690290152,4251406973194580912,1962191865428577819,579569200986071688,3317794685151034112,795847456483707755,11199215547830112256,4105484879930822443,845843573173620219,3417921579965]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w14,w2,w3,w72,w1,w4],[w397,w2,w0,w1,w10,w4],[w98,w14,w0,w1,w10,w4],[w2,w398,w0,w1,w4],[w399,w2,w3,w30,w1,w4],[w257,w14,w2,w3,w30,w4],[w92,w2,w0,w1,w19,w4],[w117,w2,w3,w0,w5,w4],[w2,w258,w3,w0,w7,w4],[w117,w8,w2,w3,w0,w4],[w117,w2,w0,w1,w10,w4],[w2,w100,w0,w1,w10,w4],[w2,w9,w0,w1,w37,w10],[w117,w28,w2,w0,w1,w4],[w2,w23,w0,w74,w5,w4],[w2,w3,w12,w1,w74,w4],[w2,w3,w0,w1,w400,w4],[w2,w3,w17,w1,w74],[w2,w3,w30,w1,w74],[w259,w2,w0,w1,w5,w4],[w22,w2,w3,w0,w87,w4],[w2,w3,w235,w12,w1,w4],[w22,w2,w3,w32,w12,w1],[w149,w22,w2,w3,w12,w1],[w22,w2,w3,w12,w7,w4],[w35,w22,w2,w3,w47,w0],[w2,w3,w401,w17,w1,w4],[w22,w2,w3,w105,w17,w4],[w2,w3,w129,w30,w1,w4],[w31,w2,w3,w72,w1,w4],[w2,w402,w0,w1,w10,w4],[w31,w139,w0,w1,w10,w4],[w2,w260,w0,w5,w4],[w2,w403,w0,w1,w5,w4],[w155,w2,w3,w12,w1,w4],[w26,w65,w2,w0,w1,w4],[w236,w2,w3,w12,w1,w4],[w65,w2,w3,w32,w12,w1],[w6,w3,w0,w1,w83,w4],[w40,w2,w0,w1,w83,w4],[w2,w3,w16,w0,w83,w4],[w18,w2,w3,w0,w83,w4],[w2,w3,w404,w0,w1,w4],[w237,w2,w3,w0,w1,w4],[w2,w3,w9,w0,w1,w83],[w2,w405,w3,w0,w1,w4],[w18,w2,w3,w190,w0,w4],[w2,w3,w190,w9,w0,w1],[w6,w0,w108,w1,w67,w4],[w98,w0,w108,w1,w67,w4],[w6,w0,w1,w67,w4],[w98,w0,w1,w67,w4],[w2,w16,w0,w67,w4],[w18,w2,w0,w67,w4],[w2,w9,w0,w1,w67],[w11,w3,w140,w1,w5,w4],[w2,w3,w47,w140,w1],[w11,w3,w0,w118,w5,w4],[w11,w3,w0,w1,w191,w4],[w238,w2,w0,w1,w5,w4],[w192,w6,w0,w1,w5,w4],[w2,w3,w129,w0,w5,w4],[w2,w3,w46,w0,w66,w4],[w2,w3,w9,w0,w66,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 143 [2021706368520552971,16192045050579955979,7350426244190615056,16568943609963547435,8990974221405251065,4259063329175485887,581519610127430072,1991874422897309178,13082755645456092984,9345453072494495414,12804775734071638016,14120669264607294385,11190911811869940507,16265945820843612955,18248364369177260834,16429050694791640275,22159]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w61,w2,w3,w0,w66,w5],[w2,w174,w3,w0,w66,w4],[w8,w2,w3,w129,w0,w4],[w8,w2,w3,w9,w0,w66],[w61,w8,w2,w3,w0,w66],[w179,w2,w3,w0,w5,w4],[w406,w2,w3,w0,w5,w4],[w63,w6,w3,w0,w5,w4],[w40,w63,w2,w0,w5,w4],[w63,w2,w3,w46,w0,w4],[w93,w63,w2,w3,w0,w4],[w63,w2,w3,w9,w0,w5],[w61,w63,w2,w3,w0,w5],[w6,w78,w3,w0,w1,w4],[w239,w2,w3,w0,w1,w4],[w407,w2,w3,w0,w1,w4],[w40,w78,w2,w0,w1,w4],[w78,w2,w3,w16,w0,w4],[w18,w78,w2,w3,w0,w4],[w78,w2,w3,w9,w0,w1],[w61,w78,w2,w3,w0,w1],[w95,w2,w0,w1,w5,w4],[w408,w2,w3,w0,w1,w4],[w240,w2,w3,w0,w1,w4],[w95,w2,w3,w16,w0,w4],[w18,w95,w2,w3,w0,w4],[w95,w2,w3,w9,w0,w1],[w61,w95,w2,w3,w0,w1],[w26,w6,w3,w0,w4],[w26,w6,w2,w0,w1,w4],[w6,w241,w0,w1,w5,w4],[w26,w6,w0,w1,w4],[w6,w23,w16,w0,w5,w4],[w6,w23,w46,w0,w1,w4],[w6,w23,w9,w0,w1,w5],[w61,w6,w23,w0,w1,w5],[w6,w23,w0,w7,w5,w4],[w6,w23,w0,w1,w19,w4],[w26,w11,w0,w1,w4],[w11,w23,w16,w0,w5,w4],[w11,w23,w9,w0,w1,w5],[w61,w11,w23,w0,w1,w5],[w11,w23,w0,w7,w5,w4],[w2,w94,w0,w1,w5,w4],[w26,w2,w16,w0,w5,w4],[w26,w2,w46,w0,w1,w4],[w26,w2,w9,w0,w1,w5],[w61,w26,w2,w0,w1,w5],[w26,w2,w0,w7,w5,w4],[w26,w2,w0,w1,w19,w4],[w26,w409,w2,w0,w1,w4],[w26,w2,w94,w0,w1,w4],[w26,w2,w410,w0,w1,w4],[w26,w70,w2,w0,w1,w4],[w26,w2,w9,w0,w1,w4],[w26,w2,w9,w0,w1],[w61,w26,w2,w0,w1],[w24,w2,w23,w9,w0,w5],[w2,w180,w3,w0,w1,w4],[w2,w3,w261,w9,w0,w1],[w11,w119,w3,w0,w1,w4],[w56,w119,w2,w3,w0,w1],[w411,w3,w0,w1,w4],[w6,w3,w0,w1,w262,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 126 [11022717837718288629,13443033848459037327,12362279604277280692,12592059943905655695,1953375862007594815,13764968101745204096,2246068053379581151,799092865371931890,1653419180163017483,193849065614930543,5763473860818048240,3959201667111450865,17410645654576230607,17949642355903700748,2697452698728550148,7751425829795092217,1953230213067269874]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w8,w11,w6,w0,w1,w4],[w6,w156,w3,w0,w1,w4],[w6,w71,w0,w1,w5,w4],[w263,w2,w0,w1,w5,w4],[w136,w6,w0,w1,w5,w4],[w6,w2,w17,w1,w5,w4],[w6,w2,w0,w57,w5,w4],[w264,w2,w0,w1,w5,w4],[w6,w193,w0,w1,w5,w4],[w6,w2,w0,w1,w51,w4],[w157,w2,w3,w0,w1,w4],[w6,w2,w3,w158,w1,w4],[w6,w20,w0,w1,w19,w4],[w56,w6,w20,w0,w1,w4],[w6,w3,w0,w1,w19,w265],[w119,w6,w3,w0,w1,w19],[w56,w119,w6,w3,w0,w1],[w6,w3,w12,w5,w4],[w8,w6,w0,w1,w19,w4],[w6,w3,w47,w0,w1,w4],[w8,w6,w52,w0,w1,w4],[w194,w6,w3,w0,w1,w4],[w263,w6,w0,w1,w5,w4],[w6,w17,w1,w5,w4],[w6,w0,w57,w5,w4],[w6,w0,w1,w10,w4],[w6,w3,w0,w1,w51,w4],[w6,w264,w0,w1,w5,w4],[w6,w130,w0,w1,w5,w4],[w6,w0,w75,w1,w5,w4],[w6,w0,w1,w51,w5,w4],[w6,w0,w1,w51,w4],[w34,w6,w16,w0,w5,w4],[w34,w18,w6,w0,w5,w4],[w34,w6,w46,w0,w1,w4],[w34,w93,w6,w0,w1,w4],[w34,w6,w9,w0,w1,w5],[w6,w3,w12,w1,w4],[w6,w3,w0,w1,w73],[w6,w3,w0,w1,w54],[w28,w6,w0,w1,w5,w4],[w6,w3,w0,w1,w87,w4],[w11,w3,w0,w1,w19,w4],[w6,w50,w0,w1,w19,w4],[w40,w6,w0,w1,w19,w4],[w6,w0,w1,w19,w10,w4],[w6,w3,w16,w0,w19,w4],[w18,w6,w3,w0,w19,w4],[w6,w3,w266,w0,w1,w4],[w131,w6,w3,w0,w1,w4],[w6,w3,w9,w0,w1,w19],[w61,w6,w3,w0,w1,w19],[w157,w6,w3,w0,w1,w4],[w157,w3,w0,w1,w4],[w99,w6,w0,w1,w4],[w6,w3,w158,w1,w4],[w86,w6,w3,w0,w4],[w6,w3,w0,w1,w19,w4],[w6,w3,w243,w0,w1,w4],[w56,w40,w6,w0,w1,w4],[w56,w6,w3,w16,w0,w4],[w56,w18,w6,w3,w0,w4],[w56,w6,w3,w9,w0,w1],[w6,w412,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 222 [12893816426291279619,16148563207156621328,2085939241005285809,1984310686555818955,14414627679694338062,12804217586322094213,1953296570212965504,3024007947969818760,17532313185070465116,7634621126601633625,17482750502382465743,7634200462542597956,2161931708284825436,14928283778080047115,12966056844244860081,2161924344827821867,14667427446017667083,14289786717480160128,9807561240000292085,8429079704247452410,3110609772692484895,3106106239954421915,1953202260535785515,9347704997130473003,9582737103074630427,14973284848847784442,899]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w69,w6,w3,w0,w1,w4],[w6,w3,w17,w1,w4],[w6,w3,w0,w57,w4],[w6,w3,w0,w75,w1,w4],[w6,w0,w7,w1,w10,w4],[w28,w6,w0,w7,w1,w4],[w28,w6,w0,w1,w4],[w6,w195,w0,w1,w4],[w6,w3,w30,w1,w4],[w413,w2,w3,w0,w1,w4],[w11,w3,w0,w1,w267,w4],[w414,w2,w0,w1,w5,w4],[w120,w2,w0,w1,w51,w4],[w11,w135,w1,w5,w4],[w11,w0,w1,w5,w187],[w11,w3,w244,w1,w5,w4],[w11,w3,w0,w1,w19,w268],[w11,w156,w3,w0,w1,w19],[w11,w3,w47,w0,w1,w4],[w11,w17,w1,w5,w4],[w11,w0,w57,w5,w4],[w11,w0,w1,w10,w4],[w11,w130,w0,w1,w5,w4],[w11,w0,w75,w1,w5,w4],[w11,w0,w1,w51,w5,w4],[w34,w11,w16,w0,w5,w4],[w34,w18,w11,w0,w5,w4],[w34,w11,w9,w0,w1,w5],[w11,w3,w0,w1,w87,w4],[w11,w0,w1,w19,w10,w4],[w11,w3,w266,w0,w1,w4],[w131,w11,w3,w0,w1,w4],[w11,w3,w9,w0,w1,w19],[w61,w11,w3,w0,w1,w19],[w11,w157,w3,w0,w1,w4],[w11,w0,w7,w1,w10,w4],[w28,w11,w0,w7,w1,w4],[w11,w3,w133,w0,w1,w4],[w77,w11,w3,w0,w1,w4],[w11,w3,w9,w0,w7,w1],[w11,w3,w148,w0,w1,w4],[w24,w11,w3,w9,w0,w1],[w8,w2,w12,w5,w4],[w2,w3,w17,w1,w19],[w415,w2,w0,w1,w5,w4],[w134,w2,w17,w1,w5,w4],[w2,w105,w17,w5,w4],[w189,w2,w17,w5,w4],[w2,w17,w7,w1,w5],[w2,w17,w1,w19,w5],[w77,w2,w0,w1,w5,w33],[w2,w17,w0,w7,w1,w5],[w70,w2,w0,w57,w5,w4],[w2,w105,w0,w5,w4],[w416,w2,w0,w5,w4],[w2,w9,w0,w57,w5],[w417,w2,w0,w1,w19,w5],[w181,w2,w0,w5,w4],[w2,w16,w0,w51,w5,w4],[w18,w2,w0,w51,w5,w4],[w2,w242,w0,w1,w5,w4],[w115,w2,w0,w1,w5,w4],[w2,w9,w0,w1,w51,w5],[w2,w3,w418,w30,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 265 [1984059389568465336,12734070581046741790,10732095332413217676,792646501168116192,804961031640232399,3155646935382870939,8474487417416651,8417117524761385856,1016548741208556751,2169479071035078667,13100727284328937483,7852501407324134409,9004015619015844063,9564379089200263608,14937308682680857776,10380004716600030392,7329090081232396569,7740463968755496370,7740310531395492635,12732205828508683803,13164221691740598929,9575228314700132528,12983714096593625528,12804775742821581558,16354454679783060401,11190911957898828571,16266491178610989851,13308333642887705121,3815850384013867512,18108841033368532383,9853849]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w2,w3,w30,w1,w19],[w419,w2,w3,w0,w1],[w40,w2,w0,w1,w87,w4],[w2,w3,w420,w0,w1,w4],[w150,w2,w3,w0,w1,w4],[w2,w3,w9,w0,w1,w87],[w2,w3,w158,w1,w19],[w269,w2,w3,w0,w1,w19],[w269,w2,w3,w0,w1],[w26,w2,w12,w1,w4],[w421,w2,w3,w12,w1,w4],[w422,w3,w12,w1,w4],[w2,w3,w12,w1,w423,w4],[w3,w32,w12,w151,w1,w4],[w106,w3,w32,w12,w1,w4],[w106,w3,w12,w1,w4],[w2,w32,w12,w84,w1,w4],[w2,w3,w32,w12,w7,w1],[w24,w2,w3,w32,w12,w1],[w424,w2,w3,w32,w12,w1],[w3,w32,w12,w151,w1],[w106,w2,w3,w32,w12,w1],[w106,w3,w32,w12,w1],[w2,w32,w12,w84,w1],[w2,w3,w133,w32,w12,w1],[w2,w3,w32,w12,w1,w425],[w249,w2,w3,w32,w12,w1],[w132,w2,w3,w32,w12,w1],[w2,w12,w7,w1,w10,w4],[w2,w12,w1,w10,w4],[w150,w2,w3,w12,w1,w4],[w2,w3,w246,w12,w1,w4],[w26,w2,w0,w1,w73],[w26,w2,w0,w1,w54],[w26,w2,w90,w1,w4],[w26,w79,w2,w0,w1,w4],[w13,w134,w2,w17,w1,w4],[w13,w153,w2,w17,w1,w4],[w13,w2,w17,w7,w1],[w13,w77,w2,w0,w1,w33],[w13,w2,w17,w0,w7,w1],[w2,w12,w0,w1,w10,w4],[w13,w2,w250,w0,w1,w4],[w13,w2,w9,w0,w1,w10],[w13,w2,w152,w0,w1,w4],[w13,w2,w80,w9,w0,w1],[w426,w3,w0,w1,w4],[w427,w2,w3,w0,w1,w4],[w270,w2,w3,w0,w1,w141],[w79,w2,w3,w196,w1,w4],[w2,w3,w428,w0,w1],[w2,w3,w47,w196,w1],[w2,w3,w47,w17,w1],[w2,w180,w3,w30,w1,w4],[w69,w2,w3,w17,w1],[w176,w2,w3,w17,w1],[w2,w52,w3,w105,w17,w1],[w2,w247,w17,w1,w4],[w134,w2,w3,w17,w7,w1],[w153,w2,w3,w17,w7,w1],[w429,w3,w17,w1,w4],[w175,w3,w17,w1,w4],[w2,w17,w248,w1,w4],[w2,w430,w17,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 271 [5934437430268899931,12865499446803918694,3141561023191212465,16135001768486620955,2368703167041832224,2160213923866996407,11080818379975238064,1295306014937709647,2368702148884020591,18157206769325789944,13055911123767720745,3418810413839744959,10591233358035269045,6599481957627686809,14339302429395779513,18180779841764954715,13624051895480848899,14193594474158595851,2965928165955998105,17775908599259425570,17778731726087588820,12462497399823082980,13533243160073532853,7378859443707339745,13166714100066865003,17983365578537670240,7731262988874095434,6560437455252992184,13092315251812511922,6564941511576313087,14321252662850120459,6594880783787288252,795762862765279243]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w53,w2,w3,w17,w7,w1],[w2,w17,w7,w1,w10],[w28,w2,w17,w7,w1],[w28,w2,w17,w1],[w96,w2,w3,w17,w7,w1],[w96,w2,w3,w17,w1],[w53,w28,w2,w0,w1,w33],[w53,w197,w2,w3,w0,w1],[w197,w2,w0,w1,w10],[w77,w86,w2,w3,w0,w1],[w431,w2,w3,w72,w1,w4],[w2,w3,w72,w432,w1,w4],[w433,w2,w3,w72,w1,w4],[w434,w2,w3,w72,w1,w4],[w2,w3,w32,w72,w1],[w2,w3,w72,w7,w1],[w139,w0,w1,w121,w10,w4],[w28,w2,w271,w0,w1,w4],[w53,w98,w0,w1,w10,w4],[w53,w28,w272,w0,w1,w4],[w53,w28,w2,w0,w1,w58],[w53,w2,w3,w30,w7,w1],[w53,w88,w2,w3,w0,w1],[w2,w30,w7,w1,w10],[w88,w2,w0,w1,w10],[w435,w2,w0,w1,w10,w4],[w98,w2,w9,w0,w1,w10],[w28,w2,w30,w7,w1],[w28,w88,w2,w0,w1],[w99,w2,w3,w133,w0,w1],[w77,w99,w2,w3,w0,w1],[w182,w2,w3,w30,w7,w1],[w183,w2,w3,w30,w7,w1],[w85,w2,w3,w30,w7,w1],[w85,w2,w3,w30,w1],[w436,w88,w2,w3,w0,w1],[w85,w88,w2,w3,w0,w1],[w85,w2,w3,w0,w1],[w2,w3,w437,w0,w1],[w88,w70,w2,w3,w0,w1],[w2,w438,w30,w1,w4],[w2,w3,w80,w251,w0,w1],[w35,w2,w152,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 141) (nx := s16_x_4) (decHints s16_P 145 [2453214825857528447,6582899259550600027,7718883469835188217,14946051932033846027,12638889853234919422,9181550827801664757,18089589760705541554,6583131649169107803,14941569352629746683,3252125988446124447,12817831634420041202,6871185874071696821,2356989755608528304,17527828493285428059,4549750944605437717,6581999545523484851,13884797209782475659,17668148051683970545,21277]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3)) ++ ((s16_d_5_4 ++ s16_d_5_5) ++ (s16_d_5_6 ++ s16_d_5_7)))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3)) (LevelN_append (LevelN_append s16_l_5_4 s16_l_5_5) (LevelN_append s16_l_5_6 s16_l_5_7)))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 491 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w31,w3,w0,w1,w97,w4],[w2,w3,w0,w7,w1,w97,w4],[w2,w3,w0,w7,w97,w4],[w24,w2,w3,w0,w97,w4],[w2,w3,w0,w1,w439,w97,w4],[w159,w2,w3,w0,w1,w5,w4],[w159,w2,w3,w0,w7,w4],[w24,w159,w2,w3,w0,w4],[w440,w3,w0,w1,w4],[w48,w3,w41,w0,w1,w4],[w31,w48,w3,w0,w7,w1,w4],[w24,w31,w48,w3,w0,w1,w4],[w198,w2,w3,w0,w1,w5,w4],[w198,w2,w3,w0,w1,w4],[w8,w48,w2,w0,w1,w5,w4],[w8,w2,w36,w3,w0,w1,w4],[w2,w36,w3,w0,w1,w4],[w2,w3,w0,w7,w1,w154,w4],[w2,w3,w0,w1,w154,w4],[w48,w2,w0,w7,w1,w10,w4],[w48,w2,w0,w1,w10,w4],[w24,w48,w2,w3,w0,w7,w1],[w441,w2,w3,w0,w1,w4],[w24,w48,w160,w3,w0,w1,w4],[w15,w21,w0,w1,w5,w4],[w15,w3,w41,w0,w1,w4],[w2,w3,w41,w0,w5,w4],[w39,w2,w3,w0,w5,w4],[w2,w3,w199,w0,w1,w5,w4],[w2,w3,w21,w0,w1,w19,w4],[w6,w21,w0,w1,w5,w4],[w11,w21,w0,w1,w5,w4],[w2,w41,w21,w0,w5,w4],[w2,w41,w0,w1,w5,w4],[w2,w41,w0,w5,w4],[w39,w2,w21,w0,w5,w4],[w122,w2,w0,w1,w5,w4],[w2,w20,w0,w1,w5,w4],[w2,w21,w0,w7,w1,w5,w4],[w2,w21,w0,w1,w19,w5,w4],[w13,w2,w41,w0,w1,w4],[w13,w2,w21,w0,w7,w1,w4],[w2,w3,w47,w21,w0,w1,w4],[w8,w2,w3,w41,w0,w4],[w39,w8,w2,w3,w0,w4],[w8,w2,w3,w199,w0,w1,w4],[w2,w41,w20,w0,w1,w4],[w2,w3,w41,w0,w7,w4],[w24,w2,w3,w41,w0,w4],[w39,w2,w3,w0,w1,w442,w4],[w39,w2,w3,w0,w7,w1,w4],[w39,w2,w3,w0,w7,w4],[w39,w24,w2,w3,w0,w4],[w2,w3,w135,w1,w4],[w2,w3,w188,w0,w1],[w2,w3,w0,w1,w443,w4],[w2,w3,w444,w0,w1,w4],[w2,w21,w0,w7,w1,w10,w4],[w2,w21,w0,w1,w10,w4],[w28,w2,w21,w0,w7,w1,w4],[w107,w2,w3,w0,w7,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1055 [12480352683171685091,14223126428178492715,2170481869333476128,7071410224268845586,4450314077682217654,12838402582177854310,3607577666614144448,7161586538241140267,12835843539749004835,13912518796480395443,16869977176364267197,8586088904353537537,818885474899592258,1129628484114303837,9300139079983897607,10932410240891895875,10453060418265232451,4071708369754365214,15206053470626071404,6067273917701230873,15125657183034348902,17433647515795862820,14205572399675622211,3834311685824956345,1543393138971039059,17454580732032037506,16772609044338845120,6067548519381953312,3834361446036921413,1158185232490486867,1233581898861644552,49592581625230084,308564776171385920,578721382704185364,1088493978757738936,8868785151141773709,13266206475346528256,8319582566317355441,13495815141640435799,4051144891919609864,7630064727738499,792663770988052527,13380195527870644527,122072226343027169,7712889902800241072,12731688257058877872,800298376775119792,809252906083257147,3521535293012357179,12712265029786275538,614675236242931,13770749935349336891,4103265517053880572,4980494811498168,122082830615425152,252409640286886702,9223620198731352754,9349208394683660304,9947918460254933944,17331742534443053498,6846473101349960661,852218269416817150,12948447066030342416,12762930523525396656,4900584207961244755,13266339272314310792,1153169666476609542,17723946572305248689,793481633011538715,12947849730300436491,809241370790245296,12949053765989403531,7368090766676016003,4285378127396759366,825204026847560775,6230043333753876663,8586957901217071287,8711084554577265766,5128325158296522507,17489874574956250726,17573290145358490520,6765566040504328242,16479204622588043294,16478688697524696129,7301817461235824560,5404320657796449110,5425525169035377531,14119828272507606197,9825547185767522837,3835048113547284283,6345601679121274936,69634675198090448,3021]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w107,w2,w3,w0,w1,w4],[w2,w3,w252,w0,w1,w4],[w2,w3,w0,w7,w1,w200,w4],[w35,w2,w3,w0,w1,w200,w4],[w2,w3,w0,w1,w445,w4],[w446,w2,w3,w0,w1,w4],[w49,w2,w3,w0,w1,w19,w4],[w49,w2,w3,w47,w0,w1,w4],[w49,w2,w3,w17,w1,w4],[w2,w3,w0,w7,w1,w253,w4],[w49,w2,w0,w7,w1,w10,w4],[w49,w2,w0,w1,w10,w4],[w28,w49,w2,w0,w7,w1,w4],[w49,w99,w2,w0,w1,w4],[w49,w2,w3,w30,w1,w4],[w184,w2,w0,w1,w5,w4],[w2,w68,w3,w0,w1,w60,w4],[w15,w14,w3,w0,w1,w60,w4],[w15,w2,w0,w1,w60,w5,w4],[w14,w3,w0,w1,w60,w4],[w31,w3,w0,w1,w60,w4],[w11,w3,w0,w1,w60,w4],[w2,w3,w0,w7,w1,w60,w4],[w2,w3,w0,w1,w447,w60,w4],[w2,w3,w448,w1,w4],[w2,w3,w0,w1,w449],[w273,w14,w3,w0,w1,w4],[w15,w14,w68,w3,w0,w1,w4],[w15,w2,w68,w0,w1,w5,w4],[w2,w68,w3,w0,w1,w5,w4],[w2,w68,w0,w1,w5,w4],[w109,w2,w68,w0,w1,w4],[w13,w2,w68,w0,w1,w4],[w2,w450,w3,w1,w4],[w2,w3,w0,w1,w274,w4],[w2,w3,w0,w274,w4],[w2,w275,w3,w0,w1,w4],[w2,w275,w3,w0,w4],[w15,w3,w451,w0,w1,w4],[w15,w3,w20,w0,w1,w4],[w15,w20,w0,w1,w4],[w15,w14,w3,w0,w1,w5,w4],[w15,w14,w0,w1,w5,w4],[w13,w15,w14,w0,w1,w4],[w8,w15,w14,w3,w0,w1,w4],[w15,w14,w3,w0,w7,w1,w4],[w24,w15,w14,w3,w0,w1,w4],[w15,w31,w0,w1,w5,w4],[w2,w36,w3,w0,w1,w5,w4],[w15,w6,w3,w0,w1,w5,w4],[w8,w15,w2,w0,w1,w5,w4],[w15,w2,w36,w0,w1,w5,w4],[w15,w2,w36,w0,w1,w4],[w2,w36,w0,w1,w5,w4],[w15,w6,w0,w1,w5,w4],[w15,w11,w0,w1,w5,w4],[w15,w2,w0,w7,w1,w5,w4],[w24,w15,w2,w0,w1,w5,w4],[w15,w2,w0,w1,w19,w5,w4],[w64,w15,w2,w0,w1,w5,w4],[w8,w198,w2,w3,w0,w1,w4],[w2,w3,w0,w7,w1,w116,w4],[w2,w3,w0,w1,w116,w4],[w15,w2,w0,w7,w1,w10,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 879 [13326502948135318595,8459543801977863035,13222356349358167543,795783846812676272,6225459455412894571,7365127862204726415,6581929180976754784,13114591405503033829,13043381325052491701,3474618386298394037,13266339744817058389,8619809999682997120,17801446984911063079,9376869965645435096,9819319986581887835,1982067915450635348,13196785389392648219,8121990312207279746,863548394139514738,12859873113840233259,17382514743663358400,2202297532479582184,4916544589242507793,22301479088177332,13031071219953851,13003938160121207603,4950778909150882626,4926457772095318830,8363386090019665127,16680853212305315687,5412853844958895681,3117687491828466405,4805539490615528260,7782425837847659119,5700995351654460435,4261023042219222257,1241607773772385931,10511983836194145027,1418934749169263134,16015338082439601665,6779407407671194081,16480326090437312997,7126177075768375218,12818685224504124502,13020435586518036052,5412787331390551991,5412796667744531742,16380913343337194782,16880618071604808353,5190407401029389873,7998586583843544740,17296086595240237826,11172083747632298232,934145837826075659,11465323731279000288,16941979604140883968,11459615151419738894,14630924910989635393,11486132585695751687,14450285045122920128,3489168788116674566,1860269291124537452,486445299545474297,8002043319816415539,17482823065850131189,17698946364875029305,10876496905365790598,13929389546173663135,17127190187598459638,11192834915730906016,17304220564667649947,14103879508746006324,11199082019521409262,12758586881304080908,13476827636331802394,3600629036865255922,4846842553696667474,9940890592405040175,8386941917622456187,96463604489217623]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w15,w2,w0,w1,w10,w4],[w24,w15,w2,w3,w0,w7,w1],[w254,w2,w3,w0,w1,w4],[w24,w15,w276,w3,w0,w1,w4],[w2,w23,w20,w0,w1,w4],[w13,w2,w20,w0,w1,w4],[w8,w2,w20,w0,w1,w4],[w2,w52,w20,w0,w1,w4],[w2,w20,w0,w1,w4,w33],[w34,w2,w20,w0,w1,w4],[w45,w2,w20,w0,w1,w4],[w2,w3,w185,w20,w0,w1,w4],[w277,w2,w3,w20,w0,w1,w4],[w2,w3,w20,w0,w7,w1,w4],[w35,w2,w3,w20,w0,w1,w4],[w122,w2,w20,w0,w1,w4],[w2,w185,w20,w0,w1,w4],[w2,w20,w0,w1,w4,w452],[w277,w2,w20,w0,w1,w4],[w453,w2,w20,w0,w1,w4],[w2,w20,w0,w7,w1,w4],[w2,w20,w0,w1,w4,w58],[w35,w2,w20,w0,w1,w4],[w24,w2,w20,w0,w1,w4],[w109,w2,w0,w1,w5,w4],[w8,w109,w2,w0,w1,w4],[w109,w2,w0,w7,w1,w4],[w24,w109,w2,w0,w1,w4],[w2,w3,w454,w0,w1,w4],[w137,w2,w3,w0,w1,w5,w4],[w13,w137,w2,w3,w0,w1,w4],[w35,w137,w2,w3,w0,w1],[w138,w3,w0,w1,w37,w4],[w138,w3,w0,w1,w4],[w14,w201,w3,w0,w1,w4],[w14,w3,w202,w0,w1,w4],[w14,w2,w23,w0,w5,w4],[w11,w14,w3,w0,w1,w5,w4],[w11,w14,w3,w0,w1,w4],[w14,w2,w3,w0,w5,w4,w58],[w35,w14,w2,w3,w0,w5,w4],[w14,w2,w3,w0,w1,w19,w4],[w64,w14,w2,w3,w0,w1,w4],[w2,w104,w3,w0,w1,w4],[w14,w2,w3,w12,w1,w4],[w14,w2,w3,w0,w1,w73],[w14,w2,w3,w0,w1,w54,w4],[w14,w2,w3,w0,w1,w54],[w13,w14,w2,w3,w0,w7,w4],[w13,w24,w14,w2,w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1095 [2572130589904056962,14930447918726010319,3842472370340827430,7373630943828359119,4996593615062902453,52530314773988099,13308334471950371592,12249855870521881528,12030997003194329866,12682155292385750784,16999694322957680830,9455324112339645487,7746193260279443720,220143372275189432,794826649592937731,592366183465354160,9463004377329760259,12153150097020007811,17873529753910840075,12441761113258000566,13065242327050289328,4038214873517836998,9275193851729315939,801107918962819131,6370485721888689931,3961030825892709168,5814345233890050060,2158919704953386016,3386801525216811952,12734475162445940751,10110417339552280579,17568595132875518688,809377629716835320,12819435228024570800,3120854011381055664,12438804601684650882,637813754721708200,15470709387273107467,9816440584717117107,12424142230688799660,9271205753535556524,9491348316737800243,13884793234174175293,13275269249380857584,811478820704418483,4255491786261805835,795794885549165326,13886488845778354947,837875031734339249,3725515795899790266,10063922193261376256,4254507034605194811,9236886594072022667,12948043227551805624,13886482079739338931,1806232294385759933,268861384210594577,16289970281149693955,16289971378621453235,2455054105959829889,2461422305267429426,14051284859825021499,2572360383052823213,13093460244286366498,6580715838574540727,8460982791952236725,3850871628812146289,16385884715054619507,12702199559441368067,17834148001445707952,505441281957847325,792830035407399435,15037522113683725888,5425504603858476213,267036959623036996,12947858496535908411,9153759766086884870,4746938848771770032,17361582190486631211,5404353037515141600,192446259689246,225214083253084591,4550944700877197907,12684936870480780592,13238259310035934530,12948107337114259774,1165276705210690310,12653403086334914795,1058346973057167362,14964603598732788400,8000276413249735931,7422130070462992394,4569746277007482998,6139024092943594491,3521551212292031778,11061700438759460616,12682895077637685389,12667778368143165116,5725974325677535089,54504409854]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w14,w71,w3,w0,w1,w4],[w2,w3,w455,w0,w1,w4],[w14,w2,w3,w0,w1,w110,w4],[w14,w2,w3,w0,w110,w4],[w69,w14,w2,w3,w0,w4],[w456,w2,w3,w0,w1,w4],[w136,w14,w3,w0,w1,w4],[w14,w2,w3,w17,w1,w4],[w14,w2,w3,w0,w57,w4],[w86,w14,w2,w3,w0,w4],[w457,w2,w3,w0,w1,w4],[w14,w186,w3,w0,w1,w4],[w14,w2,w3,w0,w1,w161,w4],[w45,w14,w2,w3,w0,w7,w1],[w35,w45,w14,w2,w3,w0,w1],[w14,w3,w0,w1,w121,w4],[w14,w2,w3,w0,w1,w10,w4],[w14,w2,w0,w1,w10,w4],[w28,w14,w2,w0,w1,w4],[w256,w2,w3,w0,w1,w4],[w99,w14,w2,w3,w0,w1,w4],[w14,w2,w3,w30,w1,w4],[w14,w278,w3,w0,w1,w4],[w14,w2,w3,w203,w0,w1,w4],[w35,w24,w14,w2,w3,w0],[w2,w201,w0,w1,w5,w4],[w92,w2,w0,w1,w5,w4],[w2,w3,w0,w7,w37,w5,w4],[w2,w3,w0,w1,w204,w5,w4],[w2,w3,w0,w1,w37,w19,w4],[w2,w258,w3,w0,w1,w4],[w2,w3,w47,w0,w1,w37,w4],[w8,w2,w3,w0,w7,w37,w4],[w8,w2,w3,w0,w1,w204,w4],[w92,w45,w2,w0,w1,w4],[w92,w2,w3,w0,w7,w1,w4],[w2,w0,w7,w1,w37,w10,w4],[w2,w0,w1,w37,w10,w4],[w28,w2,w0,w7,w1,w37,w4],[w117,w2,w3,w0,w7,w1,w4],[w117,w2,w3,w0,w1,w4],[w2,w91,w0,w1,w5,w4],[w13,w2,w91,w0,w1,w4],[w2,w3,w458,w91,w0,w1,w4],[w459,w2,w3,w91,w0,w1,w4],[w2,w3,w91,w0,w7,w1,w4],[w35,w2,w3,w91,w0,w1,w4],[w2,w279,w0,w1,w5,w4],[w2,w23,w3,w0,w1,w74,w4],[w2,w3,w0,w1,w74,w5,w4],[w13,w2,w3,w0,w1,w74,w4],[w8,w2,w3,w0,w1,w74,w4],[w2,w3,w0,w1,w460,w4],[w2,w3,w0,w1,w74,w33],[w2,w3,w0,w1,w74,w58],[w31,w138,w3,w0,w1,w4],[w22,w2,w23,w0,w5,w4],[w22,w2,w23,w3,w0,w7,w4],[w22,w11,w3,w0,w1,w4],[w34,w22,w2,w0,w1,w5,w4],[w35,w22,w2,w3,w0,w5,w4],[w22,w2,w3,w0,w1,w19,w4],[w22,w280,w3,w0,w1,w4],[w22,w2,w3,w12,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1020 [2176434953884251195,15232357220468699195,8969898855457031731,75187338102522132,16073638650567469867,7729303225550371120,4270539739315975664,10032630440759364411,3941606492682182741,7236012997938080595,13244091907433718598,17324015344212292726,12818564414726996148,7721821274934524272,8986764244702665499,4569886669623724919,11310855832325553345,13206748072415478712,4807442568458419011,9707275262373572423,3993276472586111855,13237962782007825254,7718610548860275399,4752436128798652160,3698937759126301168,17531896663753667252,12699959774558685735,6143952523845712672,217061746715347776,12950088581064716172,12358409234943423408,1025584117268270850,17650645878088892300,16145439639031855979,5919137884819620786,1397858510350334720,3703707906247606664,2047839250169316198,3155660168648422327,12837142119819471655,8531919763406173910,17777590846682003228,266903662234115077,227514567536698948,8698552414048106243,12949884724045936311,307001250204908723,1434697932590881044,1461435705761734177,13266244522385875067,17343925974318711217,6301508994133443143,12985061127796495858,3534054102378165251,15407014230919374099,2589610623982314485,6937344724519309919,13194140094639391750,11169840817421944176,12733283078764170043,5947018750956084725,17527837552104486178,5483274616915583773,4266706974744017787,3132055677906667511,12770098615230366480,3459241369840789559,858798847789370115,614272437154685457,193936707249721457,10458116454749516467,3977205512150257950,4634960528218988023,1815477625974400370,12706719453309613429,5816499366816619392,6946157541709273886,6147713317444216368,13215381699031423835,13093384070311917394,3987188047554928501,32778860204408899,1005059365649687011,193662694755865059,16132753614801928368,12817317866250698288,16090036776637579748,13245963846863035441,1653994245192102576,4551202011563025,2462062596748579505,16081205477303136735,194008685056229169]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w22,w2,w3,w0,w1,w73],[w22,w2,w3,w0,w1,w54,w4],[w22,w2,w3,w0,w1,w54],[w22,w13,w2,w3,w0,w7,w4],[w22,w2,w3,w47,w0,w1,w4],[w35,w22,w8,w2,w3,w0,w4],[w2,w3,w461,w0,w1,w4],[w22,w2,w3,w0,w110,w4],[w22,w69,w2,w3,w0,w1,w4],[w22,w69,w2,w3,w0,w4],[w2,w3,w0,w1,w462,w4],[w22,w2,w3,w17,w1,w4],[w22,w2,w3,w0,w57,w4],[w22,w86,w2,w3,w0,w4],[w259,w2,w3,w0,w1,w4],[w22,w2,w3,w0,w75,w1,w4],[w22,w2,w0,w7,w1,w10,w4],[w22,w2,w0,w1,w10,w4],[w22,w28,w2,w0,w7,w1,w4],[w22,w28,w2,w0,w1,w4],[w22,w281,w3,w0,w1,w4],[w22,w2,w3,w30,w1,w4],[w35,w22,w24,w2,w3,w0],[w22,w160,w3,w0,w1,w4],[w8,w2,w128,w0,w1,w4],[w2,w3,w128,w0,w7,w1,w4],[w8,w282,w2,w0,w1,w4],[w2,w463,w0,w1,w4],[w464,w2,w0,w1,w4],[w465,w2,w3,w1,w4],[w2,w283,w3,w0,w1,w5,w4],[w2,w104,w3,w0,w1,w5,w4],[w31,w6,w3,w0,w1,w5,w4],[w31,w2,w3,w0,w7,w5,w4],[w24,w31,w2,w3,w0,w5,w4],[w31,w2,w3,w0,w1,w19,w4],[w64,w31,w2,w3,w0,w1,w4],[w31,w2,w3,w0,w1,w161,w4],[w45,w31,w2,w3,w0,w7,w1],[w31,w2,w3,w0,w1,w10,w4],[w31,w2,w0,w1,w10,w4],[w2,w205,w0,w1,w5,w4],[w13,w2,w205,w0,w1,w4],[w2,w3,w260,w0,w1,w4],[w466,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w467,w4],[w2,w468,w3,w0,w1,w4],[w284,w2,w0,w1,w5,w4],[w469,w2,w3,w0,w1,w4],[w2,w3,w470,w0,w1,w4],[w155,w2,w3,w0,w1,w5,w4],[w13,w155,w2,w3,w0,w1,w4],[w65,w2,w23,w0,w1,w5,w4],[w471,w2,w3,w0,w1,w5,w4],[w11,w65,w3,w0,w1,w5,w4],[w8,w65,w2,w0,w1,w5,w4],[w65,w2,w3,w12,w1,w4],[w13,w8,w65,w2,w0,w1,w4],[w8,w2,w472,w3,w0,w1,w4],[w8,w65,w2,w3,w0,w1,w141],[w8,w65,w2,w3,w47,w0,w1],[w6,w3,w0,w1,w5,w4,w162],[w2,w3,w0,w108,w1,w5,w4],[w2,w3,w0,w1,w83,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 928 [50658429261320235,4551929704112420455,12731766466843735931,2666286668395315458,10172379217438714706,827872740691015565,6855637450775266059,244148980152393474,3697811637973530560,1395881761567795141,6845665240434426180,4251462933906059955,4994563317353541904,1004302995523112436,820608892756090628,14734383232209605387,10991440281390572647,7358445567923133195,8578174740452044982,827748321584013495,795804966043808695,3118292250819345855,17488238520796870791,3680397708695353194,7365149466018953921,8136526786304274435,6560402406947532800,2472679064096967771,14465765153887531957,75175869037994168,2666294779252325136,3107084551449149522,8265429897936388100,17488111631083942066,12906743872887056250,8197309712957929259,3750925830649407275,16080994221430356838,5418768527207347008,123984511079039051,8133979974932629360,5345512952483174152,1000958627574520212,16522332995016844638,16509716427203223106,2182871437863179441,17718601336793379301,7419809060466295824,132893519572467741,3416825608755159556,2693787062416765446,10012418411178292149,1089134722784711178,13093569063160134071,4274520343751746488,13310872766727822139,2158271513721581832,11651288497205250196,11532314798322725306,858799210719871146,12903996225620097851,4293089277395579187,13071231110119666616,8897752850230428536,16971906139102214123,3544636390004961287,6300843294087420305,3535672259877549414,4257421521254579091,1419074857508378897,12218322668132909535,8901209925310552474,12878138126579604347,9347067594076813169,3536319355446327355,12373413305394091621,17488516439803787951,9780420051222401143,11434920998289508791,769881528943779321,1006412867336929822,7518086095267052308,1747616558919043136,27139348660977664]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w2,w3,w0,w1,w83,w4],[w473,w2,w3,w0,w1,w4],[w474,w2,w3,w0,w1,w4],[w2,w3,w190,w0,w1,w4],[w8,w2,w285,w0,w1,w4],[w8,w286,w2,w0,w1,w4],[w2,w3,w0,w1,w475,w4],[w476,w2,w3,w0,w1,w4],[w2,w3,w0,w108,w1,w67,w4],[w2,w3,w0,w1,w67,w4],[w2,w0,w108,w1,w67,w4],[w2,w0,w1,w67,w4],[w287,w2,w0,w108,w1,w4],[w287,w2,w0,w1,w4],[w2,w3,w477,w0,w1,w4],[w2,w288,w0,w1,w5,w4],[w2,w3,w0,w1,w478,w4],[w479,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w480,w4],[w481,w2,w3,w0,w1,w4],[w2,w289,w0,w1,w5,w4],[w2,w3,w140,w1,w5,w4],[w8,w2,w3,w140,w1,w4],[w2,w3,w0,w206,w5,w4],[w8,w2,w3,w0,w206,w4],[w482,w2,w3,w0,w1,w4],[w2,w3,w0,w118,w1,w290,w4],[w2,w3,w0,w1,w290,w4],[w2,w3,w0,w118,w1,w5,w4],[w2,w3,w0,w118,w5,w4],[w8,w2,w3,w0,w118,w4],[w2,w3,w0,w1,w191,w5,w4],[w2,w3,w0,w1,w191,w4],[w142,w11,w3,w0,w1,w5,w4],[w483,w2,w3,w0,w1,w4],[w142,w2,w3,w47,w0,w1],[w2,w291,w0,w1,w5,w4],[w2,w3,w0,w1,w484,w4],[w485,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w486,w4],[w487,w2,w3,w0,w1,w4],[w192,w2,w0,w1,w5,w4],[w63,w2,w3,w0,w1,w66,w4],[w2,w3,w0,w66,w5,w4],[w8,w2,w3,w0,w66,w4],[w488,w2,w3,w0,w1,w4],[w63,w2,w3,w292,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1108 [12610114429900944128,2307720610109390860,3827481691783765488,7085602538456735611,9455382460225507681,23420697644333952,3610526921273639040,7735594909205316,3761098442575729461,8891545955948584964,12640288266619284347,11072969072286440957,5216962902756124177,1016414938706484100,1806017406342004994,11029925811243592465,6225419518894380985,1267683826953761859,4666329448805586533,4846861857674233856,2342012545869023232,441836241425406752,3100302384305686,12804783026350661104,2571869851458188216,4251873639127036082,16071107716542365872,13641930190812200017,1983865579917668529,12948335678127726507,9379503453101883530,4294385909866607536,4469781591919499,9259474789421541790,1612395355657935616,9455361302560724581,16263070220120367746,9387827380500168736,7287424219996691234,2429612525566051158,3112580152562180690,11065662254586528820,4914947066852522363,1836197145197230899,3531359843050153553,2788074588940022715,12951000933886664337,15792912714052881204,13406894081601614370,3797857363212557229,13143225753139589739,12837143965352451878,3112879261379186630,13669025967645003954,2500402009217379762,4914267269385774626,7283219016493793923,1420928778592462934,2893602910820837426,3544926074065498664,3148644132859504209,1305395343788293043,7359480946344833595,1420430567082703667,6898110052607664443,4998788103812491285,8924863267665552162,17415566433537045211,6879374195489965597,8897823351883711285,3441431084071596540,1593699988587815509,9224577103131067314,9286898693112627200,7161711869898529563,13293248597073100896,9468311780578144695,591769253158026112,302922819590560571,8905790855266439569,1419817246345466265,6225401403229684753,12759138717735654321,4630975786610974483,4912020107503408105,17296966084406086400,2157988802447762973,4923864038236086150,1248905185132064811,7052573373380649439,4691479207203783741,9231846007335445780,1077626049]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w2,w3,w292,w0,w1,w4],[w63,w2,w3,w0,w1,w5,w4],[w63,w2,w3,w0,w5,w4],[w8,w63,w2,w3,w0,w4],[w78,w2,w3,w0,w1,w5,w4],[w78,w2,w3,w0,w1,w4],[w111,w6,w3,w0,w1,w5,w4],[w8,w111,w2,w0,w1,w5,w4],[w8,w95,w2,w3,w0,w1,w4],[w95,w2,w3,w0,w1,w4],[w2,w202,w0,w1,w5,w4],[w8,w2,w23,w0,w5,w4],[w6,w23,w3,w0,w1,w4],[w26,w2,w3,w0,w1,w4],[w6,w23,w3,w0,w5,w4],[w26,w2,w3,w0,w5,w4],[w26,w2,w3,w0,w4],[w6,w2,w23,w0,w1,w5,w4],[w6,w23,w0,w1,w5,w4],[w11,w23,w0,w1,w5,w4],[w26,w2,w23,w0,w1,w4],[w26,w2,w0,w1,w5,w4],[w26,w2,w0,w1,w4],[w2,w23,w0,w7,w5,w4],[w24,w2,w23,w0,w5,w4],[w2,w23,w0,w1,w19,w5,w4],[w2,w23,w0,w1,w10,w4],[w2,w3,w261,w0,w1,w4],[w119,w2,w3,w0,w1,w5,w4],[w6,w3,w0,w1,w163,w4],[w11,w6,w3,w0,w1,w5,w4],[w11,w6,w3,w0,w1,w4],[w8,w6,w2,w0,w1,w5,w4],[w6,w2,w0,w1,w5,w4,w33],[w34,w6,w2,w0,w1,w5,w4],[w6,w2,w3,w0,w1,w19,w4],[w6,w2,w3,w0,w1,w4,w164],[w56,w6,w2,w3,w0,w1,w4],[w64,w6,w2,w3,w0,w1,w4],[w6,w20,w0,w1,w5,w4],[w6,w3,w0,w1,w5,w4,w265],[w119,w6,w3,w0,w1,w5,w4],[w13,w6,w3,w0,w5,w4],[w8,w6,w0,w1,w5,w4],[w8,w6,w3,w0,w1,w4],[w6,w52,w3,w0,w1,w5,w4],[w6,w0,w1,w5,w4,w33],[w34,w6,w3,w0,w1,w5,w4],[w34,w6,w0,w1,w5,w4],[w13,w6,w3,w0,w1,w4],[w6,w3,w0,w7,w1,w5,w4],[w35,w6,w3,w0,w1,w5,w4],[w6,w3,w0,w1,w19,w5,w4],[w6,w3,w0,w1,w19,w4],[w6,w3,w0,w1,w4,w164],[w56,w6,w3,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1099 [9802093386193404672,6225453616341692848,12755232378977328667,17429201166606130963,12947874346042410218,8205337647853461254,12988737847708556788,12948134463846169347,7345483091164627176,13218591847350666803,3919047657164502967,12042055246127345664,10192173478010647007,17610746354390448255,16653735532051359517,13795052599654114064,15308587399837623,2890732075937067487,12722687948759466463,53263645743820803,12761440754174394379,1189549645278216377,11808450330666571801,12685233531518451898,14684933313358659586,1230521921732625163,6023493553993657,1230240337240333825,16176963001098772795,9259541949822009778,11031586583218337819,10461305039786869009,2166759315798040961,10800016743575986665,3521570751272520510,16078396811342971570,13294827868417688112,9358299755297239728,18123011754112709305,860958844270987293,17487618137857908779,16080956918642505757,12876282817039692177,4258462479182478866,2157417744715817249,16080955630988396617,3099233592248809089,10511167717061394911,1770441839820221334,12838234075468209649,10511288330378805426,15644926902778639292,9152071160371778015,18415746172560540167,2466725345335249437,9358237093529295659,17447696176960904189,2461420278281050397,12876402023891411515,802400161386180886,13772766504413176498,2499815253850656944,2356045751080061707,3760807553418988328,11664079722398135988,17682910485725820851,6215004354369440285,12720032178140995376,12876266358163234571,9952374819487719585,576590428249984176,3470935809579810867,17361582492730985648,12970452365348680704,6845486484680472443,13411139822997408183,16107612945686945592,17928726624662846881,12817064336055929629,5693382414725816066,4157862454623219765,12656436425563959344,11664154478901420086,10067321463373003190,16784084065491941563,800263769855997378,14445413581255810552,17906457665395695093,2159018109337283463,12889472686563123034,9358620778207845873,3426308793378211968,6883122595118561419,9417503700096326535,12288215648354152927,7821822226532401179,1985438582798026779,15789040761241452574,1981832049482238107,16192705139157366798,17431284099099778944,16921451144162333,14249916283755437560,2159407711419899381,12402343559913572492,14826377516049744351,11664375936903921669,14627833341303238826,16144011711684281023,12879925546338746545,16077039197696605374,9638462676215577985,15122853537609077215,9857196010275560579,16069764806792819167,2158580879459219377,9276040828633992029,14449166275201913311,16108564392389346757,18145530298410969553,9417783611971390749,13750016937543310216,16263256641806239873,1021095182736678784,16275874675787963896,559218]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w56,w6,w3,w0,w1,w4],[w64,w6,w3,w0,w1,w4],[w6,w52,w3,w0,w1,w4],[w6,w3,w0,w1,w4,w33],[w34,w6,w3,w0,w1,w4],[w45,w6,w3,w0,w1,w4],[w6,w3,w0,w7,w1,w4],[w6,w3,w0,w1,w4,w58],[w35,w6,w3,w0,w1,w4],[w24,w6,w3,w0,w1,w4],[w2,w3,w0,w1,w19,w163,w4],[w2,w3,w0,w1,w5,w262,w4],[w2,w3,w0,w1,w5,w267,w4],[w120,w11,w3,w0,w1,w4],[w34,w120,w2,w0,w1,w5,w4],[w120,w2,w3,w0,w1,w19,w4],[w56,w120,w2,w3,w0,w1,w4],[w2,w156,w3,w0,w1,w5,w4],[w8,w11,w2,w0,w1,w5,w4],[w11,w2,w3,w0,w1,w19,w4],[w64,w11,w2,w3,w0,w1,w4],[w122,w11,w0,w1,w5,w4],[w11,w3,w0,w1,w5,w4,w268],[w11,w156,w3,w0,w1,w5,w4],[w8,w11,w0,w1,w5,w4],[w8,w11,w3,w0,w1,w4],[w11,w0,w1,w5,w4,w33],[w34,w11,w0,w1,w5,w4],[w11,w3,w0,w7,w1,w5,w4],[w35,w11,w3,w0,w1,w5,w4],[w11,w3,w0,w1,w19,w5,w4],[w11,w3,w0,w1,w19,w4],[w56,w11,w3,w0,w1,w5,w4],[w64,w11,w3,w0,w1,w4],[w45,w11,w3,w0,w1,w4],[w11,w3,w0,w7,w1,w4],[w24,w11,w3,w0,w1,w4],[w2,w3,w12,w1,w5,w4],[w2,w3,w0,w1,w5,w73],[w2,w3,w0,w1,w54,w5],[w13,w8,w2,w0,w5,w4],[w2,w3,w12,w5,w4],[w2,w3,w47,w0,w1,w5,w4],[w8,w2,w52,w0,w1,w5,w4],[w8,w2,w3,w0,w1,w19,w4],[w8,w2,w71,w0,w1,w5,w4],[w2,w71,w0,w1,w5,w4],[w8,w79,w2,w0,w1,w5,w4],[w8,w2,w0,w1,w19,w5,w4],[w69,w2,w3,w0,w1,w5,w4],[w194,w2,w3,w0,w1,w5,w4],[w194,w2,w3,w0,w1,w4],[w2,w3,w17,w1,w5,w4],[w2,w3,w0,w57,w5,w4],[w86,w2,w3,w0,w5,w4],[w2,w3,w0,w1,w19,w33],[w136,w2,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1054 [16116917453869573619,12817112649686107105,16275951445423733174,2159161420843710596,9767777593526569854,9431064847218092680,1971600831904069199,15002566966061505323,16275730535369285123,914471645991405577,13601860003692603328,3322399236858886273,9286627535832882680,135635216332743135,3101514081944775728,6677713088378969584,4092431416947421664,9223574533854374024,16266070020117240779,865548956917084337,2161131746259409950,14668190863257890860,2205824605171157963,804961031392283851,17487489568439710619,2088858730476605213,3144059955683662891,3119901815301972666,13027406018945156291,12818592217601061068,4373754711638327472,15900568749895495951,1221233127138790955,15914643407835433948,17392765223354175019,9332736189053132768,6347893072647894645,13260983371800347744,12966390506518066356,416004482009002417,17351013795143803359,1185862143661353501,13023093139965342720,16193612217556376395,9228703227004711346,13258606038398734095,13326678513427677665,6879795846589062641,8681726816154519413,4746824243947183600,122075141289408667,7682612021952576,1945695779718821752,2169470245671574302,17874236068003257848,9493340116375625501,808209528860168,206884503153607391,2453883594984140274,9280152672901792479,9235605481845365744,16275775341409403615,16121555566643871874,17726976827070478833,207035538640318523,17943149380763514039,9261700097488953389,12695076185692164575,13266279915135619551,3106106722747539330,9346293829189239851,824633750896818219,13817094200073078599,206896718124605187,8075762599073805502,9801089817401305975,3131990954936152752,12889320238746150903,3111451961433267698,6782728803596311423,1806752879888826384,2454847249338936081,945178334546896482,10570249776813118176,10453278206639284830,9376804005446425471,12817013646634850704,2385640141078224394,16126015815454462225,7037759616534547441,18160798398263775,15076660398471901243,12335887810919407641,16275842046497893202,3535584221408071945,7357047237015331652,14017491125306484305,9404211430756048780,3076682202428352809,835859398297914907,9809515252854682242,9404229322031029234,2369370465383880737,1612600013383362082,2170163733681320571,9666556703252054664,1359847074793088354,1062849671697162788,2157341947926016059,10655524585690]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w2,w17,w1,w5,w4],[w2,w0,w7,w1,w5,w33],[w2,w0,w57,w1,w5,w4],[w2,w0,w57,w5,w4],[w2,w0,w1,w19,w5,w33],[w2,w0,w1,w10,w5,w4],[w2,w3,w0,w75,w1,w5,w4],[w2,w3,w0,w1,w51,w5,w4],[w2,w3,w0,w1,w51,w4],[w2,w193,w0,w1,w5,w4],[w2,w0,w75,w1,w5,w4],[w2,w0,w1,w51,w5,w4],[w2,w0,w7,w1,w10,w5,w4],[w28,w2,w0,w7,w1,w5,w4],[w28,w2,w0,w1,w5,w4],[w2,w195,w0,w1,w5,w4],[w99,w2,w0,w1,w5,w4],[w2,w3,w30,w1,w5,w4],[w2,w3,w0,w1,w19,w58],[w2,w3,w0,w1,w87,w5,w4],[w2,w3,w0,w1,w87,w4],[w35,w64,w2,w3,w0,w1],[w2,w80,w0,w1,w5,w4],[w2,w207,w0,w1,w5,w4],[w2,w0,w1,w19,w10,w5,w4],[w2,w3,w0,w1,w19,w164],[w489,w3,w0,w1,w5,w4],[w490,w3,w0,w1,w5,w4],[w2,w3,w158,w1,w5,w4],[w56,w64,w2,w3,w0,w1],[w293,w3,w0,w1,w5,w4],[w491,w3,w0,w1,w5,w4],[w293,w3,w0,w1,w4],[w2,w3,w12,w1,w73],[w2,w3,w12,w1,w54],[w13,w8,w2,w12,w1,w4],[w492,w2,w3,w12,w1,w4],[w8,w2,w3,w12,w1,w4],[w8,w2,w3,w12,w4],[w93,w2,w3,w12,w1,w4],[w2,w3,w32,w12,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 994 [12733569169278505695,13294839267447404208,16099131865911205369,1953296897706931986,13452858196493015944,13452860197943583265,12734116111611460272,822946167895666870,795889385659437791,383000247426003682,12948043214500180912,4479032911323050928,2004433820960666145,11664106478532008731,13686966601652116991,800480946267206185,18064422447565705951,2572155839412568621,17883261443448156338,17449339838980989229,13970034927431324205,1981831998171887746,16333293272803162203,1261303534894327060,7027885926346854667,7688032806169166593,11059600133331165457,122123930472617494,17294423861219093536,79289007959182109,10032612792311340830,153423803321322299,10096498351679413744,17519810761008214495,16096478549050868269,2157754384014554914,5814344696490811358,2508555565179800360,2394529278102409298,1144441096478130193,73502705059227950,1232033569306520320,459966472753654552,17449110335081579136,3106226988713006093,17441142181320598043,3130549156802472714,2500108168721494711,12878081476369059314,3108090951933103605,2765888719652303394,2964176857818538581,15122984391956321890,2405216024431439346,3764219697851177771,7326044030975008548,17851181364744495698,1591510245635248685,3311593969332409010,4550143407050568354,1551510419984614064,2457587893612479867,1805990799777213227,2158720733760596760,2474871046474489709,2518125659295523368,1382026756142279526,9377200587465261864,2430406798211752578,252272223828731422,12804492060711714824,17474641791811275652,2848393784037231389,9345727555483214376,3310851797838574008,12831650307060934386,9223409538404222289,612630288962437187,122077368542767899,843162157058455376,3106177722833469876,14665271461304502811,16509715877648719429,11232432676548793521,1341538189370843774,2534946808785266961,11024831369551384833,4674471091766895121,1005062198923431946,40535913673190324,16289834936018274704,1276755861700796433,16797158949959640041,4509758395756125729,4840805217903586091,17447711973894650155,3355948712075416365,8299569721845346539,18096231860211823327,10489398163603120017,17585978969302209134,3040738517155666841,11742706]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w2,w3,w32,w12,w1],[w149,w2,w3,w12,w1],[w2,w3,w12,w7,w1,w4],[w24,w2,w3,w12,w1,w4],[w2,w3,w493,w1,w4],[w13,w8,w2,w0,w1,w73],[w8,w2,w3,w0,w1,w73],[w13,w8,w2,w0,w1,w54],[w2,w0,w1,w54,w33],[w8,w2,w3,w0,w1,w54],[w28,w2,w0,w1,w54],[w8,w26,w2,w3,w0,w4],[w13,w26,w2,w0,w1,w4],[w8,w26,w2,w0,w1,w4],[w13,w8,w79,w2,w0,w1,w4],[w13,w2,w17,w1,w4],[w13,w2,w0,w7,w1,w33],[w13,w2,w0,w57,w1,w4],[w13,w2,w0,w75,w1,w4],[w2,w3,w0,w7,w1,w87,w4],[w13,w2,w0,w7,w1,w10,w4],[w13,w2,w0,w1,w10,w4],[w13,w2,w80,w0,w1,w4],[w294,w71,w3,w0,w1,w4],[w143,w2,w71,w3,w0,w1,w4],[w2,w71,w3,w47,w0,w1,w4],[w8,w2,w494,w3,w0,w1,w4],[w8,w2,w3,w135,w1,w4],[w8,w2,w3,w0,w1,w187],[w8,w2,w3,w188,w0,w1],[w122,w79,w3,w0,w1,w4],[w143,w79,w2,w3,w0,w1,w4],[w79,w2,w3,w0,w1,w4,w141],[w208,w79,w2,w3,w0,w1,w4],[w79,w2,w3,w47,w0,w1,w4],[w8,w270,w2,w3,w0,w1,w4],[w8,w2,w0,w1,w10,w4],[w143,w2,w3,w0,w1,w141],[w8,w2,w203,w0,w1,w4],[w8,w2,w3,w196,w1,w4],[w8,w2,w3,w0,w57,w4],[w208,w2,w3,w47,w0,w1],[w2,w3,w47,w0,w1,w33],[w35,w2,w3,w47,w0,w1],[w8,w2,w3,w0,w1,w51,w4],[w8,w2,w3,w17,w1,w4],[w86,w8,w2,w3,w0,w4],[w28,w8,w2,w0,w1,w4],[w8,w2,w3,w30,w1,w4],[w8,w2,w295,w0,w1,w4],[w2,w3,w495,w0,w1,w4],[w496,w2,w3,w0,w1,w4],[w69,w2,w3,w0,w1,w110,w4],[w497,w2,w3,w0,w1,w110,w4],[w69,w45,w2,w3,w0,w1],[w69,w498,w2,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1011 [18244891312835654121,18099579595989705517,16112186163493583567,3310500729103224898,7059748855025426212,16797908890055221737,16070002321905401077,18216795170769115168,7218695445304906781,10899519878145646881,12876321484513620703,3312840290387013634,16078461220556579460,6187978951238560562,1361654875596382494,9336026669702923,16794681538617938329,2382733025615421713,1160313379732201961,11034401385840978705,152647445664272475,10561541346080414466,1347104127479586386,3102980234028323305,6775030199536390673,77376558395724261,16794346451859216414,12983307152205626129,16078152696698108177,1841983529922140482,4818570380008038942,9705859390467838908,10561156827909239064,2491099358811464338,7781063667427918559,12731877021700524811,4818615864175681318,13164620612509584943,16078223262507464368,12849809747836022594,12732714857305090739,1924076152961442344,12330329190594253115,4818670552890829650,2937080477637851829,4818611005576033714,17677238431999797286,3310342894627326964,2702760157570720325,17429224493371360594,9751101369245394221,16072814061204599536,8441226071345051730,5441244486271260470,12684395735551056715,5443357164573876659,4251538950579034955,9617244041100008219,1953155413152844619,12889430973808122683,3311988995918151683,16116222384327058325,373889216852785746,10126827686196338502,13047640956780000696,9286901498777380951,1984594854287475224,9689250211743868962,2893675057366203233,11902441485543519153,7377426272377940776,12804774051156516648,1619995878722631713,2457587962439894626,3121803142948344031,1953219924950194978,5842775469973459167,17447985289097061810,17561036546371626253,9663236498426831901,1982065124483843960,9931895072895672985,1234585227030665513,13142214750957083419,1290595758156001569,2499998555131159121,7359495674546318603,16072057489698371250,12327390128250757968,4846041497753489817,13020768622441743427,3595197634610247607,4951628302012060484,798845657879491412,5843862409326575873,72982906355931473,59]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w69,w2,w3,w0,w1,w33],[w499,w2,w3,w0,w1],[w2,w52,w3,w17,w1],[w2,w3,w0,w1,w500,w4],[w501,w2,w3,w0,w1,w4],[w134,w2,w3,w17,w1,w4],[w153,w2,w3,w17,w1,w4],[w502,w2,w3,w17,w1,w4],[w2,w3,w105,w17,w1,w4],[w2,w3,w17,w1,w503,w4],[w189,w2,w3,w17,w1,w4],[w504,w2,w3,w17,w1,w4],[w2,w3,w17,w7,w1],[w53,w2,w3,w0,w7,w1,w33],[w2,w0,w7,w1,w10,w33],[w28,w2,w0,w7,w1,w33],[w28,w2,w0,w1,w33],[w197,w2,w3,w0,w7,w1],[w86,w2,w3,w0,w7,w1],[w2,w0,w57,w1,w10,w4],[w181,w2,w3,w0,w1,w4],[w505,w2,w3,w0,w1,w4],[w506,w2,w3,w0,w75,w1,w4],[w28,w2,w0,w75,w1,w4],[w45,w2,w3,w0,w75,w1],[w2,w507,w3,w0,w1,w4],[w508,w2,w3,w0,w1,w4],[w2,w3,w72,w1,w4],[w2,w3,w0,w7,w1,w161],[w2,w3,w0,w1,w121,w10,w4],[w2,w0,w1,w121,w10,w4],[w509,w2,w3,w0,w7,w1,w4],[w2,w3,w271,w0,w7,w1,w4],[w53,w2,w3,w0,w1,w10,w4],[w53,w2,w0,w1,w10,w4],[w53,w28,w2,w3,w0,w1,w4],[w53,w28,w2,w0,w1,w4],[w53,w2,w3,w0,w7,w1,w58],[w28,w2,w0,w1,w10,w4],[w139,w2,w3,w0,w1,w10,w4],[w98,w2,w3,w0,w1,w10,w4],[w139,w2,w0,w7,w1,w10,w4],[w2,w0,w7,w1,w10,w296,w4],[w297,w2,w0,w7,w1,w10,w4],[w98,w2,w0,w7,w1,w10,w4],[w2,w0,w7,w1,w10,w58],[w139,w2,w0,w1,w10,w4],[w2,w0,w1,w10,w296,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 1030 [11047630053185788262,16581693255814668073,6779571233829830289,8194294546171523817,7124464359022049275,7124517173906583184,7112103289787822513,5438956690315895907,3919035900717910907,5439076537888408499,12818564207997248324,11296631378055842161,8603694639388997490,18146179333484409271,9842365693035510983,7378997020015572857,13601406454694008603,7124538166784306673,3313740817610005364,10427434806795197270,12734370510922154649,13602959357038532017,7748838943204191734,12803928035043286143,12782024001290579446,15561544961755230390,17415614036346037942,13310026207202075917,10993482090409674422,12803931522527715768,13359395503191732400,1975685599207409520,15561538384891173659,828994318209429823,5827388653886638875,14733274440217726455,1957125785657508281,15950372631802899214,7717774679085878811,13197436632362995935,6590000866602966896,803623663023042039,7124574059101758898,10461282158286089723,15563735916281605618,822852401097433823,17970171117950102283,6583119943560398637,12786527531757282651,6147988889556159264,3310809099810466800,413793170147844790,16298136049964804510,8277424689947287121,6248380894447358128,13164838008720287323,2823183780204163250,4254559397755960166,2473006759369444187,4256858437237572533,3766337188026975027,153930781851648870,12768570698263291056,307201574268549044,12754197856763634864,5842832544111868691,314638942217506,12917523587960574433,5439076537888451331,4861387630246573380,13238248310574361374,5404394606143165508,8277395310601467678,3109725040956354036,13425475684548521771,16081834693710165426,13093483789292546162,3310799188890148645,12985047778484573602,11211480329056662965,801838326681066325,16105014311412467789,3761218340521253490,4254506513197258551,12949456079232825474,3843177236780677315,17669626686101984311,13372794032301610347,18436737277159931941,6581258461784683883,8277588824859565695,2892914440251022127,12753367118245090619,2442394799112280981,5924635128283615505,13699759083631444773,1085324394946844339,2530846920809903024,13093384079655261877,2676646000079007925,9802941474007806133,12948424229029370764,11206114727101094329,13297048524037069704,12682613419692202889,2704644638528547715,82]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w297,w2,w0,w1,w10,w4],[w98,w2,w0,w1,w10,w4],[w28,w2,w272,w0,w7,w1,w4],[w28,w510,w2,w0,w7,w1,w4],[w28,w2,w0,w7,w1,w58],[w2,w3,w80,w0,w7,w1],[w99,w2,w3,w0,w7,w1],[w2,w3,w30,w7,w1],[w88,w2,w3,w0,w7,w1],[w88,w2,w3,w0,w1],[w182,w2,w3,w30,w1,w4],[w183,w2,w3,w30,w1,w4],[w2,w3,w30,w511,w1,w4],[w512,w2,w3,w30,w1,w4],[w257,w2,w3,w30,w1,w4],[w24,w88,w2,w3,w0,w1],[w35,w2,w3,w80,w0,w1],[w513,w2,w3,w80,w0,w1,w4],[w514,w2,w3,w80,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 491) (nx := s16_x_5) (decHints s16_P 408 [4287622675823298760,1982068289166255496,12863089069195495451,9174436676737114291,3312883203442325939,416352001970969400,431507241975395789,2717277958042702589,6354001084669002463,13050980601227817957,803136834538725973,8659848700453106187,3312265781953917542,13225803762543998872,589391773736940146,6560375431626239474,13271539116932855743,12733477538994293595,6877805275599189424,6354004173568037045,8631199222141246293,3313948795652321899,2193115439643188200,4284531870566648690,4261163958392746679,800557836507241275,13166117524933284575,2049638621064377778,2355578806863408631,14296245369303686007,9430381246247890289,802246613732035449,12881717640865915058,7360690628238422704,12835834104843542706,12829385785525777072,3265355037087412768,12851878201340047883,6880363016474703541,9587586250067587760,2669322541505850203,12819033837474108853,13165519876450558646,5071250623809369424,541496]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := (((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ (s16_d_6_3 ++ (s16_d_6_4 ++ s16_d_6_5))) ++ ((s16_d_6_6 ++ (s16_d_6_7 ++ s16_d_6_8)) ++ (s16_d_6_9 ++ (s16_d_6_10 ++ s16_d_6_11))))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append s16_l_6_3 (LevelN_append s16_l_6_4 s16_l_6_5))) (LevelN_append (LevelN_append s16_l_6_6 (LevelN_append s16_l_6_7 s16_l_6_8)) (LevelN_append s16_l_6_9 (LevelN_append s16_l_6_10 s16_l_6_11))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 627 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w2,w3,w0,w1,w97,w4],[w159,w2,w3,w0,w1,w4],[w515,w2,w3,w0,w1,w4],[w48,w3,w21,w0,w1,w4],[w31,w48,w3,w0,w1,w4],[w48,w2,w3,w0,w1,w5,w4],[w8,w48,w2,w3,w0,w1,w4],[w48,w2,w3,w0,w7,w1,w4],[w24,w48,w2,w3,w0,w1,w4],[w15,w3,w21,w0,w1,w4],[w2,w3,w21,w0,w1,w5,w4],[w2,w21,w0,w1,w5,w4],[w13,w2,w21,w0,w1,w4],[w8,w2,w3,w21,w0,w1,w4],[w45,w2,w3,w21,w0,w1,w4],[w2,w3,w41,w21,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 897 [4513138635888582371,4696175863640697617,12296998424252857355,2518073076633299579,3831264082562322219,12254642285895827806,7085203673268856762,15065079518516833122,1097645353120018708,6220621053513085484,6150412660508369174,1302079070157296978,3828593490339647762,16221593002566497091,11818571598327193253,11530341233791038078,15268121036231750430,213897196836900410,1808497414492991351,2387406976743428395,18933294695125264,11029916856452506001,2071417724488755625,10458188483283616399,1806242597046393258,13911903000587209497,2443520630309622022,4549571978686789388,18311392358968801530,5937541306266624753,13980000918791725685,11250591245597921817,8584426002013006282,2676780790698954783,2392274467304108851,12835293537669667858,8138763386215933808,17807924959084768034,2810794672855789328,1383570777399049783,4947842874079252906,5425611296133238623,2238290122496062650,576465168405901585,123857820339671064,400586172082991113,882494710696919939,17370860652482927362,1948846011225503699,4039235441387047856,580712613977745648,10342788738001727515,4382987664451635977,12365665259972658048,1981848482130919664,1088605537833814043,11172226641556111608,216457661314416395,1153344755918176512,3317535404952981760,836052007392251711,1005035270277697017,9530746057785932196,4901112884556138547,15634096646313902904,10383895019396337680,17364737426969279232,3622090583296712936,9454819605046579315,76843772759147178,12685242678273052800,8121990510784368640,1463493150709597188,8714659068691689651,4921214257484532480,4918126387162034663,511609358151]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w2,w3,w41,w0,w1,w4],[w2,w3,w0,w1,w163,w4],[w39,w2,w3,w21,w0,w1,w4],[w39,w2,w3,w0,w1,w4],[w122,w2,w3,w0,w1,w4],[w2,w3,w199,w0,w1,w4],[w516,w2,w3,w0,w1,w4],[w2,w3,w21,w0,w7,w1,w4],[w24,w2,w3,w21,w0,w1,w4],[w2,w3,w0,w1,w200,w4],[w2,w3,w517,w0,w1,w4],[w2,w3,w518,w0,w1,w4],[w49,w15,w3,w0,w1,w4],[w49,w2,w3,w0,w1,w5,w4],[w49,w8,w2,w3,w0,w1,w4],[w49,w2,w3,w0,w1,w4,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 898 [811830729863352016,4662425955871274051,1169298939430859892,17343374279767736127,8015268176520056648,13237406549511177984,7445492815035938740,2236964592711699303,13195393763074241719,14861965680984585140,5412768218949477564,16480839567604495390,5063810980379758403,798035104348980276,4748839423855784436,5404505304547212864,16479924977551492276,797191911591032689,13237400982965465779,8442916976948475828,5423657780619179638,5405573495435575764,1134637749625356464,1093049939439586055,12830602171508651186,16439531409503102708,5423595399215703042,5063842464816975759,68645664506212180,3837137382124336352,5136149441186903364,12697166004447630405,6293192175097240324,6149477649819728702,8207048751430976583,8882294932557362517,17601207486928078772,5412858226436031497,3595885907421553950,17385849078884123700,1004504790745448534,7419477274261829462,8031925791074110255,18038620705114232050,8122091664471381517,8463698017919372062,18059631659530339652,801203639337575949,13219673930164383927,7302431005161751792,3996675797373900391,73184928529517310,3740938413372926526,6940094484943695667,72145430462550112,8911119393734525184,5791735018371590074,648008944709777386,6133341848223417701,6172882199586166096,9125193662724389365,496314317760836069,16867128580878804195,17294124347059494417,9439553615196391552,72629340143304771,1153343718200410896,1953340272329918472,9439548682416791313,2261729779204163,3712096403825623048,1760757375557085192,1288513278948409600,7376984702475862017,1152981111844188240,1191202119495397632,8820853042425825040,4797680525032058]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w49,w45,w2,w3,w0,w1,w4],[w49,w2,w3,w0,w7,w1,w4],[w49,w2,w3,w0,w1,w4,w58],[w35,w49,w2,w3,w0,w1,w4],[w24,w49,w2,w3,w0,w1,w4],[w184,w2,w3,w0,w1,w4],[w15,w2,w3,w0,w1,w60,w4],[w2,w3,w0,w1,w60,w4],[w273,w2,w3,w0,w1,w4],[w15,w2,w68,w3,w0,w1,w4],[w2,w68,w3,w0,w1,w4],[w519,w2,w3,w0,w1,w4],[w2,w520,w3,w0,w1,w4],[w15,w14,w3,w0,w1,w4],[w15,w31,w3,w0,w1,w4],[w15,w2,w3,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 933 [4861230336836435,6126696514879752456,2894310459415200771,104005553918906664,13092183409777385904,219603451401025989,2694933445753125717,4969750543174218359,12231970892386605423,13218311984959310492,12732175005697668896,3918192378301690546,802824046405251126,8198552797900271729,8122091344927106639,4842343792502847095,8578359803969478964,11473848430913943410,5487485673488495810,50442779061865511,1765749992129777744,8584437083116710411,804784288357374731,15914608223403005541,5166829520433493771,7233982226403472507,5426305590259213396,4950664634077144958,8391474904885055294,4841918385700672580,9939779803981890627,5450686019576992557,5423657780867712075,12956649605592054708,14181628736176672571,1237101838370894971,8159408930710827275,12902579059383537441,3527083444910633204,3528371506676464459,7850532707715269707,12818391211252807285,17602265590779299767,5246504751715181616,8639234362804350830,5422689159996523550,3983185687053878452,2182679100638116463,13449071410585658099,16478972177930941508,293934007965693809,8378599951836071092,14101549092160345204,8884337573602733843,8447420602621066059,11885308468272739958,4260811223721907247,17879092067279616031,12819280059822459777,5166890441219583558,5435735837995824308,16016283173020933918,3739477659196111329,4950664629731996996,7306300140019861319,8454793048070903089,2387349029131679061,16522400037151511825,16869986809159017841,5363737628865929025,5180200584882632519,8002227802573021667,9124185834607666941,4842247335077803767,11737516305202406570,11457169134849307466,13423906285180112399,1808495486083507380,1337394395588391211,3515605971257790994,3321713773923020927,11140095759656883759,10588592538]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w15,w2,w0,w1,w5,w4],[w13,w15,w2,w0,w1,w4],[w8,w15,w2,w3,w0,w1,w4],[w15,w2,w3,w0,w7,w1,w4],[w24,w15,w2,w3,w0,w1,w4],[w2,w3,w20,w0,w1,w4],[w2,w20,w0,w1,w4],[w109,w2,w3,w0,w1,w4],[w109,w2,w0,w1,w4],[w137,w2,w3,w0,w1,w4],[w14,w3,w0,w1,w37,w4],[w14,w2,w23,w3,w0,w1,w4],[w14,w2,w3,w0,w1,w5,w4],[w13,w14,w2,w3,w0,w1,w4],[w8,w14,w2,w3,w0,w1,w4],[w14,w2,w52,w3,w0,w1,w4],[w14,w2,w3,w0,w1,w4,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 919 [1358144444096778736,789308486458145839,3254609029280035247,13807767836740530320,13534706919304953659,10581538473243758624,17370826670848792877,1931800401740243684,16227280008227402513,5714532662813528789,6777195257639543067,3714448365717432297,1849452024994939908,799697969909757729,1217925736150733745,8482291815743034927,4949399877894889695,7382872541321582407,9124085325779916150,3336922276049145633,16116519255257702183,5854431512349866336,8305892761856863044,6980317881249035332,2193604276625734314,7742452633230072690,2499356433594144357,17790194281323585759,16919527299634450374,18228380999162449669,17876458204357074416,2237069087991310919,6874835262792281223,13078184160771332194,11741423668869148208,17740205955266871245,16902886778277425949,14059669803344535033,8910295629469397471,1231768656275390890,1231147371731424790,1233759657057464799,16869976103033377042,3607980538707697425,4746549933349792414,1537174558901362225,7306322568999844522,16098994966581449205,16536832888472597313,12649189910741613297,16069881594150264377,16864580929739573313,4271461023593739067,4702606223801528624,13372226401119175601,4746517165235220488,13448276506816294969,4746577432187779848,12877677756912218122,16365502408758442770,2157835218740550075,12876031013675776820,13222474996808135426,1025424618191261117,15842447128830634859,17830982081384144640,4630597709121835210,2161359118091173167,17294757014132207653,130888841956377885,14992124245491843967,3098712877971272225,2227881809486605056,17560576428820812255,5899508473813811329,10063921992650931016,9489378239680297728,11041686221355716559,1040169246337466507,16767943407115975483,16069919974010107568,2157291365005801809,7277953995427086546,12258239435694621526,50979931737227388,13837032911516327739,7746296391184462311,8310941216465840929,13641930447190713971,16101551979390267516,13205107191976476241,8860020792046177478,8576575488065452666,371062635]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w34,w14,w2,w3,w0,w1,w4],[w45,w14,w2,w3,w0,w1,w4],[w14,w2,w3,w0,w7,w1,w4],[w14,w2,w3,w0,w1,w4,w58],[w35,w14,w2,w3,w0,w1,w4],[w24,w14,w2,w3,w0,w1,w4],[w31,w3,w0,w1,w37,w4],[w2,w3,w0,w1,w37,w5,w4],[w8,w2,w3,w0,w1,w37,w4],[w2,w201,w3,w0,w1,w4],[w92,w2,w3,w0,w1,w4],[w45,w2,w3,w0,w1,w37,w4],[w2,w3,w0,w7,w1,w37,w4],[w24,w2,w3,w0,w1,w37,w4],[w2,w3,w0,w1,w204,w4],[w521,w2,w3,w0,w1,w4],[w2,w3,w91,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 1026 [3485894284084446006,482075006273274931,6175317138567227,16165218966063115025,12442438007358424753,3626558038094263127,17830662094923811635,12629815137644030625,9188503296286917564,729470173170638724,3108374077335120,7358310591051724551,13416750179138276411,13093569061250343859,8594349558102439224,4512338911856845749,4284105991410021300,10817069853255337787,5899499164254729136,10032798112714061494,3115214664342664974,2787933992212196135,13071231114649384626,3975402426711793526,2157347829933012020,7052480641469541318,8608269460495116205,3689965872358322998,7052359077558607687,8338260467259175039,2572606734545187762,7378962690426123186,12642650301971232059,8698900276173566907,235374068712815479,4285011952046747499,15212579783791291195,6582973014478056203,13256047601387927516,13676806161388237490,5378112602855142326,301189907899462627,11863788438431859172,2194154225959324491,4840017063403586020,16069172224446185539,12875834344186380657,60250981226569472,18257838779372277241,3113990583982216717,2158372353040724659,4840093440587866183,64754614732335924,536455533019131915,1004320377854419003,6980456338876730342,830665573102128638,4913783645716181471,9520029346077873217,1707164555374756868,1230539540223070587,1665752527646561814,10901975872877176289,4918777297590776395,13835193328246066672,361983438611481347,289360691352322116,2818672890644213252,13024235161076495840,8412549143973459120,826330395933892831,12713907669489366083,4923631006318244528,1161948357816484354,508326245993406208,507500169106684160,16662039013970282069,17354372659174902529,8205337647824037661,8133232076873758504,13218470487097663393,17867782995307859445,6225429469650693114,12694252083037357171,7233684212359756450,12819262655159297093,13218751959558201522,5901733608391380469,4950664629716412261,6072334668147279687,17313840210605551684,6156954045913601821,8465453746887112117,3847540166027532213,4905620690504603477,4940717367148365748,16509715877648719429,9231993032166757553,9259544328177549791,810666257331763882,16098208685297009167,817436291583468673,11960799]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w2,w279,w3,w0,w1,w4],[w2,w3,w0,w1,w74,w4],[w22,w31,w3,w0,w1,w4],[w22,w2,w23,w3,w0,w1,w4],[w22,w2,w3,w0,w1,w5,w4],[w22,w13,w2,w3,w0,w1,w4],[w22,w8,w2,w3,w0,w1,w4],[w22,w2,w52,w3,w0,w1,w4],[w22,w2,w3,w0,w1,w4,w33],[w34,w22,w2,w3,w0,w1,w4],[w22,w45,w2,w3,w0,w1,w4],[w22,w2,w3,w0,w7,w1,w4],[w22,w2,w3,w0,w1,w4,w58],[w35,w22,w2,w3,w0,w1,w4],[w22,w24,w2,w3,w0,w1,w4],[w2,w3,w128,w0,w1,w4],[w282,w2,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 1001 [13437521538349817827,1241889669337127591,8655339118123901281,16864008294895625441,12114112908892839409,5862703611072184799,12084541352503795486,6222021223638530986,9358249357294171476,4747713074463742719,2208812496194543680,4287040574960894640,6296906048940919,2157823111848366257,52534529130447752,41059247411195915,799703350526391760,3134929612596951851,1369335737626402289,3112254191842836547,12682905868329672482,12867310987279280946,804737584930160829,3147368242402495275,16089424071930789306,2373444493928527249,2157271569955635971,3098735586715959336,5085090921230491426,10511378486342320944,16068994232248969991,12817291821333739921,13741255076371693568,9805378382214174718,2157823112015089841,18206376723634996152,12683188310310849280,13821477711260953347,17311046625947885040,4400018008517634333,4414446098093997209,17950770527627551712,49568311794589440,799531254879338503,16091562019760688281,17801381559399824769,12732859457311812125,14396895081488910080,13189820272131301244,11664167692174221168,462214874562519045,777609808412095238,4621730456662059,483405028976597697,6012563643462434560,2236975146494730419,13042602614111438868,826186520440039008,12682333031214227370,2237059722266062848,2157852296238309882,3348925182071934040,12698874670716507749,18059961203493051888,835401864715155997,3132005724071828491,12838367425605629710,3127300616523986354,8265059032022322165,17817158714012121359,12808431335511935517,8825606242020651458,18083291602410238650,14361040711681324099,14000679819419039600,8337682810953643444,13886806698700693367,6046678397121687780,2788489393075544755,6304412437566335755,2158397629438256683,11722917156343690490,12877887762995838410,3130773382409077424,3459961074544680439,4629771593206400064,5120015395784245312,8880543211989103328,1165309721190533040,13002137660525924400,13002137620488433844,8582486451721133940,12759054274170990859,1373899982294317847,289428036725904913,3321736863664047108,13351925024367489503,693949567383956]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w522,w2,w3,w0,w1,w4],[w2,w283,w3,w0,w1,w4],[w31,w2,w3,w0,w1,w5,w4],[w8,w31,w2,w3,w0,w1,w4],[w45,w31,w2,w3,w0,w1,w4],[w31,w2,w3,w0,w7,w1,w4],[w24,w31,w2,w3,w0,w1,w4],[w2,w3,w205,w0,w1,w4],[w284,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w523,w4],[w155,w2,w3,w0,w1,w4],[w65,w2,w23,w3,w0,w1,w4],[w65,w2,w3,w0,w1,w5,w4],[w13,w65,w2,w3,w0,w1,w4],[w8,w65,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w5,w4,w162],[w8,w2,w3,w0,w1,w4,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 958 [2157538972583003364,5423595399215703115,16016283043472191967,6102910888335791584,4950586306742993726,5860385174892868683,6293698545590555991,6558560764592281171,6579792413264125424,392628394875640651,648800852122988800,5899569405401698175,1125651445968732673,4630619106648992512,17324005278634538992,1116883889885417207,13483208501284773360,4049645653393006455,266613652273185811,30248917803969083,3106904300444315649,3316531828080816272,12948104787139997755,4626393430933783638,7425855738225942340,16130519422932672426,17334372562733612209,12889397126432319245,16941969395225200384,10049139522133684711,6032348733611848788,3779706473116296807,13813066739177964347,12817027951544245747,13442017552240702393,16102255094379804536,914757850042219361,2194299164025123039,7743782189341812491,12817010474267661925,16390696600651822778,16069338111108096191,12086159832174133953,2159325646431955579,6334952106202855244,12284596828750361975,7790647987283030289,4512624295622566209,8466386173047201553,3110592193800168279,8470177946264868619,3740938413372926551,3771331969522554163,12256396423313430366,8535538675142600634,2158264265037722966,9125831421452214188,247824504986105685,4277743846051352835,144189143121595147,16070363368122067486,16108163252442107073,11077584176499360193,13491308797987896283,35397537548695667,17014023472452713403,919261049070297607,1070620427190452927,3555140010218597818,16155611649624078083,6606795075830721185,2157256176693175904,3106898360805687340,1058348377940549419,17525809283928809216,4914331848738811165,17654388350607109107,2473968361393241373,795795715252820097,2157272531338264635,4854068902891551773,12682290425933873219,770144879513856774,13774470191803066559,5958269805470453768,6957249918085756262,4913473174827984390,5767264903763789491,7351669738376824166,482694541298495595,15122806145894182928,16080508050117359293,575045580622192]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w2,w285,w3,w0,w1,w4],[w286,w2,w3,w0,w1,w4],[w2,w3,w0,w108,w1,w4],[w524,w2,w3,w0,w1,w4],[w2,w3,w288,w0,w1,w4],[w2,w289,w3,w0,w1,w4],[w2,w3,w140,w1,w4],[w2,w3,w0,w1,w206,w4],[w2,w3,w0,w118,w1,w4],[w142,w2,w3,w0,w1,w5,w4],[w142,w8,w2,w3,w0,w1,w4],[w2,w3,w291,w0,w1,w4],[w192,w2,w3,w0,w1,w4],[w111,w2,w3,w0,w1,w66,w4],[w2,w3,w0,w1,w66,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 861 [4630848587393221681,12788834348308643904,16073662431801448727,1814412316002119633,5446181527162576686,461108918383666838,16068851925017850079,7376906986627009233,289360950124241763,16187922722399872004,5451341215156739570,289891356203436811,4831311489120552116,337803387984954292,16275743100101161183,2157509965134044657,48728103536680782,16085483907587690975,5455844835467770736,1006753233862867835,3906844875654843319,797197271710217702,3103152895209955807,17777876755172585695,4629812799921899277,16592434499997185099,6967071578491210497,1005064388297583390,18318363751959907271,7070790082051041803,17447695354458450494,11954416112355151389,13450576423549314590,1273988665813138343,16073662242951667185,16620005164145777889,3306168938219503157,6803357845257380319,18311058506790244323,16275774934903287986,5666062827529482536,7148090475922762363,17428669005699212222,3017938670117133810,2158264768034828767,12086159998122583663,13487126616646002206,14852292276584837665,2512478617579211042,16091112919640694571,3618890650670478833,3148025974461767154,11152475091647411,15790301057422252834,3847850904840419854,17880174180619956786,4364587419169889821,2157420135938260009,4913434829363290639,7360290251197851315,7710725700753249974,306319554286218016,6053968214424225347,17297605847651836932,1495358630842141,16068858248887251067,6198645595343687153,1005792603676282355,1546799379165694935,1707164718631110211,17370945741808308603,1459502048556941357,16231049199301443652,5446362751530111378,4924533744623768761,3311241162973774852,3766497061397984288,13406735870476961334,289187180314932644,14142063974455919796,5405573366594364465,16071943006070702256,797382453763310594,13335036403731727071,5445125793578545844,13334973455377836923,6149512820982091636,55998067]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w111,w63,w2,w3,w0,w1,w4],[w63,w2,w3,w0,w1,w4],[w111,w2,w3,w0,w1,w5,w4],[w8,w111,w2,w3,w0,w1,w4],[w2,w3,w202,w0,w1,w4],[w13,w2,w23,w0,w1,w4],[w8,w2,w23,w3,w0,w1,w4],[w8,w2,w23,w3,w0,w4],[w2,w525,w3,w0,w1,w4],[w526,w2,w3,w0,w1,w4],[w2,w23,w3,w0,w1,w5,w4],[w2,w23,w3,w0,w5,w4],[w2,w23,w0,w1,w5,w4],[w2,w23,w3,w0,w7,w1,w4],[w24,w2,w23,w3,w0,w1,w4],[w6,w2,w3,w0,w1,w5,w4],[w6,w3,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 943 [4629775497513938420,2180308327547057227,4921214257435207221,13063617608881026659,17366808582132315476,1169796495585533997,17921991943248224059,289169867822875793,6072193992668955828,9236302920399127668,529739063960863455,6104945453006189493,6158484856720636191,3310428090654523648,206931387032309776,4632236850678722563,12695067083603566464,15000913118304666335,2515820047516483,17337697678412230128,40260791655075336,16073068753050756688,17529193100120981522,5767351537306230829,702289966793753958,206948980145123504,63100904135486474,16088066843226532287,1158344584815593793,4616207214823993360,3779070137303807051,9100442670002881588,16258265003592651239,2238731987496014085,2162258329342124309,1153236110585950523,2387349330814112224,135739731561935793,2202726348354732318,11392240180461965794,16149367385970906089,1707164717255040597,11232348122565939579,3838550346600408350,8887771766607668497,1153450530314736933,10456883393087967323,13356358270820884881,1225002338262050197,1237939587849781504,2396246988531274129,12801468411143098657,6779573378841973267,6779571453344014352,7932830019253825817,2172961681253593369,725012405390860033,10511167378360843017,193814410598473472,1085403571244634847,13199953698086687130,15072980685871459824,3141840436838116129,1126173872506247695,1359870557119640218,2315659385372848686,4253034376835048114,1520160978721935839,7360354197489194594,1301860109451875622,13347295103876545314,809273696704433048,1306362947643861760,8121998090361870603,5814722325419002731,1004917424957105510,14811126997784441416,3151353817592568760,13488894352066609153,12789950244475631803,2157983690875056571,3310207522691842187,13500980224856350546,581772551995065055,2512852658835366623,15829512838253260280,16118996568662540507,16297956112092494882,13668901763741059064,17663926477096399547,13772816607870738989,17878028346189884923,3139340945860791104,3665791776712635103,3665793975729729011,17586423722471009781,4679716874721372992,12974660494420932776,9452478037964570865,3665696532833841887,16108305903562650298,16109150329298091314,66]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w6,w3,w0,w1,w4],[w2,w3,w0,w1,w5,w163,w4],[w120,w2,w3,w0,w1,w5,w4],[w11,w2,w3,w0,w1,w5,w4],[w11,w2,w3,w0,w1,w4],[w11,w3,w0,w1,w5,w4],[w11,w3,w0,w1,w4],[w13,w2,w3,w0,w1,w5,w4],[w13,w2,w3,w0,w5,w4],[w8,w2,w3,w0,w1,w5,w4],[w8,w2,w0,w1,w5,w4],[w2,w52,w3,w0,w1,w5,w4],[w2,w3,w0,w1,w5,w4,w33],[w2,w0,w1,w5,w4,w33],[w34,w2,w3,w0,w1,w5,w4],[w34,w2,w0,w1,w5,w4],[w45,w2,w3,w0,w1,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 1009 [16087134392897507299,3310500727497816114,18008281024139812644,16101545103463502893,4629773182138583106,16068984757710535680,5441669630813831793,10304992418700263451,4818719081192435845,9358348363381604874,3310752943763593601,14136227485212981428,13637707943723599899,16068873276065166001,3247095946636398146,1346783035441344512,1457884239737019,121804812684650736,3311591442176740015,13970100270840153186,16068856389886402318,1061734269356802386,5971492441529498699,4901097150700451698,4847197540534469684,4991754495987041039,4950656980445316160,4918654131151273796,16680853211875591239,1945631102627303169,17663926613767293888,17317798451811934765,16069050730744407341,5971640420923345426,16071467865134673400,1998519801495718482,13567968798878252059,3310145845247876028,15361200794688760757,16107112170089501407,14935260499560906850,846759224578375492,1598197808847777980,14360779353711463356,1396924537272923323,10453638762632122384,2383920288234758879,3665696098288558815,12810474510886186504,11232362471145755122,1179406208928867039,3320806673235501073,2875848606358171929,9300245051784300574,14280782627209404194,9596599094293487494,17487943493153306651,10993534872605540295,9809603246800575259,16069117069236134623,13199799276784291426,13293267363640092659,17415902648316168886,17808041321796680562,8443670214629401389,3403560431425860287,1983865578002231991,12805756202519820079,17488518263041118706,3310163387048441963,10496502245804400451,8277352725685121425,6625324540281433585,7372698155741174769,577097230163544101,2455051307487116152,1016443707673679912,2969892997134662025,8277370589192203305,3311699829417226788,7090390751894709863,12804216704839275910,16105485754979890873,2493750843375387954,13218873713815100315,13204799346248519158,2482624664962630065,3313161965133306795,17776308797483721351,8277346784873977645,12325132970819975866,17895241283424935851,13452912528943066087,17378011182590332954,1189759504299976493,3759931962274414610,1635205985445941984,1542009076968434465,10491892941391932912,2895241377345114511,10352556337449118635,10533339106277787905,5971506211777360607,17406291129971902906,1799954517997451544,12352004246237457193,11000924035757027877,7090219570113423401,16106032424334550405,2414516736914621506,10993534845335382034,6224649064159449627]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w2,w3,w0,w7,w1,w5,w4],[w2,w3,w0,w1,w5,w4,w58],[w35,w2,w3,w0,w1,w5,w4],[w24,w2,w3,w0,w1,w5,w4],[w2,w3,w0,w1,w19,w5,w4],[w2,w3,w0,w1,w19,w4],[w2,w3,w0,w1,w5,w4,w164],[w56,w2,w3,w0,w1,w5,w4],[w64,w2,w3,w0,w1,w5,w4],[w64,w2,w3,w0,w1,w4],[w2,w280,w3,w0,w1,w4],[w13,w2,w3,w12,w1,w4],[w2,w3,w12,w1,w4],[w527,w2,w3,w0,w1,w4],[w13,w2,w3,w0,w1,w73],[w2,w3,w0,w1,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 934 [8205289899786828687,3312734934478298611,2751131280747841364,17431169725693525373,3311186441838483501,10893634312421487329,6561319798267775851,2500257428981767037,5960063493128463026,17487972946166096053,147412810055771181,17443042455382532274,1006698411578259501,17704412888113818500,10965687316700627981,2500098311796304169,2501017484290553131,153779372932080911,11034288725267917744,9430458652218436287,5496957786995143212,16101713869557871327,4261445534406048850,12391004472055343906,7377549484997918555,12806830153668621611,17883214864734936962,2743063994844551467,12613312806674389078,3310903356924228274,1005255852479920004,12876619464253246392,16081149264569348784,16120650215089093504,7301093844256435072,13478063877995718187,14064173407266811376,17461264876385682143,3102893274640143661,661457496872854239,13814279453060832895,16937909265549470598,6607050837122027408,3108066670840707855,9374574619044225579,6854015900057858645,13483202866283224564,12851903230224188725,961056050699243301,3338982476622483669,6320058084346895963,5860965489430584094,12839184761010793973,16081148687183719928,2486612813758464658,3106226098915148418,10583214698186639387,17450079329659818644,9396234587248023341,2461974947506037330,2869121890014273963,16123500135947852559,17866956164645649970,12856407118049703213,12817893826650354214,17332201219812647458,17908443932883183917,1118632279830751277,301170331701923723,9345077938914254728,12804492105974555314,6353219124819876741,16088356870852388901,6161756977922070674,2690097402470946741,16080995045098238600,9404179189363268785,17502495712626455525,10511294057823983661,12991552605762174534,3756270662998850375,72340173968663636,1157726265164890369,5056963040800280593,16256074847880766175,11385400029407797025,1302025374303097569,10583195246330898705,545462230945040652,3310587253083918815,3313966387699048262,11498498634222215657,11736144346367435487,3551701774138269586,8869759978629579073,5842592658784909585,6332375905240749599,1230298063002571025,16215507297731875088,1249236460181315473,3321932564051091954,10453172591209168409,10378842144991470206,2188900180579130864,8803958199019475345,7568596012022755814,1583386847]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w13,w2,w3,w0,w1,w54],[w2,w3,w0,w1,w54,w4],[w2,w3,w0,w1,w54],[w13,w8,w2,w3,w0,w1,w4],[w13,w8,w2,w3,w0,w4],[w13,w8,w2,w0,w1,w4],[w13,w2,w0,w1,w4,w33],[w34,w13,w2,w0,w1,w4],[w13,w2,w3,w0,w7,w1,w4],[w13,w24,w2,w3,w0,w1,w4],[w294,w8,w2,w3,w0,w1,w4],[w8,w2,w71,w3,w0,w1,w4],[w2,w71,w3,w0,w1,w4],[w122,w8,w2,w3,w0,w1,w4],[w8,w79,w2,w3,w0,w1,w4],[w143,w8,w2,w3,w0,w1,w4],[w143,w2,w3,w0,w1,w4],[w8,w2,w3,w0,w1,w4,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 963 [1594156487218888977,1613096883497859358,10583914326714816033,16794224351983301601,2157382942295399975,6004515808823078981,1304101146466473300,1253482791129469202,10787622016525399333,6149582988785310043,5921765471674520153,17334462653466023250,1522305361333212445,1919341678454315289,7058752697462828530,6152465292549775865,1157447175518229794,1737706520144234782,766420219829870369,5033637759232798,14407773740279602689,11736117975099973921,2203069028332809724,2171272803969523774,16072008508653830625,1161105031847345570,17490735066736883984,16078248890257059783,17563936150933190818,16301642058618870097,17305930049971680945,5906800299588197661,1347178517387973919,2673645190331830288,1004903712448389650,2314885440197398740,4674500067983360512,12889070415202820765,17501580986065429136,4473269934425778989,2383445299966860816,2876003582675171809,17448552106923161390,3311468297469484875,14480570776569762504,2990219856854188498,1635615197394769087,2457608539664933394,3108087098092000447,5937457769250730466,2475672605132027685,7084921195475341535,17450060766273426022,10439230871518214957,12838595895853494817,3107924505887711776,11023959245665075746,3310293825850704313,9223858744833835147,1962226968338806891,486463563907401742,13528767298445651443,17832480870409958580,13767505176252427053,842981343040833803,4750100242038124546,4858900564454293582,4934616656396894276,7233999553374224884,16480044146954068036,50066390878527095,4254972419258727568,17775722791130103919,10354583719871834925,8610884363170087152,3970589899358315,7124689310250447748,877621453022809022,9494396345292800735,12731711097254545432,4268154932633413315,2232934590491012592,9638511929546802722,11181866590459272089,2429047378197360120,12862937504372617858,6004516920007701427,6581928921742233813,4259942527082517077,2716333726395730699,6174968482642155560,12332740080131599150,2466017624187789163,17665002740214062888,2172619592025914653,4111209838408311073,1313682994476158450,8715]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w208,w8,w2,w3,w0,w1,w4],[w8,w2,w3,w47,w0,w1,w4],[w2,w3,w47,w0,w1,w4],[w8,w2,w52,w3,w0,w1,w4],[w8,w2,w3,w0,w1,w4,w33],[w34,w8,w2,w3,w0,w1,w4],[w8,w45,w2,w3,w0,w1,w4],[w8,w2,w3,w0,w7,w1,w4],[w8,w2,w3,w0,w1,w4,w58],[w35,w8,w2,w3,w0,w1,w4],[w24,w8,w2,w3,w0,w1,w4],[w2,w3,w528,w0,w1,w4],[w2,w52,w3,w0,w1,w110,w4],[w2,w3,w0,w1,w110,w4],[w69,w2,w52,w3,w0,w1,w4],[w69,w2,w3,w0,w1,w4],[w45,w2,w52,w3,w0,w1],[w2,w52,w3,w0,w1,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 1005 [2865097651894887810,4262871310795357330,9422339074790376159,2911047339313171122,2427919251888849631,7727101598378418027,16094558210105107167,12406839190069847184,1735773519880826988,11045374922165742376,10439180694118408555,15632622382945471988,2187418139115202671,16531527987736207211,6221774933064621553,7721811746653100837,6320093159842045781,13066545561411589467,14712682624579424741,17330659634991537669,1153297971662459227,2394525981715009793,36566531774176241,7084463177658476748,2765867179917138022,2414213103398889574,16078327918343889185,17454580737240112834,1295961310368013357,10453137314567550641,1635334573041693073,16243100010232801707,6369820926745372962,1232747708857385093,10962359663139907109,9332040216264976425,4260601021146931489,10041720105214872695,5918100884514125144,17324225943915882043,1568061066942580509,809279807615590203,2454051935045106443,2051120503895821115,2464891720021619243,822788937654949477,7719487666925871212,16078784013943234315,802242938595873234,6203341196977398306,2865097650464621144,2572271827012476690,6582920304874976178,14042034206027358859,4259881548592837564,3129363405114251,4261086502506234219,12732435570068228923,816951580611704245,10439075016181199467,5034533186162636469,1157442779203454510,4934616656397013008,4921640494925950452,16480111720047850580,12759788528617354577,16074986301230225690,5842881830200669650,1542013729226615057,16115319760665768192,15194880786960157521,1807386370661630006,1351843020971094297,5833757023473483958,5833586025207403791,10740900089740572601,2442396121672536306,1087006740803048998,96375566237045093,3310446517995765776,1518020743857824093,16086928459797453201,14101544982856939730,10050793817217676819,96091141531835167,887736046216486672,1522304747152908767,2394526349410769177,2250530075140805343,2245521557648542619,7384608593236088155,7376339704114392662,6780119620022513174,10583826798760301033,12478900719500260065,15194979537019561441,28267]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w136,w2,w3,w0,w1,w4],[w2,w3,w17,w1,w4],[w2,w3,w0,w7,w1,w33],[w2,w3,w0,w57,w1,w4],[w86,w2,w3,w0,w1,w4],[w2,w193,w3,w0,w1,w4],[w2,w3,w0,w1,w529,w4],[w2,w3,w0,w75,w1,w4],[w34,w45,w2,w3,w0,w1],[w2,w186,w3,w0,w1,w4],[w2,w3,w0,w1,w161,w4],[w2,w530,w3,w0,w1,w4],[w45,w2,w3,w0,w7,w1],[w35,w45,w2,w3,w0,w1],[w2,w3,w0,w7,w1,w121,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 870 [8882298325496448614,4957669291945838516,136289853072289268,16158460148776301540,2182871842064641523,15194994094962009270,16104680812864266110,1021739722053415841,12889065132393967090,17430827412897934832,16086345440225599021,16599755797812831458,17822814644909160225,12834809286986395181,17377107134823861029,3310341825245449773,9175615896514589335,12733284413588485565,16099917742981611365,8122008706393991906,812675121175482591,2157425458410665075,797712319053195082,3111408041029984013,12046553352491443515,3311186632365535967,8866291402006455964,12732722553992306443,3099600683957969840,13271838799739253875,13237969712671560274,3312932391327545266,16102427913285478078,16081071559630616400,3107679503768778145,2193185806773220063,16606194553009679211,16617791447818448370,5166837429059141955,3311347347068568699,72340387136947438,7053958517770781407,10405863742755956299,3116551071727617712,1237101839545951235,16590147295709434123,7569973426825066161,1005067673816397497,287780198607731049,232789733839671297,2157228293206453748,3310454796559188090,1093795346328268007,16133914703520052287,17502742127181894274,10050793641883672365,10921474542943047903,16607320453661384587,3342021027010912351,7376984502530158185,72586618675485077,12890433411253395806,7220084197297615940,4920099559452193892,4919042258755580639,5426843452338029381,17429589669273974046,2160127891518235917,2603975251526888262,2388633546758706211,12877403566042636886,8873484206128291621,2496416916431155746,6148014193856425554,4769898466629787474,6583005973317829170,2473514893332484319,12860910686655881509,6207685550595432231,6560437592534646309,16510852995148746229,6205712164962264675,12834790489669849429,830898622632239280,5860786594787745547,6565774032374157653,3342073766449636789,6225704720777449695,3311590837207011551,8482416708435780312,10439165983057142239,6085864322765993401,3311675344140202932,6309312143767392383,8463771642904294581,7358414551955886965,5]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w2,w3,w0,w1,w121,w4],[w53,w2,w3,w0,w7,w1,w4],[w2,w3,w0,w7,w1,w10,w4],[w2,w3,w0,w1,w10,w4],[w2,w0,w7,w1,w10,w4],[w2,w0,w1,w10,w4],[w28,w2,w3,w0,w7,w1,w4],[w28,w2,w3,w0,w1,w4],[w28,w2,w0,w7,w1,w4],[w28,w2,w0,w1,w4],[w24,w2,w3,w0,w7,w1],[w2,w3,w0,w7,w1,w58],[w281,w2,w3,w0,w1,w4],[w2,w195,w3,w0,w1,w4],[w99,w2,w3,w0,w1,w4],[w2,w3,w30,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 902 [6189201658938176996,5766018076535292388,6319751473331969611,8598293368336096843,17500747720820999493,6973652873340723401,13066476695737554533,17500806676160533427,3311798489491385851,17678693100924065134,17604318037821222701,890290917816006132,3311594148512624839,12889100020757124607,16536705412231418805,5932847226116486578,801166510895027474,17890259467473606246,16072603091779383958,279217807930996833,5919208770134100016,16078088555698958546,16106757788964716834,960862295379826114,15599161846179498843,6968490438329611696,2748696753458258632,6337373183202932054,16124889923380310751,17511085105717950625,13068124870789775421,13066450079733626197,4275416055099028826,4464574858528064223,12742184721139950944,18262623799804482997,279065113254813557,12370079774185373176,12742285152556003541,14856800183481208149,6537737281019231871,6567744449136999093,7360397456641959346,16070294410653488470,17663488665440115954,4261956517291753261,6150671230735086885,1446802362636522066,3176754176709049875,7058567100924780817,1513303895642800401,1622104080334788881,11398032442889789201,5919227347791860193,2716444897555004914,9430292248218432859,6581264161904605989,4275568809735443742,10729047289113768415,6150543053199594933,1158240736742860069,17500731428329560336,18132300591386194448,13411139861636747331,4564754435182764112,4464445066253169300,17755014260678059488,2184779843681061633,12962800479639382843,16552236191281492659,8482384724154803809,16605536241692368757,2739278238062893857,17502742022029378527,6322872850331332669,4464892378606164795,2395341130745439745,4918287310879057494,4940717296663901307,2160008202985813556,2182871867293852874,16231308688090883254,12788834348310593793,16590153909470828823,10657224360896445973,7143962946822379038,2484623268457083494,2819920088015184834,2159224771389125967,9430324460058097606,800467614691631656,17311259615912916507,17812086133987156454,15716990773590704445,7007023026003910247,15124808481751182834,3343595538908837590,509613023]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w2,w278,w3,w0,w1,w4],[w2,w3,w203,w0,w1,w4],[w2,w295,w3,w0,w1,w4],[w35,w24,w2,w3,w0,w1],[w24,w2,w160,w3,w0,w1,w4],[w2,w160,w3,w0,w1,w4],[w24,w276,w2,w3,w0,w1,w4],[w24,w2,w3,w80,w0,w1,w4],[w2,w3,w80,w0,w1,w4],[w24,w2,w207,w3,w0,w1,w4],[w2,w207,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 627) (nx := s16_x_6) (decHints s16_P 594 [16581777060292085350,5166837429008875843,3910307776856081531,13123008958134498022,3622919912587157092,17734602605047373639,3067196735519879351,2860386364757827374,2387684206580724347,7039321632432676453,4697607566617383135,12759065418775203857,2238591110212582167,3310956697033469547,16104425186766677549,13334589938021038099,10465785771059533158,6177690602710773237,17801447736328904539,3134135060609349901,2500072999680385503,8377228961618017083,8456445861774971765,824815326945735141,6225512243444544951,2160008193077892469,4918005839828436218,7233964370194576459,24171956558648372,6158484604053480629,11919716160824882503,6566442535765890490,9156087862346017566,6155107166493782706,6175862608450991467,13191322601153439067,7070188886372865392,2669321054910304438,4464057356535067272,13166325580041483441,9393138715818635440,6163091286707593090,13094134244271936802,6037181635846745991,6174634885455947301,3315739309036939311,3397239486698044914,6135410505681080664,7360485270545173362,2689305738896368907,6187978959575323413,1232042024106857728,16235865201176221206,16812475439023402483,5383505]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((((s16_d_7_0 ++ s16_d_7_1) ++ (s16_d_7_2 ++ s16_d_7_3)) ++ ((s16_d_7_4 ++ s16_d_7_5) ++ (s16_d_7_6 ++ s16_d_7_7))) ++ (((s16_d_7_8 ++ s16_d_7_9) ++ (s16_d_7_10 ++ s16_d_7_11)) ++ ((s16_d_7_12 ++ s16_d_7_13) ++ (s16_d_7_14 ++ s16_d_7_15))))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 s16_l_7_1) (LevelN_append s16_l_7_2 s16_l_7_3)) (LevelN_append (LevelN_append s16_l_7_4 s16_l_7_5) (LevelN_append s16_l_7_6 s16_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_8 s16_l_7_9) (LevelN_append s16_l_7_10 s16_l_7_11)) (LevelN_append (LevelN_append s16_l_7_12 s16_l_7_13) (LevelN_append s16_l_7_14 s16_l_7_15))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 259 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w48,w2,w3,w0,w1,w4],[w2,w3,w21,w0,w1,w4],[w49,w2,w3,w0,w1,w4],[w15,w2,w3,w0,w1,w4],[w14,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w37,w4],[w22,w2,w3,w0,w1,w4],[w31,w2,w3,w0,w1,w4],[w65,w2,w3,w0,w1,w4],[w2,w3,w0,w1,w4,w162],[w142,w2,w3,w0,w1,w4],[w111,w2,w3,w0,w1,w4],[w2,w23,w3,w0,w1,w4],[w2,w3,w0,w1,w5,w4],[w13,w2,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 259) (nx := s16_x_7) (decHints s16_P 961 [11780070493121802979,3905533605584753459,4168894479341657907,2387401420095875614,8138917186318170090,4195735106176865331,6051325191105295412,8126181542569378544,5168579472022774512,4105663565414528319,17611154827460670653,6049811653412077525,16362131043356327802,3720953196298064882,3702859707039610355,4515390532165523699,8714580662787560432,4616093932886489066,12086137426065833965,17004342929929489275,7423890248554247156,14119698337862776676,4873726254852055971,8002983545043329347,12204659741245384433,8164930876989634911,2176206160001180919,11780070493112627407,3575632937035906867,16887993305076240174,8571282145873450737,17699039490472538783,11791342205182320518,17743976164083658547,10876320620367528772,17578855515326282224,4586704851990242544,13435350925300419495,3691390352083612663,7450231378365871951,5544831903106041076,3980957372858741555,3949584536545998387,8057776253357386270,11434409943630865146,4968797472942586703,17308165328664872767,5439125393962741789,17826487273402873407,4195729977515824070,11548148004723904323,17325569802427720698,7203014637290667993,16422085209369231226,4013608828652481011,2158125795060720507,16869981444827460449,7372866526597023729,4846812618631298725,7377800208362742691,283755423866055263,16497502187294169072,1006169279082635487,7379066737489274394,16373666465635821179,13236611180492205302,5400717333611379511,11961840119049417523,2207298265733067294,6867372607583872678,13239030026281844493,17597814237105006068,4846405165613305732,446813158397682595,7372778520181366698,17756109323797964277,1370359837848132261,391541623626924493,1090980525654345679,17888183033477480214,2744422250651533093,16096742448857166303,17464717400159942449,4582482543976194355,2968399474401575928,4544959059926916594,8027369342025802237,2158265587809094905,18032381150956216259,17384421245402215197,17311664289557193757,16096742426470801242,12644689931317147441,4746682904106474232,9199440349688503800,1021326928634977783,17847590460105567355,2157595718111748026,2158989066309328677,16069720534541006421,9507731114425260113,10930653540443054321,7492390949930750431,5899481667513534383,18325673713540915052,1220739452169614621,15199845488659591535,1121842773631175408,1593702175894290198,1468700287768355295,17730555251667183743,17448741419216742752,30237]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w8,w2,w3,w0,w1,w4],[w2,w52,w3,w0,w1,w4],[w2,w3,w0,w1,w4,w33],[w34,w2,w3,w0,w1,w4],[w45,w2,w3,w0,w1,w4],[w2,w3,w0,w7,w1,w4],[w2,w3,w0,w1,w4,w58],[w35,w2,w3,w0,w1,w4],[w24,w2,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 259) (nx := s16_x_7) (decHints s16_P 620 [11969997583372804575,12627075066500964831,8880107866337090296,2159545513666362428,16930990457828270038,6899781200019660278,11472060111341478908,1437069509992097527,10012415828779319647,6193120048364517807,17686162708198814175,9736210037899934821,2157278815342653919,819391253802201271,7374192551458729737,1972461950350352150,16077131450714813823,12636944285894048593,17403067783432999679,12634398058402428701,17756390794748081663,9067831785427457461,7146763616902576093,3301944617093522278,5052461143670997471,3404265578765251039,17788425152461987177,7473296311424792605,3343221093948490207,7458488074707042783,8892276541522076518,7388188132817636854,1004584288090856950,2188823018433712218,17906056480544625041,1006176413346584349,7323098637679851866,3663104043060966750,3397883984450901606,12636117450050625369,17489165856616341293,10589569905796288290,6225621749950772383,6858210234279601586,3416686063810228054,3415578949908100537,1107746829846181209,13095375991416546813,1809867134578573813,8427817898725249503,13095376272422796111,5268632943210119669,17839285241558438367,17701712768087853341,7052561120931866141,17682400833443405302,6638124961145943307,13976177907223764859,15130264432189120358,17809906210481708534,11094484604302055320,3283651221342334567,7526041799621005933,16109902732597518126,11664154615907967462,2159048756742749024,2158969038317020873,7361729485004498458,17760903588562476534,8831403178523059859,8777364626074466623,3219837609844875750,10664385238192976351,6217815181806007838,17892615097803218419,9952387080616376861,11664228605699774303,2259535254697877339,2297113022582580845,2259500595327992049,7376456071233088765,11753828913625420277,6517235834183307743,2257918730578294118,16097669913704003181,25761]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := (s16_d_8_0 ++ s16_d_8_1)
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append s16_l_8_0 s16_l_8_1)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 24 = s16_d_8.length := rfl
def s16_d_9 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 24) (nx := s16_x_8) (decHints s16_P 30 [15125259152659455917,3453663866758690009,3442437930595586800,13534319239490423794,1035781666610804711]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 189803780549792
def s17_R : List Nat := [0,1,2,3,4,5]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17),(5,17,49)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (4294967295,10,[0,2,1,4,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(4294967295,10,[0,2,1,4,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[5,10,15,17,22,25,39,43],[1,2,4,8,14,16,18,20,26,30,31,35,38,41,49,54,57,59])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,1024,32768,131072,4194304,33554432,549755813888,8796093022208]
def s17_QM : List Nat := [2,4,16,256,16384,65536,262144,1048576,67108864,1073741824,2147483648,34359738368,274877906944,2199023255552,562949953421312,18014398509481984,144115188075855872,576460752303423488]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 262143 8 18 262144 (ofL [18014467229220865,281476050456576,64]) (ofL [1152921504606846975,1152921504606846975,16777215]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_10 : List (List Nat) := [[w2,w3,w0,w1,w4,w531]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_10 : LevelN true s17_T 10 s17_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [192480]) s17_cfg (LevelN_nil true s17_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 11 := lowSearch s17_B s17_l_10 (by decide +kernel)

def T_raw : Nat := 189803780549792
def wit : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s17_T) (V := 13) (p0 := 10) (p1 := 14) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) s17_B (by change LowN true s17_R s17_T 11; exact s17_L) h hlt

end PEqualNP.Outside.V_meta_128661__k13

theorem PEqualNP.Outside.V_meta_128661__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (189803780549792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (189803780549792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128661__k13.upper, PEqualNP.Outside.V_meta_128661__k13.lower⟩
