import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129490__k13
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
def w1 : Nat := 12297829382473034410
def w2 : Nat := 18446462603027742720
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18432388630850633676
def w6 : Nat := 14757395258967641292
def w7 : Nat := 71776119077928960
def w8 : Nat := 18229723555195321596
def w9 : Nat := 18446744073692839680
def w10 : Nat := 4291624908
def w11 : Nat := 18432107379212156928
def w12 : Nat := 18446744073456906480
def w13 : Nat := 18422818335611355050
def w14 : Nat := 1084258154755919628
def w15 : Nat := 1085086035472220160
def w16 : Nat := 12297641735351828480
def w17 : Nat := 18442521884633399280
def w18 : Nat := 67555025218437360
def w19 : Nat := 18229445395933298688
def w20 : Nat := 18446462603011031040
def w21 : Nat := 18446744069431296000
def w22 : Nat := 18379188984066604800
def w23 : Nat := 278159262022908
def w24 : Nat := 16711680
def w25 : Nat := 71777214293606640
def w26 : Nat := 4222124651642880
def w27 : Nat := 14355223815585792
def w28 : Nat := 17361641481390850044
def w29 : Nat := 1085102592570167040
def w30 : Nat := 23925373025976320
def w31 : Nat := 18446744069417926656
def w32 : Nat := 18446744073706209228
def w33 : Nat := 4294901760
def w34 : Nat := 14771750482783227084
def w35 : Nat := 12297829382461893120
def w36 : Nat := 252448524
def w37 : Nat := 18446462602775101440
def w38 : Nat := 17216961135462248174
def w39 : Nat := 70932776479359228
def w40 : Nat := 18445899635894321148
def w41 : Nat := 18442240478376099840
def w42 : Nat := 17365863605790044400
def w43 : Nat := 9757796331596458
def w44 : Nat := 18446744073708568560
def w45 : Nat := 17361376567555522560
def w46 : Nat := 18446462598732840960
def w47 : Nat := 18432388626559008768
def w48 : Nat := 18422537230001766400
def w49 : Nat := 18446744069430313200
def w50 : Nat := 12297829379620864000
def w51 : Nat := 252641280
def w52 : Nat := 18378908608601456640
def w53 : Nat := 18446740762289765628
def w54 : Nat := 12249978636421081770
def w55 : Nat := 18375811284345290496
def w56 : Nat := 12288071586141437952
def w57 : Nat := 12297829382304735394
def w58 : Nat := 18374967941746720764
def w59 : Nat := 47851476196393130
def w60 : Nat := 187647132347050
def w61 : Nat := 18446744069667225600
def w62 : Nat := 6124988953138320640
def w63 : Nat := 12297829382461893290
def w64 : Nat := 11575001642111773354
def w65 : Nat := 18432388630598185152
def w66 : Nat := 18158791861047721212
def w67 : Nat := 3689292520605548544
def w68 : Nat := 4294770684
def w69 : Nat := 12288259087233755784
def w70 : Nat := 18446462602775298048
def w71 : Nat := 18374967954379960560
def w72 : Nat := 12659524727630441130
def w73 : Nat := 71776849222369450
def w74 : Nat := 18446462598736183296
def w75 : Nat := 18446744069667032844
def w76 : Nat := 1084241610541891584
def w77 : Nat := 18446727516610621680
def w78 : Nat := 18230567980125650172
def w79 : Nat := 18374966859415944960
def w80 : Nat := 18446744073706143744
def w81 : Nat := 18446742978476179200
def w82 : Nat := 18446650250148948650
def w83 : Nat := 12370168451504515754
def w84 : Nat := 17578658688232845552
def w85 : Nat := 17362220992485851136
def w86 : Nat := 18374686483950796800
def w87 : Nat := 17361641481139384560
def w88 : Nat := 17294086455919964160
def w89 : Nat := 18374686483949813760
def w90 : Nat := 17339139675023015850
def w91 : Nat := 14762180333572836556
def w92 : Nat := 14758239683897969868
def w93 : Nat := 18446742978492890880
def w94 : Nat := 18445883091680293104
def w95 : Nat := 1085102592319488000
def w96 : Nat := 9570295239278626
def w97 : Nat := 47850746051952640
def w98 : Nat := 4291559424
def w99 : Nat := 6148820867675914240
def w100 : Nat := 49258851080274090
def w101 : Nat := 71777149870080240
def w102 : Nat := 281406257299440
def w103 : Nat := 12297922102227042046
def w104 : Nat := 12297829382472990720
def w105 : Nat := 17361658038221602560
def w106 : Nat := 12288259233262643882
def w107 : Nat := 18446744073709486080
def w108 : Nat := 17348147020308742092
def w109 : Nat := 18446462603024400384
def w110 : Nat := 1085102592570953484
def w111 : Nat := 71776119076945920
def w112 : Nat := 18446744009285042160
def w113 : Nat := 17363048856022282480
def w114 : Nat := 18446687779573189836
def w115 : Nat := 12297829382462548480
def w116 : Nat := 18085043209351393520
def w117 : Nat := 18432107379212353536
def w118 : Nat := 18446744073693822720
def w119 : Nat := 4279238400
def w120 : Nat := 12297829379611951138
def w121 : Nat := 18446462603026759680
def w122 : Nat := 16208702384077070576
def w123 : Nat := 12321754755499010730
def w124 : Nat := 18206079296368868520
def w125 : Nat := 1083695196212432650
def w126 : Nat := 71777201409687804
def w127 : Nat := 12299236757356915370
def w128 : Nat := 18446743708637331370
def w129 : Nat := 18445618178097414144
def w130 : Nat := 17362485918937706496
def w131 : Nat := 17362485906068730096
def w132 : Nat := 2863311530
def w133 : Nat := 11141290
def w134 : Nat := 12297829379611951104
def w135 : Nat := 14355442858721328
def w136 : Nat := 18446744069415567360
def w137 : Nat := 18446727516609638640
def w138 : Nat := 18446744009284059120
def w139 : Nat := 17293822573129236480
def w140 : Nat := 18423099810588131242
def w141 : Nat := 17361654726817545468
def w142 : Nat := 14757451480089559022
def w143 : Nat := 14771750628812115182
def w144 : Nat := 24206478635564970
def w145 : Nat := 12297829382462504960
def w146 : Nat := 18436892453817352192
def w147 : Nat := 18432388630837264128
def w148 : Nat := 18446744073693757440
def w149 : Nat := 281255930036172
def w150 : Nat := 1084258154503471104
def w151 : Nat := 18445899635641872624
def w152 : Nat := 12297829382305259680
def w153 : Nat := 18446744073709355004
def w154 : Nat := 18446744073457889520
def w155 : Nat := 71777149869097200
def w156 : Nat := 18446727516357980400
def w157 : Nat := 1085102592318504960
def w158 : Nat := 13522827173100698538
def w159 : Nat := 1224997790627664128
def w160 : Nat := 3674993371882992384
def w161 : Nat := 1152640029898506240
def w162 : Nat := 18229445756710551636
def w163 : Nat := 18446462594437808126
def w164 : Nat := 18422818696388607998
def w165 : Nat := 17361658016762494970
def w166 : Nat := 1085102528146640640
def w167 : Nat := 14771750688941657340
def w168 : Nat := 18398892232440938240
def w169 : Nat := 844424930328576
def w170 : Nat := 1085102592318701568
def w171 : Nat := 18085043209350869232
def w172 : Nat := 281470681743360
def w173 : Nat := 17362485914911113216
def w174 : Nat := 18378344610675883788
def w175 : Nat := 12297641735340687360
def w176 : Nat := 18432388849843633404
def w177 : Nat := 18433233055780962252
def w178 : Nat := 18446462598748569600
def w179 : Nat := 1085086035471237120
def w180 : Nat := 4043305200
def w181 : Nat := 17361376567556505600
def w182 : Nat := 1085102528145657600
def w183 : Nat := 71777214278860800
def w184 : Nat := 18446742978491907840
def w185 : Nat := 9838263505978427528
def w186 : Nat := 723401728380766730
def w187 : Nat := 18374967589559402410
def w188 : Nat := 16208455062680240128
def w189 : Nat := 16932104043738360554
def w190 : Nat := 14770906057852898508
def w191 : Nat := 13902823983795978432
def w192 : Nat := 6144129543616877892
def w193 : Nat := 17221483504097755136
def w194 : Nat := 17294087486712115440
def w195 : Nat := 18442520853841248000
def w196 : Nat := 1081144286285725440
def w197 : Nat := 18229726870910074880
def w198 : Nat := 18424225710495236010
def w199 : Nat := 18225223193972244462
def w200 : Nat := 23644258826453076
def w201 : Nat := 70931694147600384
def w202 : Nat := 18375530908880142336
def w203 : Nat := 18445336677350834170
def w204 : Nat := 18374689782484697856
def w205 : Nat := 217017207094444032
def w206 : Nat := 6144317044709195724
def w207 : Nat := 1151813179974356988
def w208 : Nat := 18446462603027746572
def w209 : Nat := 18432388849641517296
def w210 : Nat := 2852170410
def w211 : Nat := 12297829382470806152
def w212 : Nat := 187647123434154
def w213 : Nat := 12297829382470762496
def w214 : Nat := 12249977906276641280
def w215 : Nat := 12297829379611994794
def w216 : Nat := 187647289633450
def w217 : Nat := 18432388845602340864
def w218 : Nat := 17362485918953435376
def w219 : Nat := 18432107379215499264
def w220 : Nat := 18379189048490131200
def w221 : Nat := 14355442855575552
def w222 : Nat := 17723071912712929280
def w223 : Nat := 11574438692158220970
def w224 : Nat := 187647121205930
def w225 : Nat := 16932104112457837306
def w226 : Nat := 17221746210067443438
def w227 : Nat := 11597033956761989360
def w228 : Nat := 17221708680643202252
def w229 : Nat := 67818908009165040
def w230 : Nat := 4923916827594409028
def w231 : Nat := 17149969068787297792
def w232 : Nat := 15982393049595305420
def w233 : Nat := 6124895494649937920
def w234 : Nat := 12321567108377804800
def w235 : Nat := 264913582878960
def w236 : Nat := 14757183328101338124
def w237 : Nat := 4500283913665788
def w238 : Nat := 18446462963804995668
def w239 : Nat := 18206079657146121468
def w240 : Nat := 18229726862320140286
def w241 : Nat := 18423006352099748522
def w242 : Nat := 18442521936173006844
def w243 : Nat := 18443366309563727856
def w244 : Nat := 281449206972410
def w245 : Nat := 18446744060824649724
def w246 : Nat := 18446463685359501564
def w247 : Nat := 12659529142856822446
def w248 : Nat := 2531904945526088226
def w249 : Nat := 14757451540219101180
def w250 : Nat := 3689345503322124336
def w251 : Nat := 18379189048491048960
def w252 : Nat := 9570149210390528
def w253 : Nat := 18446744073441177600
def w254 : Nat := 18445899631615279344
def w255 : Nat := 1085102592570949632
def w256 : Nat := 18446479147241770764
def w257 : Nat := 18374966859415748364
def w258 : Nat := 1152656574112534284
def w259 : Nat := 18446744069414780928
def w260 : Nat := 14636694497194224
def w261 : Nat := 281251890921420
def w262 : Nat := 12297829382304735392
def w263 : Nat := 11141120
def w264 : Nat := 17361641481390846192
def w265 : Nat := 187649982245546
def w266 : Nat := 12297829382304606890
def w267 : Nat := 4279173120
def w268 : Nat := 18446463629540720880
def w269 : Nat := 18446744073457103088
def w270 : Nat := 17348130476347162572
def w271 : Nat := 2861083306
def w272 : Nat := 3689348814741713712
def w273 : Nat := 281474724065520
def w274 : Nat := 71777214277877760
def w275 : Nat := 17506321826814554866
def w276 : Nat := 9982943851654580874
def w277 : Nat := 18446555322781750356
def w278 : Nat := 12369980804383309824
def w279 : Nat := 14757432788391882478
def w280 : Nat := 17361652519204354810
def w281 : Nat := 6076574518398440532
def w282 : Nat := 6148909172203540560
def w283 : Nat := 18085043209519168250
def w284 : Nat := 18379471558555009024
def w285 : Nat := 67253750442421998
def w286 : Nat := 17149970090989514478
def w287 : Nat := 12320347380615129770
def w288 : Nat := 18441958926089912302
def w289 : Nat := 66992066674950382
def w290 : Nat := 17216698429492559872
def w291 : Nat := 1229764173535182848
def w292 : Nat := 3684563667122271010
def w293 : Nat := 12250071364765024000
def w294 : Nat := 67553994426286080
def w295 : Nat := 18422724877122972330
def w296 : Nat := 4919131752989213764
def w297 : Nat := 14699762381299387392
def w298 : Nat := 18446479095702163200
def w299 : Nat := 17365598692207165440
def w300 : Nat := 12297917687000660730
def w301 : Nat := 18374702976624234240
def w302 : Nat := 17294102948594384640
def w303 : Nat := 1080880403494997760
def w304 : Nat := 280375465148160
def w305 : Nat := 18203831164456730622
def w306 : Nat := 12370243510352998126
def w307 : Nat := 18375812160518619084
def w308 : Nat := 18206082603493687210
def w309 : Nat := 264026835340886786
def w310 : Nat := 18422540537126585090
def w311 : Nat := 72057224687517610
def w312 : Nat := 17361376911152906320
def w313 : Nat := 12370261171258523390
def w314 : Nat := 18375812366677049340
def w315 : Nat := 1085099281151364108
def w316 : Nat := 24113020147182250
def w317 : Nat := 3674993578041422640
def w318 : Nat := 18230005030172097788
def w319 : Nat := 12297923184558800890
def w320 : Nat := 18445055228143861760
def w321 : Nat := 1085364194734243068
def w322 : Nat := 12297923201738670078
def w323 : Nat := 12298110857449810602
def w324 : Nat := 12297829743250287358
def w325 : Nat := 47851836973646078
def w326 : Nat := 18158794077250846464
def w327 : Nat := 62206846040867020
def w328 : Nat := 48132951173169322
def w329 : Nat := 12370169551016143786
def w330 : Nat := 4503530908942320
def w331 : Nat := 12659530225188581290
def w332 : Nat := 17651283647467484404
def w333 : Nat := 12587471548802117294
def w334 : Nat := 14767247029183696110
def w335 : Nat := 1082331758844
def w336 : Nat := 18445898553562562304
def w337 : Nat := 17339123482996306160
def w338 : Nat := 18229722472863562752
def w339 : Nat := 23925716623360080
def w340 : Nat := 14974412466062085324
def w341 : Nat := 6148914326164296960
def w342 : Nat := 18446743854666219468
def w343 : Nat := 17361641481139056880
def w344 : Nat := 1151796635760328944
def w345 : Nat := 67571569432465404
def w346 : Nat := 1151813179721908464
def w347 : Nat := 67555025470885884
def w348 : Nat := 67835452223193084
def w349 : Nat := 1084258154755915776
def w350 : Nat := 17362485918953570304
def w351 : Nat := 1085102592571146240
def w352 : Nat := 67835465108029680
def w353 : Nat := 71777214294589440
def w354 : Nat := 18374967954631622400
def w355 : Nat := 18378344559136276224
def w356 : Nat := 45599676382183594
def w357 : Nat := 11574813994990567424
def w358 : Nat := 12297829382304737962
def w359 : Nat := 68398419356614656
def w360 : Nat := 12297829382304694272
def w361 : Nat := 17362485915163561740
def w362 : Nat := 18443366322432704256
def w363 : Nat := 47851476195868834
def w364 : Nat := 12297641735183532032
def w365 : Nat := 187647121203362
def w366 : Nat := 17348991445239070668
def w367 : Nat := 57420895514005260
def w368 : Nat := 14355447150346236
def w369 : Nat := 14355443111169852
def w370 : Nat := 17364456230906163440
def w371 : Nat := 18446744069425725440
def w372 : Nat := 18446744072266754730
def w373 : Nat := 6149102338356608972
def w374 : Nat := 6158391016886304768
def w375 : Nat := 12297641736782413772
def w376 : Nat := 18446744072277852160
def w377 : Nat := 18422818335602441984
def w378 : Nat := 18379189048490327808
def w379 : Nat := 18085032171284918512
def w380 : Nat := 16544214028044
def w381 : Nat := 281251638476748
def w382 : Nat := 18446744073709289472
def w383 : Nat := 4294705152
def w384 : Nat := 18446462598733037568
def w385 : Nat := 281462091612156
def w386 : Nat := 18446744069667028992
def w387 : Nat := 252444672
def w388 : Nat := 18446744073457041408
def w389 : Nat := 4042457088
def w390 : Nat := 18446462598985285632
def w391 : Nat := 18446479143199313676
def w392 : Nat := 16544466472716
def w393 : Nat := 18446744073453764556
def w394 : Nat := 4039180236
def w395 : Nat := 18432388626811453440
def w396 : Nat := 18432388630598189004
def w397 : Nat := 1085086035472023552
def w398 : Nat := 17361658038234185676
def w399 : Nat := 1085086039511400396
def w400 : Nat := 1085086035219775488
def w401 : Nat := 18432107378959712256
def w402 : Nat := 18446744073709351152
def w403 : Nat := 14355224068030464
def w404 : Nat := 1085102596610129868
def w405 : Nat := 2861083272
def w406 : Nat := 4294766832
def w407 : Nat := 2271914
def w408 : Nat := 2861039616
def w409 : Nat := 2863267840
def w410 : Nat := 68399450148765936
def w411 : Nat := 4042518768
def w412 : Nat := 18379189048490917644
def w413 : Nat := 17361376567555719168
def w414 : Nat := 12297641735349600256
def w415 : Nat := 18446727516610425072
def w416 : Nat := 17361376567807967232
def w417 : Nat := 12297641732490788864
def w418 : Nat := 18446727516358177008
def w419 : Nat := 68399463033471216
def w420 : Nat := 18432372086384160960
def w421 : Nat := 17361658025604874236
def w422 : Nat := 14771750701826362620
def w423 : Nat := 14757451553912454396
def w424 : Nat := 12297641735183400960
def w425 : Nat := 983040
def w426 : Nat := 18446744073456844800
def w427 : Nat := 14757395259776105724
def w428 : Nat := 18446462598985482240
def w429 : Nat := 17365863670213570800
def w430 : Nat := 17361641477096079360
def w431 : Nat := 4042322160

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
def s0_d_2 : List (List Nat) := [[w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 3381691970726276846
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s1_QM : List Nat := [1,16,256,4096,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 264304633825656746
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(3689348814741910323,4,[0,3,2,4],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,8,12,15,23,25],[0,22,27,28,31])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,256,4096,32768,8388608,33554432]
def s2_QM : List Nat := [1,4194304,134217728,268435456,2147483648]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 6 5 32 34636833 1073741823 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 9114861777597660798
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s3_d_2 : List (List Nat) := [[w185,w38,w0],[w1,w6,w275],[w276,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w185,w1,w6,w0],[w1,w6,w38,w0],[w186,w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 4 [8448]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 12 [205163978892336]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 9146387456032931566
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14],[0,4,8,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384]
def s4_QM : List Nat := [1,16,256,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 12 4 16 18764998447377 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [49120]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w1,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 3386195639074172670
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s6_QM : List Nat := [1,256,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,0,3,1]]
def s6_d_3 : List (List Nat) := [[w6,w38,w0,w3],[w1,w6,w88,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 4 [12816]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 2015954544226868218
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s7_QM : List Nat := [1,4,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [45024]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12163282290579646668
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s8_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 215613122155512574
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512]
def s9_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 4611193429701836798
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s10_QM : List Nat := [1,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 13 3 8 78536544841 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 264027556895392682
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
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
def s11_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 16918030148870662856
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 243100912856312574
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14355442858917939,5,[0,2,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1229782938247303441,3,[4,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3472328296227680304,3,[4,3,0],true) := mkSlice (w := 4) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (6148914691236517205,4,[4,1,2,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (361700864190383365,3,[4,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(14355442858917939,5,[0,2,4],false),(1229782938247303441,3,[4,2,3],false),(3472328296227680304,3,[4,3,0],true),(1085102592571150095,5,[0,4,1,3],false),(3689348814741910323,6,[0,3,4,2],false),(3674993371882992384,3,[0,4,2],false),(14757395258967641292,4,[4,3,2,0],true),(6148914691236517205,4,[4,1,2,3],false),(361700864190383365,3,[4,1,3],false),(1080880403494997760,3,[0,4,1],false),(71777214294589695,6,[1,0,2,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[2,3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(1,3,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(1,0,1)]),(6,[]),(7,[]),(8,[]),(0,[(3,0,1)]),(0,[]),(9,[]),(0,[(2,1,2)]),(10,[]),(11,[]),(12,[]),(4,[(3,0,2)]),(10,[(1,1,3)]),(4,[(1,0,2)]),(10,[(2,1,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,4,5,9,11,15,16,17,18,19,20,22,24,25],[0,8,10,14,21,23,26,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,16,32,512,2048,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s13_QM : List Nat := [1,256,1024,16384,2097152,8388608,67108864,134217728,268435456,536870912,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 21 21 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,8,4,2,14,11,9,16,1,7,15,21,6,22,23,24],[25,17,27,29,5,12,18,26,28,0,10,13,19,20,30,31],[32,33,34,35,36]]
def s13_d_4 : List (List Nat) := [[w1,w222,w8,w3,w2],[w1,w0,w8,w3,w277],[w1,w278,w0,w8,w3],[w223,w8,w3,w2],[w39,w1,w0,w19,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 6 [858908907]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 5 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w1,w6,w0,w222,w3,w2],[w186,w1,w8,w3,w2],[w1,w0,w8,w3,w2,w82],[w1,w279,w0,w3,w2],[w1,w6,w280,w3,w2],[w1,w6,w0,w187,w2],[w99,w1,w0,w8,w3,w2],[w281,w1,w0,w8,w3,w2],[w15,w1,w8,w3,w2],[w39,w1,w0,w8,w2],[w1,w0,w19,w8,w3,w2],[w23,w1,w0,w8,w3,w2],[w282,w1,w6,w0,w3,w2],[w1,w72,w6,w0,w3,w2],[w72,w6,w0,w3,w2],[w223,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 5) (nx := s13_x_4) (decHints s13_P 79 [3690712575976275979,145107524726108187,12836587369506487083,6028945863221837881,14051894057812834997,5433661202655544832,136]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 16 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w1,w6,w0,w283,w3,w2],[w186,w1,w6,w0,w3,w2],[w16,w1,w6,w0,w3,w2],[w1,w6,w0,w3,w2,w82],[w224,w1,w6,w0,w3,w2],[w99,w1,w6,w0,w3,w2],[w1,w0,w8,w3,w2],[w1,w6,w0,w3,w2,w77],[w15,w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 16) (nx := s13_x_5) (decHints s13_P 249 [11830974442806051072,11817763808149468746,193795525771882817,1448540693421695248,1953267599946117483,2432989895802862523,1305509848238459177,4885546809758905,1352794113830599188,187224249293367070,13238074991807447091,7054285843135667718,10028957702856095291,7054209083147272677,8070611688017893143,3714480342579848304,3460077607504652737,1970531141170784]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 9 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 9) (nx := s13_x_6) (decHints s13_P 25 [5420959837419405794,12690660937542323035,31755021]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 3092894237917457132
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,512,2048,8192]
def s14_QM : List Nat := [1,2,16,256,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [36832]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 17220338886723170042
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s15_QM : List Nat := [1,4,256,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 12 4 16 18764998447377 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 9849522676848167088
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,128,2048,32768]
def s16_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,0,1,3]]
def s16_d_3 : List (List Nat) := [[w185,w6,w0,w3],[w18,w1,w6,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 4 [12816]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 2305315235579174910
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s17_QM : List Nat := [1,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 12 4 16 18764998447377 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [49120]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 2016200766112070634
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,6,[2,3,4,1],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (3689292520605548544,5,[0,2,3],false) := mkSlice (w := 16) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_14 : SliceProp true s18_R s18_T (6148820867675914240,3,[2,3,1],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,6,[2,3,4,1],false),(5787213827046133840,5,[1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(14699973487531969536,3,[0,2,4],false),(14757170082422194176,3,[0,2,3],false),(93823560602965,3,[2,3,1],false),(281470681808895,4,[0,2,3,1],false),(3689292520605548544,5,[0,2,3],false),(3689348814741910323,6,[0,3,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,5,[4,2,1,0],true),(3472328296227680304,5,[0,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374686483949813760,3,[2,1,0],true),(6148820867675914240,3,[2,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_14
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(3,[]),(4,[]),(1,[(3,0,1)]),(5,[]),(6,[]),(1,[(2,0,1),(3,3,2)]),(1,[(3,0,1),(3,3,2)]),(7,[]),(1,[(3,1,2),(1,3,0)]),(8,[]),(1,[(3,1,2),(3,3,0)]),(7,[(0,0,2)]),(9,[(3,0,3),(3,4,2)]),(1,[(0,1,2)]),(10,[(2,2,3)]),(11,[]),(12,[]),(13,[]),(11,[(0,1,2)]),(11,[(3,1,2)]),(10,[(0,0,1)]),(11,[(0,1,2),(1,1,2)]),(11,[(3,1,2),(1,3,0)]),(1,[(3,1,2)]),(7,[(1,0,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(10,[]),(0,[(0,1,3)]),(8,[(0,0,1)]),(1,[(0,0,1)]),(9,[]),(8,[(1,0,1)]),(8,[(3,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(9,[(3,0,3)]),(14,[]),(1,[(2,1,2)]),(7,[(3,0,2)]),(9,[(0,2,3)]),(9,[(3,2,3)]),(11,[(2,1,2)]),(12,[(0,2,3)]),(12,[(3,2,3)]),(1,[(1,1,2)]),(11,[(1,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6,8,11,12,13,14,15,17,19,20,21,22,23,24,25,27,28],[0,2,4,10,16,18,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,64,256,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s18_QM : List Nat := [1,4,16,1024,65536,262144,67108864,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 52 52 1023 19 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1023]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,11,7,20,35,31,8,13,2,19,4,21,43,5,6],[24,41,27,37,3,17,23,45,22,36,42,52,53,30,34,55],[38,50,32,62,47,48,49,54,18,28,60,46,71,56,57,29],[63,65,70,72,25,58,59,61,64,66,44,73,74,75,76,77],[79,84,9,12,15,33,40,67,68,69,51,78,87,92,93,10],[14,16,26,39,80,81,82,83,85,86,88,89,90,91,94,95],[96,97,98,99,100,101,102]]
def s18_d_3 : List (List Nat) := [[w188,w225,w38,w3],[w34,w189,w45,w3],[w190,w189,w45,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 3 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w1,w6,w188,w122,w3],[w122,w225,w38,w3,w2],[w1,w188,w122,w38,w3],[w1,w191,w34,w45,w3],[w1,w191,w190,w45,w3],[w34,w189,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 3) (nx := s18_x_3) (decHints s18_P 5 [123683474444]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 6 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w192,w38,w0,w3,w2],[w158,w38,w0,w3,w2],[w1,w6,w122,w3,w2],[w1,w6,w193,w0,w3],[w1,w38,w0,w3,w284],[w1,w122,w38,w3,w2],[w1,w38,w193,w0,w3],[w285,w1,w38,w0,w3,w2],[w1,w226,w0,w3,w2],[w1,w286,w0,w3,w2],[w62,w158,w6,w0,w3,w2],[w62,w1,w6,w122,w3,w2],[w62,w1,w6,w193,w0,w3],[w62,w227,w1,w6,w3,w2],[w227,w1,w6,w3,w2],[w62,w1,w228,w0,w3,w2],[w1,w228,w0,w3,w2],[w159,w192,w1,w0,w3,w2],[w229,w1,w6,w45,w3],[w1,w34,w45,w0,w3],[w1,w6,w194,w45,w3],[w1,w6,w139,w0,w195],[w287,w6,w45,w0,w3],[w1,w190,w45,w0,w3],[w230,w1,w34,w0,w3,w2],[w230,w1,w0,w3,w2],[w1,w191,w34,w0,w3,w2],[w1,w6,w139,w194,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 6) (nx := s18_x_4) (decHints s18_P 168 [4268175546021122304,12733006114523774987,4123903402477597620,807049295981426553,13603486935421088523,10606605165110884659,17906509185246902287,2236335391763542865,4283461152487946102,12818164462231748791,13196315793747836337,16390644941936279093,3870592614838950355,2176847323503992606,17021804884685994797,1873884208579]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 28 = s18_d_5.length := rfl
def s18_d_6_0 : List (List Nat) := [[w1,w38,w0,w3,w5,w2],[w160,w1,w38,w0,w3,w2],[w1,w6,w231,w0,w3,w2],[w159,w1,w6,w0,w3,w2],[w1,w231,w38,w0,w3,w2],[w1,w38,w0,w3,w288,w2],[w289,w1,w38,w0,w3,w2],[w159,w1,w38,w0,w3,w2],[w1,w290,w38,w0,w3,w2],[w291,w1,w38,w0,w3,w2],[w1,w38,w0,w89,w3,w2],[w7,w1,w38,w0,w3,w2],[w292,w1,w6,w0,w3,w2],[w1,w6,w0,w89,w13,w2],[w1,w6,w0,w3,w48,w2],[w62,w1,w6,w232,w0,w3,w2],[w1,w6,w232,w0,w3,w2],[w159,w62,w1,w6,w0,w3,w2],[w233,w62,w1,w6,w0,w3,w2],[w233,w1,w6,w0,w3,w2],[w62,w1,w234,w6,w0,w3,w2],[w1,w234,w6,w0,w3,w2],[w160,w62,w1,w6,w0,w3,w2],[w62,w1,w6,w0,w89,w3,w2],[w62,w1,w6,w0,w89,w2],[w7,w62,w1,w6,w0,w2],[w293,w1,w6,w0,w3,w2],[w99,w1,w6,w0,w89,w3],[w192,w1,w6,w0,w3,w2],[w160,w1,w158,w6,w0,w3,w2],[w1,w158,w6,w0,w3,w2],[w1,w6,w139,w88,w0,w3,w2],[w1,w6,w139,w0,w3,w2],[w161,w1,w6,w88,w0,w3,w2],[w161,w1,w6,w0,w3,w2],[w1,w6,w88,w0,w89,w3,w2],[w1,w6,w0,w3,w52,w2],[w1,w6,w45,w0,w3,w195,w2],[w196,w1,w6,w45,w0,w3,w2],[w196,w1,w6,w0,w3,w2],[w1,w6,w45,w0,w89,w3],[w7,w1,w6,w45,w0,w3],[w1,w6,w139,w45,w0,w3],[w1,w6,w45,w0,w3,w195],[w294,w1,w6,w45,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 28) (nx := s18_x_5) (decHints s18_P 1105 [833387263773682312,11646777756608401561,43096649160861834,9359193201136658838,12835797846500908712,49688857692080064,13333763837985226936,8455395099079909616,5446052747700419644,13352180402728516044,5407498496791648440,4326688758365371195,797484627156274044,10426036595268395929,5592237857231671051,12734405035846322509,3509351992547547417,10790924739376843042,818578919444843321,6632563150301125724,5445152247459793244,10064763561131948349,12950394429452240057,2884556333144912052,12914935263450595826,3324538578644056880,2461511387553263897,12331457363497794319,4295265483285005059,16299127598126150203,15038539267213307953,3709596252367425852,16934135147852247219,6167680259644286473,13135658255364385687,13128946191228449716,6133448710974288051,8122674616775934774,12818938908850264903,13333919760976156824,836426356844696649,8961346080998112155,13814458822388473195,12354574957984364406,7743213276929964013,8301084504513625103,555147305558276472,678766699003474005,123655821326322816,6155018834826998502,4229784618313909043,3925844062950024811,6126781376135629670,6126991936818026880,8225076500432547760,505027021330473131,39237539897418551,612660268283584761,12819086843325543767,7627982412969778025,14173618271732025752,66259714853488834,16966563378594792523,17014119918916590667,8084017941796992492,8632234846990136035,13211252106657445659,6144673957636240140,14662796503739676532,217126272176047431,13003875199083046711,3127501882492303169,15525127575752177435,4924854968288741232,4479749207251306357,2555142801573256205,11718896415965000563,7378943980185408034,1671210703780607095,16664523113209385594,2441834273322071105,3968536818075784478,12455687422270381623,13198774914472467419,6562279876308458364,13767404806005126849,6569445018302116273,1221444681024756588,8838158205633302903,13599531900209052791,100568567102395]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w196,w1,w6,w45,w0,w3],[w1,w6,w0,w3,w295,w2],[w229,w1,w6,w0,w3,w2],[w1,w123,w6,w0,w3,w2],[w1,w34,w0,w3,w2],[w1,w6,w194,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 28) (nx := s18_x_5) (decHints s18_P 196 [6583041964475855537,3102588984135996485,3687088391749839629,3754669037009662387,124605866170451227,1965288336150464920,12806743873724003908,8845546571421299130,4013611486138538877,4915823715573856102,3920017819408093307,1097668025732014025,16328848291966099048,8871570295544225381,9779139690329780347,8435036855891356041,8987170260590546100,102]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ s18_d_6_1)
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 s18_l_6_1)
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 51 = s18_d_6.length := by decide +kernel
def s18_d_7 : List (List Nat) := [[w1,w6,w38,w0,w3,w2],[w1,w38,w0,w3,w2],[w296,w1,w0,w3,w2],[w1,w6,w0,w3,w13,w2],[w62,w1,w6,w0,w3,w2],[w99,w1,w6,w0,w3,w2],[w1,w6,w0,w3,w5,w2],[w160,w1,w6,w0,w3,w2],[w1,w6,w88,w0,w3,w2],[w18,w1,w6,w0,w3,w2],[w1,w6,w45,w0,w3,w2],[w1,w6,w45,w0,w3],[w235,w1,w6,w0,w3],[w1,w6,w0,w89,w3,w2],[w7,w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 51) (nx := s18_x_6) (decHints s18_P 652 [9853314136392893664,2056034828659755032,1243346514081228936,5918377067638541323,1155173433938616914,18211902946417711328,578099199780965666,7917361301555120616,7379198987370104320,5107375663206882664,3343595068922609937,1119338435481851629,4688678997202030844,7734564950521155905,2167604070301366485,2294784914506081931,292565433493622686,1243346515597099525,18302664050266321367,1289469999169144066,14448081215416505630,6946345227593091200,2199595447874365727,16323441891702621930,14533672483705475670,9990290926291387076,9807863769497477768,16725842416122994344,11432537337589434530,3332962864704918498,16870003342454597857,13099670577107322439,17718394469654273884,16900323717076006417,2262325878226969730,9124825550146518559,76848033566352484,9949266405944910865,11898125268946684586,8503629592665563877,17673344975912243958,16225985539993691425,17605730523972640418,16509710453055958834,2166763850981262661,2461430647174898148,15493353531215919811,17502449343043917361,3338823747317719632,17615881736572768114,16529869941351671313,7098243000311350884,7234019500505604850,3612552253159660335,16293552926052823996,6209992330173619799,46]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 15 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 15) (nx := s18_x_7) (decHints s18_P 44 [5476663074800910528,10004931600418407120,6740847219914070205,16309447613780]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 9262356915991249034
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,8,128,32768]
def s19_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3381920720684515066
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(17361641481138401520,4,[4,3,1,0],true),(71777214294589695,4,[0,1,2,4],false),(18374686483949813760,3,[0,1,2],false),(18446462603027742720,4,[0,1,2,3],false),(23925738098196565,3,[1,2,4],false),(17361376567555522560,3,[0,1,3],false),(4919131752989213764,5,[2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(6148914691236517205,6,[1,2,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,2,3)]),(6,[]),(7,[(2,0,2)]),(8,[(3,1,3),(3,4,2)]),(9,[]),(8,[]),(8,[(0,1,2)]),(8,[(3,1,2)]),(9,[(0,1,3)]),(8,[(0,1,3)]),(9,[(1,1,3)]),(8,[(1,1,3)]),(9,[(2,1,3)]),(8,[(2,1,3)]),(9,[(3,1,3)]),(8,[(3,1,3)]),(8,[(2,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,6,9,10,12,14,15,18,21,22,23,25,26,27,29],[0,2,8,20,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,64,512,1024,4096,16384,32768,262144,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s20_QM : List Nat := [1,4,256,1048576,16777216,268435456,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 23 23 255 17 8 256 (ofL [72340172838076673,4521260802379792,257]) (ofL [1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,10,4,11,7,3,5,8,15,19,23,14,17,21],[6,24,25,18,26,27,28,20,29,9,12,13,16,22,30]]
def s20_d_4 : List (List Nat) := [[w1,w297,w236,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w161,w1,w6,w0,w3,w2],[w1,w6,w0,w3,w298],[w1,w6,w0,w299,w3],[w300,w6,w0,w3,w2],[w1,w236,w0,w3,w2],[w1,w6,w0,w301,w2],[w1,w6,w302,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decHints s20_P 42 [410531537004818945,8194656066371819158,1705009676972676]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 7 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w1,w6,w88,w0,w3,w2],[w303,w1,w6,w0,w3,w2],[w1,w6,w45,w0,w3,w2],[w1,w6,w0,w3,w2,w77],[w235,w1,w6,w0,w3,w2],[w15,w1,w6,w0,w3,w2],[w1,w6,w0,w89,w3,w2],[w304,w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 7) (nx := s20_x_5) (decHints s20_P 237 [1235670002951529347,2411397298461614337,4611968664945569923,76843940081696875,6497395421960614182,4611722380768356950,8336227902516737540,1158021056724010299,6144092161400587012,12844566589091810117,8361901060323491851,13064996168365506630,14629395497732873732,9809160510011099979,3319752189308720978,2738226804324205330,300308964589841]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 8 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 8) (nx := s20_x_6) (decHints s20_P 16 [11203666219238317539,84856781739]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 9836055858428031152
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,19,27),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,7,15,23,27],[0,6,11,19,20,25,26])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,128,32768,8388608,134217728]
def s21_QM : List Nat := [1,64,2048,524288,1048576,33554432,67108864]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 5 7 128 270549121 34359738367 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12320910682756000508
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w1,w6,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 17216979878699532282
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,4,8,17,18,21,22,26],[0,2,20,24])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,16,256,131072,262144,2097152,4194304,67108864]
def s23_QM : List Nat := [1,4,1048576,16777216]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 15 8 4 16 286331153 4294967295 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 243194371344695294
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14355442858917939,5,[0,2,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s24_B s12_B s12_L (by decide +kernel)
def s24_Z : List SliceD := [(1229782938247303441,5,[2,3,4],false),(14355442858917939,5,[0,2,4],false),(361700864190383365,5,[1,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,6,[0,3,2,4],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[1,0,2,4],false),(18446462603027742720,4,[2,3,1,0],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,0,1)]),(1,[(3,0,1),(1,3,2)]),(0,[(0,0,2),(1,0,2)]),(0,[(2,0,2),(1,3,1)]),(0,[]),(1,[(0,1,2),(1,1,2)]),(2,[(0,1,2),(1,1,2)]),(0,[(3,0,2),(1,3,1)]),(2,[(2,1,2),(1,3,0)]),(3,[(0,2,3),(1,2,3)]),(0,[(3,1,2),(1,3,0)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(1,[]),(1,[(3,0,1)]),(0,[(0,0,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(0,[(2,0,2)]),(2,[(1,1,2)]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(1,[(2,1,2)]),(2,[(2,0,1),(3,3,2)]),(2,[(1,0,1)]),(2,[(3,1,2),(3,3,0)]),(1,[(3,1,2),(3,3,0)]),(1,[(2,1,2),(1,3,0)]),(4,[(0,2,3),(1,2,3)]),(3,[]),(5,[(0,2,3),(1,2,3)]),(1,[(3,1,2),(1,3,0)]),(2,[(3,1,2),(1,3,0)]),(4,[]),(0,[(3,0,2)]),(0,[(0,1,2),(1,1,2)]),(5,[(0,1,3),(1,1,3)]),(0,[(2,1,2)]),(0,[(2,1,2),(1,3,0)]),(2,[(2,0,2),(3,3,1)]),(0,[(3,1,2),(3,3,0)]),(5,[(3,2,3),(1,4,1)]),(1,[(1,0,2),(0,0,2)]),(3,[(0,2,3)]),(6,[]),(0,[(3,1,2)]),(4,[(3,2,3)]),(4,[(0,2,3)]),(6,[(0,1,3)]),(3,[(3,2,3)]),(6,[(0,1,3),(1,1,3)]),(1,[(2,0,2)]),(7,[]),(5,[(2,1,3),(1,4,2)]),(1,[(3,0,2)]),(5,[]),(5,[(3,1,3),(1,4,2)]),(2,[(2,0,1)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(5,[(3,2,3)]),(5,[(1,2,3)]),(0,[(1,1,2)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(5,[(1,1,3)]),(2,[(2,0,2)]),(5,[(0,1,3)]),(6,[(2,1,3),(1,4,2)]),(5,[(2,1,2),(1,4,3)]),(5,[(2,1,2),(3,4,3)]),(2,[(0,0,2),(1,0,2)]),(5,[(2,1,3)]),(2,[(2,0,2),(1,3,1)]),(2,[(3,0,2)]),(1,[(3,0,2),(1,3,1)]),(2,[(3,0,2),(1,3,1)]),(1,[(3,0,2),(3,3,1)]),(5,[(3,2,3),(3,4,1)]),(1,[(1,0,2)]),(6,[(0,2,3),(1,2,3)]),(6,[(3,2,3),(1,4,1)]),(5,[(3,1,3)]),(0,[(1,0,2)]),(6,[(1,1,3)]),(3,[(1,2,3)]),(6,[(3,1,3)]),(5,[(1,1,2)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(6,[(3,2,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[0,2]],[1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,18,19,20,22,24,25],[0,21,23,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s24_QM : List Nat := [1,2097152,8388608,67108864,134217728,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 96 96 255 21 8 256 (ofL [72340172838076673,4521260802379792,1103823438081]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[13,58,4,36,47,21,32,55,24,16,18,25,65,48,52,17],[87,63,20,50,70,89,22,44,101,15,39,60,71,102,19,72],[98,103,110,111,35,66,96,106,159,123,77,108,125,131,181,182],[135,56,104,23,150,118,107,126,130,140,165,141,177,57,64,88],[97,7,8,99,144,147,149,114,115,120,100,105,175,133,134,189],[59,173,193,93,109,112,113,164,166,167,37,132,179,136,129,46],[49,117,139,155,160,161,214,218,3,143,27,163,121,116,124,31],[127,128,174,176,183,53,119,142,148,157,170,171,180,195,69,211],[426,83,91,5,9,12,152,154,156,153,29,162,30,168,122,33],[34,40,184,186,281,54,145,172,366,187,190,196,201,203,210,215],[216,220,221,409,237,240,243,245,429,250,222,257,445,271,259,138],[241,2,6,10,28,169,178,185,51,328,158,365,368,192,194,67],[197,198,200,377,384,385,208,209,212,76,229,412,235,78,238,239],[423,242,80,252,223,255,230,254,258,264,447,266,449,267,360,273],[276,137,146,151,94,1,14,38,42,43,280,279,286,288,291,294],[297,300,313,315,319,320,325,312,324,333,335,340,350,367,364,191],[199,386,387,207,217,219,404,405,282,406,378]]
def s24_d_1 : List (List Nat) := [[w305,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 1 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w237,w8,w13],[w26,w162,w13],[w8,w140,w41],[w90,w66,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 1) (nx := s24_x_1) (decHints s24_P 1 [188]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 4 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w306,w0,w19,w3],[w1,w0,w19,w307],[w124,w17,w163,w2],[w8,w13,w17,w238],[w8,w197,w13,w17],[w19,w13,w17,w53],[w26,w19,w8,w13],[w8,w13,w41,w53],[w8,w164,w17,w2],[w162,w13,w17,w2],[w23,w26,w8,w13],[w8,w140,w17,w2],[w239,w13,w17,w2],[w30,w8,w13,w41],[w8,w13,w41,w112],[w26,w8,w13,w41],[w26,w8,w198,w2],[w39,w125,w124,w2],[w39,w90,w8,w2],[w39,w15,w19,w13],[w39,w0,w197,w13],[w39,w0,w308,w2],[w90,w240,w3,w2],[w309,w0,w66,w2],[w7,w90,w8,w2],[w7,w0,w8,w310],[w7,w0,w162,w13],[w126,w0,w19,w13],[w8,w241,w17,w2],[w126,w1,w19,w17],[w237,w1,w8,w3],[w83,w8,w3,w41],[w1,w8,w55,w41],[w199,w13,w17,w2],[w127,w8,w3,w41],[w100,w8,w22,w2],[w72,w141,w19,w3],[w39,w1,w19,w22],[w1,w66,w22,w2],[w7,w142,w0,w48],[w7,w6,w165,w48],[w311,w6,w312,w13],[w313,w0,w19,w3],[w1,w0,w19,w314],[w8,w164,w242,w2],[w8,w140,w243,w2],[w101,w6,w90,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 4) (nx := s24_x_2) (decHints s24_P 27 [13576090629920784607,17450424754980846895,17802579734911483780,8644032538782718848,6356271]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 47 = s24_d_3.length := rfl
def s24_d_4_0 : List (List Nat) := [[w73,w143,w0,w13,w2],[w73,w6,w0,w48,w13],[w23,w315,w1,w8,w3],[w316,w6,w0,w3,w48],[w1,w84,w19,w8,w3],[w23,w1,w84,w8,w3],[w7,w91,w0,w13,w2],[w7,w6,w113,w13,w2],[w144,w1,w6,w0,w3],[w1,w91,w0,w3,w48],[w1,w6,w0,w19,w55],[w23,w83,w6,w0,w3],[w23,w1,w6,w0,w55],[w1,w165,w240,w3,w2],[w317,w1,w0,w58,w2],[w1,w91,w113,w3,w2],[w1,w113,w318,w3,w2],[w124,w8,w13,w17,w2],[w8,w13,w17,w163,w2],[w200,w8,w13,w17,w2],[w19,w8,w13,w17,w2],[w8,w13,w17,w2,w53],[w23,w8,w13,w17,w2],[w30,w8,w13,w17,w2],[w8,w13,w41,w17,w2],[w8,w13,w41,w2],[w8,w13,w17,w2,w112],[w102,w8,w13,w17,w2],[w26,w8,w13,w17,w2],[w26,w8,w13,w2],[w201,w0,w8,w13,w2],[w0,w8,w202,w13,w2],[w39,w125,w8,w13,w2],[w39,w15,w8,w13,w2],[w39,w0,w124,w13,w2],[w200,w125,w8,w3,w2],[w39,w0,w19,w13,w2],[w30,w125,w8,w3,w2],[w26,w7,w8,w13,w2],[w7,w0,w78,w13,w2],[w7,w0,w66,w13,w2],[w90,w8,w3,w13,w2],[w90,w8,w3,w2],[w7,w15,w8,w13,w2],[w7,w0,w19,w8,w13],[w23,w7,w0,w8,w13],[w7,w0,w8,w48,w13],[w23,w15,w8,w3,w13],[w0,w124,w3,w163,w2],[w0,w8,w3,w13,w238],[w0,w8,w197,w3,w13],[w0,w19,w3,w13,w53],[w126,w0,w8,w13,w2],[w0,w8,w58,w13,w2],[w0,w8,w3,w164,w2],[w0,w162,w3,w13,w2],[w0,w8,w55,w13,w2],[w0,w8,w3,w140,w2],[w0,w239,w3,w13,w2],[w201,w1,w8,w17,w2],[w1,w8,w202,w17,w2],[w39,w1,w19,w17,w2],[w30,w125,w6,w17,w2],[w1,w19,w3,w17,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 47) (nx := s24_x_3) (decHints s24_P 149 [1119129754072507122,5738982054900534775,3367478252280946730,5727816793678490843,17688747101133195787,13641240805234211985,11567434673994455259,5466288876358839221,14712319634571391522,3031168361789979407,17508622958775446303,15899971813792346175,10219224809489763292,18397135205622411810,14705364175138453728,9292558576235445007,14176994842469530287,17464680016166849294,15804045619575380277,119871]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := [[w7,w1,w19,w8,w17],[w26,w1,w19,w8,w3],[w126,w1,w8,w17,w2],[w1,w8,w3,w41,w53],[w103,w8,w3,w17,w2],[w1,w8,w58,w17,w2],[w23,w7,w1,w8,w17],[w23,w26,w1,w8,w3],[w83,w8,w3,w17,w2],[w1,w8,w55,w17,w2],[w30,w6,w0,w13,w41],[w7,w1,w78,w17,w2],[w7,w1,w66,w17,w2],[w1,w66,w8,w17,w2],[w7,w1,w8,w41,w17],[w102,w7,w1,w8,w17],[w1,w8,w3,w41,w112],[w26,w1,w8,w3,w41],[w319,w8,w3,w17,w2],[w127,w8,w3,w17,w2],[w26,w127,w8,w3,w2],[w26,w1,w78,w3,w2],[w26,w1,w8,w22,w2],[w72,w8,w3,w22,w2],[w26,w72,w8,w3,w2],[w72,w141,w8,w3,w2],[w100,w15,w8,w3,w2],[w7,w34,w0,w48,w13],[w23,w15,w72,w8,w3],[w0,w42,w78,w13,w2],[w39,w1,w8,w22,w2],[w1,w19,w8,w3,w22],[w23,w1,w8,w3,w22],[w7,w1,w8,w22,w2],[w7,w92,w0,w13,w2],[w7,w6,w0,w198,w2],[w7,w6,w0,w48,w128],[w7,w6,w0,w187,w48],[w7,w6,w0,w48,w203],[w7,w6,w0,w13,w320],[w244,w7,w6,w0,w13],[w39,w15,w1,w19,w3],[w7,w6,w90,w0,w2],[w23,w15,w1,w19,w3],[w7,w142,w0,w13,w2],[w7,w6,w165,w13,w2],[w23,w321,w1,w8,w3],[w23,w15,w103,w8,w3],[w23,w15,w1,w8,w58],[w23,w15,w1,w8,w204],[w7,w1,w0,w19,w40],[w1,w0,w19,w3,w245],[w1,w0,w66,w40,w2],[w322,w0,w8,w3,w2],[w323,w0,w8,w3,w2],[w1,w0,w19,w3,w246],[w324,w0,w8,w3,w2],[w0,w8,w3,w241,w2],[w39,w1,w0,w19,w93],[w39,w166,w1,w8,w2],[w103,w0,w19,w3,w2],[w1,w0,w19,w58,w2],[w83,w0,w19,w8,w3],[w1,w0,w19,w8,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 47) (nx := s24_x_3) (decHints s24_P 83 [15260408666523442476,18146480357976678583,12123569207954063203,15543483921085750652,9580173051909463853,18136608822987279324,1365384547274832881,2530778839394254812,18234830736019093007,6887117496983174644,8502710538882381270,4545818328940756813,9696467]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_2 : List (List Nat) := [[w144,w6,w0,w3,w13],[w144,w6,w0,w3,w2],[w73,w6,w0,w48,w128],[w144,w6,w0,w3,w48],[w144,w6,w0,w3,w128],[w126,w1,w0,w19,w3],[w101,w6,w0,w48,w13],[w1,w0,w19,w78,w3],[w103,w141,w8,w3,w2],[w103,w0,w8,w58,w2],[w103,w0,w8,w204,w2],[w325,w0,w8,w3,w2],[w30,w142,w0,w3,w2],[w1,w141,w8,w58,w2],[w0,w8,w58,w164,w2],[w1,w8,w58,w242,w2],[w1,w0,w66,w58,w2],[w30,w6,w165,w3,w2],[w23,w83,w0,w8,w3],[w23,w1,w0,w8,w55],[w23,w166,w1,w8,w3],[w23,w1,w0,w78,w3],[w83,w0,w8,w55,w2],[w83,w0,w326,w8,w2],[w83,w84,w8,w3,w2],[w327,w91,w0,w13,w2],[w328,w0,w8,w3,w2],[w1,w84,w8,w55,w2],[w0,w8,w55,w140,w2],[w1,w8,w55,w243,w2],[w7,w166,w1,w8,w2],[w101,w167,w0,w13,w2],[w329,w0,w8,w3,w2],[w1,w0,w66,w2,w93],[w26,w1,w66,w3,w2],[w100,w6,w0,w198,w2],[w0,w199,w3,w13,w2],[w90,w0,w199,w3,w2],[w73,w6,w0,w168,w2],[w67,w247,w0,w3,w2],[w30,w143,w0,w3,w2],[w248,w247,w0,w3,w2],[w330,w1,w6,w0,w3],[w1,w92,w0,w3,w41],[w102,w1,w92,w0,w3],[w127,w92,w0,w3,w2],[w7,w331,w6,w0,w2],[w1,w34,w113,w3,w2],[w100,w6,w0,w22,w2],[w127,w34,w0,w3,w2],[w1,w34,w332,w3,w2],[w333,w34,w0,w3,w2],[w100,w334,w0,w3,w2],[w72,w34,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_2 : LevelN true s24_T 4 s24_d_4_2 := levelStep_fast (nl := 47) (nx := s24_x_3) (decHints s24_P 34 [2156262116083367087,15041970798659032847,4751933076010893560,1095208204528041647,1105067601221659351,2983153]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := (s24_d_4_0 ++ (s24_d_4_1 ++ s24_d_4_2))
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append s24_l_4_0 (LevelN_append s24_l_4_1 s24_l_4_2))
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 182 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : List (List Nat) := [[w7,w6,w0,w13,w2,w82],[w73,w6,w0,w13,w2,w82],[w73,w6,w0,w13,w2],[w1,w0,w19,w8,w3,w114],[w1,w0,w19,w3,w2,w114],[w1,w0,w19,w3,w114],[w23,w1,w0,w8,w3,w114],[w30,w6,w0,w3,w2,w82],[w67,w1,w84,w8,w3,w2],[w1,w84,w8,w3,w2],[w7,w99,w6,w0,w13,w2],[w67,w1,w0,w19,w8,w3],[w23,w67,w1,w0,w8,w3],[w7,w123,w6,w0,w13,w2],[w30,w7,w6,w0,w13,w2],[w7,w1,w34,w0,w13,w2],[w7,w1,w6,w0,w48,w13],[w23,w15,w1,w6,w8,w3],[w1,w6,w0,w19,w3,w53],[w30,w1,w6,w0,w3,w48],[w1,w142,w0,w3,w13,w2],[w1,w6,w0,w8,w58,w2],[w23,w205,w1,w6,w0,w3],[w1,w142,w0,w3,w2],[w1,w6,w0,w58,w2],[w1,w91,w0,w3,w13,w2],[w1,w6,w0,w8,w55,w2],[w30,w123,w6,w0,w3,w2],[w30,w1,w91,w0,w3,w2],[w1,w91,w0,w3,w2],[w30,w1,w6,w113,w3,w2],[w1,w6,w0,w55,w2],[w30,w1,w6,w0,w168,w2],[w8,w13,w17,w2],[w39,w0,w8,w13,w2],[w7,w0,w8,w13,w2],[w0,w124,w8,w3,w13,w2],[w0,w8,w3,w13,w163,w2],[w200,w0,w8,w3,w13,w2],[w0,w19,w8,w3,w13,w2],[w0,w8,w3,w13,w2,w53],[w23,w0,w8,w3,w13,w2],[w30,w0,w8,w3,w13,w2],[w39,w1,w8,w17,w2],[w1,w19,w8,w3,w17,w2],[w1,w8,w3,w17,w2,w53],[w23,w1,w8,w3,w17,w2],[w30,w6,w0,w13,w17,w2],[w7,w1,w8,w17,w2],[w1,w8,w3,w41,w17,w2],[w1,w8,w3,w41,w2],[w1,w8,w3,w17,w2,w112],[w102,w1,w8,w3,w17,w2],[w26,w1,w8,w3,w17,w2],[w26,w1,w8,w3,w2],[w7,w34,w0,w13,w2],[w7,w6,w0,w42,w13,w2],[w1,w8,w3,w22,w2],[w26,w7,w6,w0,w13,w2],[w7,w6,w0,w13,w2,w128],[w7,w6,w0,w187,w13,w2],[w7,w6,w0,w13,w203,w2],[w39,w15,w1,w8,w3,w2],[w7,w6,w0,w13,w2,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 182) (nx := s24_x_4) (decHints s24_P 455 [7530619716730241778,18089833456706552902,6916398360570864943,4913240016834679545,7908056184973924642,3198327316441789538,3108244273103865536,17491701652042544191,17355696207462528660,8140105004673863525,12733608191375931151,1305463483665381312,11280455211162651723,9190893134108749855,5427389571517300504,6628471548080526582,16117647434007576608,16114475355415403809,17383860456378858273,9572356070566965,892821858661944610,9839221897655341871,11237096100162536223,17902685895220406975,17463762828326333810,18162895242033676209,14488048175496093682,15929205473865299232,18217302326201662194,11599385203824004866,16050720267799024624,17718319750864167674,13889699058579951611,16424642476170612736,16425625660441227471,992681083595730908,1141031337277517919,2089142263733005728,17868945592470019568,2289500209878175551,2266433349548507414,12758561367302136049,17923125515944804267,1128733374579490608,13254577759507050929,10741913180648249861,2486355472692804288,9948727300125406163,17438186221834083659,10330413313308843784,4393552748862236145,8873060894107807837,1957083208004007090,2661689987902163789,10318296292938611259,4879125521540083556,17766565677924678239,17523495089487712092,47382]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w7,w15,w1,w8,w3,w2],[w7,w6,w0,w48,w13,w2],[w7,w6,w0,w48,w13],[w23,w15,w1,w8,w3,w2],[w23,w15,w1,w8,w3],[w39,w1,w0,w8,w40,w2],[w1,w0,w19,w3,w40,w2],[w30,w6,w0,w3,w203,w2],[w7,w1,w0,w8,w40,w2],[w1,w0,w8,w3,w129,w2],[w1,w0,w8,w3,w2,w245],[w244,w6,w0,w3,w13,w2],[w169,w1,w0,w8,w3,w2],[w201,w1,w0,w8,w3,w2],[w1,w0,w8,w3,w2,w246],[w335,w1,w0,w8,w3,w2],[w1,w0,w8,w3,w202,w2],[w39,w1,w0,w19,w3,w2],[w30,w125,w6,w0,w3,w2],[w39,w1,w0,w8,w2,w93],[w23,w1,w0,w19,w3,w2],[w1,w0,w8,w3,w336,w2],[w30,w6,w0,w3,w48,w13],[w1,w0,w19,w8,w3,w53],[w1,w0,w19,w3,w2,w53],[w1,w0,w19,w3,w53],[w1,w0,w19,w8,w3,w93],[w7,w1,w0,w19,w8,w3],[w73,w6,w0,w13,w2,w128],[w23,w1,w0,w8,w3,w53],[w30,w6,w0,w3,w2,w128],[w126,w1,w0,w8,w3,w2],[w23,w103,w0,w8,w3,w2],[w103,w0,w8,w3,w2],[w23,w1,w141,w8,w3,w2],[w23,w1,w0,w8,w58,w2],[w1,w0,w8,w3,w58,w2],[w1,w0,w8,w58,w2],[w23,w1,w0,w8,w204,w2],[w23,w205,w1,w0,w8,w3],[w23,w205,w1,w0,w3,w2],[w23,w1,w0,w8,w3,w93],[w23,w7,w1,w0,w8,w3],[w30,w91,w0,w3,w13,w2],[w83,w0,w8,w3,w2],[w30,w6,w113,w3,w13,w2],[w1,w0,w8,w3,w55,w2],[w1,w0,w8,w55,w2],[w30,w6,w337,w3,w13,w2],[w30,w6,w0,w168,w13,w2],[w101,w6,w0,w13,w2,w77],[w101,w6,w0,w13,w2],[w1,w0,w338,w8,w3,w2],[w339,w6,w0,w3,w13,w2],[w7,w1,w0,w8,w2,w93],[w26,w7,w1,w8,w3,w2],[w7,w1,w0,w78,w3,w2],[w1,w0,w8,w78,w3,w2],[w1,w0,w78,w3,w2],[w7,w1,w0,w66,w3,w2],[w1,w0,w66,w8,w3,w2],[w1,w0,w66,w3,w2],[w1,w0,w84,w3,w2,w114],[w73,w99,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 182) (nx := s24_x_4) (decHints s24_P 417 [8284124715250413851,12173352126141186271,8439171146187079263,1023720364325236548,11215645943269291663,16079807545795892943,17636781259151228608,17478220337286778808,896743004831625185,494709130472419083,4970087051072377711,10183862792548483551,806515940625938319,8021739573211574221,11310015776916074244,369211666445620466,13560082284270515311,3435390133429477207,1328556903408297724,4585780274588007664,10511398230654127092,18090652913891803063,8036987994290111551,17338850818591890936,17113130961231695810,17501233774954215727,5410692286633999354,10236104679081628665,18077694774197251868,17565095862956989580,17392644435709009089,10021228311409188710,8010208156480964975,3025028861692147417,15199895793304588957,5327952640401341743,17829482261533125997,10335093582257512281,10511321256112942332,17297017703439670775,71054710316683021,11664277940448734495,18325140415535103230,17585978613847498726,7637946368266289375,14923554730373063135,12101986873793033468,16107676088178677023,17663081514603426128,15491098050437439313,11664177330169991391,11371421597024854270,7535130936435482100,12817105528040293446,17468088509558405620,17330354886746143609,12960430777047439985,14337175188398208464,11068473446116215984,11357907820618485707,3076486061701132415,17347179039658424767,10950924410566913892,7274170126884847371,8041447954068497651,17743252203453804730,100785943]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := [[w1,w34,w0,w3,w2,w82],[w1,w143,w0,w3,w2,w82],[w30,w73,w6,w0,w3,w2],[w73,w1,w143,w0,w3,w2],[w1,w143,w0,w3,w2],[w1,w0,w84,w3,w2,w53],[w7,w1,w6,w0,w168,w2],[w67,w1,w340,w0,w3,w2],[w67,w83,w6,w0,w3,w2],[w67,w1,w6,w0,w55,w2],[w67,w72,w6,w0,w3,w2],[w7,w1,w34,w0,w17,w2],[w7,w1,w6,w42,w17,w2],[w7,w15,w1,w6,w17,w2],[w7,w1,w6,w0,w41,w17],[w102,w7,w1,w6,w0,w17],[w1,w6,w0,w3,w41,w112],[w26,w1,w6,w0,w3,w41],[w1,w249,w0,w3,w17,w2],[w102,w26,w1,w6,w0,w3],[w1,w249,w0,w3,w2],[w1,w92,w0,w3,w17,w2],[w26,w1,w92,w0,w3,w2],[w1,w92,w0,w3,w2],[w26,w1,w6,w0,w22,w2],[w7,w341,w1,w6,w0,w2],[w7,w1,w34,w0,w2,w93],[w7,w166,w1,w6,w0,w2],[w1,w34,w0,w3,w2,w77],[w1,w167,w0,w3,w2,w77],[w101,w1,w167,w0,w3,w2],[w1,w167,w0,w3,w2],[w1,w123,w34,w0,w3,w2],[w7,w1,w91,w0,w3,w2],[w7,w1,w6,w113,w3,w2],[w30,w1,w34,w0,w3,w2],[w1,w34,w0,w42,w3,w2],[w26,w1,w34,w0,w3,w2],[w100,w15,w6,w0,w3,w2],[w7,w1,w34,w0,w2,w342],[w1,w34,w226,w0,w3,w2],[w248,w72,w6,w0,w3,w2],[w1,w34,w0,w78,w3,w2],[w100,w72,w6,w0,w3,w2],[w100,w6,w0,w3,w2],[w7,w72,w6,w0,w3,w2],[w1,w0,w42,w78,w3,w2],[w7,w1,w6,w0,w22,w2],[w7,w127,w6,w0,w3,w2],[w7,w1,w92,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 182) (nx := s24_x_4) (decHints s24_P 141 [16859857837067100543,14033109974100385579,14538040895514938873,5693953689191652857,4568371793465963536,17676873912965597944,17310413166460401221,795940994020400906,16080939842622580480,16080933274311851009,17747361858642500193,18303155572563894085,5447555232856924105,9162558886320922571,17334131750703408840,15418815171173903389,6873915730994095421,16126094001412628232,9219424523270162865,16107259547560663795,16086085953016427793,5401820521665607361,3913522935135]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (s24_d_5_0 ++ (s24_d_5_1 ++ s24_d_5_2))
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append s24_l_5_0 (LevelN_append s24_l_5_1 s24_l_5_2))
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 178 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : List (List Nat) := [[w1,w0,w8,w3,w2,w114],[w67,w1,w0,w8,w3,w2],[w7,w1,w6,w0,w13,w2],[w1,w6,w0,w19,w8,w3,w2],[w1,w6,w0,w19,w3,w2],[w1,w6,w0,w8,w3,w2,w53],[w1,w6,w0,w3,w2,w53],[w23,w1,w6,w0,w8,w3,w2],[w23,w1,w6,w0,w3,w2],[w30,w1,w6,w0,w3,w13,w2],[w30,w1,w6,w0,w3,w2],[w0,w8,w3,w13,w2],[w1,w8,w3,w17,w2],[w7,w6,w0,w13,w2],[w1,w0,w8,w3,w40,w2],[w39,w1,w0,w8,w3,w2],[w1,w0,w19,w8,w3,w2],[w1,w0,w8,w3,w2,w53],[w23,w1,w0,w8,w3,w2],[w30,w6,w0,w3,w13,w2],[w1,w0,w8,w3,w2,w93],[w7,w1,w0,w8,w3,w2],[w67,w1,w0,w3,w2,w114],[w7,w1,w6,w0,w3,w2,w82],[w73,w1,w6,w0,w3,w2,w82],[w73,w1,w6,w0,w3,w2],[w67,w1,w6,w0,w84,w3,w2],[w1,w6,w0,w84,w3,w2],[w30,w99,w1,w6,w0,w3,w2],[w67,w1,w6,w0,w3,w2,w77],[w7,w99,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w17,w2],[w1,w6,w0,w3,w41,w17,w2],[w1,w6,w0,w3,w41,w2],[w1,w6,w0,w3,w17,w2,w112],[w1,w6,w0,w3,w2,w112],[w102,w1,w6,w0,w3,w17,w2],[w102,w1,w6,w0,w3,w2],[w26,w1,w6,w0,w3,w17,w2],[w26,w1,w6,w0,w3,w2],[w250,w1,w6,w0,w3,w2,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 178) (nx := s24_x_5) (decHints s24_P 1099 [1287918443612217378,17515026283064564498,6858098160578789466,2164365940805966617,13091998594566840883,3593891586718265621,1287848074867121699,10517703617626755084,13215956182820600700,4936992180574373475,2272066049794620475,15568683411508019066,2440881690719941403,1075145036714786485,10061476086368406348,11750763034476220299,6580354942207575242,10788303591683353514,8617275845726136169,13796659211451987803,1082605034798125860,17566126346217771715,3968640016408016731,8378804234827863859,3527180509181624503,826406646607476491,8813790034430869419,17558387615827038011,10146947695942380339,5827486329990099423,5709301756172685562,6148013955768304567,17502469322820629232,2445506334064399133,16098946103240291103,16103731880110730289,3670519821131053617,8282647679265481445,18176247715505111808,13112528480326718493,2350229182297995183,2160407866555534064,14424857777308192692,9862932663110128887,2159718465011682879,6133331148395917093,743029127321637343,5827462269963808544,18239297083788033020,4586901235601282333,147506272522280447,17734911243656037137,995310964564893555,1116624428679040030,85364012355617021,6705439773763496939,12937488442351216671,14930873064379832504,4247002148421506288,9184521064355274587,17995926189942707452,11165156792977207104,11235348271323900779,9184521066643127647,17577576789152055804,17420643693940722928,14065648669518732401,17325106906004779295,14534275984052526936,3527179486441960387,12735087948101307455,1654949017477387504,8205313271711580383,18284860030975942910,14480580847104331672,17643624907891668815,17442207346065702871,4303187380036054816,17910804675016740667,554641081565687036,1928011305879317534,1364687572772708268,17374874157771585631,50367197175904285,15110824811776649346,6900352247997538073,3148412730977532,10443877351582369819,16133565286009740032,675529979969080000,113117146951065136,14136553905532461872,5833324667056448635,3318584161823324575,5624418364041410107,5072310027456555819,17562554986837293115,17795827386142132377,12974650061793386331,17705543030618197862,12923993441018010369,2530448730896690069,4832701708097412955,17706216338040420463,4266963237188103234,14175627426730013798,1278143642918844556,10444323110152903537,11489702545001300448,11664113809638940532,12372935906359374144,13520065251427134911,12976025744784926639,13770697019574275003,13233530359072661755,8734513415275899281,6098401074668337863,4567808882731386527,15522623087338724861,16072066579129048568,8365229904919753968,10199932635358458129,17801453313006286603,8367116003259643225,9845395912931146511,13182281534088520159,10758874433293585908,5827528553314971871,1953327603952183295,3122526067]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w250,w1,w6,w0,w3,w2],[w7,w1,w6,w0,w2,w93],[w7,w1,w6,w0,w3,w2,w77],[w101,w1,w6,w0,w3,w2,w77],[w101,w1,w6,w0,w3,w2],[w7,w1,w123,w6,w0,w3,w2],[w1,w123,w6,w0,w3,w2],[w30,w7,w1,w6,w0,w3,w2],[w7,w1,w34,w0,w3,w2],[w1,w34,w0,w3,w2],[w7,w1,w6,w0,w42,w3,w2],[w1,w6,w0,w42,w3,w2],[w26,w7,w1,w6,w0,w3,w2],[w7,w15,w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 178) (nx := s24_x_5) (decHints s24_P 275 [3870196780156010742,13373074120864123284,18132019158708884917,12896603850502193382,7748993240868548608,8018305028815576075,17999185016021047027,1245088185205365161,10500592350005623172,134948300720533275,13275464065952641712,9309699863861246650,12360274752125498904,15563207879278200822,2157989218326887404,135049920908590848,10088079038625095156,16108001432187210480,3098730462124640001,3142434722659090079,11469276329098338507,12816989436408167600,18013475606030585022,17389789839131275744,9346232431956815796,10500594713417516678,1987094326294994835,1448313115714884943,9152633010680361281,5700243163353046946,17667614689852081916,16087560713792254234,40526606929]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := (s24_d_6_0 ++ s24_d_6_1)
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append s24_l_6_0 s24_l_6_1)
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_6 : 55 = s24_d_6.length := by decide +kernel
def s24_d_7 : List (List Nat) := [[w1,w6,w0,w8,w3,w2],[w1,w0,w8,w3,w2],[w59,w6,w0,w3,w2],[w1,w6,w0,w3,w2,w82],[w67,w1,w6,w0,w3,w2],[w1,w6,w0,w3,w17,w2],[w1,w6,w0,w3,w2,w77],[w7,w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 55) (nx := s24_x_6) (decHints s24_P 421 [2747514498782012211,3681098195131049506,3727910873666171697,16498340204675027187,3232442105767059520,2166759886311882092,2676636526625051154,13889653072722998069,17580944302427539655,2442721101746283504,16509705723412882002,7955801595829427777,2566529667250415135,13065317802210108194,17617588562649413498,15231985801972760544,11741218395095391034,3689061846415049051,208099013283677154,12814343891242898403,4991147349240579029,1433663473830477887,846504198721793,5561404654234975747,15217491570886328593,16527421123491721949,6149206040242363921,8605137236133811542,7706273826399808285,3420368601703643105,1229500210047972503,4308978364884186683,3683389993627091718,1971926813598871835,4288466846325440321,17560067737615352859,4899923193525779379,12989599533785695296,4920169693456331505,4]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 8 = s24_d_7.length := rfl
def s24_d_8 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 8) (nx := s24_x_7) (decHints s24_P 44 [14267957593356252710,3823481526604068421,12822016133073744332,487651311583237149]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 4611403436422790910
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,4,9,15,17,23,24,27,29],[0,8,16,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,512,32768,131072,8388608,16777216,134217728,536870912]
def s25_QM : List Nat := [1,256,65536,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 10 4 16 73300775185 1099511627775 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [131040]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 192246292446641916
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s17_B s17_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,4,9,13,19,21,25],[0,1,8,18,20,24,27,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,16,512,8192,524288,2097152,33554432]
def s26_QM : List Nat := [1,2,256,262144,1048576,16777216,134217728,536870912]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 7 8 256 282578800148737 72057594037927935 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w1,w6,w0,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [122848]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 5796971623638564860
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,0,8),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18446744069414584320,5,[2,1,3,0,4],false) := mkSlice (w := 32) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (858993459,6,[2,3,0,4],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (2814792717434890,5,[1,4,5],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (858980352,5,[0,2,3],false) := mkSlice (w := 16) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18446462603027742720,8,[2,1,3,5,0],false) := mkSlice (w := 16) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (3689348814741910323,9,[2,5,0,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (3689292520605548544,6,[2,5,0,3],false) := mkSlice (w := 16) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (71777214294589695,8,[2,0,1,4,5],false) := mkSlice (w := 0) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (217020518514230019,6,[0,3,4,5],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (47851476196393130,6,[2,1,4,5],false) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (14757395258967641292,6,[4,0,5,3,2],true) := mkSlice (w := 2) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (2459565876494606882,6,[2,5,3,4],false) := mkSlice (w := 1) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (281470681808895,5,[2,0,1,3,5],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (144680345676153346,5,[3,4,5],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (4222189076152335,6,[0,1,4,5],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (12297829382473034410,9,[1,2,5,3,4],false) := mkSlice (w := 1) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SliceProp true s27_R s27_T (4294901760,6,[1,0,2,3],false) := mkSlice (w := 16) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_19 : SliceProp true s27_R s27_T (4294967295,7,[1,2,3,0,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_20 : SliceProp true s27_R s27_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_21 : SliceProp true s27_R s27_T (723401728380766730,6,[1,3,4,5],false) := mkSlice (w := 1) s27_B s17_B s17_L (by decide +kernel)
def s27_Z : List SliceD := [(18446744069414584320,5,[2,1,3,0,4],false),(572662306,5,[2,3,4],false),(858993459,6,[2,3,0,4],false),(2814792717434890,5,[1,4,5],false),(858980352,5,[0,2,3],false),(18446462603027742720,8,[2,1,3,5,0],false),(3689348814741910323,9,[2,5,0,3,4],false),(3689292520605548544,6,[2,5,0,3],false),(71777214294589695,8,[2,0,1,4,5],false),(217020518514230019,6,[0,3,4,5],false),(47851476196393130,6,[2,1,4,5],false),(14757395258967641292,6,[4,0,5,3,2],true),(2459565876494606882,6,[2,5,3,4],false),(281470681808895,5,[2,0,1,3,5],false),(144680345676153346,5,[3,4,5],false),(4222189076152335,6,[0,1,4,5],false),(12297829382473034410,9,[1,2,5,3,4],false),(2863311530,6,[1,2,3,4],false),(4294901760,6,[1,0,2,3],false),(4294967295,7,[1,2,3,0,4],false),(1085102592571150095,7,[0,1,3,4,5],false),(723401728380766730,6,[1,3,4,5],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_21
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,5,4)]),(1,[]),(2,[(0,0,1),(1,0,1)]),(3,[(1,1,2)]),(4,[(2,1,2),(3,3,0)]),(0,[(1,1,2)]),(5,[(2,0,2),(1,1,2)]),(4,[]),(4,[(2,1,2)]),(6,[]),(2,[]),(7,[]),(2,[(3,0,1)]),(8,[(3,2,3),(3,5,4)]),(9,[]),(9,[(3,1,3),(3,4,2)]),(10,[]),(4,[(2,0,2)]),(3,[(2,1,2)]),(4,[(0,0,2)]),(11,[(1,2,3),(0,5,1)]),(12,[]),(13,[(1,2,3)]),(4,[(1,1,2)]),(3,[(2,0,2)]),(1,[(0,1,2),(1,1,2)]),(10,[(0,2,3),(1,2,3)]),(3,[(0,1,2)]),(14,[]),(15,[(1,2,3)]),(15,[(2,2,3)]),(8,[]),(15,[(0,2,3)]),(3,[(0,0,1)]),(15,[(0,1,2)]),(14,[(0,1,2)]),(14,[(0,0,2)]),(15,[(0,1,3)]),(15,[(2,1,3)]),(9,[(3,1,3)]),(14,[(2,0,2)]),(15,[(3,2,3)]),(15,[(2,1,2)]),(15,[(3,1,2)]),(11,[(0,3,4)]),(14,[(3,0,1)]),(11,[(3,3,4)]),(15,[(3,1,2),(1,4,3)]),(3,[(3,0,1),(1,3,2)]),(8,[(3,2,3),(1,5,4)]),(1,[(2,0,1)]),(9,[(3,1,2),(3,4,3)]),(15,[(1,1,3)]),(3,[(1,0,2)]),(4,[(0,1,2)]),(14,[(3,0,2)]),(8,[(3,2,4),(3,5,3)]),(5,[(1,1,2),(2,5,0)]),(11,[(2,0,3)]),(5,[(1,1,2),(3,5,0)]),(15,[]),(9,[(1,1,3)]),(11,[(1,2,3)]),(11,[(1,2,3),(0,5,0)]),(11,[]),(9,[(1,1,2)]),(14,[(0,0,1)]),(9,[(2,1,2)]),(15,[(2,1,3),(3,4,2)]),(3,[(2,0,2),(1,3,1)]),(3,[(2,0,2),(3,3,1)]),(4,[(3,1,2)]),(5,[(1,1,2),(0,0,2)]),(5,[(3,0,2),(1,1,2)]),(5,[(1,1,2),(1,5,0)]),(11,[(1,2,3),(0,5,4)]),(1,[(3,0,1)]),(15,[(3,1,2),(3,4,3)]),(15,[(3,1,3),(3,4,2)]),(3,[]),(3,[(3,1,2)]),(6,[(3,0,3),(0,5,4)]),(9,[(3,1,2)]),(8,[(0,2,4)]),(8,[(3,2,3)]),(3,[(0,0,2)]),(8,[(3,2,4)]),(8,[(0,3,4)]),(6,[(1,0,1),(2,5,3)]),(10,[(0,1,2)]),(3,[(2,0,1)]),(5,[(0,2,4),(1,1,2)]),(15,[(3,1,3)]),(8,[(0,2,3),(1,3,4)]),(7,[(3,2,3)]),(12,[(2,2,3)]),(1,[(2,1,2)]),(10,[(3,1,2),(1,4,3)]),(7,[(1,2,3)]),(7,[(2,0,3)]),(11,[(2,1,3)]),(11,[(0,0,1)]),(5,[(1,1,2),(2,5,3)]),(5,[]),(16,[]),(17,[(2,1,2),(3,4,3)]),(14,[(1,1,2)]),(0,[]),(18,[(2,2,3),(3,4,1)]),(18,[(3,2,3)]),(18,[(3,2,3),(3,4,1)]),(15,[(3,2,3),(1,4,1)]),(19,[]),(20,[]),(17,[(0,1,3)]),(18,[]),(8,[(2,3,4)]),(6,[(1,0,3),(1,1,3)]),(6,[(1,1,3),(1,5,0)]),(1,[(1,0,1)]),(9,[(0,2,3)]),(9,[(2,2,3)]),(6,[(3,0,3),(3,5,4)]),(6,[(3,0,3),(3,3,4)]),(3,[(3,0,1)]),(6,[(3,0,3),(1,5,1)]),(6,[(3,0,3),(1,1,3)]),(6,[(3,0,3),(2,5,1)]),(6,[(0,3,4),(3,0,3)]),(15,[(1,1,2)]),(6,[(3,0,4),(1,5,3)]),(6,[(3,0,4),(2,5,3)]),(5,[(1,1,2),(0,5,0)]),(5,[(1,1,2)]),(6,[(1,0,1),(1,1,3)]),(6,[(1,0,1),(1,5,3)]),(6,[(3,3,4),(1,5,0)]),(6,[(1,0,3),(3,5,4)]),(5,[(1,0,2),(1,1,2)]),(6,[(1,1,3),(2,5,0)]),(8,[(2,2,4)]),(6,[(3,1,3),(1,1,3)]),(8,[(1,3,4)]),(9,[(0,1,2)]),(8,[(0,2,3),(1,5,4)]),(8,[(2,3,4),(0,5,2)]),(8,[(0,2,3),(1,2,4)]),(8,[(2,2,4),(0,2,3)]),(8,[(0,2,3),(2,3,4)]),(8,[(2,2,4),(3,2,3)]),(8,[(1,2,4),(0,5,3)]),(8,[(2,2,4),(1,5,0)]),(8,[(2,2,4),(3,5,3)]),(8,[(0,3,4),(3,5,2)]),(18,[(1,2,3)]),(13,[]),(17,[(1,1,2)]),(21,[]),(5,[(2,0,2)]),(18,[(2,2,3)]),(21,[(0,2,3)]),(5,[(3,0,2)]),(5,[(1,0,2)]),(17,[]),(8,[(2,3,4),(1,3,4)]),(8,[(2,3,4),(0,3,4)]),(6,[(3,0,3)]),(16,[(1,0,3),(3,3,4)]),(16,[(1,2,3),(1,0,3)]),(6,[(1,1,3)]),(8,[(0,2,3)]),(16,[(1,0,3),(0,5,4)]),(16,[(1,0,3),(3,5,4)]),(6,[(3,1,3)]),(8,[(1,2,4)]),(16,[(1,0,3),(1,5,2)]),(16,[(1,0,3),(2,5,2)]),(16,[(1,0,3),(3,2,4)]),(6,[(1,0,3),(3,3,4)]),(16,[(3,1,4),(1,5,2)]),(16,[(3,1,4),(2,5,2)]),(16,[(1,1,2),(3,2,4)]),(16,[(1,1,2),(0,5,4)]),(16,[(1,1,2),(3,5,4)]),(6,[(3,3,4),(2,5,0)]),(16,[(3,3,4),(1,5,2)]),(16,[(3,3,4),(2,5,2)]),(16,[(1,2,3),(3,3,4)]),(16,[(1,2,3),(0,5,4)]),(16,[(1,2,3),(3,5,4)]),(16,[(1,0,3)]),(6,[(1,0,3)]),(16,[(3,1,4)]),(6,[(3,0,4)]),(16,[(1,1,2)]),(6,[(1,0,1)]),(16,[(3,3,4)]),(6,[(3,3,4)]),(16,[(1,2,3)]),(16,[(3,2,4)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,7,8,9,12,13,15,17,18,19,20,21,22,23,24,27,30,33,35,36,38,39,41,43,44,45,49,52,53,54,60],[0,1,16,29,31,32,34,40,48,50,51,55,56,57,59,61])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,128,256,512,4096,8192,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,134217728,1073741824,8589934592,34359738368,68719476736,274877906944,549755813888,2199023255552,8796093022208,17592186044416,35184372088832,562949953421312,4503599627370496,9007199254740992,18014398509481984,1152921504606846976]
def s27_QM : List Nat := [1,2,65536,536870912,2147483648,4294967296,17179869184,1099511627776,281474976710656,1125899906842624,2251799813685248,36028797018963968,72057594037927936,144115188075855872,576460752303423488,2305843009213693952]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 200 200 65535 34 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,281479271743489,4503668347895824,72058693566333184,17592454483968,281479271743489]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[60,7,10,14,115,31,113,112,79,1,11,64,103,155,163,157],[9,22,107,32,16,5,8,104,38,30,18,28,21,34,37,6],[29,24,33,3,159,27,52,87,23,46,57,154,12,116,133,43],[41,109,62,158,74,162,58,54,89,88,71,61,49,82,40,53],[0,179,36,102,160,39,68,76,80,176,97,161,185,200,207,188],[203,209,210,42,85,130,172,204,236,83,84,139,169,229,255,282],[337,124,205,206,208,213,214,218,222,224,232,235,237,35,257,276],[279,86,370,392,182,194,201,202,211,212,17,216,217,219,220,225],[234,239,250,275,308,334,338,362,371,372,390,118,136,19,223,226],[228,230,238,240,47,65,256,259,280,290,293,316,332,339,342,365],[375,92,397,399,168,190,13,215,221,227,55,263,265,271,272,274],[283,286,297,309,314,315,317,333,354,360,361,363,90,366,374,382],[383,393,395,398,400,401,411,413,429,431,437,120,156,167,171,198],[4,231,233,241,56,243,246,251,253,258,260,262,278,285,288,292],[296,302,303,320,326,327,329,345,346,347,351,355,357,369,373,376],[377,378,379,381,385,391,394,403,405,406,412,414,419,438,440,446],[126,134,140,142,666,173,177,187,196,20,48]]
def s27_d_3 : List (List Nat) := [[w10,w56,w50,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w145,w0,w11,w5,w4],[w10,w1,w0,w251,w11],[w10,w18,w104,w0,w11],[w68,w104,w0,w3,w11],[w1,w28,w130,w5,w2],[w115,w0,w11,w5,w4],[w1,w28,w105,w5,w2],[w15,w1,w28,w11,w9],[w7,w16,w116,w5,w4],[w56,w50,w0,w5,w4],[w10,w56,w1,w0,w21],[w10,w69,w50,w0,w2],[w10,w1,w0,w146,w21],[w206,w50,w0,w5,w4],[w16,w116,w5,w4,w21],[w16,w50,w116,w5,w4],[w10,w16,w50,w0,w5],[w10,w50,w1,w0,w11],[w10,w43,w1,w0,w21],[w60,w63,w0,w5,w4],[w43,w63,w0,w5,w4],[w29,w1,w28,w147,w2],[w10,w43,w16,w0,w9],[w10,w43,w35,w0,w2],[w10,w16,w35,w0,w11],[w10,w106,w16,w0,w9],[w16,w35,w0,w5,w31],[w170,w1,w0,w5,w20],[w60,w1,w0,w5,w31],[w10,w27,w16,w35,w0],[w10,w35,w0,w146,w2],[w10,w56,w16,w35,w0],[w10,w252,w16,w35,w0],[w60,w1,w343,w5,w4],[w161,w1,w28,w11,w4],[w1,w28,w11,w2,w253],[w10,w59,w104,w0,w11],[w10,w56,w104,w0,w3],[w10,w43,w104,w0,w3],[w16,w171,w3,w5,w4],[w16,w171,w3,w5,w31],[w27,w1,w28,w2,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 8 [16112070641780323599,512]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 42 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w145,w0,w52,w5,w2,w4],[w145,w0,w5,w2,w4],[w1,w0,w11,w5,w4,w148],[w1,w0,w52,w11,w4,w32],[w10,w1,w0,w52,w11,w4],[w10,w172,w1,w0,w52,w5],[w149,w1,w0,w52,w5,w4],[w10,w1,w0,w11,w2,w49],[w33,w1,w0,w11,w5,w49],[w10,w27,w1,w0,w2,w49],[w1,w0,w5,w74,w2,w49],[w1,w0,w117,w5,w4,w49],[w149,w1,w0,w5,w2,w49],[w150,w207,w1,w5,w2,w4],[w207,w1,w173,w5,w2,w4],[w14,w344,w1,w5,w2,w4],[w18,w14,w64,w5,w2,w4],[w345,w14,w1,w5,w2,w4],[w14,w346,w1,w5,w2,w4],[w347,w14,w1,w5,w2,w4],[w18,w14,w57,w5,w2,w4],[w18,w14,w1,w5,w208,w4],[w18,w14,w1,w5,w70,w4],[w348,w14,w1,w5,w2,w4],[w14,w1,w5,w254,w2,w4],[w18,w349,w1,w5,w2,w4],[w18,w1,w350,w5,w2,w4],[w18,w14,w104,w5,w2,w4],[w18,w255,w1,w5,w2,w4],[w10,w18,w1,w0,w11,w107],[w10,w1,w0,w251,w5,w2],[w10,w18,w104,w0,w5,w2],[w10,w18,w351,w1,w5,w2],[w10,w352,w1,w0,w5,w2],[w1,w0,w11,w40,w4,w21],[w1,w0,w5,w129,w4,w21],[w24,w1,w0,w11,w40,w4],[w68,w7,w1,w0,w11,w4],[w29,w1,w147,w40,w2,w4],[w68,w1,w0,w11,w2,w9],[w68,w1,w0,w3,w11,w107],[w68,w104,w0,w3,w5,w2],[w68,w353,w1,w0,w5,w2],[w68,w1,w0,w354,w5,w2],[w64,w0,w174,w5,w2,w4],[w64,w0,w3,w5,w256,w4],[w64,w0,w85,w3,w5,w4],[w64,w0,w355,w5,w2,w4],[w356,w64,w0,w5,w2,w4],[w357,w64,w0,w3,w5,w4],[w64,w0,w5,w2,w4,w9],[w358,w0,w3,w5,w2,w4],[w1,w0,w85,w174,w11,w4],[w359,w14,w1,w0,w11,w4],[w360,w0,w3,w5,w2,w4],[w14,w1,w5,w151,w2,w9],[w1,w0,w361,w3,w5,w2],[w7,w1,w0,w11,w4,w75],[w57,w0,w174,w5,w2,w4],[w14,w1,w28,w5,w2,w9],[w1,w0,w174,w5,w70,w4],[w36,w1,w0,w5,w362,w2],[w36,w1,w0,w130,w5,w2],[w57,w28,w3,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 29 [17698902413025845132,1102345009632291673,12969311069174828821,2256855046284180543,735179686389]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w57,w0,w257,w5,w2,w4],[w57,w0,w3,w5,w208,w4],[w57,w0,w3,w5,w70,w4],[w363,w57,w0,w5,w2,w4],[w364,w57,w0,w3,w5,w4],[w365,w57,w0,w3,w5,w4],[w7,w57,w0,w5,w2,w4],[w1,w28,w3,w65,w2,w4],[w1,w28,w3,w5,w70,w4],[w1,w0,w257,w5,w70,w4],[w36,w7,w1,w0,w11,w4],[w36,w1,w0,w11,w2,w9],[w36,w27,w1,w0,w2,w9],[w14,w258,w1,w0,w11,w4],[w14,w1,w0,w11,w4,w21],[w24,w14,w1,w0,w11,w4],[w7,w14,w1,w11,w94,w4],[w10,w1,w0,w130,w5,w2],[w27,w14,w1,w0,w20,w4],[w64,w0,w22,w5,w2,w4],[w1,w131,w22,w5,w2,w4],[w1,w0,w22,w5,w2,w259],[w1,w108,w0,w22,w11,w4],[w15,w115,w0,w5,w2,w4],[w115,w0,w22,w5,w2,w4],[w115,w0,w5,w2,w4],[w1,w0,w11,w5,w4,w118],[w119,w1,w0,w11,w5,w4],[w1,w0,w22,w11,w4,w32],[w10,w1,w0,w22,w11,w4],[w1,w0,w22,w5,w109,w4],[w1,w366,w0,w3,w2,w4],[w10,w1,w0,w3,w11,w61],[w1,w0,w79,w5,w37,w4],[w1,w0,w79,w11,w5,w4],[w10,w1,w0,w105,w5,w2],[w10,w15,w1,w0,w11,w9],[w15,w1,w28,w5,w2,w9],[w15,w1,w28,w3,w11,w4],[w24,w1,w0,w11,w5,w12],[w7,w152,w0,w5,w2,w4],[w367,w1,w0,w71,w2,w4],[w10,w1,w0,w71,w5,w2],[w260,w7,w1,w0,w5,w4],[w10,w7,w1,w0,w11,w12],[w261,w7,w1,w0,w5,w4],[w29,w1,w147,w5,w2,w12],[w29,w1,w5,w20,w2,w12],[w1,w0,w5,w209,w2,w9],[w27,w1,w0,w5,w20,w12],[w1,w0,w117,w5,w12,w9],[w1,w0,w86,w5,w46,w12],[w25,w1,w0,w47,w2,w153],[w36,w25,w1,w0,w47,w2],[w10,w25,w1,w0,w65,w2],[w25,w110,w1,w5,w2,w4],[w25,w57,w0,w5,w2,w4],[w25,w1,w0,w5,w70,w4],[w25,w1,w0,w5,w2,w31],[w1,w0,w3,w5,w37,w31],[w262,w0,w3,w5,w2,w4],[w10,w1,w0,w3,w209,w2],[w368,w1,w0,w3,w2,w12],[w10,w1,w0,w3,w117,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 29 [13087333806776167339,3434938052277106890,17658387605954121975,18064983716009287554,1057021776]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w369,w1,w0,w3,w2,w4],[w36,w1,w0,w3,w117,w4],[w25,w1,w0,w117,w5,w4],[w1,w370,w5,w2,w4,w21],[w54,w16,w0,w5,w4,w21],[w54,w50,w0,w5,w2,w4],[w24,w95,w1,w0,w5,w2],[w7,w16,w50,w0,w5,w4],[w7,w1,w116,w5,w2,w4],[w10,w7,w1,w0,w11,w21],[w56,w1,w0,w5,w4,w21],[w69,w50,w0,w5,w2,w4],[w10,w69,w1,w0,w2,w21],[w1,w0,w5,w146,w4,w21],[w10,w96,w1,w0,w2,w21],[w206,w1,w0,w5,w4,w21],[w16,w50,w0,w5,w4,w21],[w16,w50,w0,w5,w4],[w10,w16,w1,w0,w5,w21],[w1,w116,w5,w2,w4,w21],[w50,w1,w116,w5,w2,w4],[w50,w1,w0,w11,w5,w4],[w10,w50,w1,w0,w5,w2],[w210,w1,w0,w11,w5,w4],[w43,w1,w0,w5,w4,w21],[w10,w1,w0,w11,w5,w21],[w10,w1,w0,w11,w21],[w63,w1,w0,w5,w20,w4],[w175,w63,w1,w0,w5,w4],[w96,w63,w0,w5,w2,w4],[w16,w63,w0,w5,w4],[w63,w1,w0,w11,w5,w4],[w1,w0,w87,w5,w20,w4],[w24,w60,w1,w0,w5,w4],[w24,w206,w1,w0,w5,w4],[w24,w43,w1,w0,w5,w4],[w1,w0,w11,w5,w4,w371],[w97,w1,w0,w11,w4,w32],[w10,w97,w1,w0,w11,w4],[w1,w0,w11,w5,w4,w372],[w54,w1,w0,w11,w4,w32],[w10,w54,w1,w0,w11,w4],[w7,w56,w1,w0,w4,w32],[w10,w7,w56,w1,w0,w4],[w43,w7,w69,w0,w5,w4],[w43,w7,w1,w0,w4,w32],[w10,w43,w7,w1,w0,w4],[w132,w10,w7,w1,w0,w11],[w10,w7,w1,w0,w11,w80],[w7,w110,w1,w0,w11,w4],[w7,w1,w0,w28,w11,w4],[w97,w211,w0,w5,w2,w4],[w54,w16,w0,w5,w4,w32],[w54,w1,w0,w5,w109,w4],[w7,w373,w1,w0,w5,w4],[w7,w16,w211,w0,w5,w4],[w212,w7,w1,w0,w5,w4],[w54,w120,w0,w5,w2,w4],[w7,w16,w120,w0,w5,w4],[w10,w54,w16,w0,w5,w4],[w10,w7,w1,w0,w146,w4],[w29,w1,w5,w151,w2,w9],[w29,w1,w28,w5,w2,w9],[w10,w29,w1,w0,w147,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 60 [17955731840643174331,4571713545426116449,7060289217930191869,2235191963492481583,5720130556401747191,14048151195257656305,17460263277694220063,2664639285654412068,3418778458744222303,18262065658530975996,214]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w10,w56,w1,w0,w2,w9],[w43,w16,w0,w5,w4,w9],[w43,w35,w0,w5,w2,w4],[w10,w43,w1,w0,w2,w9],[w16,w35,w0,w11,w5,w4],[w10,w16,w1,w0,w11,w9],[w10,w35,w1,w0,w11,w2],[w133,w10,w1,w0,w11,w2],[w1,w0,w28,w11,w2,w9],[w10,w1,w0,w11,w74,w9],[w106,w16,w0,w5,w4,w9],[w10,w106,w1,w0,w2,w9],[w106,w1,w0,w5,w20,w4],[w1,w0,w131,w5,w20,w4],[w16,w1,w0,w5,w31,w9],[w35,w1,w0,w5,w2,w31],[w170,w1,w0,w5,w2,w9],[w1,w0,w5,w20,w31],[w27,w16,w35,w0,w5,w4],[w10,w27,w16,w1,w0,w9],[w10,w27,w35,w1,w0,w2],[w133,w10,w27,w1,w0,w2],[w27,w1,w0,w28,w2,w9],[w10,w27,w1,w0,w20,w9],[w60,w27,w1,w0,w5,w4],[w10,w69,w120,w0,w2,w9],[w10,w16,w120,w0,w5,w9],[w10,w120,w35,w0,w5,w2],[w1,w0,w28,w147,w2,w9],[w10,w374,w1,w0,w2,w9],[w10,w1,w0,w146,w2,w9],[w10,w96,w35,w0,w2,w9],[w10,w96,w35,w0,w2],[w10,w16,w35,w0,w5,w2],[w10,w56,w16,w1,w0,w9],[w10,w252,w16,w1,w0,w9],[w10,w16,w35,w0,w5,w9],[w10,w16,w35,w0,w5],[w60,w16,w0,w5,w4,w9],[w60,w35,w0,w5,w2,w4],[w16,w35,w0,w5,w20,w4],[w263,w60,w1,w0,w5,w4],[w60,w16,w0,w5,w4],[w16,w63,w0,w5,w4,w9],[w24,w16,w35,w0,w5,w4],[w59,w213,w0,w5,w2,w4],[w16,w213,w0,w3,w5,w4],[w214,w215,w0,w5,w2,w4],[w16,w215,w0,w3,w5,w4],[w1,w88,w264,w5,w2,w4],[w43,w16,w0,w3,w4,w32],[w1,w88,w28,w11,w2,w4],[w10,w59,w1,w0,w11,w107],[w10,w56,w1,w0,w3,w107],[w10,w43,w16,w0,w3,w4],[w10,w43,w1,w0,w3,w107],[w375,w1,w0,w3,w11,w4],[w10,w1,w0,w3,w11,w376],[w16,w134,w0,w3,w5,w4],[w1,w171,w3,w5,w2,w4],[w214,w134,w0,w5,w2,w4],[w16,w134,w0,w3,w5,w31],[w1,w171,w3,w5,w2,w31],[w1,w0,w377,w5,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 104 [3890317561920565017,6909363160453402523,4970079500338455283,8018085966158474012,6886318770190939838,17075717916150869908,11344450222108217903,17753168800758994527,5722383180443299820,17984780731120824212,17460344780232798057,12442496951903117177,15127660782536055707,7275089209874116927,459970414074]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w214,w134,w0,w5,w2,w31],[w262,w0,w3,w5,w2,w31],[w1,w0,w3,w5,w70,w31],[w1,w0,w378,w5,w2,w31],[w27,w1,w88,w28,w2,w4],[w10,w59,w106,w0,w2,w4],[w10,w106,w16,w0,w3,w4],[w212,w16,w0,w3,w5,w4],[w1,w379,w3,w5,w2,w4],[w265,w16,w0,w3,w5,w4],[w216,w266,w6,w0,w3,w4],[w152,w6,w116,w3,w2,w4],[w1,w0,w176,w2,w12,w9],[w7,w29,w1,w6,w20,w12],[w1,w6,w0,w117,w12,w9],[w54,w16,w6,w0,w21,w9],[w60,w63,w6,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 7 [17925539933764718065,36]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := ((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ (s27_d_5_3 ++ s27_d_5_4)))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 (LevelN_append s27_l_5_3 s27_l_5_4)))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 273 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w1,w0,w52,w5,w177,w2,w4],[w1,w0,w52,w5,w2,w4,w148],[w1,w0,w5,w2,w4,w148],[w267,w1,w0,w5,w2,w4],[w1,w0,w52,w11,w5,w4],[w1,w0,w52,w5,w2,w4,w32],[w10,w1,w0,w52,w5,w2,w4],[w1,w0,w52,w5,w46,w4],[w1,w0,w11,w5,w2,w4,w49],[w27,w1,w0,w5,w2,w4,w49],[w1,w0,w47,w5,w2,w49],[w10,w1,w0,w5,w2,w49],[w135,w1,w0,w5,w2,w4,w49],[w1,w0,w5,w46,w2,w49],[w33,w1,w0,w5,w2,w49],[w1,w0,w5,w178,w2,w4,w49],[w1,w0,w5,w178,w2,w4],[w14,w207,w1,w5,w2,w4],[w18,w76,w14,w1,w5,w2,w4],[w18,w14,w1,w5,w2,w256,w4],[w380,w18,w14,w1,w5,w2,w4],[w18,w14,w1,w85,w5,w2,w4],[w18,w150,w14,w1,w5,w2,w4],[w18,w14,w1,w5,w2,w4,w75],[w36,w18,w14,w1,w5,w2,w4],[w18,w14,w1,w173,w5,w2,w4],[w18,w14,w1,w11,w5,w2,w4],[w381,w18,w14,w1,w5,w2,w4],[w18,w14,w1,w47,w5,w2,w4],[w10,w18,w14,w1,w5,w2,w4],[w18,w14,w1,w5,w46,w2,w4],[w18,w14,w1,w5,w2,w4,w107],[w33,w18,w14,w1,w5,w2,w4],[w172,w18,w14,w1,w5,w2,w4],[w18,w1,w0,w5,w2,w4,w80],[w98,w18,w1,w0,w5,w2,w4],[w18,w1,w0,w11,w2,w4,w32],[w10,w18,w1,w0,w11,w2,w4],[w33,w18,w1,w0,w11,w5,w4],[w18,w1,w131,w5,w2,w4],[w18,w1,w0,w5,w2,w4,w31],[w18,w1,w0,w5,w2,w31],[w18,w1,w0,w5,w217,w2],[w10,w27,w18,w1,w0,w2,w4],[w1,w0,w5,w254,w2,w4],[w18,w110,w1,w5,w2,w4],[w18,w1,w0,w5,w109,w2,w4],[w18,w1,w0,w5,w74,w2,w4],[w10,w18,w1,w0,w5,w2,w107],[w10,w172,w18,w1,w0,w5,w2],[w18,w1,w218,w5,w2,w4],[w18,w1,w0,w219,w5,w4],[w1,w0,w5,w2,w268,w4],[w149,w18,w1,w0,w5,w2,w4],[w1,w0,w5,w40,w2,w4,w21],[w24,w1,w0,w5,w40,w2,w4],[w7,w1,w0,w11,w40,w4],[w7,w1,w0,w5,w129,w4],[w68,w7,w1,w0,w5,w2,w4],[w29,w1,w5,w40,w2,w4,w9],[w1,w0,w11,w40,w2,w4,w9],[w1,w0,w5,w129,w2,w4,w9],[w68,w1,w0,w5,w2,w9],[w1,w0,w5,w40,w20,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 477 [16622999664302930539,13492691629555600432,13527621355084040890,3874146175849048747,12760210396233513907,13526209360963221686,12912597225236319158,13504971798709794486,1497083071193806111,17777730564249793738,10031971249749453603,14424763987359643315,10588299110798570692,1133524053911120747,4337935072511095031,13455083392678476604,2281984410908687035,7058019861094527799,13452881270669028283,18136905761100659643,18134794335796575203,18100964965755859963,12337817589869260795,12836169018796632939,3513022349193723574,920687884677128947,3441579977341005903,15488938287730851258,5710053275247770927,13069218729344058868,2288379195801185045,16090678649248490227,2368842886435626016,10805009320359412541,1636690201421086671,2525940974015741169,13541245938406928607,12840008190095244066,13527665609759706827,18139286430606818225,3942534397373135984,1095426580262288323,7724072569240568052,17507355861864859423,14817114559251870255,2525955116863569775,2789621114336325855,12840008535024778220,13527666421508525771,12836756744029581887,5756717630089281208,2175726438395936197,17676534514087017759,15794369900266159313,12699963467354078171,2395821548551784390,7277186703052994035,15914364001081040159,13671434124078269778,3521776273955054842,112311071]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w68,w1,w0,w3,w11,w2,w4],[w33,w1,w0,w3,w11,w40,w4],[w1,w0,w3,w5,w2,w4,w382],[w383,w1,w0,w3,w5,w2,w4],[w33,w1,w0,w3,w5,w129,w4],[w1,w0,w3,w5,w384,w2,w4],[w68,w1,w0,w3,w5,w2,w107],[w68,w172,w1,w0,w3,w5,w2],[w1,w0,w5,w40,w2,w81,w4],[w385,w1,w0,w3,w5,w2,w4],[w14,w64,w0,w3,w5,w2,w4],[w14,w1,w3,w5,w94,w2,w4],[w76,w1,w0,w85,w3,w5,w4],[w76,w64,w0,w3,w5,w2,w4],[w64,w0,w3,w5,w2,w4],[w76,w1,w3,w5,w94,w2,w4],[w76,w1,w108,w0,w3,w2,w4],[w1,w0,w3,w5,w2,w4,w386],[w387,w1,w0,w3,w5,w2,w4],[w76,w1,w0,w5,w2,w4,w9],[w14,w1,w0,w85,w3,w11,w4],[w1,w0,w3,w5,w2,w4,w388],[w389,w1,w0,w3,w5,w2,w4],[w1,w0,w85,w5,w2,w4,w9],[w1,w0,w85,w3,w11,w5,w4],[w1,w0,w85,w3,w5,w46,w4],[w14,w1,w3,w5,w151,w2,w4],[w150,w1,w0,w3,w5,w2,w75],[w150,w14,w1,w0,w5,w2,w9],[w36,w1,w0,w3,w5,w2,w75],[w14,w1,w0,w3,w47,w2,w75],[w7,w1,w0,w5,w2,w4,w75],[w1,w0,w3,w11,w2,w4,w75],[w27,w1,w0,w3,w2,w4,w75],[w1,w0,w3,w47,w5,w2,w75],[w10,w1,w0,w3,w5,w2,w75],[w1,w0,w3,w5,w390,w2,w4],[w14,w57,w0,w3,w5,w2,w4],[w14,w1,w28,w3,w5,w2,w4],[w14,w1,w0,w3,w5,w70,w4],[w36,w1,w0,w173,w3,w5,w2],[w36,w14,w1,w0,w5,w2,w9],[w36,w57,w0,w3,w5,w2,w4],[w57,w0,w3,w5,w2,w4],[w36,w1,w28,w3,w5,w2,w4],[w36,w1,w0,w3,w65,w2,w4],[w36,w1,w0,w3,w5,w208,w4],[w36,w1,w0,w3,w5,w70,w4],[w1,w0,w3,w5,w70,w2,w4],[w1,w0,w3,w5,w70,w4],[w36,w7,w1,w0,w5,w2,w4],[w36,w1,w0,w5,w2,w9],[w36,w1,w0,w3,w11,w2,w4],[w36,w27,w1,w0,w3,w2,w4],[w14,w258,w1,w0,w5,w2,w4],[w14,w1,w0,w5,w2,w4,w21],[w24,w14,w1,w0,w5,w2,w4],[w7,w14,w1,w0,w11,w5,w4],[w7,w14,w1,w0,w11,w4],[w14,w1,w0,w130,w5,w2,w4],[w1,w0,w130,w5,w2,w4,w9],[w1,w0,w130,w5,w2,w4],[w14,w1,w0,w11,w2,w4,w9],[w27,w14,w1,w0,w2,w4,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 284 [851734893148848092,13165611546286709685,11494860740289491120,8957393522083967162,11472269482265014495,14672582996133004731,17431122919140822519,13094153585522648077,6177987732832521717,14919859121384176399,1127495422484282783,17706582630191542619,3448397627558943664,17414045005974941107,5919333074842415155,6862841188914888351,2160425806014183932,2020703030554784336,2157645800469819519,13843496815068752800,134945390771110367,17473926263243193022,16117076232138369847,16117170291512702272,1233409602442098240,18090796338255735567,18301979053039445005,2159962888812063595,12383507729194859232,16628800255628651324,18062454538845354674,2160113677312216903,4553647185210747729,16106013542737776117,17854460528204313873,9165945274073693978,3116736325801723844,3683653065873862605,7740336522489708767,653549495951645199,17385004884784126031,66]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w14,w1,w0,w47,w5,w2,w9],[w10,w14,w1,w0,w5,w2,w9],[w14,w1,w0,w5,w20,w2,w4],[w14,w1,w3,w11,w94,w2,w4],[w33,w14,w1,w0,w3,w11,w4],[w14,w1,w0,w3,w217,w2],[w14,w1,w0,w3,w219,w4],[w1,w0,w3,w5,w2,w391,w4],[w392,w1,w0,w3,w5,w2,w4],[w14,w1,w0,w5,w2,w81,w4],[w76,w1,w0,w22,w5,w2,w4],[w169,w1,w0,w22,w5,w2,w4],[w1,w108,w0,w22,w5,w2,w4],[w1,w0,w22,w5,w2,w4,w61],[w51,w1,w0,w22,w5,w2,w4],[w15,w1,w0,w5,w2,w4,w118],[w119,w15,w1,w0,w5,w2,w4],[w15,w1,w0,w22,w11,w5,w4],[w1,w0,w22,w5,w2,w4,w118],[w1,w0,w5,w2,w4,w118],[w119,w1,w0,w22,w5,w2,w4],[w119,w1,w0,w5,w2,w4],[w1,w0,w22,w11,w5,w4],[w1,w0,w22,w5,w2,w4,w32],[w10,w1,w0,w22,w5,w2,w4],[w15,w64,w0,w3,w5,w2,w4],[w76,w1,w0,w3,w177,w2,w4],[w15,w1,w0,w3,w11,w177,w4],[w15,w1,w0,w3,w5,w2,w259],[w169,w1,w108,w0,w3,w2,w4],[w15,w1,w108,w0,w3,w11,w4],[w1,w0,w3,w5,w2,w4,w393],[w394,w1,w0,w3,w5,w2,w4],[w1,w108,w0,w5,w2,w4,w9],[w51,w1,w0,w3,w5,w2,w61],[w1,w0,w3,w11,w5,w4,w61],[w10,w1,w0,w3,w5,w2,w61],[w1,w0,w3,w395,w5,w2,w4],[w15,w1,w0,w79,w5,w2,w4],[w51,w1,w0,w79,w5,w2,w4],[w1,w0,w79,w5,w2,w4],[w1,w0,w3,w396,w5,w2,w4],[w51,w1,w0,w3,w5,w37,w4],[w51,w1,w0,w3,w11,w5,w4],[w179,w1,w0,w5,w2,w4,w9],[w15,w1,w0,w105,w5,w2,w4],[w1,w0,w105,w5,w2,w4,w9],[w1,w0,w105,w5,w2,w4],[w15,w1,w0,w11,w5,w4,w9],[w10,w15,w1,w0,w5,w2,w9],[w15,w1,w0,w5,w20,w4,w9],[w15,w1,w0,w5,w20,w4],[w15,w1,w3,w11,w5,w94,w4],[w15,w1,w0,w3,w11,w4,w32],[w10,w15,w1,w0,w3,w11,w4],[w397,w1,w0,w3,w5,w2,w4],[w1,w0,w398,w3,w5,w2,w4],[w15,w1,w0,w3,w5,w109,w4],[w399,w1,w0,w3,w5,w2,w4],[w400,w1,w0,w3,w5,w2,w4],[w15,w1,w28,w3,w5,w2,w4],[w24,w7,w1,w0,w5,w2,w12],[w24,w1,w0,w5,w2,w12],[w111,w1,w0,w5,w2,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 306 [3197324508080713138,4827813383058821599,2436641711507897695,1063115395553091362,3521766590006747133,864125005021318643,2098096944112082187,4674718881150987279,16131856760480730622,4382759955228598737,17493595112537413624,9165966486546004778,1287850872370743990,4248722986824323135,16117130428616018616,16569646577652248865,12913442303702186939,12836771589965659835,3611323675074803902,2161269514507812027,12619919537107389490,17724679060860313076,3095980513286407551,13088118572467485023,6556782953474821621,8643903388858166027,6668682450859007739,13222387480505999339,15056479533926587893,1005218469922026270,6848604903453307669,16117206717701414830,14318837333604825889,7726122436974735642,1781370925754003731,16094457003643285418,1104334214395145249,18240106100214310386,16981736912634022762,13813453453665153843,6715336637595852734]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w111,w1,w0,w5,w2,w4],[w7,w1,w0,w5,w2,w4,w154],[w7,w1,w0,w71,w5,w2,w4],[w1,w0,w71,w5,w2,w4,w12],[w1,w0,w71,w5,w2,w4],[w7,w1,w0,w11,w5,w4,w12],[w10,w7,w1,w0,w5,w2,w12],[w7,w1,w0,w65,w5,w2,w4],[w7,w1,w0,w5,w37,w4,w12],[w7,w1,w0,w5,w37,w4],[w1,w0,w65,w5,w2,w4,w9],[w29,w1,w5,w2,w12,w9],[w1,w0,w11,w5,w2,w12,w9],[w27,w1,w0,w5,w2,w12,w9],[w1,w0,w65,w5,w2,w12,w9],[w1,w0,w65,w5,w2,w9],[w135,w1,w0,w5,w2,w12,w9],[w1,w0,w5,w37,w2,w12,w9],[w1,w0,w5,w20,w2,w12,w9],[w1,w0,w5,w20,w2,w12],[w1,w0,w86,w5,w2,w4,w12],[w25,w1,w0,w47,w5,w2,w12],[w10,w25,w1,w0,w5,w2,w12],[w25,w1,w0,w65,w5,w2,w4],[w25,w1,w0,w5,w2,w4,w153],[w36,w25,w1,w0,w5,w2,w4],[w25,w1,w0,w5,w46,w2,w12],[w33,w25,w1,w0,w5,w2,w12],[w25,w1,w0,w5,w37,w2,w4],[w51,w25,w1,w0,w5,w2,w4],[w111,w25,w1,w0,w5,w2,w4],[w25,w1,w0,w86,w5,w2,w4],[w1,w0,w86,w5,w2,w4],[w25,w1,w0,w11,w5,w2,w4],[w27,w25,w1,w0,w5,w2,w4],[w25,w1,w0,w47,w5,w2],[w25,w1,w0,w5,w2,w4,w32],[w10,w25,w1,w0,w5,w2,w4],[w10,w25,w1,w0,w5,w2],[w98,w1,w0,w3,w5,w2,w12],[w1,w0,w3,w401,w5,w2,w4],[w1,w0,w3,w5,w2,w4,w402],[w260,w1,w0,w3,w5,w2,w4],[w10,w1,w0,w3,w11,w2,w12],[w33,w1,w0,w3,w11,w5,w12],[w1,w0,w3,w5,w2,w31,w12],[w1,w0,w3,w5,w2,w4,w269],[w1,w0,w3,w5,w209,w2,w4],[w10,w27,w1,w0,w3,w2,w12],[w27,w1,w0,w3,w5,w37,w4],[w1,w0,w3,w47,w2,w12,w153],[w36,w1,w0,w3,w47,w2,w12],[w110,w1,w3,w5,w2,w4,w12],[w1,w0,w3,w65,w2,w4,w32],[w1,w28,w3,w5,w2,w4,w12],[w10,w1,w0,w3,w65,w2,w4],[w10,w1,w28,w3,w5,w2,w12],[w1,w0,w3,w5,w74,w2,w12],[w10,w1,w0,w3,w65,w2,w12],[w10,w135,w1,w0,w3,w2,w12],[w1,w0,w3,w65,w2,w4,w153],[w403,w1,w0,w3,w5,w2,w4],[w57,w0,w3,w5,w2,w4,w12],[w1,w0,w3,w5,w70,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 318 [3741201955577637995,6462720300695665515,15929103448092290266,2160838381513134325,14829565454306184979,16099096519421080031,2157281944756613937,12368774703200423715,17778740942868235962,155825767490454151,3593592085063605888,12882458244665051831,10600897649882373626,2443518618256002847,1603248472242504642,12937611353157519743,13460356249792936122,16081818468731644616,6181948453843286321,9153270395542677488,4355250614668488763,12713647583092683231,9156976909323570125,13098356174920087003,14462952472553961142,13449362255719612085,2274874968470583974,14679799348527346633,17518422399941063619,14108576681083788219,71729301154903014,12617202912019549093,1387635506420977431,6561645336434318835,2157879659197570554,1089083988264292692,13257105462357067504,13092476348287396699,14606777225647607226,11168418960226852301,17783222180459182767,22118998715274]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w36,w135,w1,w0,w3,w2,w4],[w1,w0,w3,w117,w5,w4,w12],[w1,w0,w5,w2,w81,w12],[w149,w1,w0,w3,w5,w2,w12],[w33,w1,w0,w3,w5,w37,w12],[w261,w1,w0,w3,w5,w2,w4],[w1,w0,w79,w5,w2,w4,w12],[w10,w1,w0,w220,w5,w2],[w1,w270,w0,w5,w2,w9],[w10,w404,w1,w0,w3,w5,w2],[w1,w0,w42,w5,w2,w4,w21],[w24,w1,w0,w42,w5,w2,w4],[w180,w7,w1,w0,w5,w2,w4],[w7,w1,w0,w42,w11,w5,w4],[w7,w1,w0,w5,w2,w4,w136],[w26,w1,w0,w5,w2,w4,w21],[w97,w1,w0,w5,w2,w4,w21],[w54,w1,w0,w5,w2,w4,w21],[w24,w1,w0,w5,w2,w21],[w7,w16,w1,w0,w5,w4,w21],[w7,w50,w1,w0,w5,w2,w4],[w210,w7,w1,w0,w5,w2,w4],[w7,w95,w1,w0,w5,w2,w4],[w7,w1,w0,w11,w5,w4,w21],[w10,w7,w1,w0,w5,w2,w21],[w69,w1,w0,w5,w2,w4,w21],[w96,w1,w0,w5,w2,w4,w21],[w16,w1,w0,w5,w4,w21],[w50,w1,w0,w5,w2,w4,w21],[w50,w1,w0,w5,w2,w4],[w210,w1,w0,w5,w2,w4],[w95,w1,w0,w5,w2,w4,w21],[w1,w0,w11,w5,w4,w21],[w10,w1,w0,w5,w2,w21],[w7,w63,w1,w0,w5,w2,w4],[w7,w1,w0,w87,w5,w2,w4],[w24,w54,w1,w0,w5,w2,w4],[w263,w1,w0,w5,w2,w4],[w24,w63,w1,w0,w5,w2,w4],[w63,w1,w0,w5,w2,w4],[w24,w1,w0,w87,w5,w2,w4],[w24,w1,w0,w5,w20,w4],[w24,w69,w1,w0,w5,w2,w4],[w24,w96,w1,w0,w5,w2,w4],[w24,w16,w1,w0,w5,w4],[w24,w1,w0,w11,w5,w4],[w97,w1,w0,w11,w5,w4],[w7,w54,w1,w0,w11,w5,w4],[w54,w1,w0,w11,w5,w4],[w7,w56,w1,w0,w5,w4],[w43,w7,w1,w0,w11,w5,w4],[w43,w7,w1,w0,w5,w4],[w7,w69,w1,w0,w11,w5,w4],[w132,w7,w1,w0,w11,w5,w4],[w7,w1,w0,w11,w5,w94,w4],[w7,w1,w0,w11,w5,w4,w80],[w7,w1,w0,w11,w4,w32],[w10,w7,w1,w0,w11,w5,w4],[w10,w7,w1,w0,w11,w4],[w97,w1,w0,w5,w2,w4,w32],[w54,w1,w0,w5,w2,w4,w32],[w7,w69,w1,w0,w2,w4,w32],[w7,w16,w1,w0,w5,w4,w32],[w7,w211,w1,w0,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 509 [17978277057114161631,12613363173204943885,6740500178604867227,386333180410837683,12963911962800666495,12835841523931033021,1007314394020360970,16121533629218028180,17397295047167560513,12328235718342187975,2159108163215211087,23045522958556148,12759160594764874207,2428835681776849654,13065469272344438521,5899632984384837914,2159688333516192183,12614794524859608965,9592093049424124317,2464468199340707499,14010571502918540187,13454724668220242120,5899702314491780602,14968475707845954238,14099404781336066248,5899440762718758133,1635106947194682109,1635107758872600049,16077198895344639806,16273740855821123153,14057627481435191730,12916243140455394074,13452505755067791029,12736174712300155375,16076755779392858902,17361300357635290209,12749609601585642267,9165493152566460346,7775447986604784318,1232508002017653217,12762059783560436827,13168454626925592502,7718074699479391743,18091518236883857681,7716550593453356721,12889718802267369615,17777600786394955222,7745202751514854941,17994614664159752591,17994622516071871757,17854465600557938205,15371558515456970533,10334597223369997789,13167768244882755025,2161127327496845753,8997599409453698822,7774614684798533500,1495100369562697647,8357169150541383418,2160550318742164415,13666815144302329110,1285761557199792369,13770124570494827855,7730140378009091092,17325875287765393215,18058433810385756043,13804266614206458739,93300407]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w7,w110,w1,w0,w5,w2,w4],[w7,w1,w0,w5,w109,w4],[w405,w7,w1,w0,w5,w2,w4],[w7,w120,w1,w0,w5,w2,w4],[w7,w1,w0,w28,w5,w2,w4],[w10,w97,w1,w0,w5,w2,w4],[w10,w54,w1,w0,w5,w2,w4],[w10,w7,w69,w1,w0,w2,w4],[w10,w96,w7,w1,w0,w2,w4],[w10,w7,w16,w1,w0,w5,w4],[w132,w10,w7,w1,w0,w5,w2],[w1,w0,w47,w5,w2,w9,w44],[w1,w0,w5,w20,w2,w4,w44],[w1,w0,w5,w121,w2,w4,w9],[w1,w181,w0,w5,w2,w4,w9],[w29,w1,w0,w47,w5,w2,w9],[w10,w29,w1,w0,w5,w2,w9],[w29,w1,w0,w5,w20,w2,w4],[w24,w29,w1,w0,w5,w2,w4],[w56,w1,w0,w5,w2,w4,w9],[w43,w1,w0,w5,w2,w4,w9],[w16,w1,w0,w11,w5,w4,w9],[w35,w1,w0,w11,w5,w2,w4],[w133,w1,w0,w11,w5,w2,w4],[w1,w0,w5,w94,w2,w4,w9],[w10,w1,w0,w11,w5,w2,w9],[w10,w1,w0,w11,w2,w9],[w24,w1,w0,w11,w5,w4,w9],[w106,w1,w0,w5,w2,w4,w9],[w1,w0,w131,w5,w2,w4,w9],[w1,w0,w5,w2,w31,w9],[w27,w16,w1,w0,w5,w4,w9],[w27,w35,w1,w0,w5,w2,w4],[w133,w27,w1,w0,w5,w2,w4],[w10,w27,w1,w0,w2,w9],[w27,w1,w0,w5,w20,w4,w9],[w27,w1,w0,w5,w20,w4],[w1,w0,w5,w151,w2,w9],[w1,w0,w28,w5,w2,w4,w9],[w10,w120,w1,w0,w5,w2,w9],[w10,w1,w0,w28,w5,w2,w9],[w1,w0,w28,w5,w2,w9],[w10,w1,w0,w5,w74,w2,w9],[w10,w69,w1,w0,w5,w2,w9],[w10,w69,w1,w0,w2,w9],[w10,w96,w1,w0,w2,w9],[w10,w16,w1,w0,w5,w2,w9],[w10,w16,w1,w0,w5,w9],[w10,w224,w1,w0,w5,w9],[w10,w35,w1,w0,w5,w2,w9],[w10,w35,w1,w0,w5,w2],[w133,w10,w1,w0,w5,w2],[w10,w1,w0,w5,w20,w2,w9],[w175,w1,w0,w5,w2,w4,w9],[w60,w1,w0,w5,w2,w4,w9],[w16,w1,w0,w5,w20,w4,w9],[w35,w1,w0,w5,w20,w2,w4],[w133,w1,w0,w5,w20,w2,w4],[w1,w0,w5,w2,w137,w4,w9],[w69,w1,w0,w5,w20,w2,w4],[w96,w1,w0,w5,w20,w2,w4],[w175,w1,w0,w5,w2,w4],[w60,w1,w0,w5,w20,w2,w4],[w60,w1,w0,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 505 [6164291775442206943,14525721371689839377,7778065868337945585,17992383164164452955,16112520416704048027,2033081120447591505,15777096715059722681,13503750392686255439,17468076632654943921,774606982584852326,13452635211425737491,1279773928138732982,9050837735492548239,8570854526707732331,14419958382275009643,1374381217174370447,4587181351038979965,17403871103477053688,1004954666657497629,2962799667891466709,13771113393700076735,16117164228157238269,1230082471858927761,17993306926247698347,10511238435857967389,17996049439887702266,12664026623347620125,4543271229080647354,10313824932173969364,12835137853365141275,5268638383342481690,1637645267158613439,16071691165595439583,1880843496370405168,16085769571293980945,15828858512637937025,1881934194431697627,5651133160414683615,15140536507793386459,16072495563260514267,2485179578862912673,9509769992793103865,14322547892610769375,11065949711083870166,15582342054212510175,16112629833005129495,17949581996611519137,17985526002572306973,7812638276771105309,11075452170300791705,11068366437641494002,7790834527286772175,11664209380926880153,11212832742248667385,17901595878033562027,7720843188448137672,16789034440464702363,11664159944713174847,13164474072530886142,3569972077775546617,12784346399427467883,18116825774164228806,12424213853572475989,12784429778018131884,16116750752964671158,13459493155842798001,4548262252140764662,268277599837695]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w16,w1,w0,w5,w20,w4],[w1,w0,w5,w20,w2,w137,w4],[w63,w1,w0,w5,w2,w4,w9],[w1,w0,w87,w5,w2,w4,w9],[w24,w16,w1,w0,w5,w4,w9],[w24,w35,w1,w0,w5,w2,w4],[w406,w1,w0,w3,w5,w2,w4],[w64,w0,w3,w11,w5,w2,w4],[w98,w1,w0,w3,w5,w2,w80],[w10,w1,w0,w3,w11,w2,w80],[w33,w1,w0,w3,w11,w5,w80],[w59,w1,w0,w5,w2,w4,w80],[w16,w1,w0,w3,w5,w4,w80],[w213,w1,w0,w3,w5,w2,w4],[w407,w1,w0,w3,w5,w2,w4],[w255,w1,w0,w3,w5,w2,w4],[w10,w1,w0,w3,w5,w2,w80],[w1,w0,w3,w11,w5,w74,w4],[w408,w1,w0,w3,w5,w2,w4],[w215,w1,w0,w3,w5,w2,w4],[w1,w0,w264,w3,w5,w2,w4],[w98,w1,w0,w3,w5,w74,w4],[w98,w59,w1,w0,w5,w2,w4],[w98,w16,w1,w0,w3,w5,w4],[w59,w1,w0,w11,w2,w4,w32],[w56,w1,w0,w3,w2,w4,w32],[w43,w1,w0,w3,w2,w4,w32],[w16,w1,w0,w3,w11,w4,w32],[w110,w1,w0,w3,w11,w2,w4],[w1,w0,w28,w3,w11,w2,w4],[w10,w1,w0,w3,w11,w74,w4],[w10,w59,w1,w0,w11,w2,w4],[w10,w56,w1,w0,w3,w2,w4],[w10,w43,w1,w0,w3,w2,w4],[w10,w16,w1,w0,w3,w11,w4],[w132,w10,w1,w0,w3,w11,w2],[w409,w1,w0,w3,w11,w5,w4],[w33,w59,w1,w0,w11,w5,w4],[w33,w56,w1,w0,w3,w5,w4],[w33,w43,w1,w0,w3,w5,w4],[w410,w1,w0,w131,w5,w2,w4],[w411,w1,w0,w3,w5,w2,w4],[w59,w1,w0,w5,w2,w4,w31],[w16,w1,w0,w3,w5,w4,w31],[w132,w1,w0,w3,w5,w2,w31],[w134,w1,w0,w3,w5,w2,w4],[w271,w1,w0,w3,w5,w2,w4],[w170,w1,w0,w3,w5,w2,w4],[w59,w1,w0,w5,w2,w31],[w16,w1,w0,w3,w5,w31],[w134,w1,w0,w3,w5,w2,w31],[w271,w1,w0,w3,w5,w2,w31],[w1,w0,w3,w5,w2,w31,w269],[w170,w1,w0,w3,w5,w2,w31],[w27,w1,w0,w28,w3,w2,w4],[w10,w106,w1,w0,w3,w2,w4],[w10,w27,w59,w1,w0,w2,w4],[w10,w27,w16,w1,w0,w3,w4],[w132,w10,w27,w1,w0,w3,w2],[w110,w1,w0,w412,w5,w2,w4],[w1,w413,w0,w3,w5,w2,w4],[w59,w1,w0,w5,w109,w2,w4],[w414,w1,w0,w3,w5,w2,w4],[w212,w1,w0,w3,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 272 [12747086011946478609,13458645449825130175,11649699582067809782,13382078191363537338,12325220506489970457,12817134158433301084,11217335596940179651,7740416944472448875,14924077016517230427,6425791758627090882,13045621493289279314,8871512669870755317,13093566335443399631,17613328120737284553,4321962364409677325,16094723410582615151,12173679453299997617,17495110130304874763,4104133700448960468,10349485111432312719,9725364055494630898,10858907337312917233,12230293016397795471,13470546582230015473,1005213241142065849,5963292899628070182,1119458902047854074,7740300111239909617,6980314375502487313,6980416055043034612,18379186776726441461,18230307344208748528,16111054554534048017,12347777232584775617,17370659461275590129,18288486675521842205,2161096560280063005,16125413189591285740,6612912602738695873,16076823086530009889,136183745]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w16,w1,w0,w3,w5,w109,w4],[w1,w0,w3,w5,w2,w415,w4],[w1,w416,w0,w3,w5,w2,w4],[w10,w57,w0,w3,w5,w2,w4],[w10,w1,w0,w3,w5,w70,w4],[w59,w1,w0,w5,w74,w2,w4],[w417,w1,w0,w3,w5,w2,w4],[w265,w1,w0,w3,w5,w2,w4],[w16,w1,w0,w3,w5,w74,w4],[w1,w0,w3,w5,w2,w418,w4],[w419,w1,w0,w218,w5,w2,w4],[w155,w1,w0,w5,w2,w156,w4],[w155,w1,w0,w5,w2,w4],[w1,w0,w3,w420,w5,w2,w4],[w1,w0,w5,w2,w81,w138,w4],[w182,w1,w0,w5,w2,w81,w4],[w1,w0,w421,w3,w5,w2,w4],[w7,w1,w6,w87,w17,w2,w4],[w111,w1,w6,w0,w2,w4,w44],[w7,w29,w1,w6,w2,w4,w44],[w7,w1,w6,w0,w121,w4,w44],[w1,w6,w92,w0,w22,w2,w4],[w29,w272,w1,w6,w3,w2,w4],[w1,w6,w0,w86,w2,w4,w44],[w25,w272,w1,w6,w0,w2,w4],[w182,w1,w6,w3,w2,w138,w4],[w155,w1,w6,w0,w2,w138,w4],[w145,w6,w0,w3,w52,w2,w4],[w145,w6,w0,w3,w2,w4],[w183,w1,w6,w0,w22,w2,w4],[w15,w115,w6,w0,w3,w2,w4],[w115,w6,w0,w3,w22,w2,w4],[w115,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w79,w37,w4],[w266,w1,w6,w0,w3,w37,w4],[w51,w216,w1,w6,w0,w3,w4],[w24,w1,w6,w0,w3,w71,w2],[w111,w1,w6,w0,w2,w12,w9],[w7,w152,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w2,w154,w9],[w152,w6,w0,w3,w2,w4],[w7,w1,w0,w3,w176,w2,w4],[w7,w1,w6,w0,w71,w2,w9],[w1,w0,w3,w176,w2,w4,w12],[w1,w6,w0,w71,w2,w12,w9],[w1,w6,w0,w71,w2,w4,w44],[w1,w0,w3,w71,w176,w2,w4],[w7,w29,w1,w6,w2,w12,w9],[w7,w1,w6,w0,w37,w12,w9],[w7,w1,w6,w0,w20,w12,w9],[w7,w1,w6,w0,w37,w4,w44],[w29,w1,w6,w5,w2,w12,w9],[w29,w1,w6,w3,w20,w2,w12],[w1,w6,w422,w0,w2,w12,w9],[w135,w1,w6,w0,w2,w12,w9],[w1,w6,w0,w86,w2,w12,w9],[w1,w6,w0,w86,w3,w46,w12],[w25,w1,w6,w0,w2,w81,w12],[w25,w1,w6,w0,w2,w184,w4],[w273,w1,w423,w0,w3,w2,w12],[w33,w424,w1,w6,w0,w3,w12],[w33,w216,w1,w6,w0,w3,w12],[w95,w1,w6,w42,w3,w2,w4],[w152,w6,w0,w42,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 125 [6608357077106498667,12750674670998259699,15122824725612138155,2064173700590133040,16076842847280681439,13524584937119523281,16972760068513377365,12804669655691799603,1006942504939027644,13314813995887070374,17925364391989786551,10093162669195380237,3251032371080493964,16069720841324191691,10127722609732273105,15913668096801185274,2158862356230043068,17812263196347559261,14657668085534645533,3408334323]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w7,w1,w6,w0,w2,w136,w9],[w24,w95,w1,w6,w0,w3,w2],[w7,w95,w1,w6,w0,w2,w9],[w97,w1,w6,w0,w2,w21,w9],[w54,w1,w6,w0,w2,w21,w9],[w7,w16,w1,w6,w0,w21,w9],[w7,w1,w6,w0,w20,w21,w9],[w1,w6,w0,w87,w3,w20,w4],[w63,w1,w6,w0,w3,w20,w4],[w24,w60,w1,w6,w0,w3,w4],[w7,w1,w6,w0,w20,w4,w44],[w7,w1,w6,w0,w121,w4,w9],[w7,w29,w1,w6,w0,w20,w4],[w97,w1,w6,w0,w20,w4,w9],[w54,w1,w6,w0,w20,w4,w9],[w7,w175,w1,w6,w0,w4,w9],[w60,w7,w1,w6,w0,w4,w9],[w29,w1,w6,w3,w2,w137,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 273) (nx := s27_x_5) (decHints s27_P 14 [9171529923970333263,18208263906273310654,57241803694247197]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ s27_d_6_3)) ++ ((s27_d_6_4 ++ s27_d_6_5) ++ (s27_d_6_6 ++ (s27_d_6_7 ++ s27_d_6_8))))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 s27_l_6_3)) (LevelN_append (LevelN_append s27_l_6_4 s27_l_6_5) (LevelN_append s27_l_6_6 (LevelN_append s27_l_6_7 s27_l_6_8))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 530 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w1,w0,w52,w5,w2,w4],[w1,w0,w5,w2,w4,w49],[w18,w14,w1,w5,w2,w4],[w18,w1,w0,w11,w5,w2,w4],[w27,w18,w1,w0,w5,w2,w4],[w18,w1,w0,w47,w5,w2,w4],[w18,w1,w0,w5,w2,w4,w32],[w10,w18,w1,w0,w5,w2,w4],[w221,w18,w1,w0,w5,w2,w4],[w18,w1,w0,w5,w46,w2,w4],[w33,w18,w1,w0,w5,w2,w4],[w7,w1,w0,w5,w40,w2,w4],[w1,w0,w5,w40,w2,w4,w9],[w1,w0,w3,w11,w40,w2,w4],[w1,w0,w3,w47,w40,w2,w4],[w1,w0,w3,w5,w129,w2,w4],[w68,w1,w0,w3,w5,w2,w4],[w1,w0,w3,w5,w40,w46,w2,w4],[w33,w1,w0,w3,w5,w40,w2,w4],[w76,w14,w1,w0,w3,w5,w2,w4],[w76,w1,w0,w3,w5,w2,w4],[w14,w1,w0,w85,w3,w5,w2,w4],[w1,w0,w85,w3,w5,w2,w4],[w150,w14,w1,w0,w3,w5,w2,w4],[w14,w1,w0,w3,w5,w2,w4,w75],[w1,w0,w3,w5,w2,w4,w75],[w36,w14,w1,w0,w3,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 1005 [16380494750754587107,4194555456143730364,13051268734621018931,17811660790084793547,2175771621691538306,3401681567587040780,13454257301455879097,4551655650227901434,18139144407518215102,16409799804587102150,3401116985191503090,3890318253369533692,18357903250923257391,6911938005735304422,3205485937264912886,3218563842856166188,18167323174978234924,5511451003481500818,14034558251600458435,12699962914255062212,17636447786914342091,11235411953512719221,15442647324309905307,14678584430017328340,1007608736985875966,12619070750395944239,17642323002834701645,5543064787556815373,18311478802290568206,3729911837868934113,12955646399466422844,13190933062063256059,14068179876712247545,13536618972376855011,16987232821522943052,3439662409411787714,17450256394241166007,4524932025816919616,17721910741566211004,13132421663875198161,3669548919828560379,11212609518270864219,4603237044055651087,15833790420366968000,15817483782992016143,15798118409230434219,14680220843577815599,4175082660080369358,13525219783470616507,13208953235017497017,16486477276170632123,11600744581561039792,2502853666950872943,11600937064638389947,13997059806137662444,4391255633273990348,3599722680897024907,17995179839626132363,12927011760673626915,13528144694790228792,12915959568301081307,13382938544603838142,13541403805247859519,3255535093674724539,13743631172004236458,6911877482018033598,2374303554799908039,232671655008090579,13302376021395181040,15839172880614033545,11366483874648274425,16860300105094112063,14988013136745564289,17297304941521566983,1005389574961987065,15551234086081934167,2531216141654028839,3670573484623463923,3687371248242535424,3232515382696545276,18013096263261461771,13676799714839813932,9195646880240941728,17829997062742995905,14107368464546821901,14113212248116937523,4385447053749861427,15861127980857941052,8943159832821423115,18174789957910887452,12921770527406435485,2158138590731541814,2157820205034253392,14700276524838412192,6751982000921493958,3297535475127135029,795958586339164639,3376325795041275099,15783703536927234827,17357081599304392667,15853654793974177821,12911540929234514443,8133237807404416448,5183866011218024441,14033586834751109199,17357374099800671231,17698394408132301085,18257405062091052301,4825908125980966785,1004552098941485762,8133398421193948181,8133287003237381338,3394697053901622075,810584364775952838,11913380971846881459,17508944165121403499,18433165170825396010,1305480682932138269,16085782204044532732,14803577488335119137,6697801727895281147,4485862033922858483,12901460446170844956,14607181161215097792,9176913666684662363,3592502369916689911,9199765380961346492,18240105209254632358,17802157237288567658,2161216561619099611,19]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w36,w1,w0,w3,w5,w2,w4],[w14,w1,w0,w173,w3,w5,w2,w4],[w7,w14,w1,w0,w5,w2,w4],[w14,w1,w0,w5,w2,w4,w9],[w14,w1,w0,w3,w11,w5,w2,w4],[w14,w1,w0,w3,w11,w2,w4],[w27,w14,w1,w0,w3,w2,w4],[w14,w1,w0,w3,w47,w5,w2,w4],[w14,w1,w0,w3,w47,w2,w4],[w10,w14,w1,w0,w3,w5,w2,w4],[w221,w14,w1,w0,w3,w2,w4],[w14,w1,w0,w3,w5,w46,w2,w4],[w33,w14,w1,w0,w3,w5,w2,w4],[w15,w1,w0,w22,w5,w2,w4],[w1,w0,w22,w5,w2,w4],[w76,w15,w1,w0,w3,w5,w2,w4],[w15,w1,w0,w3,w5,w177,w2,w4],[w169,w15,w1,w0,w3,w5,w2,w4],[w15,w1,w108,w0,w3,w5,w2,w4],[w1,w108,w0,w3,w5,w2,w4],[w15,w1,w0,w3,w5,w2,w4,w61],[w1,w0,w3,w5,w2,w4,w61],[w51,w15,w1,w0,w3,w5,w2,w4],[w51,w1,w0,w3,w5,w2,w4],[w15,w1,w0,w5,w2,w4,w9],[w15,w1,w0,w3,w11,w5,w4],[w15,w1,w0,w3,w5,w2,w4,w32],[w10,w15,w1,w0,w3,w5,w2,w4],[w7,w1,w0,w5,w2,w4,w12],[w1,w0,w5,w2,w4,w12,w9],[w1,w0,w5,w2,w12,w9],[w25,w1,w0,w5,w2,w4,w12],[w25,w1,w0,w5,w2,w4],[w1,w0,w3,w11,w5,w2,w4,w12],[w27,w1,w0,w3,w5,w2,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 1027 [17780829112896351340,13794771252269757213,17595348823794626789,3593717600261661469,16631155498285211128,13671098723255512500,2141444511058601978,5693427281845992477,9515536590352637172,13190474328715440607,18172604160404819450,11212705986548461571,2157783507789679576,16069051286344531826,18301780217779175745,6336565214891849981,16117013396977737489,2724498496852504881,4746587427697712930,17991655240441544325,17518363673419177898,39118707609121628,17608857914435420874,798296018545324932,11791317360734953246,501500177488195523,2158101824997850156,14975383291878884276,14532874233811488719,799107191818727602,5551587465702244575,12735193609063365643,8645403693765037552,16492118267280022399,3666477987051589569,4494405453729362907,2436975955367887627,7070074296789580834,1135173033548058141,3590246574228365276,14975527849238400572,15037730063711977939,4337026566996210143,13524066631782628786,13100702157952302016,795795779871559904,17009846330693132829,15451745826826682320,17590482680281161695,17752928176077558239,101314786447446098,1657095061165357231,18023323198120313320,6133335000953773862,3460101739515720559,14749153668411547422,16163424560994590212,13429495469551886842,18352127781132829445,2158574135400187165,440789468775861477,15087585469487008955,15419620529177677881,9363191978865326623,2304994886517227743,814349925329269450,15418107706018410943,13947478849927446975,11749355931809093873,6571893105200996154,2157851647459849563,3750921143438966646,16105434664588408863,1568750064636916864,10127570848557509711,11750144048269215937,6655950449823441315,5115070887477441989,5699932260799512331,5758756990258573612,2158651366600145692,17680778852137167862,14191251387245595458,17573586616058887857,9031951566195360212,16133285920514211709,4103834430567266129,5472772810598155631,1259871821301661457,2158012226315516928,861044257550249189,14794053155232353035,4355507723752761282,12262259425393053228,817680201785342143,18058300630371524363,17546551810511200066,16130493216058460189,136102260693216353,13793387601154928912,17838683317337031674,43780022880225309,15595834603668967440,12290210069269551099,13342356557040492961,3675832436418780057,6857044835743625899,161586501446523568,2533631323362050,9842784766528100504,3458817437043038345,13824908551792872432,2160179346570550782,10511158704898232201,12329606361371487001,4072664737990582095,5765504934908444446,14482363343945721864,2157402204839735503,11664073388336344346,281475781381454772,17080497478061850629,13527551001038380013,217017800252170719,13527020937585354798,2160498428552551931,3471918976949129162,2999924208103716719,4823832247412850319,17325078640051007967,17344198832501181213,18383654060837243692,12817165308956486173,169]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w1,w0,w3,w47,w5,w2,w12],[w1,w0,w3,w5,w2,w4,w12,w32],[w10,w1,w0,w3,w5,w2,w4,w12],[w10,w1,w0,w3,w5,w2,w12],[w1,w0,w3,w65,w5,w2,w4,w12],[w1,w0,w3,w65,w5,w2,w4],[w1,w0,w3,w5,w2,w4,w12,w153],[w36,w1,w0,w3,w5,w2,w4,w12],[w135,w1,w0,w3,w5,w2,w4,w12],[w1,w0,w3,w5,w46,w2,w12],[w33,w1,w0,w3,w5,w2,w12],[w1,w0,w3,w5,w37,w2,w4,w12],[w1,w0,w3,w5,w37,w2,w4],[w51,w1,w0,w3,w5,w2,w4,w12],[w1,w0,w220,w5,w2,w4],[w1,w270,w0,w3,w5,w2,w4],[w157,w1,w0,w5,w2,w9],[w10,w157,w1,w0,w3,w5,w2],[w7,w1,w0,w42,w5,w2,w4],[w26,w7,w1,w0,w5,w2,w4],[w7,w1,w0,w5,w2,w4,w21],[w1,w0,w5,w2,w4,w21],[w24,w7,w1,w0,w5,w2,w4],[w24,w1,w0,w5,w2,w4],[w7,w1,w0,w11,w5,w4],[w7,w1,w0,w5,w2,w4,w32],[w10,w7,w1,w0,w5,w2,w4],[w1,w0,w5,w2,w4,w9,w44],[w29,w1,w0,w5,w2,w4,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 998 [14106175373736223209,1025713653702341155,8007731858091408527,1205752899458429110,11664248736194879281,3509389378619044396,12843615996018479067,863316682431380922,4446138102233394284,806638975706080050,15842342343653536523,17352104225340764642,13969951586485529117,13776530210024370354,13969896882682328014,2274867329253514738,14105811827733688777,6175908794472739379,8015405629109112667,14107404745414931400,2160215657102936051,18094897818239185500,17080497504031388127,15842268535754240479,2157509325579476748,17411443768951553148,9286295017012312861,9880321173038948119,13969896921955751535,16299524908077162136,17920124367134468273,11948633360532908573,17653742276734820282,13743177617952087695,18352469622829817791,1922124304849428252,16108136846240754672,13204304251479860385,10023536997245307592,13081638709120672651,10311186064566094680,13673455182197682458,1888030188280864528,18355188135849221905,16347664089050208797,2475623164677195009,2441273314430031282,2058647704891940638,6581205857654612969,3612760605449369010,945178519516880603,945178549392904482,3459729944776410082,2158316187454414352,1234605473860784669,12839694229855646354,2166844663509098784,1581343118000324744,13260916301629611776,11677670035270704009,16098382239665425914,41673645992383697,12239616134711319427,12720442121968881664,2157234670614409222,2160180668347739005,2158853499629898893,1250907875397721901,15122824880621295281,11231166004183818011,2292859894810831088,11935965773304831473,2170160838173116081,1432671453922320268,12370084284258705246,6696586520209842655,3876107638603198943,16095329476658323935,5842679523272890849,11212673420932018449,1875392873630458335,18157224068074531745,16963719620458242527,1932571003671728609,17776106944325424817,2161413223305960989,1435358618918841342,17370931178188640603,2161375701443390749,17428683940664703791,16252082250876411412,13394091348993373427,17866307340751281654,11729262192530067229,17369888615940570458,6853905481851731229,11465591474071917249,16131259575796096989,17428892203259649265,15188023395244518429,2602501424909432315,18383114969147012849,1165851773693137259,4624619586037351135,11682867106501737660,6930472293887877793,851351568231968241,2166234578033312479,1880974321553367485,3312996903039450394,206896214851689376,16076673823190063100,2387431014888504578,1269485066126225883,1230290844385215199,1225787345171721713,3351207799891821279,3313154725411141787,15133768208695143217,12327780306856783351,14918939694086704641,7002518108107764261,6854059719553733152,17296830836338503692,17298047958245142829,43266314541]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w1,w0,w11,w5,w2,w4,w9],[w27,w1,w0,w5,w2,w4,w9],[w1,w0,w47,w5,w2,w9],[w10,w1,w0,w5,w2,w4,w9],[w10,w1,w0,w5,w2,w9],[w1,w0,w5,w20,w2,w4,w9],[w1,w0,w5,w20,w2,w4],[w24,w1,w0,w5,w2,w4,w9],[w1,w0,w3,w11,w5,w94,w2,w4],[w1,w0,w3,w5,w94,w2,w4],[w76,w1,w0,w3,w11,w5,w2,w4],[w1,w0,w3,w11,w5,w2,w4,w80],[w1,w0,w3,w5,w2,w4,w80],[w98,w1,w0,w3,w11,w5,w2,w4],[w98,w1,w0,w3,w5,w2,w4],[w1,w0,w3,w11,w2,w4,w32],[w10,w1,w0,w3,w11,w5,w2,w4],[w10,w1,w0,w3,w11,w2,w4],[w33,w1,w0,w3,w11,w5,w4],[w1,w0,w131,w3,w5,w2,w4],[w1,w0,w3,w5,w2,w4,w31],[w1,w0,w3,w5,w2,w31],[w1,w0,w3,w5,w217,w2],[w10,w27,w1,w0,w3,w2,w4],[w1,w0,w3,w5,w151,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 993 [16112684495055557343,17361708607751527698,17409508369394303533,9012032897180360523,2167835207214960929,11683145648044970365,1581290350796071329,16070007714148482348,17401101356269819170,11718825423123079725,10533347932144870111,1717231355738894205,17373227796392934702,11465901988850414125,3252407221770904094,2168555647627246626,2481815394630950716,1288625524280534991,12385512436616771870,12835915495347458592,3295142448272121493,1255988290647088091,13772816461558653202,12104181780559638013,15790515232049341147,3665814415415061173,17965753881036271091,9452476824616395565,16117145234765458937,2142499404989045554,17875596005561031665,3312345926778950189,2498327972906327970,13633204327748414962,16077625130710412793,3310334928788045890,1914556971321978916,2418765021070942091,16267896795092087073,2160238949875980977,16108158349300470047,16099150701795132226,13205362678764848450,12718037108967792406,10057714391868251640,16265015138542556851,3322568967307530657,12343826808893993439,13493592668720044955,1787676927471981066,12392732093434834417,11614219092075064315,16117026383650300639,2158701055362077169,9286332039159734196,14033421638262791679,16341829950170580935,14035989223601636592,11330916883646225757,3509328454055288733,15196321558749454515,17618327151519739389,17372273547350982458,3310714370947481373,10439075253071094037,5971513977081245168,17334600278798627269,16245941752964182868,12129002015171957075,1176247755896591010,5971609354177999146,16076756265572241168,6130317169270930258,2112996440735592795,16514121013157450463,10305345976874783455,16070582840154091038,16074300205573206370,7124425831208841872,3310472340949770772,12799759152388890880,5971670482382008736,16073960533197263385,7124554906768320594,12255045151501649653,3311149438779941599,7124578259708338038,1437651996569891098,1230082016697862385,4111208129005588703,5971527962332376561,2045442447050347025,17428729407174989041,16116712569196716325,3314195089301828752,1653242682812719094,17485807927763972575,7130559607673529645,14280741747046100764,795840749249802431,12251811864480972028,17496255592992582197,3314596277342312237,2823177588343262546,1473486254033302239,1088858656944255711,3238960456998684145,3310445836444839411,1558708438732705634,1885355725321997221,14983750146865109550,1118913549311144191,17373043341825007793,3314385061473161088,1222902250314076087,17969222811210685963,17370901830202017581,1231751544560947072,1202655785749897487,13731898513568084145,3390632087965831650,2166762244143102831,1288625514130314978,13450591942507703793,12830950087007865616,16071145802992394768,17694888299601138050,16074913732707471273,11032853453471619618,6036299244444204178,2512766429257855827,3684412972424479277,2]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w110,w1,w0,w3,w5,w2,w4],[w1,w0,w3,w5,w109,w2,w4],[w10,w1,w0,w28,w3,w5,w2,w4],[w1,w0,w28,w3,w5,w2,w4],[w36,w10,w1,w0,w3,w5,w2,w4],[w98,w10,w1,w0,w3,w5,w2,w4],[w10,w1,w0,w3,w5,w74,w2,w4],[w1,w0,w3,w5,w74,w2,w4],[w1,w0,w218,w3,w5,w2,w4],[w1,w0,w3,w219,w5,w4],[w1,w0,w3,w5,w2,w156,w4],[w1,w0,w5,w2,w81,w4],[w149,w1,w0,w3,w5,w2,w4],[w7,w1,w6,w42,w17,w2,w4],[w7,w1,w6,w0,w17,w2,w4,w21],[w24,w7,w1,w6,w0,w17,w2,w4],[w7,w1,w6,w0,w2,w4,w44],[w26,w1,w6,w42,w3,w2,w4],[w26,w1,w6,w0,w22,w2,w4],[w26,w1,w6,w0,w3,w2,w4,w136],[w1,w6,w0,w3,w2,w4,w136],[w425,w1,w6,w0,w3,w2,w4],[w29,w1,w6,w3,w2,w4,w44],[w25,w1,w6,w0,w2,w4,w44],[w1,w6,w0,w3,w121,w2,w4,w44],[w1,w6,w0,w3,w121,w2,w4],[w1,w6,w0,w3,w2,w138,w4],[w1,w6,w0,w3,w52,w2,w4,w148],[w1,w6,w0,w3,w2,w4,w148],[w267,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w52,w46,w4],[w1,w6,w0,w3,w46,w2,w49],[w33,w1,w6,w0,w3,w2,w49],[w1,w6,w0,w3,w178,w2,w4,w49],[w1,w6,w0,w3,w178,w2,w4],[w1,w6,w0,w3,w2,w268,w4],[w1,w6,w0,w3,w22,w2,w4,w61],[w51,w1,w6,w0,w3,w22,w2,w4],[w15,w1,w6,w0,w3,w2,w4,w118],[w119,w15,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w22,w2,w4,w118],[w1,w6,w0,w3,w2,w4,w118],[w119,w1,w6,w0,w3,w22,w2,w4],[w119,w1,w6,w0,w3,w2,w4],[w15,w1,w6,w0,w3,w2,w4,w136],[w26,w1,w6,w0,w3,w2,w4,w61],[w51,w1,w6,w0,w3,w2,w61],[w15,w1,w6,w0,w3,w2,w61,w12],[w183,w15,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w61,w12],[w183,w1,w6,w0,w3,w2,w4,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 1060 [17657219137597981711,17519624168639969325,14113080791015598680,14127581958641762555,12816975207987016171,3422786276095151052,800808451791780800,9430353099170569995,1766219317251011014,17552830072496754911,2388355949809889624,11608312671703719697,12761531877480403618,8722907113647740157,3665684575127912927,14821846384218918320,10439304197412074726,17618609350735097271,2680540024891235148,3711493491989017139,13848003420875852555,15842277202464006107,10654633703918363359,16077764769748845279,13672287795708558466,1262465784222495194,15361208857834892785,17375506248007283217,17911061462962103853,17883215564619372589,1006713804447473436,1096659439201416063,1558708438777847579,2168642508443148197,2112996475047748258,11065873841312071930,7420259975262488860,17447139257790953999,17144404633752393120,2464350435449441077,2170787698353250578,801105957797095839,16243960355752660782,10055162005434236449,10040974979187859985,10583215347042849503,4193186651458891957,12934209616336644515,13155822896098136824,2498404819167010616,16225947954529312274,17551022292495318563,2717168317673474349,11106617382870014811,3153047341423976254,9809439368566411554,3310175687898858464,13388920802598994073,16072728906208170417,3688980850539410,17296215107139469448,9226943251346086189,8920377476756189880,6560437866266909899,971384883715603211,1946030213453141941,795830896175025707,8867073005393226587,9836084790995651883,833974134703618816,70137820152856699,34622121669527755,12877957082965318896,13310583117849480370,13308614846342082741,13308899458826154673,17920587841050620130,12799171978285129497,17920022687874857148,12872096473298967085,3310620722416759218,15432554660086369082,14648571279956363464,14717584068912597883,7622255188748121541,13236836685738784283,3133128072253630386,6560349771889625870,8867072350725952581,16956614144442759979,10444613960630741995,10030514225039323295,3126261387392411275,10446601610145018550,13311003922861246735,14391174237777191736,4591333747746518489,1953270001666274915,3453019625690739126,17848242200861654715,12876556284194098118,17919998410405679356,8505992425557953284,1974295234319267190,1138162733335653243,13311779441501404345,10040589898403067320,13141980568687392949,555167807425551857,3311785577036871035,8431894532913580906,8803965877106801508,15021679340609854200,14666585678465845448,14893224454380047227,7622255188748121541,8892270438705640987,14203780441363407286,818524610008685691,3121767177733364491,16986447477084990293,13742657026234601951,4918691959395320498,1957733718448942027,14251858473445709632,4928172955906313288,14655914383623178164,129480036]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w183,w1,w6,w0,w3,w2,w4],[w15,w1,w6,w0,w3,w79,w2,w4],[w15,w1,w6,w0,w3,w37,w4],[w51,w1,w6,w0,w3,w79,w2,w4],[w1,w6,w0,w3,w79,w2,w4],[w51,w1,w6,w0,w3,w37,w4],[w15,w1,w6,w0,w3,w37,w4,w12],[w179,w1,w6,w0,w3,w2,w4,w9],[w179,w1,w6,w0,w3,w2,w4],[w15,w1,w6,w0,w105,w3,w2,w4],[w1,w6,w0,w105,w3,w2,w4,w9],[w1,w6,w0,w105,w3,w2,w4],[w15,w1,w6,w0,w3,w20,w4,w9],[w15,w1,w6,w0,w3,w20,w4],[w24,w7,w1,w6,w0,w3,w2,w12],[w24,w1,w6,w0,w3,w2,w12],[w111,w1,w6,w0,w3,w2,w4,w12],[w111,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w3,w2,w4,w154],[w1,w6,w0,w3,w2,w4,w154],[w7,w1,w6,w0,w3,w71,w2,w4],[w1,w6,w0,w3,w71,w2,w4,w12],[w1,w6,w0,w3,w71,w2,w4],[w7,w1,w6,w0,w2,w12,w9],[w7,w1,w6,w0,w2,w4,w12,w44],[w7,w1,w6,w0,w3,w37,w4,w12],[w7,w1,w6,w0,w3,w37,w4],[w29,w1,w6,w3,w2,w4,w12],[w25,w1,w6,w0,w2,w4,w9],[w29,w1,w6,w3,w2,w12,w9],[w25,w1,w6,w0,w2,w12,w9],[w1,w6,w0,w3,w37,w2,w12,w9],[w1,w6,w0,w3,w20,w2,w12,w9],[w1,w6,w0,w3,w20,w2,w12],[w1,w6,w0,w3,w46,w2,w12,w44],[w1,w6,w0,w3,w37,w2,w4,w44],[w1,w6,w0,w3,w121,w2,w4,w12],[w1,w6,w0,w86,w3,w2,w4,w12],[w25,w1,w6,w0,w3,w46,w2,w12],[w33,w25,w1,w6,w0,w3,w2,w12],[w25,w1,w6,w0,w3,w37,w2,w4],[w51,w25,w1,w6,w0,w3,w2,w4],[w111,w25,w1,w6,w0,w3,w2,w4],[w25,w1,w6,w0,w86,w3,w2,w4],[w1,w6,w0,w86,w3,w2,w4],[w1,w6,w0,w3,w2,w81,w12],[w273,w1,w6,w0,w3,w2,w12],[w33,w1,w6,w0,w3,w37,w12],[w1,w6,w0,w3,w2,w184,w4,w12],[w1,w6,w0,w3,w37,w2,w184,w4],[w1,w6,w0,w3,w2,w184,w4],[w1,w6,w0,w3,w79,w2,w4,w12],[w1,w6,w0,w42,w3,w2,w4,w21],[w24,w1,w6,w0,w42,w3,w2,w4],[w180,w7,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w42,w2,w4,w9],[w1,w6,w0,w42,w3,w2,w4,w154],[w180,w1,w6,w0,w42,w3,w2,w4],[w180,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w3,w2,w4,w136],[w26,w1,w6,w0,w3,w2,w4,w21],[w26,w7,w1,w6,w0,w2,w4,w9],[w24,w1,w6,w0,w3,w2,w21],[w7,w95,w1,w6,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 968 [6560349770027355020,1953163349020443126,14827469385440656208,17685709072037818581,12878241326152231720,1093042387807423297,17666261524485445817,13816691535520963117,2161371303414382524,16936730928001837831,3133233335271507435,11736146809695054677,14646879829311635738,13121026108234576939,14684879272348333127,8469911194227661740,10046734126707059543,17488479125810150283,13623337181741304784,6725833422267592885,6302045908047607389,12739941679459578294,4904890770326811319,14029915891319581579,12877527880522763034,16125751957595572040,5078788670991349121,13744905144338106292,8393377174450516303,10060194543617963478,6560349770564225835,8531835485095159670,13972620426983742507,11234842754338445497,10095756568330892943,12732484818259774556,13174653767988852668,14391165544733652407,13077142385714338645,18204358715857640273,3111412416608657339,16087767362510455221,1093097477901251762,15059119129561724381,6727753449365888271,13606976147901320027,6298114573108826293,15912855437278170395,15449138329288398293,11736099229260434812,5417252776872390141,16103515402487203959,18000700010645113010,5768454911634463533,17920631715260774320,10020979947021773613,14029914791539459115,3123449412375776026,28710880152928949,8897706519641459894,34741797956014109,382812138529078152,554752799956061008,3310963762893403056,16071007373779267771,8920274028778424242,16135040657635903488,9802215435069685154,16071537132220123056,17921993952595934626,11181865083743480093,12772466691071068084,5238924503480908024,8882744109736609652,5105589801058327917,17489649651790645035,18425034234257701883,8773769375098075437,3310886655424853085,12993360099156166172,16094742204308397554,13387459155991836065,14033096450845056498,3155892813929520633,16135195747431439355,12994109517829421217,8886361505951080126,13385470747544040747,7147822570757891555,4907848240179988342,3619818723193085323,15124133692782794339,5149780293800195877,5489310087428640244,10024522165505082079,1020939772022145759,14676120320973941573,818260245109001132,5959720446447029019,8207738585787072539,15122978259743031733,13215725675056652034,5143186070554147000,3310180142192973749,16107056855379981562,15543894771204806338,12731875981686257590,12804495995675863909,13816971912426271409,17826376191766412990,16112852285622545693,1933341976369760209,16074521122015720513,14042077479013577888,16072604264852579337,12406852725824346562]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w7,w1,w6,w0,w2,w21,w9],[w95,w1,w6,w0,w3,w2,w4,w21],[w95,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w87,w3,w2,w4],[w24,w1,w6,w0,w87,w3,w2,w4],[w1,w6,w0,w87,w3,w2,w4],[w24,w1,w6,w0,w3,w20,w4],[w7,w1,w6,w0,w2,w4,w9,w44],[w7,w29,w1,w6,w0,w2,w4,w9],[w7,w29,w1,w6,w0,w2,w4],[w7,w1,w6,w0,w20,w4,w9],[w1,w6,w0,w3,w20,w2,w4,w44],[w1,w6,w0,w3,w121,w2,w4,w9],[w1,w6,w181,w0,w3,w2,w4,w9],[w29,w1,w6,w0,w3,w20,w2,w4],[w24,w29,w1,w6,w0,w3,w2,w4],[w179,w29,w1,w6,w0,w3,w2,w4],[w29,w1,w6,w181,w0,w3,w2,w4],[w1,w6,w181,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w137,w4,w9],[w1,w6,w0,w3,w20,w2,w137,w4],[w1,w6,w0,w3,w2,w137,w4],[w1,w6,w0,w87,w3,w2,w4,w9],[w1,w6,w0,w3,w2,w156,w138,w4],[w155,w1,w6,w0,w3,w2,w156,w4],[w155,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w81,w138,w4],[w182,w1,w6,w0,w3,w2,w81,w4],[w182,w1,w6,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 530) (nx := s27_x_6) (decHints s27_P 391 [16455046707147424479,14042217238453038578,13250117205010165242,10145426390358292407,15624530251970448219,10115849705367908442,6664056258680347661,16275840845942033933,3311882041080491515,17004263672340668412,17005024826898500603,3110839362369817435,6072395441514474475,3127670459267226411,16441512138894267103,16073860401007344817,13894866063811540384,3310940534397071433,3312312723151062077,9232242956609707961,12803937347764473864,6714286970687227217,4966395020733502175,3310454495065746932,4919288548972950683,5315042365538492364,4887214408185601835,8626102885991258976,5051634391268213174,16071608602903573547,1359882324142918834,1957778984870721466,18098783809824320811,16941393818024610651,13237815619799554859,12845074747182803810,16076549164793409016,13896633680180459842,12733286625039797434,12878242744444825781,12983299039023968945,16123694824672403067,10583271288992216790,12451269536725478899,11736195315501042523,14368297768688203954,2200933304696027594,1886437281969965980,10023374462010746524,795830643593100303,5959800904715788123,15857104987455058613,114485430]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := ((s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2)) ++ ((s27_d_7_3 ++ s27_d_7_4) ++ (s27_d_7_5 ++ s27_d_7_6)))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2)) (LevelN_append (LevelN_append s27_l_7_3 s27_l_7_4) (LevelN_append s27_l_7_5 s27_l_7_6)))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 260 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w18,w1,w0,w5,w2,w4],[w1,w0,w3,w5,w40,w2,w4],[w14,w1,w0,w3,w5,w2,w4],[w15,w1,w0,w3,w5,w2,w4],[w1,w0,w3,w5,w2,w4,w12],[w157,w1,w0,w3,w5,w2,w4],[w7,w1,w0,w5,w2,w4],[w1,w0,w5,w2,w4,w9],[w1,w0,w3,w11,w5,w2,w4],[w27,w1,w0,w3,w5,w2,w4],[w1,w0,w3,w47,w5,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 260) (nx := s27_x_7) (decHints s27_P 1045 [3869530310208887603,4269187192672443187,14533337758660008734,14533337758510461120,14204175362600876464,17518865073664292036,3459692991072313234,14447768060049785312,14447768064215253440,229739669792230528,3472328298372050995,1026540150376648240,3399667563162186496,837874090436124859,1509280940971569678,13889594693326221213,13159763323745142913,2662528245732947381,18244036988970713935,18333949523663188533,902980650280170069,9279680810662235272,229899017411113740,3688501078341464843,11457164457124492000,6122537092255576822,8498643291824238655,13889594693425451004,9939591644798691457,12246218875266748896,11483912902297050891,10308167736028640059,16154415305609310431,903719946306748545,217020712593686728,14408207505271347,17568543013687513258,16130188785734045453,3315503661876059888,902985503752636424,14448041046997273730,3472328296275063232,17501044445598130992,9010771424969266,18185511037430662405,572149726156100089,16113912392353055199,18231098008133303041,17371086491324899302,9581993693164728887,2027114759437555535,2171930198744769170,2671161391677842005,2162572375741835810,907770651372210441,3472328308357763554,3315549976932855856,16293480164685382177,12871052379723813873,16129064833083111865,6175512448848824593,12664436567381832021,3024645023335034898,12797890565158944155,11539049988342098425,12279050988076073946,11606814114788228413,10878930263892144289,11211413972940582811,8042187557663644082,1181615339039594233,1941617961520515568,2440922354916908848,2157558429865668883,1366192878054924130,17399645817892119986,14831133492060856861,11519607144331788999,4175344638342329027,15927836850623730591,11519385222510780221,5904996236974304275,14709283814068399148,3389851750623207218,15725905652816146618,6039658027295903219,11941958128934049085,11592051739825356202,2440856499919516634,1012090152594305731,2157279057420922657,12757303196925960467,1266904790720519664,800530276999435226,3593603331590654748,1427835372946120886,13272635262354108594,16942422080015241392,4412870891169505463,13975214035585446385,4443431576329568031,4412870819656506865,17434753511127334314,12799435380479434527,2485593481110089952,2962849487009685954,9161216779609042463,5695842900617863978,5900290496875529205,2460568838066611634,17573879119474729953,2166831834151920300,146587656370]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w1,w0,w3,w5,w2,w4,w32],[w10,w1,w0,w3,w5,w2,w4],[w221,w1,w0,w3,w5,w2,w4],[w1,w0,w3,w5,w46,w2,w4],[w33,w1,w0,w3,w5,w2,w4],[w7,w1,w6,w0,w17,w2,w4],[w26,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w4,w44],[w1,w6,w0,w3,w17,w46,w2,w4],[w33,w1,w6,w0,w3,w17,w2,w4],[w1,w6,w0,w3,w52,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 260) (nx := s27_x_7) (decHints s27_P 874 [18008221435058780604,11502438689320001344,11502439713373489931,1004499087807614449,16121792173844843002,2165031316637863584,804948610874544572,13556433489639825587,1288005364052041951,3359931320883031855,2355577296818998062,17343944073491296779,13460990597536653751,16208957658631233776,17518437615693315599,6543638946958997679,2473139592356408565,18021735764770168306,16208702119415325725,18307024801320526073,11389334756142414304,16209191796555709967,18283972165557424025,2142903130002283313,12790082332873657841,17372582627682631469,2440806926832086908,9003448798289206774,2990120847738614239,2414194528788459698,2533593382951987215,3392039702073983455,1308898061419852321,2170787698739331551,17501188536126268991,16230449557675303187,13988952930633068065,13970897952048949537,17920191854131933676,1918852516979815029,14710210668081086242,1272848683793296114,12254901799409989346,14923418582940466721,5697355967634152603,1346344420836971287,2454755439824461589,3255429421633350306,1854631736608879321,17429725063138683855,11629700221988711793,11608777984114102810,1272979314410856730,11212705376512385298,17487722729090191240,12709263704692121632,2157458783018790913,700480719792758692,9923833170519240859,12744973681954621880,3102401865081225218,1985530349069660687,16920023898546772736,17704415999682119809,410407056685373453,16101127196200930431,8130456564103249729,12478205764988436968,15136484058278603693,16766105010521177600,14666126920916688385,8866985189973227488,13236281295812627835,17501187145850357237,971505441046781974,8870819496541311455,12799172966410671407,12799031186208453560,10064923723198962164,1066380923492974019,6684902659852036278,3958902354839711180,3106106241505233072,12469674264049004759,13131864101175905275,12970414561551543998,12469623240415456078,18103339361926589710,3255517237312564653,12532266432488943083,8626565007017716653,16479205529308015885,2190971242811800756,12912764810568860467,1974091447408172597,13143366306839726054,12622328744385830770,15623753319567817164,8]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w1,w6,w0,w3,w2,w4,w49],[w18,w1,w6,w0,w3,w46,w2,w4],[w33,w18,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w4,w426],[w15,w1,w6,w0,w3,w22,w2,w4],[w1,w6,w0,w3,w22,w2,w4],[w26,w15,w1,w6,w0,w3,w2,w4],[w15,w1,w6,w0,w3,w2,w4,w61],[w1,w6,w0,w3,w2,w4,w61],[w51,w15,w1,w6,w0,w3,w2,w4],[w51,w1,w6,w0,w3,w2,w4],[w15,w1,w6,w0,w3,w2,w4,w12],[w15,w1,w6,w0,w3,w2,w4,w9],[w7,w1,w6,w0,w3,w2,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 260) (nx := s27_x_7) (decHints s27_P 884 [13596402342129180235,4269134489859174628,7335909925324020686,13836465454023337318,17999851830984305401,17848248826291279133,17560582465584340170,15617582778102184592,13153729936702007146,17489923636408268664,8614132553605494746,11497004804497951644,14054032173114195136,16768743561969056969,15691360073853291600,14627325129857065656,16112823612183918180,5968067127842060656,18085113857169067420,13465396554570110733,5899570288050418098,10884629514164287420,12885606335161769773,2189282342350737086,16630401767686929995,3700607824693494577,6404230937988676838,1964767591205457920,18023302330469746278,2901622759919013,13934663939426729989,9651392090205604745,7040815763017560832,1973333285472358427,16149490500829660699,16176521635758311557,6603950375297917427,15040368384043694623,5623248121836978664,742951009257528069,11268094573867470126,16097586842215783927,5441755855969699681,17305981739643910219,16736148619037518593,194234412228801201,13798795260027929264,16577468938058236114,17865887333732326929,4921395640680078428,17633298207439347959,10323452941896351501,2157461647761978944,2166992400415081670,17730493912977892879,14654983733825469280,12780724336194352097,17574205026683523349,16436808513031889990,17478285099781543365,1965330530436445725,16090036743718063940,512830108563748016,18098632862998900779,16081021790443331371,5711325476219433313,4805797159660897356,12879379817155210052,16238595631307492860,13641249293158598066,14192054428133708530,18152862190542724628,4473732815870290939,18321187224102704975,7358325721223023362,13219321941371128055,13135622913325800257,316428882546984420,1964047446924608574,4760630929901642164,4103543715052978256,17848523709197317487,9549890428790423378,1374443178594449483,288234775815249984,4734439650288451396,446159298774958107,10324712459356603488,13384425542335277940,2158683802445553143,5190495456223944504,4612582127308486788,1130315905081761,366756118006920436,1964051640020648965,436]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_3 : List (List Nat) := [[w1,w6,w0,w3,w2,w4,w12,w9],[w1,w6,w0,w3,w2,w12,w9],[w274,w1,w6,w0,w3,w2,w12],[w1,w6,w0,w3,w2,w4,w12,w44],[w25,w1,w6,w0,w3,w2,w4,w12],[w25,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w46,w2,w12],[w33,w1,w6,w0,w3,w2,w12],[w1,w6,w0,w3,w37,w2,w4,w12],[w1,w6,w0,w3,w37,w2,w4],[w51,w1,w6,w0,w3,w2,w4,w12],[w1,w427,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_3 : LevelN true s27_T 8 s27_d_8_3 := levelStep_fast (nl := 260) (nx := s27_x_7) (decHints s27_P 797 [4295092037750308411,3125219188559002523,8103984688213205618,8361987668246398510,8716629462790665991,6152040742634407799,268310684253577216,13259635257854933819,9491401651601520771,7849809472917111736,2860368788010972144,8493908688819660495,16197228978077982839,8608331964158637298,13013424280115120375,16667927796932430071,537748556139623346,4476701053315138279,23327751773654560,5441676456839209989,16103600136679067392,12682268551990163328,16189297975618468615,16103650674359072692,5166978907772531345,4530290842102420704,10511195204088457078,16719701609319659268,3315756328040730325,8871536491353456796,10511379530369729135,13296878572126730695,17081006990815710092,17316464194926406923,13384840889891680294,363542151448082881,16176514109192603142,11285155479595978451,17307298857619397869,2196599596543639672,2459668251431647035,8603879197043536359,16462767421970834550,8594976675495213233,12744977712934046863,5062930276884394933,5064147442344019502,12950447219455771675,12951987162960868286,17560735294659969983,1302123288943352589,16938621224279417727,13240215549330449438,4734481349840530423,17634195252916154591,17960236516387015571,1373899013232344976,4320208192506434579,10308618459109690180,2962797584155426629,10045125345244471179,2179969948505622374,1120022023784779643,10057656238009454841,10662623736319524651,9168789962851928875,3332969049475456532,1965612004232863297,16092120012096201844,2157986780507140257,4964359752096343048,5439009426900280347,17313036608746872651,5112847024806111773,17848962587025152836,1447995221726690061,8929309525760754734,5642864391324032891,7774534458657176366,152570323209827102,2167328]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_4 : List (List Nat) := [[w1,w6,w0,w3,w428,w2,w4],[w1,w6,w0,w3,w220,w2,w4],[w157,w1,w6,w0,w3,w2,w9],[w7,w1,w6,w0,w42,w3,w2,w4],[w1,w6,w0,w42,w3,w2,w4],[w26,w7,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w3,w2,w4,w21],[w1,w6,w0,w3,w2,w4,w21],[w24,w7,w1,w6,w0,w3,w2,w4],[w24,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w2,w4,w9],[w1,w6,w0,w3,w2,w4,w9,w44],[w29,w1,w6,w0,w3,w2,w4,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_4 : LevelN true s27_T 8 s27_d_8_4 := levelStep_fast (nl := 260) (nx := s27_x_7) (decHints s27_P 812 [16482247630599364171,2175294825705028784,7040505547228132187,11386507254517078886,4268921733380785766,16662821414620613614,2460569456300019233,5764700844594553435,4919029492435809248,8535857820367696923,16406682116746997950,2465406451360604303,8607572983309328419,17392644415308071908,17726181872975740960,15321772722784043009,11628198072355094662,193655702832935263,16262532694435478256,16112740723559060736,477908226603500961,9857122292776042984,12830506882709720248,798814654033499637,17302584509067228128,14407016716044427040,1946030383992797408,17828994576752332880,16107719944642198045,8446404845820321,11725316104512052102,11664111931022815275,3137616901411717818,193655642704773647,17906543821741566720,194464647807535885,13970480581483044336,5027219824948747509,4692597175789824798,3426379064845906207,14962116785667653908,4919565362599149320,5887360661789296847,1347732226238061396,2259782345162710046,1294191233704137201,12762939624712024351,6791957481004158492,2187642601821548865,7472177528609031652,10156712389768163807,6117044178145006052,8380512004284432820,725548691625843499,14718524736396243423,16261106215800714283,3117875413206823601,15078812710180498244,17499653203409575410,13452497463508382859,12745093547044289727,12817071597049436954,16460292902280175091,13741011661316487409,5382047028779859903,6791957287630332254,14770931879848975917,4475680608969407695,4995913251014974960,4907594590364536647,13302236582784382747,13014076586897231689,4616481799573064953,4680634210829197662,14950576305000861444,1964725340771135043,430578216835503444,17849929226578435568,5727257114635121157,8865247906302556939,15544097912013780912,13286991399229267440,5799264331454646713,8578426962714359159,13315637179274501,17307052924041363503,901247119824793344,554469549275052830,14946843660053933312,1748]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_5 : List (List Nat) := [[w29,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w20,w2,w4,w9],[w1,w6,w0,w3,w20,w2,w4],[w24,w1,w6,w0,w3,w2,w4,w9],[w1,w6,w0,w429,w3,w2,w4],[w1,w6,w0,w3,w2,w156,w4],[w1,w6,w0,w3,w2,w81,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_5 : LevelN true s27_T 8 s27_d_8_5 := levelStep_fast (nl := 260) (nx := s27_x_7) (decHints s27_P 447 [17703667215398385800,17319437825731398402,18094888288375865524,873119670284506479,2199450987150819807,7926387023340930528,3386971004452917263,17717367615962022128,2252359198393360444,16437932067465066932,16231290958001458193,17852061729425579778,12817116631578227846,16090451379106567261,6157682123798235569,14145682714082260039,14738946722257116700,17591002153661442846,5626654281400265537,1563049628987260876,17738305419358580289,8010611487764593693,16472184246272732741,3336255710434718801,16436807428776152975,2383208005903169459,13005063392700669424,15784539251490213703,13238258197037166815,13005056630920785183,2181908138586257342,14676733635891007355,3324192529331195451,16667294584798323291,4919388767047351812,393632264275211291,16410185068119975710,13106208237862943920,4749241413334147621,7790652908278048574,10096498351682401135,3346654202721223143,12709127025888552731,18213931413561992124,16654974574189273770,11249418521609891009,13555266164038873967,4931006067111870327,8463796087911892052,27]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := ((s27_d_8_0 ++ (s27_d_8_1 ++ s27_d_8_2)) ++ (s27_d_8_3 ++ (s27_d_8_4 ++ s27_d_8_5)))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append (LevelN_append s27_l_8_0 (LevelN_append s27_l_8_1 s27_l_8_2)) (LevelN_append s27_l_8_3 (LevelN_append s27_l_8_4 s27_l_8_5)))
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 68 = s27_d_8.length := by decide +kernel
def s27_d_9_0 : List (List Nat) := [[w1,w0,w3,w5,w2,w4],[w1,w6,w0,w3,w17,w2,w4],[w18,w1,w6,w0,w3,w2,w4],[w1,w6,w45,w0,w3,w2,w4],[w15,w1,w6,w0,w3,w2,w4],[w1,w6,w430,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w4,w12],[w431,w1,w6,w0,w3,w2,w4],[w157,w1,w6,w0,w3,w2,w4],[w7,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w2,w4,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_0 : LevelN true s27_T 9 s27_d_9_0 := levelStep_fast (nl := 68) (nx := s27_x_8) (decHints s27_P 926 [12030705537459653040,17994818024057237403,13434127354926100390,14118982676557799001,13199782360215651280,6138957526180188389,4571705710789628661,15883982249669944317,16529535227392707379,10138931025828382081,3703287428094133432,6575168452904042070,17580660911911072512,16528744973860076301,17502506922734018658,5693025033983747332,12476368447299585793,5434919835042239311,7305372251294229942,3415537692555221862,12818685320177870445,2184843211998914532,6797592466780673507,7358401913940398943,2182871896654834870,7329078751568546587,16263398768213646179,6225670501559901745,7450752925713937947,2162257454597806878,5407712580244282907,868615014331403211,16264102571219482035,94388668474979584,11485852710303654325,5432661409386525430,868616061640705611,3912233955380960795,13897885382819574627,1947250774037633793,135587820946514358,7377429117256598863,8639225590016423627,230781286110049822,6225670483709162723,9108361222673249894,12737502864329416295,13279712007713147748,8411104818482881524,4585781129133734463,7833090434401088698,1005360394490820147,6572778408486645820,1005907162300661983,11485410916808318780,8088187866299397735,7274728879570550047,17356724115451743279,17356678410317460546,4495072858789059397,16084154952824174283,455398317386262512,1006021673249822310,7257095484559287951,3595689672023362406,2163907496429019907,8986874913101410311,4573224515197581115,8607917628404495738,4272573982448924443,5421009294935242315,12819297582103345979,2531646616132335219,7234012868628309795,8597221331516680054,11226237869604435022,6633228009106952139,18226313750477388318,17816773506424197081,12052547078475214605,2186982070087962523,13677321300609978139,6633227552913678249,6098333361160684277,17734992454288629,13066607123320493396,6465087731161309665,17625762881638539038,5329059578472012617,17495247919389854619,2185124677751734802,3392043616131551810,288763720647007009,526762912579024207,135101349006132726,5149117674355109461,9231800566709006196,22902686527]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9_1 : List (List Nat) := [[w274,w1,w6,w0,w3,w2,w4],[w1,w6,w0,w3,w46,w2,w4],[w33,w1,w6,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_1 : LevelN true s27_T 9 s27_d_9_1 := levelStep_fast (nl := 68) (nx := s27_x_8) (decHints s27_P 253 [2835987623590016887,6230573401752582007,13066428077082900311,6463714071772641715,16688997971344964382,2184781410888654369,8423270032652845120,8986783102921504085,2193782655403472699,8482286541801663018,18213092484558838642,8791553647596232484,16658548903085455222,2169458864009639761,4733766298158346727,11839035143500579039,3405924483487515739,8193529036077876815,13240828351443770907,17561717336962764275,16264680643738958861,14335416804564482929,3815348927031521562,8406518949418819119,3322374182057140660]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9 : List (List Nat) := (s27_d_9_0 ++ s27_d_9_1)
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := (LevelN_append s27_l_9_0 s27_l_9_1)
def s27_x_9 := toC16 s27_d_9
theorem s27_n_9 : 14 = s27_d_9.length := rfl
def s27_d_10 : List (List Nat) := [[w1,w6,w0,w3,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_10 : LevelN true s27_T 10 s27_d_10 := levelStep_fast (nl := 14) (nx := s27_x_9) (decHints s27_P 31 [16551325933215481547,1953244979392102232,6426410135298702367,4599289514272355611,463663550]) s27_cfg s27_l_9 s27_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 11 := lowSearch s27_B s27_l_10 (by decide +kernel)

def T_raw : Nat := 12649772450070986755
def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [6, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s27_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 34) (p3 := 35) (by decide +kernel) (by decide +kernel) s27_B (by change LowN true s27_R s27_T 11; exact s27_L) h hlt

end PEqualNP.Outside.V_meta_129490__k13

theorem PEqualNP.Outside.V_meta_129490__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12649772450070986755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12649772450070986755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129490__k13.upper, PEqualNP.Outside.V_meta_129490__k13.lower⟩
