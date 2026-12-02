import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130315__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 17216961135462248174
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18085043209519168250
def w6 : Nat := 18442521884633399280
def w7 : Nat := 1080880403494997760
def w8 : Nat := 18226345803934399728
def w9 : Nat := 1084258154755919628
def w10 : Nat := 57421771435671756
def w11 : Nat := 3674993371882992384
def w12 : Nat := 14699973487531969536
def w13 : Nat := 18432388630850633676
def w14 : Nat := 280375465148160
def w15 : Nat := 71776995251257548
def w16 : Nat := 13889313184910721216
def w17 : Nat := 281251638476748
def w18 : Nat := 18446462603027742720
def w19 : Nat := 18374686483949813760
def w20 : Nat := 18446687779573189836
def w21 : Nat := 18428941610357145792
def w22 : Nat := 18446742978492890880
def w23 : Nat := 71776119077928960
def w24 : Nat := 18446518678120772352
def w25 : Nat := 18389322083230547712
def w26 : Nat := 3689292520605548544
def w27 : Nat := 18432332555757604044
def w28 : Nat := 47851476196393130
def w29 : Nat := 18229723555195321596
def w30 : Nat := 17361640450346250240
def w31 : Nat := 18413248040372076424
def w32 : Nat := 18229670572478745804
def w33 : Nat := 18446650250148948650
def w34 : Nat := 18444773237771009928
def w35 : Nat := 17361641000102064256
def w36 : Nat := 17940362382806677640
def w37 : Nat := 1085102528146640640
def w38 : Nat := 14771750482783227084
def w39 : Nat := 17361376567555522560
def w40 : Nat := 264913582878960
def w41 : Nat := 187647121205930
def w42 : Nat := 18446725308997431022
def w43 : Nat := 37529424241186
def w44 : Nat := 18446743562608443272
def w45 : Nat := 33495522236366848
def w46 : Nat := 14974412466062085324
def w47 : Nat := 1085102562506379016
def w48 : Nat := 18446612720724707464
def w49 : Nat := 18442521403597062016
def w50 : Nat := 8608461803019003494
def w51 : Nat := 9838263505978427528
def w52 : Nat := 10344644685780193160
def w53 : Nat := 18422255377067868072
def w54 : Nat := 71777141280145646
def w55 : Nat := 262705969688302
def w56 : Nat := 2459565876494606882
def w57 : Nat := 18398836449405684804
def w58 : Nat := 18398892524498714436
def w59 : Nat := 6148895926524396612
def w60 : Nat := 3689330050029789730
def w61 : Nat := 18394107449893519172
def w62 : Nat := 18446537661876225092
def w63 : Nat := 4919131752989213764
def w64 : Nat := 12288259087233755784
def w65 : Nat := 1085097073538173450
def w66 : Nat := 18446614928337898122
def w67 : Nat := 6148933455948637798
def w68 : Nat := 67555025218437360
def w69 : Nat := 18444773718807347192
def w70 : Nat := 31525678435270768
def w71 : Nat := 18446727516610621680
def w72 : Nat := 1085086035472220160
def w73 : Nat := 71776703193481352
def w74 : Nat := 17361517854799724672
def w75 : Nat := 18446736347063384312
def w76 : Nat := 123626338676848
def w77 : Nat := 1085094865924982792
def w78 : Nat := 7378697629483820646
def w79 : Nat := 18446743854666219468
def w80 : Nat := 5642533481369980494
def w81 : Nat := 18420003542893920160
def w82 : Nat := 16493559407081481444
def w83 : Nat := 18446473641093696010
def w84 : Nat := 18422818335611355050
def w85 : Nat := 12153149036796881064
def w86 : Nat := 9982943851654580874
def w87 : Nat := 18388477864458649392
def w88 : Nat := 66992066674950382
def w89 : Nat := 12297791853048793224
def w90 : Nat := 18446478056320077326
def w91 : Nat := 281397667364846
def w92 : Nat := 18446463625229959406
def w93 : Nat := 1022202216686
def w94 : Nat := 18374967881617178606
def w95 : Nat := 18384537154654240546
def w96 : Nat := 18446462749056630818
def w97 : Nat := 9570295239278626
def w98 : Nat := 225176545447116
def w99 : Nat := 18446500132451983906
def w100 : Nat := 71776265106817058
def w101 : Nat := 18446463479201071308
def w102 : Nat := 18374967735588290508
def w103 : Nat := 18446743270550667076
def w104 : Nat := 71776411135705156
def w105 : Nat := 6510615555426900570
def w106 : Nat := 14757432788391882478
def w107 : Nat := 3684563667122271010
def w108 : Nat := 14757451480089559022
def w109 : Nat := 18446687925602077934
def w110 : Nat := 225322574335214
def w111 : Nat := 18446463333172183210
def w112 : Nat := 3689292666634436642
def w113 : Nat := 14757395404996529390
def w114 : Nat := 48076068626287854
def w115 : Nat := 12297904441321516782
def w116 : Nat := 14355369844473890
def w117 : Nat := 17361553176610775200
def w118 : Nat := 71776849222369450
def w119 : Nat := 14771750628812115182
def w120 : Nat := 18432388776879521774
def w121 : Nat := 57421917464559854
def w122 : Nat := 18374967589559402410
def w123 : Nat := 6144129543616877892
def w124 : Nat := 57608834441325294
def w125 : Nat := 18446650104120060552
def w126 : Nat := 18446556353573901636
def w127 : Nat := 187939178982126
def w128 : Nat := 12316969972951591662
def w129 : Nat := 12259548201515919906
def w130 : Nat := 47851768254169326
def w131 : Nat := 17940362863843014904
def w132 : Nat := 8102099357864587376
def w133 : Nat := 11574427654092267680
def w134 : Nat := 723401728380766730
def w135 : Nat := 3472328296227680304
def w136 : Nat := 16204198715729174752
def w137 : Nat := 1012762419733073422
def w138 : Nat := 18441958926089912302
def w139 : Nat := 17072280789786094828
def w140 : Nat := 3617008641903833650
def w141 : Nat := 14902075604643794638
def w142 : Nat := 5787213827046133840
def w143 : Nat := 15914838024376868060
def w144 : Nat := 18446743708637331370
def w145 : Nat := 281105609588650
def w146 : Nat := 14766965554206919918
def w147 : Nat := 14719114078010526788
def w148 : Nat := 730144440490
def w149 : Nat := 14757245141270676548
def w150 : Nat := 16927600444109941482
def w151 : Nat := 3038287259199220266
def w152 : Nat := 6076574518398440532
def w153 : Nat := 12587190073825341102
def w154 : Nat := 11719107999768421026
def w155 : Nat := 18446475848706886668
def w156 : Nat := 13455272147882261178
def w157 : Nat := 12297679264776069666
def w158 : Nat := 17361654726817545468
def w159 : Nat := 17361429550272098352
def w160 : Nat := 868082074056920076
def w161 : Nat := 12297697810444858112
def w162 : Nat := 18374966855136706560
def w163 : Nat := 56075093029632
def w164 : Nat := 18422817604040785920
def w165 : Nat := 18446674533894045888
def w166 : Nat := 6148914326164296960
def w167 : Nat := 18398892229588768000
def w168 : Nat := 15408456724316018112
def w169 : Nat := 17348130475289395392
def w170 : Nat := 18429010878532731072
def w171 : Nat := 18446706471270866380
def w172 : Nat := 18446463479201136588
def w173 : Nat := 6149083573645602542
def w174 : Nat := 6149102119314390988
def w175 : Nat := 18440832828261974208
def w176 : Nat := 17357137675083104448
def w177 : Nat := 18080528365397917888
def w178 : Nat := 6148914618222073156
def w179 : Nat := 18398892521646544196
def w180 : Nat := 47851479048563370
def w181 : Nat := 71776999529512908
def w182 : Nat := 6148952001617426244
def w183 : Nat := 6149064735919037900
def w184 : Nat := 1098613379376824076
def w185 : Nat := 15987178124200500684
def w186 : Nat := 12297641735351828480
def w187 : Nat := 18446744069414584320
def w188 : Nat := 12297828652328550400
def w189 : Nat := 18446742978492825600
def w190 : Nat := 1022202281966
def w191 : Nat := 66992070667988718
def w192 : Nat := 18446556061516125440
def w193 : Nat := 18446593590940366626
def w194 : Nat := 6149101243141062400
def w195 : Nat := 6125176600259526570
def w196 : Nat := 6149101973285502890
def w197 : Nat := 3689348741727466274
def w198 : Nat := 18441921396665671116
def w199 : Nat := 18422630688490149120
def w200 : Nat := 15987159432502824140
def w201 : Nat := 18432388629994982604
def w202 : Nat := 18446518824149660450
def w203 : Nat := 71776269385020194
def w204 : Nat := 18446462749056643874
def w205 : Nat := 6148914326164275200
def w206 : Nat := 730144505770
def w207 : Nat := 18374967585281212330
def w208 : Nat := 18446743854666206412
def w209 : Nat := 47851480474648490
def w210 : Nat := 71776999529499852
def w211 : Nat := 57421774858276044
def w212 : Nat := 71777145558401006
def w213 : Nat := 1084258154705587212
def w214 : Nat := 14355370700124962
def w215 : Nat := 14757395404996542446
def w216 : Nat := 14771750483638865100
def w217 : Nat := 14771750629667766254
def w218 : Nat := 57421920887177198
def w219 : Nat := 18446463479201123532
def w220 : Nat := 15982393049595305420
def w221 : Nat := 17216923606038006988
def w222 : Nat := 71776853500624810
def w223 : Nat := 6124988953138320640
def w224 : Nat := 16204163393918124224
def w225 : Nat := 18441958780061024204
def w226 : Nat := 18438018078326440128
def w227 : Nat := 16204163394438234048
def w228 : Nat := 1157478087220277296
def w229 : Nat := 66991924924317644
def w230 : Nat := 1084821104692694028
def w231 : Nat := 18422817605466914560
def w232 : Nat := 17357137674544136384
def w233 : Nat := 18422817601177518080
def w234 : Nat := 57421775713927116
def w235 : Nat := 19141176020238284
def w236 : Nat := 1085101488764554766
def w237 : Nat := 361710798449741326
def w238 : Nat := 4278255360
def w239 : Nat := 18441958779775798476
def w240 : Nat := 19141175735012556
def w241 : Nat := 12659072149729709068
def w242 : Nat := 71776853500603050
def w243 : Nat := 14757395405852180462
def w244 : Nat := 3679778446488187648
def w245 : Nat := 3689348595698578176
def w246 : Nat := 206338818882474
def w247 : Nat := 12297848074170710954
def w248 : Nat := 18422818334185269930
def w249 : Nat := 14974415764596969420
def w250 : Nat := 71776123356184320
def w251 : Nat := 18442521884381737200
def w252 : Nat := 18398892232440938240
def w253 : Nat := 6148839559373590784
def w254 : Nat := 17361641274979971264
def w255 : Nat := 1085102579686248204
def w256 : Nat := 17216925813651197646
def w257 : Nat := 18441958788650958798
def w258 : Nat := 18437173704885394892
def w259 : Nat := 62206849748688332
def w260 : Nat := 18420003884897444080
def w261 : Nat := 6727635726048779532
def w262 : Nat := 14766965554777353966
def w263 : Nat := 6187195801460923852
def w264 : Nat := 52636553938975658
def w265 : Nat := 281105609566890
def w266 : Nat := 6148820867675914240
def w267 : Nat := 18398892229588746240
def w268 : Nat := 17216698429492559872
def w269 : Nat := 2242526593268256270
def w270 : Nat := 17433962889264357600
def w271 : Nat := 1291989857302614510
def w272 : Nat := 18446481294725419264
def w273 : Nat := 1230026879504871150
def w274 : Nat := 71777145558396654
def w275 : Nat := 1022202277614
def w276 : Nat := 1229782865232859392
def w277 : Nat := 12297922840961417130
def w278 : Nat := 17216979827159924718
def w279 : Nat := 18446463625230020334
def w280 : Nat := 9570299517533986
def w281 : Nat := 280521494036258
def w282 : Nat := 15987177248027172096
def w283 : Nat := 18446742974197923840
def w284 : Nat := 4294967040
def w285 : Nat := 2459808868564401954
def w286 : Nat := 18420003541300060320
def w287 : Nat := 6872316011595390720
def w288 : Nat := 275951648832250
def w289 : Nat := 17723341293061797120
def w290 : Nat := 18446550907555369040
def w291 : Nat := 6172840429334713770
def w292 : Nat := 15991963344834584046
def w293 : Nat := 18422818331321958400
def w294 : Nat := 18085032171453214960
def w295 : Nat := 5787390436101386480
def w296 : Nat := 6869413300897386240
def w297 : Nat := 56221121917730
def w298 : Nat := 9570296094929698
def w299 : Nat := 71776123356119040
def w300 : Nat := 18422537230001766400
def w301 : Nat := 18446744000695107566
def w302 : Nat := 4289396650
def w303 : Nat := 71777214277877760
def w304 : Nat := 17578658688232845552
def w305 : Nat := 13889366167627297008
def w306 : Nat := 14738310889611001770
def w307 : Nat := 14974134298210127822
def w308 : Nat := 18446479138651836170
def w309 : Nat := 1083959766197927850
def w310 : Nat := 12297818344407081120
def w311 : Nat := 6148909172203540560
def w312 : Nat := 18422553765625859850
def w313 : Nat := 17339139675023015850
def w314 : Nat := 67555029245030640
def w315 : Nat := 14766965555062570990
def w316 : Nat := 18446463333172248490
def w317 : Nat := 17316604793632850000
def w318 : Nat := 18441902704967994572
def w319 : Nat := 18446476544491588782
def w320 : Nat := 3689311212303225088
def w321 : Nat := 12321717518132545740
def w322 : Nat := 8589302374813881600
def w323 : Nat := 17348130476094714048
def w324 : Nat := 18432388626559008768
def w325 : Nat := 18441958775767171072
def w326 : Nat := 1225035174023017216
def w327 : Nat := 66991924639091916
def w328 : Nat := 18438018078846549952
def w329 : Nat := 2233854684928425728
def w330 : Nat := 2242580679269285888
def w331 : Nat := 18374401693258284284
def w332 : Nat := 1012760212119882764
def w333 : Nat := 17357137675351552192
def w334 : Nat := 1084821104709472012
def w335 : Nat := 18379752148784119808
def w336 : Nat := 18446726485818470400
def w337 : Nat := 18442521880339415040
def w338 : Nat := 18379189044211875840
def w339 : Nat := 17288984498627596236
def w340 : Nat := 16208104095132598476
def w341 : Nat := 3684563521093382912
def w342 : Nat := 14973571339666640844
def w343 : Nat := 13892690936171643084
def w344 : Nat := 4551519643703590656
def w345 : Nat := 4557430887737720832
def w346 : Nat := 17216961134316923562
def w347 : Nat := 18446687779573137408
def w348 : Nat := 14974134289620193228
def w349 : Nat := 13890439136357433548
def w350 : Nat := 18441958779203144908
def w351 : Nat := 22519032971325680
def w352 : Nat := 6149008514797120170
def w353 : Nat := 18080528365666365632
def w354 : Nat := 12659072149746487052
def w355 : Nat := 18441958778630438912
def w356 : Nat := 13522676909374845696
def w357 : Nat := 18446743850371252224
def w358 : Nat := 12321755047556786926
def w359 : Nat := 18445336634317271280
def w360 : Nat := 22519030276485360
def w361 : Nat := 18446668941846625194
def w362 : Nat := 14757413950665317836
def w363 : Nat := 14771750629667761902
def w364 : Nat := 13889348506721771744
def w365 : Nat := 57421920887172846
def w366 : Nat := 18374967585281146880
def w367 : Nat := 3674993517911880482
def w368 : Nat := 18446479095702163200
def w369 : Nat := 734422695850
def w370 : Nat := 18432351247455280588
def w371 : Nat := 18374779942438196480
def w372 : Nat := 730144484010
def w373 : Nat := 3675143635608845226
def w374 : Nat := 18374967074180038656
def w375 : Nat := 18374967585281190570
def w376 : Nat := 12297828652328593920
def w377 : Nat := 14757395404996538094
def w378 : Nat := 18446556426588323840
def w379 : Nat := 18437173705455828940
def w380 : Nat := 18437173701163089920
def w381 : Nat := 2450014272953004800
def w382 : Nat := 18437173704885390540
def w383 : Nat := 62206849748683980
def w384 : Nat := 8598835140628919040
def w385 : Nat := 18446463333172226730
def w386 : Nat := 12297923133019193326
def w387 : Nat := 18422818189582466952
def w388 : Nat := 71814524675498734
def w389 : Nat := 18374967005443850018
def w390 : Nat := 18398892521646539844
def w391 : Nat := 14757451334060670924
def w392 : Nat := 71833070344287180
def w393 : Nat := 18446687925602086638
def w394 : Nat := 18398836446553523268
def w395 : Nat := 12249978633568955050
def w396 : Nat := 6129774027743515904
def w397 : Nat := 18422818291235594400
def w398 : Nat := 12297818345833168800
def w399 : Nat := 9838263798036203724
def w400 : Nat := 17723342323853948400
def w401 : Nat := 11574427997689651440
def w402 : Nat := 13527612247705893802
def w403 : Nat := 14771750483638878156
def w404 : Nat := 2459584568192283426
def w405 : Nat := 225322574343918
def w406 : Nat := 17216960989433351372
def w407 : Nat := 15987178124200496332
def w408 : Nat := 18398892593229332480
def w409 : Nat := 12321567108377804800
def w410 : Nat := 6125175870115086080
def w411 : Nat := 6149102336926023680
def w412 : Nat := 18374910784321932288
def w413 : Nat := 1229764173535182848
def w414 : Nat := 17149969068787297792
def w415 : Nat := 18441958921796059136
def w416 : Nat := 18379752002755231744
def w417 : Nat := 1224997790627664128
def w418 : Nat := 17221483504097755136
def w419 : Nat := 17361623820232876256
def w420 : Nat := 18441940234392235758
def w421 : Nat := 67253750442421998
def w422 : Nat := 17216960113260031488
def w423 : Nat := 12297642465496268970
def w424 : Nat := 17216699451694776558
def w425 : Nat := 17221746210067443438
def w426 : Nat := 17149970090989514478
def w427 : Nat := 18374967950353367040
def w428 : Nat := 18441958925804695278
def w429 : Nat := 18384537150373756928
def w430 : Nat := 15924971278159633664
def w431 : Nat := 18384537150946419234
def w432 : Nat := 9570295809712674
def w433 : Nat := 18420003538605178880
def w434 : Nat := 4288741280
def w435 : Nat := 18446639212082995360
def w436 : Nat := 5787401474167339770
def w437 : Nat := 18084855562397962320
def w438 : Nat := 18085042135777344000
def w439 : Nat := 18014674465325120250
def w440 : Nat := 18377781652132396810
def w441 : Nat := 12659529495044140800
def w442 : Nat := 5836471947981967440
def w443 : Nat := 17207390840222969548
def w444 : Nat := 18446725162968542924
def w445 : Nat := 6196747256691901644
def w446 : Nat := 18422762114489437320
def w447 : Nat := 281406257299440
def w448 : Nat := 17341937932116357290
def w449 : Nat := 17339123139398922400
def w450 : Nat := 1083695196212432650
def w451 : Nat := 18422801799987261600
def w452 : Nat := 18446744069425725610
def w453 : Nat := 18398876083363901520
def w454 : Nat := 48115702584504570
def w455 : Nat := 6148914689804861440
def w456 : Nat := 3689348813882916864
def w457 : Nat := 1229820467385204736
def w458 : Nat := 17149931685391944704
def w459 : Nat := 66991920646062284
def w460 : Nat := 17216923602029379584
def w461 : Nat := 17294086455919964160
def w462 : Nat := 17361641477096079360
def w463 : Nat := 1085102592318504960
def w464 : Nat := 14738254084373531648
def w465 : Nat := 14757395255531667456
def w466 : Nat := 17339122452204154880
def w467 : Nat := 1083695153262759680
def w468 : Nat := 4289396480
def w469 : Nat := 18062513142518968320
def w470 : Nat := 12657946198299774720
def w471 : Nat := 12658122850304700330
def w472 : Nat := 18446738211079191210
def w473 : Nat := 18446655747707088810
def w474 : Nat := 12297917687000660730
def w475 : Nat := 18446743704342364160
def w476 : Nat := 93458488382720
def w477 : Nat := 18446743708637309610
def w478 : Nat := 868084281670110734
def w479 : Nat := 17294098181180684970
def w480 : Nat := 1081057055499923370
def w481 : Nat := 2459584640634060800
def w482 : Nat := 17678299799219466240
def w483 : Nat := 12321754755499010730
def w484 : Nat := 4291624908
def w485 : Nat := 13522827173100698538
def w486 : Nat := 18422799643913678506
def w487 : Nat := 13527593556008217258
def w488 : Nat := 9838301035402668714
def w489 : Nat := 18389322079807930368
def w490 : Nat := 275608051448490
def w491 : Nat := 6148908828606156800
def w492 : Nat := 18446556405113509200
def w493 : Nat := 12297923184558800890
def w494 : Nat := 187990718589690
def w495 : Nat := 6148821211273298000
def w496 : Nat := 193144679346090
def w497 : Nat := 176652004925610
def w498 : Nat := 6148826365234054400
def w499 : Nat := 18084954904991541930
def w500 : Nat := 723578337436019370
def w501 : Nat := 18442520853841248000
def w502 : Nat := 18422818292661682080
def w503 : Nat := 12297652773417781770
def w504 : Nat := 18374967890207113200
def w505 : Nat := 12659524727630441130
def w506 : Nat := 11574438692158220970
def w507 : Nat := 18379188984066604800
def w508 : Nat := 14767002937602273006
def w509 : Nat := 17216960989433360076
def w510 : Nat := 17216923752066895086
def w511 : Nat := 17207390986251857646
def w512 : Nat := 12249978636421081770
def w513 : Nat := 4923916827594409028
def w514 : Nat := 3684563666837053986
def w515 : Nat := 3689348595698565120
def w516 : Nat := 12321754756925074090
def w517 : Nat := 12249977906276641280
def w518 : Nat := 6845575888801652480
def w519 : Nat := 6872316418017198080
def w520 : Nat := 70369817935872250
def w521 : Nat := 18397485201154441040
def w522 : Nat := 18446649520004508160
def w523 : Nat := 17364456273855836410
def w524 : Nat := 17316604797659443280
def w525 : Nat := 18446738554676574970
def w526 : Nat := 88304527626320
def w527 : Nat := 17361652519204354810
def w528 : Nat := 17361464872083148880
def w529 : Nat := 9847833801217706154
def w530 : Nat := 18062524867779689130
def w531 : Nat := 768438411859724970
def w532 : Nat := 12295014589755599520
def w533 : Nat := 6147507294877799760
def w534 : Nat := 12320347724212513530
def w535 : Nat := 12252792698994076170
def w536 : Nat := 18446463633819894000
def w537 : Nat := 11577242446809702570
def w538 : Nat := 71777149870080240
def w539 : Nat := 18422724877122972330
def w540 : Nat := 48038393173158570

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_p_2 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_p_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 1000000 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_p_2 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_p_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 1000000 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 465566715463730806
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (15,3,[0,1],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(15,3,[0,1],false)]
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
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,32,64,512,1024]
def s2_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_p_4 : List (List Nat) := [[0]]
set_option maxRecDepth 1000000 in
def s2_d_4 : List (List Nat) := [[w0,w1,w3,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_p_4 1 [0]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 1000000 in
theorem s2_n_4 : 1 = s2_d_4.length := by decide +kernel
def s2_p_5 : List (List Nat) := [[2,0,1,3]]
set_option maxRecDepth 1000000 in
def s2_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 1) (nx := s2_x_4) (decHints s2_p_5 21 [72341276661518897,5112065]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 1000000 in
theorem s2_n_5 : 1 = s2_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 572528838726256626
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (4369,3,[2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17476,3,[2,3],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(4369,3,[2,3],false),(17476,3,[2,3],false),(3855,3,[3,0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s3_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_p_4 : List (List Nat) := [[0,1]]
set_option maxRecDepth 1000000 in
def s3_d_4 : List (List Nat) := [[w1,w2,w5,w4],[w0,w1,w2,w4,w6],[w7,w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_p_4 6 [4097]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 1000000 in
theorem s3_n_4 : 3 = s3_d_4.length := by decide +kernel
def s3_p_5 : List (List Nat) := [[0,2,3,1,4,5]]
set_option maxRecDepth 1000000 in
def s3_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_p_5 12 [365940422949742048]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 1000000 in
theorem s3_n_5 : 1 = s3_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 255583178743088012
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1285,3,[1,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (2570,3,[1,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1285,3,[1,3],false),(2570,3,[1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,128,256,512]
def s4_QM : List Nat := [1,2,16,32,64,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s4_d_3 : List (List Nat) := [[w0,w1,w8,w4],[w9,w0,w1,w4],[w10,w11,w0,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_p_3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 1000000 in
theorem s4_n_3 : 3 = s4_d_3.length := by decide +kernel
def s4_p_4 : List (List Nat) := [[0,1,4,2,3]]
set_option maxRecDepth 1000000 in
def s4_d_4 : List (List Nat) := [[w0,w12,w1,w2,w4],[w0,w1,w2,w4,w13],[w10,w0,w1,w2,w4],[w11,w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_p_4 14 [9027060258308865]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 1000000 in
theorem s4_n_4 : 4 = s4_d_4.length := by decide +kernel
def s4_p_5 : List (List Nat) := [[0,1,2,3,4,5]]
set_option maxRecDepth 1000000 in
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_p_5 14 [379187338487534304,30]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 1000000 in
theorem s4_n_5 : 1 = s4_d_5.length := by decide +kernel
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_p_2 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_p_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 1000000 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 17942981797461772
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (16843009,3,[3,4],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (1431655765,6,[3,4,1,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (4042322160,6,[0,3,1,4],false) := mkSlice (w := 4) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (33686018,3,[3,4],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (5570645,3,[4,1,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (2290649224,3,[4,2,3],true) := mkSlice (w := 3) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (21845,3,[3,1,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_8 : SliceProp true s6_R s6_T (11141290,3,[4,1,2],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(16843009,3,[3,4],false),(1431655765,6,[3,4,1,2],false),(2863311530,6,[1,2,3,4],false),(4042322160,6,[0,3,1,4],false),(33686018,3,[3,4],false),(5570645,3,[4,1,2],false),(2290649224,3,[4,2,3],true),(21845,3,[3,1,2],false),(11141290,3,[4,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_8
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(1,0,2)]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(0,1,3)]),(1,[(1,0,1)]),(2,[(1,2,3)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(2,[(3,2,3)]),(3,[(3,1,3)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,8,9,10,11,12,13,15,16,17,18,19,20,21],[0,1,4,5,6,7,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,256,512,1024,2048,4096,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s6_QM : List Nat := [1,2,16,32,64,128,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 17 17 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s6_d_3 : List (List Nat) := [[w14,w15,w0,w16]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_p_3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 1000000 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
def s6_p_4 : List (List Nat) := [[17,0]]
set_option maxRecDepth 1000000 in
def s6_d_4 : List (List Nat) := [[w17,w0,w16,w4,w18],[w0,w16,w19,w4,w20],[w14,w0,w16,w4,w20],[w15,w0,w16,w4,w18],[w0,w1,w4,w21,w18],[w14,w15,w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 1) (nx := s6_x_3) (decHints s6_p_4 5 [257]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 1000000 in
theorem s6_n_4 : 6 = s6_d_4.length := by decide +kernel
def s6_p_5 : List (List Nat) := [[0,7,4,6,2,18,19,17,20,22,21,8]]
set_option maxRecDepth 1000000 in
def s6_d_5 : List (List Nat) := [[w0,w16,w4,w13,w18],[w0,w16,w4,w18,w20],[w0,w16,w1,w19,w4,w18],[w0,w16,w1,w4,w18,w22],[w14,w0,w16,w1,w4,w18],[w23,w0,w16,w1,w4,w18],[w17,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w24],[w0,w1,w2,w19,w4,w20],[w14,w0,w1,w2,w4,w20],[w15,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w25,w18],[w14,w26,w0,w1,w2,w4],[w0,w2,w4,w27,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 6) (nx := s6_x_4) (decHints s6_p_5 76 [16172707805619298528,144257459138069024,171156577351696650,9224662864852631553,1238789939966030857]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 1000000 in
theorem s6_n_5 : 14 = s6_d_5.length := by decide +kernel
def s6_p_6 : List (List Nat) := [[0,6,8,7,2,4,3,11,9,12,15,17,18,19,20,21],[22,25,26,29,5,23,24,27,28,10,30,13,14,16]]
set_option maxRecDepth 1000000 in
def s6_d_6 : List (List Nat) := [[w0,w16,w1,w4,w18],[w0,w1,w2,w4,w13,w18],[w11,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w20],[w26,w0,w1,w2,w4,w18],[w0,w1,w2,w19,w4,w18],[w0,w1,w2,w4,w18,w22],[w14,w0,w1,w2,w4,w18],[w23,w0,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 14) (nx := s6_x_5) (decHints s6_p_6 273 [12889315181728915168,12817344918169783809,796579979042557449,3602988888606380768,6922033855696536491,2163226318613451744,121601952526454273,13165767598638489648,3593943218754622231,5620841640857305856,583243304530993237,1059103618013135892,438540672569506579,8753151673197532673,55086168274306969,1013558483465143043,1181632033840174080,12809558408161662734,1009384943149521079,3038277281826340915,2276647612970]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 1000000 in
theorem s6_n_6 : 9 = s6_d_6.length := by decide +kernel
def s6_p_7 : List (List Nat) := [[0,1,3,2,17,18,19,20,21,22,23,24,25]]
set_option maxRecDepth 1000000 in
def s6_d_7 : List (List Nat) := [[w0,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 9) (nx := s6_x_6) (decHints s6_p_7 48 [76614932567744528,5765170748150976561,12186775914020892768,6923]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
def s6_x_7 := toC16 s6_d_7
set_option maxRecDepth 1000000 in
theorem s6_n_7 : 1 = s6_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 255020220199601034
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,128,256,512]
def s7_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s7_d_3 : List (List Nat) := [[w28,w1,w2,w4],[w0,w1,w29,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_p_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 1000000 in
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_p_4 : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 1000000 in
def s7_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_p_4 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 1000000 in
theorem s7_n_4 : 1 = s7_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 2005947296194662
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (65535,6,[2,0,3,1],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (5570645,3,[1,4,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (240,3,[0,1],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (15,3,[0,1],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (572662306,3,[4,3,2],true) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(16711935,6,[0,1,4,2],false),(65535,6,[2,0,3,1],false),(5570645,3,[1,4,2],false),(858993459,5,[0,2,3,4],false),(240,3,[0,1],false),(15,3,[0,1],false),(572662306,3,[4,3,2],true),(3342387,3,[0,4,2],false)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,1,3)]),(0,[(1,0,1)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(7,[]),(1,[(3,1,3)]),(3,[(2,0,3)]),(3,[(1,1,2)]),(1,[(2,1,3),(3,1,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,5,6,13,16,17,18],[0,3,4,7,8,9,10,11,12,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,32,64,8192,65536,131072,262144]
def s8_QM : List Nat := [1,8,16,128,256,512,1024,2048,4096,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 16 16 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s8_d_3 : List (List Nat) := [[w0,w30,w31,w20],[w2,w32,w31,w33],[w0,w2,w34,w20],[w0,w35,w31,w20],[w0,w36,w4,w20]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_p_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 1000000 in
theorem s8_n_3 : 5 = s8_d_3.length := by decide +kernel
def s8_p_4 : List (List Nat) := [[6,16,17,18,19,20,13]]
set_option maxRecDepth 1000000 in
def s8_d_4 : List (List Nat) := [[w2,w4,w31,w33,w20],[w0,w2,w31,w20,w22],[w23,w0,w2,w31,w20],[w0,w1,w30,w31,w18],[w37,w0,w1,w31,w18],[w0,w38,w2,w31,w18],[w2,w31,w18,w33,w20],[w2,w31,w33,w20],[w1,w39,w2,w31,w33],[w40,w1,w2,w31,w33],[w41,w2,w31,w18,w20],[w2,w31,w18,w20,w42],[w43,w2,w31,w18,w20],[w0,w39,w2,w31,w20],[w40,w0,w2,w31,w20],[w0,w2,w31,w20,w44],[w45,w0,w2,w31,w20],[w0,w2,w32,w31,w18],[w0,w1,w2,w34,w18],[w0,w46,w2,w31,w18],[w0,w1,w35,w31,w18],[w47,w0,w1,w31,w18],[w0,w1,w30,w4,w48],[w37,w0,w1,w4,w48],[w0,w1,w2,w49,w48],[w0,w1,w35,w4,w48],[w47,w0,w1,w4,w48],[w50,w2,w4,w18,w20],[w51,w0,w30,w4,w20],[w0,w1,w36,w4,w18],[w52,w0,w1,w4,w18],[w1,w3,w2,w53,w18],[w40,w54,w0,w1,w2],[w54,w0,w1,w39,w2],[w55,w37,w0,w1,w4],[w56,w2,w4,w57,w18],[w28,w15,w56,w2,w18],[w56,w2,w4,w58,w18],[w40,w56,w59,w2,w4],[w56,w0,w30,w4,w20],[w60,w2,w4,w61,w18],[w0,w1,w30,w4,w62],[w40,w60,w63,w2,w4],[w64,w2,w4,w33,w20],[w65,w0,w1,w4,w66],[w67,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 5) (nx := s8_x_3) (decHints s8_p_4 20 [4836939668687683841,1301]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 1000000 in
theorem s8_n_4 : 46 = s8_d_4.length := by decide +kernel
def s8_p_5 : List (List Nat) := [[6,2,4,5,1,0,3,13,16,17,23,25,30,14,15,44],[52,54,55,58,59,18,19,20,21,22,24,26,27,28,29,31],[32,38,39,43,47,48,50,51,53,56,57,61,33,34,35,36],[37,7,40,41,42,12,45,46,49,60]]
set_option maxRecDepth 1000000 in
def s8_d_5 : List (List Nat) := [[w1,w2,w4,w31,w18,w33],[w0,w2,w4,w31,w18,w20],[w0,w1,w2,w31,w6,w18],[w68,w0,w1,w2,w31,w18],[w0,w1,w2,w31,w18,w22],[w23,w0,w1,w2,w31,w18],[w0,w1,w2,w4,w18,w44],[w1,w2,w31,w18,w33],[w41,w1,w2,w31,w18],[w0,w2,w31,w18,w20],[w0,w1,w2,w31,w69,w18],[w70,w0,w1,w2,w31,w18],[w0,w1,w39,w2,w31,w18],[w0,w1,w2,w31,w18,w71],[w40,w0,w1,w2,w31,w18],[w72,w0,w1,w2,w31,w18],[w0,w1,w2,w31,w18,w44],[w45,w0,w1,w2,w31,w18],[w0,w2,w4,w13,w18,w48],[w0,w1,w2,w4,w48,w71],[w40,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w48,w22],[w73,w0,w1,w2,w4,w18],[w0,w2,w4,w13,w48],[w0,w1,w2,w4,w6,w48],[w68,w0,w1,w2,w4,w48],[w0,w1,w74,w2,w4,w48],[w0,w1,w2,w4,w48,w75],[w76,w0,w1,w2,w4,w48],[w77,w0,w1,w2,w4,w48],[w0,w1,w2,w4,w48,w44],[w73,w0,w1,w2,w4,w48],[w78,w0,w2,w4,w18],[w55,w51,w0,w2,w4,w18],[w51,w2,w4,w13,w18,w33],[w51,w2,w4,w33,w20],[w40,w51,w1,w2,w4,w33],[w51,w0,w2,w4,w18,w79],[w51,w2,w4,w18,w20,w42],[w43,w51,w2,w4,w18,w20],[w40,w51,w0,w2,w4,w20],[w51,w0,w2,w4,w20,w22],[w15,w51,w0,w2,w4,w18],[w51,w0,w1,w30,w4,w18],[w37,w51,w0,w1,w4,w18],[w55,w56,w0,w2,w4,w18],[w80,w0,w1,w2,w4,w18],[w0,w1,w3,w2,w81,w18],[w0,w1,w82,w2,w4,w18],[w0,w1,w3,w2,w4,w83],[w55,w1,w2,w4,w84,w18],[w1,w3,w2,w84,w6,w18],[w28,w1,w2,w4,w18,w42],[w55,w28,w1,w2,w4,w18],[w85,w1,w3,w2,w4,w18],[w86,w1,w3,w2,w4,w18],[w0,w1,w3,w2,w87,w18],[w88,w0,w1,w2,w13,w18],[w89,w1,w3,w2,w4,w18],[w55,w0,w1,w2,w4,w20],[w0,w1,w3,w2,w4,w90],[w91,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w92],[w93,w0,w1,w2,w4,w18],[w88,w0,w1,w2,w6,w18],[w88,w23,w0,w1,w2,w18],[w40,w0,w1,w2,w4,w42],[w54,w0,w1,w2,w4,w18],[w54,w0,w1,w2,w18],[w0,w1,w2,w4,w94,w18],[w55,w0,w1,w2,w4,w71],[w55,w0,w1,w2,w4,w22],[w0,w1,w3,w30,w4,w18],[w37,w0,w1,w3,w4,w18],[w0,w2,w4,w95,w18,w20],[w0,w1,w2,w95,w6,w18],[w0,w1,w2,w4,w18,w96],[w97,w0,w2,w4,w18,w20],[w98,w97,w0,w2,w4,w18],[w28,w1,w2,w4,w18,w99],[w0,w2,w4,w13,w18,w99],[w40,w0,w1,w2,w4,w99],[w100,w0,w1,w2,w4,w18],[w56,w0,w2,w4,w18,w62],[w56,w2,w84,w13,w18],[w56,w2,w4,w84,w18,w20],[w56,w1,w2,w84,w6,w18],[w28,w56,w2,w4,w18,w20],[w98,w28,w56,w2,w4,w18],[w56,w0,w1,w2,w87,w18],[w56,w0,w2,w4,w18,w79],[w17,w56,w0,w2,w4,w18],[w56,w0,w2,w4,w18,w101],[w10,w56,w0,w2,w6,w18],[w56,w89,w2,w4,w18,w20],[w56,w59,w2,w4,w18,w20],[w56,w59,w2,w4,w18],[w40,w56,w0,w2,w4,w20],[w56,w0,w2,w4,w20,w22],[w15,w56,w0,w2,w4,w18],[w56,w0,w2,w4,w102,w18],[w56,w0,w1,w30,w4,w18],[w37,w56,w0,w1,w4,w18],[w1,w2,w4,w61,w18,w33],[w41,w1,w2,w4,w61,w18],[w0,w1,w2,w4,w18,w103],[w40,w0,w1,w2,w4,w62],[w0,w1,w2,w4,w62,w22],[w104,w0,w1,w2,w4,w18],[w63,w0,w1,w2,w81,w18],[w63,w0,w1,w2,w4,w83],[w60,w63,w2,w4,w18],[w40,w63,w1,w2,w4,w33],[w41,w63,w1,w2,w4,w22],[w63,w0,w1,w30,w4,w18],[w37,w63,w0,w1,w4,w18],[w105,w0,w1,w4,w18],[w1,w106,w2,w4,w84,w18],[w41,w1,w2,w84,w13,w18],[w0,w2,w84,w13,w18,w20],[w107,w0,w2,w4,w18,w20],[w0,w1,w108,w2,w4,w18],[w0,w1,w2,w4,w18,w109],[w110,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w111,w20],[w112,w0,w1,w2,w4,w18],[w0,w1,w113,w2,w4,w18],[w28,w1,w2,w4,w33,w20],[w28,w60,w1,w2,w4,w18],[w28,w1,w106,w2,w4,w18],[w0,w1,w2,w4,w57,w18],[w28,w15,w0,w1,w2,w18],[w114,w0,w1,w2,w4,w18],[w28,w115,w1,w2,w4,w18],[w64,w1,w2,w4,w18,w33],[w0,w2,w4,w13,w33,w20],[w60,w0,w2,w4,w13,w18],[w116,w0,w1,w2,w4,w18],[w89,w1,w2,w4,w33,w20],[w0,w1,w117,w4,w20],[w118,w0,w1,w2,w4,w20],[w40,w60,w0,w1,w2,w4],[w0,w1,w119,w2,w4,w18],[w0,w1,w2,w4,w120,w18],[w121,w0,w1,w2,w4,w18],[w0,w1,w106,w2,w4,w22],[w0,w1,w2,w122,w13,w18],[w41,w123,w1,w2,w4,w18],[w124,w0,w1,w2,w4,w18],[w0,w1,w2,w53,w18],[w0,w1,w2,w4,w66],[w0,w1,w2,w4,w18,w125],[w64,w0,w2,w4,w18,w20],[w0,w1,w2,w4,w18,w126],[w15,w0,w1,w2,w13,w18],[w15,w0,w2,w13,w18,w20],[w15,w0,w1,w2,w18,w79],[w127,w0,w1,w2,w4,w18],[w0,w128,w1,w2,w6,w18],[w129,w0,w2,w4,w18,w20],[w89,w1,w2,w4,w18,w42],[w54,w0,w1,w2,w18,w20],[w43,w59,w1,w2,w4,w18],[w0,w1,w2,w4,w58,w18],[w40,w59,w0,w1,w2,w4],[w0,w1,w30,w4,w20],[w15,w0,w1,w2,w20,w22],[w130,w0,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 46) (nx := s8_x_4) (decHints s8_p_5 308 [345576027353430408,16190071377683901873,8124512905073835953,12953128508861624337,4351004666426148033,15330644355873550637,14321752210528077268,1717680224103162199,3317604816791838093,13855196830702370989,3157105978817782706,8947723154477204155,8463710229032545138,4237271569050645280,1373618791056681925,10622111354783057,12981260548128672769,18186167272653653942,18197711885079330821,3477115381243452946,11171654164025822210,2467464831347721491,1855856967412301875,11188669825899635218,13032305772081148501,1579660470]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 1000000 in
theorem s8_n_5 : 168 = s8_d_5.length := by decide +kernel
def s8_p_6 : List (List Nat) := [[2,4,3,6,5,0,1,11,8,9,13,12,7,10,14,53],[68,82,93,94,106,172,22,50,51,52,56,57,61,67,73,75],[79,100,101,102,103,104,109,113,114,121,128,129,134,135,138,143],[151,153,159,170,16,17,18,19,20,23,24,25,29,30,34,35],[36,37,39,40,41,48,49,54,55,58,59,60,62,63,64,65],[66,69,70,71,72,74,80,86,87,88,89,90,91,95,96,97],[99,105,107,108,110,111,112,115,116,117,118,119,120,122,123,125],[126,127,130,131,132,133,136,140,144,145,147,149,150,152,154,155],[156,157,161,162,163,168,171,174,175,176,178,180,181,182,21,26],[27,28,31,32,33,38,42,43,44,45,46,47,76,77,78,81],[83,84,85,92,98,124,137,139,141,142,146,148,158,160,164,165],[166,167,169,173,177,179,183]]
set_option maxRecDepth 1000000 in
def s8_d_6 : List (List Nat) := [[w56,w0,w1,w2,w4,w18],[w0,w1,w131,w4,w18],[w132,w0,w1,w4,w18],[w0,w1,w2,w4,w31,w18],[w0,w1,w2,w31,w18],[w0,w1,w2,w4,w18,w48],[w0,w1,w2,w4,w48],[w51,w0,w3,w2,w4,w18],[w51,w1,w2,w4,w18,w33],[w41,w51,w1,w2,w4,w18],[w51,w0,w2,w4,w13,w18],[w51,w0,w2,w4,w18,w20],[w51,w0,w1,w2,w4,w6,w18],[w68,w51,w0,w1,w2,w4,w18],[w51,w0,w1,w2,w4,w18,w71],[w40,w51,w0,w1,w2,w4,w18],[w51,w0,w1,w2,w4,w18,w22],[w56,w0,w3,w2,w4,w18],[w133,w0,w1,w3,w2,w4,w18],[w134,w0,w1,w3,w2,w4,w18],[w1,w3,w2,w4,w84,w18],[w28,w0,w1,w3,w2,w4,w18],[w28,w1,w3,w2,w4,w18],[w41,w0,w1,w3,w2,w4,w18],[w0,w1,w3,w2,w29,w4,w18],[w135,w0,w1,w3,w2,w4,w18],[w0,w1,w3,w2,w4,w13,w18],[w0,w1,w3,w2,w4,w18,w20],[w0,w1,w136,w3,w2,w4,w18],[w137,w0,w1,w3,w2,w4,w18],[w0,w1,w2,w4,w138,w18],[w88,w0,w1,w3,w2,w4,w18],[w88,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w42],[w55,w0,w1,w3,w2,w4,w18],[w55,w0,w1,w2,w4,w18],[w0,w1,w3,w2,w4,w6,w18],[w68,w0,w1,w3,w2,w4,w18],[w0,w1,w3,w2,w4,w18,w71],[w40,w0,w1,w3,w2,w4,w18],[w0,w1,w3,w2,w4,w18,w22],[w0,w1,w3,w2,w4,w18],[w0,w1,w2,w4,w95,w18],[w97,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w99],[w43,w0,w1,w2,w4,w18],[w56,w63,w0,w2,w4,w18],[w56,w1,w2,w4,w84,w18],[w28,w56,w1,w2,w4,w18],[w56,w0,w1,w2,w29,w4,w18],[w56,w135,w0,w1,w2,w4,w18],[w56,w0,w1,w2,w4,w13,w18],[w56,w0,w2,w4,w13,w18],[w10,w56,w0,w2,w4,w18],[w56,w0,w1,w2,w4,w18,w20],[w56,w0,w2,w4,w18,w20],[w98,w56,w0,w2,w4,w18],[w56,w0,w1,w2,w4,w6,w18],[w68,w56,w0,w1,w2,w4,w18],[w56,w0,w1,w2,w4,w18,w71],[w40,w56,w0,w1,w2,w4,w18],[w56,w0,w1,w2,w4,w18,w22],[w0,w1,w2,w4,w61,w18],[w0,w1,w2,w4,w18,w62],[w63,w133,w0,w1,w2,w4,w18],[w134,w63,w0,w1,w2,w4,w18],[w28,w63,w0,w1,w2,w4,w18],[w63,w1,w2,w4,w18,w33],[w41,w63,w0,w1,w2,w4,w18],[w41,w63,w1,w2,w4,w18],[w63,w0,w1,w2,w4,w6,w18],[w68,w63,w0,w1,w2,w4,w18],[w63,w0,w1,w2,w4,w18,w71],[w40,w63,w0,w1,w2,w4,w18],[w63,w0,w1,w2,w4,w18,w22],[w0,w1,w139,w2,w4,w18],[w0,w1,w2,w81,w18],[w133,w0,w1,w5,w4,w18],[w135,w0,w1,w5,w4,w18],[w140,w0,w1,w2,w4,w18],[w0,w1,w141,w2,w4,w18],[w0,w1,w2,w4,w83],[w134,w142,w0,w1,w4,w18],[w0,w1,w143,w2,w4,w18],[w142,w0,w1,w29,w4,w18],[w28,w0,w1,w2,w84,w18],[w1,w2,w4,w84,w18,w33],[w41,w1,w2,w4,w84,w18],[w0,w1,w2,w84,w13,w18],[w107,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w84,w18,w20],[w0,w1,w2,w84,w6,w18],[w0,w1,w2,w4,w18,w144],[w145,w0,w1,w2,w4,w18],[w28,w0,w1,w146,w2,w4,w18],[w0,w1,w146,w2,w4,w18],[w28,w0,w147,w1,w2,w4,w18],[w28,w0,w1,w2,w4,w18,w111],[w0,w1,w2,w4,w18,w111],[w148,w0,w1,w2,w4,w18],[w28,w0,w1,w2,w4,w18,w33],[w28,w1,w2,w4,w18,w33],[w41,w28,w1,w2,w4,w18],[w28,w0,w1,w2,w4,w18,w20],[w98,w28,w0,w1,w2,w4,w18],[w41,w0,w1,w2,w4,w33],[w0,w1,w2,w4,w13,w18,w33],[w0,w1,w2,w4,w33,w20],[w60,w0,w1,w2,w4,w18],[w40,w0,w1,w2,w4,w33],[w0,w1,w117,w4,w18,w33],[w0,w1,w117,w4,w18],[w65,w0,w1,w4,w18,w33],[w65,w0,w1,w4,w18],[w118,w0,w1,w2,w4,w18,w33],[w118,w0,w1,w2,w4,w18],[w41,w0,w1,w106,w2,w4,w18],[w0,w1,w106,w2,w4,w18],[w41,w0,w149,w1,w2,w4,w18],[w0,w1,w2,w4,w122,w18],[w41,w0,w1,w2,w4,w13,w18],[w41,w10,w0,w1,w2,w4,w18],[w41,w0,w1,w2,w4,w22],[w0,w1,w150,w2,w4,w18],[w151,w0,w1,w2,w4,w18],[w85,w0,w1,w2,w4,w18],[w152,w0,w1,w2,w4,w18],[w0,w153,w1,w2,w4,w18],[w154,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w155],[w0,w156,w1,w2,w4,w18],[w86,w0,w1,w2,w4,w18],[w0,w1,w2,w87,w18],[w64,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w13,w138,w18],[w97,w0,w1,w2,w4,w13,w18],[w123,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w13,w18,w20],[w0,w2,w4,w13,w18,w20],[w98,w0,w2,w4,w13,w18],[w0,w1,w2,w4,w13,w18,w79],[w0,w1,w2,w4,w18,w79],[w17,w0,w1,w2,w4,w18],[w0,w128,w1,w2,w4,w18],[w129,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w101],[w10,w0,w2,w4,w18,w20],[w10,w0,w1,w2,w6,w18],[w89,w0,w1,w2,w4,w18,w20],[w89,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w20,w42],[w43,w0,w1,w2,w4,w18,w20],[w59,w0,w1,w2,w4,w18,w20],[w59,w0,w1,w2,w4,w18],[w40,w0,w1,w2,w4,w20],[w0,w1,w2,w4,w20,w22],[w0,w1,w2,w4,w18,w20,w79],[w15,w0,w1,w2,w4,w18,w20],[w15,w0,w1,w2,w4,w18],[w0,w115,w1,w2,w4,w18],[w157,w0,w1,w2,w4,w18],[w0,w1,w158,w4,w18],[w0,w1,w159,w4,w18],[w0,w1,w2,w4,w102,w18],[w0,w1,w30,w4,w18],[w37,w0,w1,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 168) (nx := s8_x_5) (decHints s8_p_6 2940 [6932816659863314656,1161964037246820576,2450488234926596112,1161383419123470880,2179816994524905488,154283747609419808,11335652484233560546,15839206984399200768,13129665121150570508,3315497058338735627,2450556461067865811,6846983562471546895,17331523130368135414,4477439361141452949,4702238563070228006,747416896567381761,2522910806727852558,1081393884418744350,6905703091647058168,11597628860435226382,12750550376066852064,3905726561282560227,4484936187306522211,722271413082516251,71246159020753678,6072224604624019462,4469557858055247104,16289839477033140427,803437499450981072,4399947511708365235,1310001356862192411,1169554982011165652,1221620713221079300,17586628030334648561,6761063844552962336,17459061579062470159,3593908039435952112,4752176151595654940,6004217504134803465,520309540105037138,17705150143985578531,90427624172555105,1452571345191182132,4188106874698400627,1654020724977092139,7170083824937730841,5919193374610826995,6644769000227360901,5113990344350052358,4702680196794659555,10839941580359684401,5046677155324480099,12326127148647535633,2275658348950059548,1491242418632990620,4689586374642504769,1568129115954549780,36888753103568415,5827773599946457364,85339896452285264,1189197005454181392,10050627407988523072,3688272589033238755,4702677405284054542,74641486885638449,11597452979711836244,224620489653223936,486441742556791811,361710775875404318,17654202932863831557,2594359373442637858,5982520846034407472,378548809680048181,486635269224662352,148058530588526382,1009744478588120834,1216587789167374524,14295329441947779825,12896672381484087751,1021243559008586795,1234596676420821555,1175772657656162483,288544853937916992,13907960541432967233,3683980723207743933,5787374096434017589,3832324133847438356,2589769922861294435,12030781810938942484,13060177198092328738,3702807652572628992,18161719821444985702,14371343639448371,13060732546535472913,2603401720417755427,17016345415699919425,2315097065861877010,6072332390200512067,305965631883469894,4901061265426613249,1170968958275240976,2162024728990057216,2453920923432058897,1248061288253490145,2315096765683339621,7282692305971118129,1176548093665875473,16213257923534708752,17582335536402653441,3679737768231239827,5067751356276936720,1445937153268912484,6052891659308586254,4921892544174960693,6153430432195358945,15063983649062121478,3485792906239909889,4743188091576282160,153141297355431972,7277909361152775426,15002471377605101059,631281315542155042,12949007882939338817,1171218569142211603,4819188266912776206,823884220584902164,16145405785115001090,14396064662029090,14336037713189344392,5766032906184556678,16273460647923283542,1153500325236265301,3680570167253012481,15273308655859405585,6982092373259206881,117111526179999295,487505528568677902,4562246811430350909,10026156283828141839,16146255025772127916,6715235641455752800,4445957537934877938,1238548104640016659,3766402672025084765,1036674547431306052,244721830254097155,12908720879885557302,460510727204973362,5722780031073038817,3534834514404655382,1449615801516830945,1233495782808806212,4922224472986894660,4935404512141525313,16221456993841439027,6935509470945468722,15095825597329511477,1153261259357020454,51231881783497971,16427512557455632906,2880004962221883443,51229104853652325,1164127762807936526,17295231387378389248,670756864253560196,526751874796356479,75722609979819280,2586225236203540798,4928420494815928334,7277909361136111110,2324948398203078148,5765873062276768256,80502944762823013,5774195557054611473,1288660695613793553,1608089692092244510,364809299993567841,3323953397977060944,2180644136499948001,7225555308030075152,23116136759431392,16177482228761051237,7131765824325289025,4689395382180975675,4917389919606883345,144207551386684929,94344726415144528,3964073685777087055,5919208839404475171,10733048987761473526,17378657679950303458,1234617486316239780,2762225441156953365,1374180993674387458,8182218184370231479,16232149616140334262,2168014142286797491,2453924629502710309,1463672443665252896,5702234973786355009,5766085336726044812,9435653986622398518,6332454036099313683,2747514756948435281,5702213940688269606,1243346308334703548,16231276608388119611,3817134068787647824,23645007858503247,121608319810019429,9156172857829232446,2807133247983125705,7143623043341021222,2761735668308902670,428036250448028514,12835560278919811649,4690043681048542415,2766020717664322273,2735115511824441633,2700665626374263398,3675406950529454694,17663770483886483024,16306998647870730208,6931715103566803505,2479572836448289044,3913633848895743488,11390133482404454496,1459481022568471010,4714745640446465089,1428470311552106766,2441270227219132464,16356546016420385042,1296492842532607807,3450183921586794527,0]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 1000000 in
theorem s8_n_6 : 166 = s8_d_6.length := by decide +kernel
def s8_p_7 : List (List Nat) := [[4,3,0,1,5,2,6,11,8,9,33,10,12,101,121,7],[46,49,59,61,108,115,157,16,23,24,25,26,27,28,29,30],[31,32,34,35,36,37,38,39,40,41,42,43,52,53,54,55],[56,57,62,63,64,65,66,67,68,69,70,71,72,73,74,75],[76,77,80,81,82,83,84,85,86,87,88,89,90,93,94,98],[100,102,103,104,106,107,116,117,118,119,120,122,123,125,136,137],[138,153,154,155,162,163,170,171,17,18,19,20,21,22,44,45],[47,48,50,51,58,60,78,79,91,92,95,96,97,99,105,109],[110,111,112,113,114,124,126,127,128,129,130,131,132,133,134,135],[139,140,141,142,143,144,145,146,147,148,149,150,151,152,156,158],[159,160,161,164,165,166,167,168,169,172,173,174,175,176,177,178],[179,180,181]]
set_option maxRecDepth 1000000 in
def s8_d_7 : List (List Nat) := [[w51,w0,w1,w2,w4,w18],[w0,w1,w3,w2,w4,w18],[w56,w0,w1,w2,w4,w18],[w63,w0,w1,w2,w4,w18],[w133,w0,w1,w2,w4,w18],[w0,w1,w2,w5,w4,w18],[w134,w0,w1,w2,w4,w18],[w142,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w84,w18],[w28,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w33],[w41,w0,w1,w2,w4,w18],[w0,w16,w1,w2,w4,w18],[w0,w1,w2,w29,w4,w18],[w160,w0,w1,w2,w4,w18],[w135,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w13,w18],[w10,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w20],[w98,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w6,w18],[w68,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w71],[w40,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w22]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 166) (nx := s8_x_6) (decHints s8_p_7 1511 [6714586537157315349,4608010704823206113,4545241514231550288,5828029394155790674,2168196654827460182,14199306196125551637,6252486517462881218,10117269362321502539,7407411398802261638,15096624634954259147,9538698710523050256,13130568399333579618,10965453117943935990,15735882317157715261,6430949315254969430,6010253418540901755,6401117374111357537,14797651541990200733,1220758072723427805,17586287521269085451,1644113710168738640,1016475487780606014,9020168054994047762,13155285500379427057,8782419562998665057,12691127195916107023,4558012280741109617,16425829766382306397,14208932983605445957,6144041298308829015,6072330058591458388,4674807142799443008,305684156906865925,1098597993759842270,229123938939175678,72145894292849950,17356931397000176910,6345388003976676628,4468978404150079968,6043920723819384837,4687757170303950928,3467282439022583822,2179746751072977382,4901113015153214464,6236739767441048576,17749497756237710596,9363586158756492641,17308728744262848738,19437347466774161,7156749957753341252,6120762300975871387,360363936609687119,13084355836495704644,5012781081652122378,12823171056166650960,135741324918742047,2171262915375660575,6936071509812080310,3725008008022980127,3401068753285284910,742919557308878385,5743483993990488862,2179267045672370188,12911925637308593696,17921272010803318323,6868645016890528053,6687763205322025812,2257781500634266383,292227860647452503,23049423822189888,6192696938772512309,19144697601680881,1300999410237182020,16232064876704306195,5905028467430366724,78215434458920432,72075255216136209,16154450209565314576,6849439979325743154,1374176298486738458,11385628942634016513,16473605453400572897,1013557125632542192,3468405327688426528,3598448386234319332,1153220863831835712,292172404578599169,18161911052137152516,16321592761004449229,8624797198141316976,4684887323336180335,1670662774778306084,4468767117287753775,8033211650475434274,2769447781076439812,1374180906163560718,18556586910685039,16303841009125563940,17447192977659191824,944649684704617122,2274863444535545853,10878567006658835214,15491379464108423791,3393232946247766017,17429807980602319625,14047624457510732722,18405966193492099299,2878047654848312071,9169857946670993635,16226805968464187924,3526870480252375281,16361041087198925086,17425207487501493008,3035182186183331616,17429571436885852174,16293464904449458850,16285614533966488065,1009947626833838848,16154447177152990721,16159162797541637170,16293462573236362785,17569881223726162432,3315777301698776896,288527248617856516,148058066351416126,16145651233368048432,3472888848795766848,17525159823993163100,1025465237823873826,7786213780703032288,16365555342168690525,4470579760120156913,13475052538297528802,216703906898640912,2539510667606916878,57906]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 1000000 in
theorem s8_n_7 : 25 = s8_d_7.length := by decide +kernel
def s8_p_8 : List (List Nat) := [[0,1,16,17,18,19,20,21,22,23,24,25,26,27,28,29],[30,31,32,33,34,35,36,37,38,39,40]]
set_option maxRecDepth 1000000 in
def s8_d_8 : List (List Nat) := [[w0,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 25) (nx := s8_x_7) (decHints s8_p_8 40 [1950071423031989298,10050634370897916203,15785340697980934928,284885483]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 1000000 in
theorem s8_n_8 : 1 = s8_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 166072770328658510
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (255,3,[1,0,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,64,512]
def s9_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s9_d_3 : List (List Nat) := [[w134,w0,w1,w4],[w10,w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_p_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 1000000 in
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_p_4 : List (List Nat) := [[0,2,1,3]]
set_option maxRecDepth 1000000 in
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_p_4 4 [12816]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 1000000 in
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 17924436128673326
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (50529027,3,[0,4,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (2694881440,3,[4,1,3],true) := mkSlice (w := 5) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (5570645,3,[4,1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1431655765,5,[1,4,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (4042322160,5,[0,3,1,4],false) := mkSlice (w := 4) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (2290649224,3,[4,2,3],true) := mkSlice (w := 3) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (255,3,[0,1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (84215045,3,[1,4,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(50529027,3,[0,4,3],false),(2694881440,3,[4,1,3],true),(5570645,3,[4,1,2],false),(1431655765,5,[1,4,2,3],false),(4042322160,5,[0,3,1,4],false),(2290649224,3,[4,2,3],true),(255,3,[0,1,2],false),(84215045,3,[1,4,3],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,9,10,11,13,15,16,17,18,19,20,21],[0,4,6,7,8,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,512,1024,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s10_QM : List Nat := [1,16,64,128,256,4096,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_p_5 : List (List Nat) := [[1,0,5,2,7]]
set_option maxRecDepth 1000000 in
def s10_d_5 : List (List Nat) := [[w1,w2,w4,w18,w33],[w0,w16,w1,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_p_5 16 [1301894403824038658]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 1000000 in
theorem s10_n_5 : 2 = s10_d_5.length := by decide +kernel
def s10_p_6 : List (List Nat) := [[0,1,2,5,6,8,3,9,4]]
set_option maxRecDepth 1000000 in
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 2) (nx := s10_x_5) (decHints s10_p_6 44 [2671217397520663056,3472310703367417878,72851504762896]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 1000000 in
theorem s10_n_6 : 1 = s10_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 17220354236936289520
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1431633920,3,[1,2,3],false) := mkSlice (w := 16) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(1431633920,3,[1,2,3],false),(855651072,3,[0,2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,7,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,9,16,18,24,28])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s11_QM : List Nat := [1,2,4,8,256,512,65536,262144,16777216,268435456]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_p_5 : List (List Nat) := [[0,1]]
set_option maxRecDepth 1000000 in
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_p_5 4 [4352]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 1000000 in
theorem s11_n_5 : 1 = s11_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 5946356805222190
def s12_R : List Nat := [0,1,2,3,4,5]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,8,[2,3,5,0,4],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18446744069414584320,9,[0,4,2,3,1],false) := mkSlice (w := 32) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (217020518514230019,6,[0,4,3,5],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3472328296227680304,6,[3,5,0,4],false) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (16711935,6,[0,4,1,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (281470681808895,7,[0,3,5,2,1],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (93823560602965,5,[1,3,2,5],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (3689348813882916864,6,[2,0,3,4],false) := mkSlice (w := 32) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (196611,3,[0,4],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (844437815033856,3,[0,4],false) := mkSlice (w := 32) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (3145776,3,[0,4],false) := mkSlice (w := 4) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (13511005040541696,3,[0,4],false) := mkSlice (w := 36) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (18374966859414961920,6,[1,4,5,0,2],true) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SliceProp true s12_R s12_T (71777214277877760,6,[0,4,1,2],false) := mkSlice (w := 32) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SliceProp true s12_R s12_T (281470681743360,5,[0,2,3,1],false) := mkSlice (w := 32) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SliceProp true s12_R s12_T (5570645,3,[4,1,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_16 : SliceProp true s12_R s12_T (187647121162240,3,[1,3,2],true) := mkSlice (w := 33) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_17 : SliceProp true s12_R s12_T (186916976765440,3,[1,5,2],true) := mkSlice (w := 9) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_18 : SliceProp true s12_R s12_T (1157442765409226768,3,[4,3,5],false) := mkSlice (w := 4) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_19 : SliceProp true s12_R s12_T (3311419785987,3,[0,3,5],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_20 : SliceProp true s12_R s12_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_21 : SliceProp true s12_R s12_T (72340172838076673,3,[4,3,5],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_22 : SliceProp true s12_R s12_T (21845,3,[3,1,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_23 : SliceProp true s12_R s12_T (255,3,[0,1,2],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_24 : SliceProp true s12_R s12_T (3458817291183992832,3,[4,5,0],true) := mkSlice (w := 12) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_25 : SliceProp true s12_R s12_T (23925738092625920,3,[4,1,2],false) := mkSlice (w := 32) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_26 : SliceProp true s12_R s12_T (1095216660480,3,[0,1,2],false) := mkSlice (w := 32) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,8,[2,3,5,0,4],false),(18446744069414584320,9,[0,4,2,3,1],false),(217020518514230019,6,[0,4,3,5],false),(3472328296227680304,6,[3,5,0,4],false),(16711935,6,[0,4,1,2],false),(281470681808895,7,[0,3,5,2,1],false),(93823560602965,5,[1,3,2,5],false),(3689348813882916864,6,[2,0,3,4],false),(196611,3,[0,4],false),(844437815033856,3,[0,4],false),(3145776,3,[0,4],false),(13511005040541696,3,[0,4],false),(18374966859414961920,6,[1,4,5,0,2],true),(71777214277877760,6,[0,4,1,2],false),(281470681743360,5,[0,2,3,1],false),(5570645,3,[4,1,2],false),(187647121162240,3,[1,3,2],true),(186916976765440,3,[1,5,2],true),(1157442765409226768,3,[4,3,5],false),(3311419785987,3,[0,3,5],false),(5519032976645,3,[1,3,5],false),(72340172838076673,3,[4,3,5],false),(21845,3,[3,1,2],false),(255,3,[0,1,2],false),(3458817291183992832,3,[4,5,0],true),(23925738092625920,3,[4,1,2],false),(1095216660480,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_26
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,4)]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(2,0,4)]),(8,[]),(9,[]),(1,[(0,0,2)]),(10,[]),(11,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(2,0,3)]),(0,[(1,1,3)]),(12,[]),(13,[]),(1,[(1,0,3)]),(0,[(3,1,3)]),(1,[(2,0,1)]),(0,[(0,3,4)]),(14,[]),(1,[(0,0,1)]),(0,[(1,3,4)]),(1,[(1,0,1)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(1,[(3,0,1)]),(1,[(1,2,4)]),(1,[(2,2,4)]),(1,[(1,3,4)]),(1,[(1,1,4)]),(1,[(2,1,4)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(2,1,2)]),(0,[(1,1,4)]),(1,[(1,1,3)]),(0,[(3,1,4)]),(1,[(2,1,3)]),(0,[(0,1,2)]),(15,[]),(16,[]),(17,[]),(1,[(1,0,4),(2,0,4)]),(18,[]),(5,[(1,0,4)]),(19,[]),(1,[(0,0,1),(1,0,4)]),(20,[]),(3,[(1,2,3)]),(3,[(3,2,3)]),(1,[(3,0,1),(1,0,4)]),(1,[(1,0,4),(2,2,4)]),(1,[(1,0,4),(1,1,4)]),(1,[(1,0,4),(0,2,5)]),(1,[(1,0,4),(3,2,5)]),(3,[(1,0,2)]),(2,[(1,0,1)]),(21,[]),(1,[(1,0,4),(1,1,3)]),(5,[(0,1,2)]),(22,[]),(7,[(1,1,3)]),(1,[(0,0,1),(2,0,4)]),(14,[(2,0,3)]),(1,[(3,0,1),(2,0,4)]),(23,[]),(1,[(2,0,4),(1,1,3)]),(1,[(0,0,2),(1,0,2)]),(1,[(1,0,2),(3,1,2)]),(1,[(2,0,2),(3,0,2)]),(1,[(3,0,2),(1,1,2)]),(24,[]),(1,[(1,0,3),(1,1,4)]),(0,[(0,1,2),(1,1,3)]),(4,[(1,0,1)]),(13,[(1,0,1)]),(25,[]),(1,[(2,0,3),(1,1,4)]),(1,[(0,0,1),(1,0,1)]),(1,[(0,0,1),(1,2,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,1),(1,3,4)]),(1,[(0,0,1),(1,1,4)]),(1,[(2,0,1),(1,1,3)]),(0,[(1,1,4),(0,3,4)]),(1,[(0,0,1),(1,1,3)]),(0,[(0,1,2),(0,3,4)]),(1,[(1,0,1),(2,0,1)]),(1,[(1,0,1),(1,2,4)]),(1,[(1,0,1),(2,2,4)]),(1,[(1,0,1),(1,3,4)]),(1,[(1,0,1),(1,1,4)]),(1,[(1,0,1),(1,1,2)]),(1,[(1,0,1),(3,1,2)]),(0,[(0,1,2),(1,3,4)]),(1,[(2,0,1),(3,0,1)]),(1,[(2,0,1),(1,2,4)]),(1,[(2,0,1),(2,2,4)]),(1,[(2,0,1),(1,3,4)]),(1,[(2,0,1),(1,1,4)]),(1,[(2,0,1),(2,1,4)]),(1,[(2,0,1),(1,1,2)]),(1,[(2,0,1),(3,1,2)]),(0,[(1,1,4),(2,3,4)]),(0,[(3,1,4),(2,3,4)]),(1,[(2,0,1),(2,1,3)]),(0,[(0,1,2),(2,3,4)]),(1,[(3,0,1),(1,2,4)]),(1,[(3,0,1),(2,2,4)]),(1,[(3,0,1),(1,3,4)]),(0,[(0,1,2),(3,3,4)]),(1,[(1,1,4),(2,2,4)]),(1,[(1,1,4),(0,0,5)]),(1,[(1,1,4),(1,0,5)]),(1,[(1,1,4),(2,0,5)]),(1,[(1,1,4),(3,0,5)]),(1,[(1,1,3),(1,1,4)]),(1,[(1,1,4),(1,3,5)]),(1,[(1,1,4),(3,3,5)]),(0,[(0,1,2),(1,1,4)]),(1,[(2,0,3),(1,0,4)]),(1,[(0,0,1),(1,0,4),(2,2,4)]),(1,[(0,0,1),(1,0,4),(1,1,4)]),(1,[(0,0,1),(1,0,4),(1,1,3)]),(1,[(3,0,1),(1,0,4),(2,2,4)]),(1,[(1,0,4),(1,1,4),(0,0,6)]),(1,[(1,0,4),(3,3,5)]),(7,[(2,1,3)]),(6,[(2,1,3)]),(1,[(1,0,3),(1,2,3)]),(7,[(0,1,3)]),(1,[(0,0,1),(1,1,4),(2,2,4)]),(1,[(0,0,1),(1,1,4),(1,0,6)]),(1,[(0,0,1),(1,1,4),(2,0,6)]),(0,[(0,1,2),(1,1,4),(0,3,4)]),(1,[(2,0,1),(1,1,4),(2,2,4)]),(1,[(2,0,1),(1,1,4),(0,0,6)]),(1,[(2,0,1),(1,1,4),(3,0,6)]),(0,[(0,1,2),(1,1,4),(2,3,4)]),(7,[(3,1,3)]),(1,[(1,1,3),(1,4,5)]),(6,[(2,0,2)]),(26,[]),(1,[(2,1,3),(1,2,3)]),(14,[(1,1,2)]),(1,[(2,0,1),(2,1,3),(1,2,3)]),(1,[(1,1,4),(1,3,4),(3,3,5)]),(1,[(1,1,3),(1,1,4),(3,3,6)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,16,18,20,24,26,28,33,34,35,37,45,48,50,52],[0,4,6,7,14,15,17,19,21,22,23,25,27,29,30,31,32,36,38,39,40,41,42,43,44,46,47,49,51,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,256,512,1024,2048,4096,8192,65536,262144,1048576,16777216,67108864,268435456,8589934592,17179869184,34359738368,137438953472,35184372088832,281474976710656,1125899906842624,4503599627370496]
def s12_QM : List Nat := [1,16,64,128,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648,4294967296,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 158 158 1099511627775 24 40 1099511627776 (ofL [1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_p_4 : List (List Nat) := [[50]]
set_option maxRecDepth 1000000 in
def s12_d_4 : List (List Nat) := [[w161,w3,w2,w162,w20],[w163,w3,w2,w164,w20],[w3,w2,w4,w164,w165],[w11,w3,w2,w164,w20],[w55,w135,w166,w2,w162],[w55,w166,w16,w2,w162],[w55,w1,w2,w162,w167],[w168,w3,w2,w162,w18],[w166,w3,w2,w162,w165],[w145,w0,w169,w162,w20],[w145,w0,w2,w170,w20],[w0,w108,w2,w162,w165],[w0,w1,w2,w164,w171],[w0,w1,w2,w164,w172],[w163,w173,w1,w2,w162],[w163,w1,w2,w164,w42],[w43,w174,w1,w2,w162],[w43,w1,w2,w164,w79],[w0,w169,w4,w164,w20],[w0,w2,w4,w175,w20],[w0,w176,w4,w164,w20],[w0,w177,w162,w4,w20],[w41,w135,w178,w2,w162],[w41,w1,w2,w162,w179],[w41,w180,w181,w1,w2],[w41,w178,w16,w2,w162],[w41,w182,w1,w2,w162],[w41,w183,w1,w2,w162],[w184,w0,w162,w18,w20],[w0,w185,w2,w170,w18],[w0,w185,w169,w162,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_p_4 1 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 1000000 in
theorem s12_n_4 : 31 = s12_d_4.length := by decide +kernel
def s12_p_5 : List (List Nat) := [[50,10,51,49,162,20,170,26,172,180,184,158,159,161,163,164],[5,165,166,167,169,173,174,175,176,181,182,183,185,13,160,168],[171,177,178,179,187,188,8,81,151,70,75,186]]
set_option maxRecDepth 1000000 in
def s12_d_5 : List (List Nat) := [[w135,w186,w3,w2,w162,w22],[w135,w3,w2,w4,w164,w18],[w161,w3,w2,w4,w20,w187],[w163,w186,w3,w2,w162,w20],[w3,w2,w162,w4,w164,w20],[w3,w2,w4,w164,w20],[w16,w3,w2,w4,w164,w18],[w11,w1,w3,w2,w164,w18],[w1,w3,w2,w4,w164,w20],[w91,w135,w0,w2,w162,w18],[w55,w135,w166,w2,w4,w187],[w55,w135,w0,w2,w162,w22],[w135,w166,w3,w2,w162,w18],[w188,w3,w2,w162,w4,w20],[w188,w1,w2,w162,w138,w18],[w91,w0,w1,w2,w162,w189],[w190,w0,w1,w2,w162,w18],[w91,w0,w16,w2,w162,w18],[w91,w0,w1,w2,w162,w20],[w55,w166,w16,w2,w4,w187],[w55,w166,w1,w2,w162],[w55,w180,w1,w2,w162,w22],[w168,w3,w2,w4,w18,w187],[w166,w3,w2,w4,w165,w187],[w166,w16,w3,w2,w162,w18],[w1,w3,w2,w162,w167,w18],[w191,w166,w1,w2,w162,w18],[w0,w1,w185,w2,w162,w18],[w0,w1,w2,w162,w192,w193],[w56,w166,w1,w2,w162,w192],[w56,w194,w1,w2,w162,w22],[w56,w1,w2,w164,w13,w18],[w56,w1,w2,w4,w164,w20],[w195,w0,w1,w2,w162,w20],[w0,w1,w2,w164,w84,w20],[w196,w0,w1,w2,w162],[w197,w186,w0,w1,w2,w162],[w0,w1,w2,w162,w198,w18],[w0,w1,w2,w162,w199,w20],[w41,w197,w0,w1,w2,w162],[w145,w0,w1,w200,w2,w162],[w145,w135,w0,w2,w162,w20],[w135,w0,w108,w2,w162,w18],[w0,w2,w162,w201,w18,w202],[w203,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w18,w204],[w107,w205,w1,w2,w162,w18],[w0,w169,w162,w84,w18,w20],[w145,w0,w2,w162,w201,w20],[w188,w1,w2,w162,w84,w20],[w206,w0,w1,w2,w162,w20],[w0,w1,w2,w162,w207,w20],[w145,w0,w1,w2,w162,w208],[w209,w210,w0,w1,w2,w18],[w145,w210,w0,w1,w2,w162],[w145,w0,w1,w2,w162,w20],[w197,w0,w2,w162,w18,w20],[w145,w0,w16,w2,w162,w20],[w145,w211,w0,w2,w162,w20],[w212,w0,w1,w2,w18,w20],[w209,w0,w1,w169,w84,w18],[w0,w1,w169,w162,w18,w144],[w145,w0,w1,w169,w162,w18],[w145,w213,w0,w1,w162,w18],[w197,w0,w2,w162,w201,w18],[w214,w0,w1,w2,w162,w18],[w0,w1,w108,w2,w162,w189],[w0,w1,w215,w2,w162,w18],[w145,w0,w1,w216,w2,w162],[w0,w1,w217,w2,w162,w18],[w0,w16,w108,w2,w162,w18],[w218,w0,w1,w2,w162,w18],[w145,w0,w1,w2,w170,w18],[w145,w0,w1,w2,w162,w165],[w145,w0,w1,w2,w162,w155],[w145,w0,w1,w2,w162,w219],[w0,w108,w2,w4,w165,w187],[w0,w220,w221,w2,w162,w18],[w186,w1,w220,w2,w162,w33],[w186,w0,w1,w2,w162,w171],[w0,w1,w220,w2,w164,w18],[w41,w0,w1,w2,w162,w171],[w0,w1,w221,w2,w162,w192],[w0,w221,w2,w162,w192],[w0,w1,w2,w164,w192],[w0,w1,w200,w2,w162,w192],[w197,w0,w1,w2,w162,w192],[w222,w0,w1,w2,w192],[w0,w1,w185,w2,w162,w192],[w0,w221,w2,w162,w198,w18],[w223,w0,w1,w2,w164,w20],[w0,w221,w2,w162,w13,w189],[w0,w221,w2,w162,w24],[w0,w221,w169,w162,w4,w18],[w213,w0,w221,w162,w4,w18],[w0,w224,w2,w162,w225,w18],[w0,w221,w2,w4,w226,w18],[w0,w227,w221,w2,w4,w18],[w228,w0,w2,w162,w225,w18],[w229,w0,w221,w2,w162,w18],[w0,w221,w2,w162,w225,w189],[w0,w221,w176,w162,w4,w18],[w230,w0,w221,w162,w4,w18],[w0,w1,w169,w162,w231,w18],[w0,w1,w232,w233,w231,w18],[w135,w0,w2,w164,w13,w18],[w135,w186,w0,w2,w162,w79],[w135,w0,w2,w4,w164,w20],[w234,w0,w1,w2,w164,w18],[w0,w16,w2,w164,w13,w18],[w0,w1,w2,w164,w13,w20],[w235,w0,w1,w2,w164,w18],[w181,w186,w0,w1,w2,w162],[w11,w0,w1,w2,w164,w20],[w236,w173,w1,w4,w20,w187],[w237,w173,w1,w4,w20,w187],[w163,w173,w1,w2,w4,w187],[w173,w1,w2,w162,w4,w20],[w238,w173,w1,w2,w4,w20],[w163,w186,w1,w2,w162,w42],[w1,w2,w4,w164,w20,w42],[w43,w174,w1,w2,w4,w187],[w43,w186,w1,w2,w162,w79],[w43,w1,w2,w4,w164,w20],[w174,w0,w1,w2,w162,w20],[w0,w1,w2,w164,w20,w79],[w161,w0,w1,w2,w162,w20],[w163,w0,w1,w2,w164,w20],[w0,w2,w4,w164,w201,w20],[w211,w0,w2,w4,w164,w20],[w0,w16,w2,w4,w164,w20],[w0,w2,w4,w164,w239,w20],[w240,w0,w2,w4,w164,w20],[w186,w0,w169,w162,w4,w20],[w186,w0,w1,w185,w2,w162],[w186,w0,w1,w169,w162,w22],[w213,w186,w0,w1,w162,w22],[w0,w1,w169,w4,w164,w18],[w213,w0,w1,w4,w164,w18],[w0,w1,w2,w4,w164,w219],[w0,w1,w2,w4,w175,w18],[w0,w1,w2,w4,w164,w165],[w0,w1,w2,w4,w164,w155],[w0,w1,w176,w4,w164,w18],[w230,w0,w1,w4,w164,w18],[w0,w1,w177,w162,w4,w18],[w0,w241,w1,w162,w4,w18],[w234,w242,w0,w1,w2,w18],[w0,w1,w169,w162,w122,w18],[w0,w1,w243,w2,w162,w18],[w41,w244,w0,w1,w2,w162],[w41,w135,w0,w2,w162,w79],[w41,w135,w178,w2,w4,w187],[w41,w180,w1,w2,w162,w79],[w41,w178,w1,w2,w162],[w41,w181,w0,w1,w2,w162],[w41,w178,w16,w2,w4,w187],[w41,w245,w0,w2,w162,w20],[w41,w182,w1,w2,w4,w187],[w41,w89,w1,w2,w162,w79],[w163,w41,w59,w1,w2,w162],[w41,w178,w1,w2,w162,w20],[w246,w0,w1,w2,w162,w20],[w41,w247,w1,w2,w162,w20],[w41,w0,w169,w162,w4,w20],[w41,w166,w1,w2,w162,w71],[w41,w183,w1,w2,w4,w187],[w41,w98,w166,w1,w2,w162],[w41,w0,w1,w185,w2,w162],[w41,w245,w1,w2,w162,w248],[w41,w180,w245,w1,w2,w162],[w41,w245,w0,w2,w162,w201],[w41,w0,w249,w2,w162,w22],[w41,w250,w37,w0,w1,w2],[w41,w1,w2,w248,w251,w22],[w41,w0,w1,w169,w162,w22],[w41,w213,w0,w1,w162,w22],[w0,w200,w169,w162,w4,w18],[w0,w1,w169,w162,w252,w18],[w135,w178,w0,w2,w162,w18],[w135,w0,w185,w2,w162,w18],[w0,w1,w2,w162,w179,w18],[w180,w178,w1,w2,w162,w18],[w180,w181,w0,w1,w2,w18],[w56,w178,w1,w2,w162,w18],[w178,w0,w16,w2,w162,w18],[w56,w253,w1,w2,w162,w18],[w236,w67,w1,w4,w18,w187],[w67,w1,w2,w162,w4,w18],[w238,w67,w1,w2,w4,w18],[w182,w0,w1,w2,w162,w18],[w43,w178,w1,w2,w162,w18],[w0,w169,w162,w18,w20,w22],[w245,w0,w254,w162,w18,w20],[w255,w245,w0,w162,w18,w20],[w181,w245,w0,w2,w18,w20],[w181,w255,w0,w1,w18,w20],[w0,w169,w162,w18,w20,w79],[w137,w0,w256,w162,w4,w18],[w238,w137,w0,w256,w4,w18],[w0,w256,w2,w162,w257,w18],[w0,w16,w185,w2,w162,w18],[w1,w185,w2,w162,w248,w18],[w180,w1,w185,w2,w162,w18],[w0,w185,w2,w162,w201,w18],[w211,w0,w185,w2,w162,w18],[w0,w1,w2,w162,w258,w18],[w259,w0,w1,w2,w162,w18],[w166,w0,w1,w2,w260,w18],[w0,w1,w168,w2,w162,w18],[w166,w0,w1,w2,w162,w165],[w166,w0,w1,w2,w170,w18],[w261,w0,w1,w2,w162,w18],[w183,w0,w1,w2,w162,w18],[w166,w1,w2,w248,w251,w18],[w166,w1,w262,w2,w162,w18],[w166,w0,w1,w169,w162,w18],[w213,w166,w0,w1,w162,w18],[w263,w0,w1,w2,w162,w18],[w264,w0,w1,w2,w162,w18],[w265,w245,w0,w1,w2,w162],[w250,w0,w1,w169,w18,w22]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 31) (nx := s12_x_4) (decHints s12_p_5 175 [2314852545386515211,13547406308703681563,13021512063186493499,216758494181111734,6685792383642679472,1585375652513270939,8097580985472217904,13298499337408633863,3220843167224687754,15828775142794506939,7843878263183928354,1134539427193584700,9289251453733179056,2213816178156093468,1930285093915205557,12419551190650130795,17]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 1000000 in
theorem s12_n_5 : 222 = s12_d_5.length := by decide +kernel
def s12_p_6 : List (List Nat) := [[10,49,50,51,5,13,20,26,70,53,75,81,1,8,55,3],[2,7,0,148,185,213,144,239,237,264,309,158,311,315,161,169],[170,172,187,191,193,195,196,197,199,210,214,219,236,250,69,277],[280,292,317,318,320,323,332,159,162,163,167,168,171,176,178,179],[182,183,188,192,194,198,200,205,206,207,208,209,215,223,228,235],[240,241,243,84,246,248,249,253,256,263,265,274,275,286,291,293],[294,154,308,310,312,316,319,321,322,325,326,327,328,329,330,331],[333,334,337,338,346,347,348,349,350,351,352,359,364,372,160,164],[165,166,151,173,174,175,177,180,181,184,186,189,190,201,204,212],[216,217,218,220,221,222,224,226,231,232,234,238,242,244,247,140],[251,252,258,261,267,268,271,272,278,279,281,282,283,284,285,287],[288,289,290,295,296,297,306,314,324,138,335,336,339,340,342,343],[344,345,11,353,354,355,356,357,358,360,361,362,363,367,368,370],[371,373,374,375,378,379,59,120,129,57,73,202,203,211,225,227],[229,230,233,245,254,96,255,257,259,260,262,266,269,270,54,273],[276,298,299,300,301,302,303,304,305,307,313,155,341,156,157,365],[366,369,376,377]]
set_option maxRecDepth 1000000 in
def s12_d_6 : List (List Nat) := [[w135,w0,w3,w2,w162,w84,w18],[w107,w0,w3,w2,w162,w18],[w0,w1,w136,w162,w84,w18],[w137,w0,w1,w162,w84,w18],[w180,w1,w3,w2,w162,w84,w18],[w191,w0,w1,w2,w162,w84,w18],[w0,w220,w3,w2,w162,w18],[w0,w1,w3,w2,w162,w192],[w0,w136,w221,w4,w18,w187],[w137,w0,w221,w4,w18,w187],[w0,w1,w136,w231,w18,w187],[w137,w0,w1,w231,w18,w187],[w186,w1,w136,w4,w33,w187],[w186,w0,w136,w4,w20,w187],[w173,w0,w1,w2,w4,w187],[w135,w186,w3,w2,w4,w22,w187],[w135,w186,w3,w2,w162,w4,w18],[w186,w136,w3,w4,w20,w187],[w137,w186,w3,w4,w20,w187],[w163,w186,w3,w2,w4,w20,w187],[w186,w3,w2,w162,w4,w20],[w186,w1,w136,w4,w42,w187],[w173,w1,w3,w2,w4,w187],[w186,w1,w3,w2,w162,w22],[w1,w3,w2,w162,w4,w164,w18],[w1,w3,w2,w4,w164,w18],[w186,w1,w3,w2,w162,w4,w189],[w41,w0,w136,w4,w20,w187],[w0,w200,w136,w4,w18,w187],[w135,w266,w3,w2,w162,w4,w18],[w1,w3,w2,w162,w4,w267,w18],[w135,w0,w3,w2,w162,w138,w18],[w135,w0,w2,w162,w138,w18],[w91,w135,w0,w2,w4,w18,w187],[w135,w0,w2,w4,w18,w92,w187],[w135,w0,w2,w162,w4,w18,w42],[w238,w135,w0,w2,w4,w18,w42],[w55,w135,w0,w2,w4,w22,w187],[w55,w135,w0,w2,w162,w4,w18],[w238,w55,w135,w0,w2,w4,w18],[w135,w166,w3,w2,w4,w18,w187],[w135,w0,w3,w2,w162,w18,w22],[w137,w89,w3,w4,w18,w20,w187],[w89,w3,w2,w162,w4,w18,w20],[w0,w136,w268,w4,w20,w187],[w55,w0,w136,w4,w20,w187],[w0,w136,w162,w4,w18,w20],[w238,w0,w136,w4,w18,w20],[w137,w0,w221,w4,w18,w20,w187],[w163,w0,w3,w2,w162,w18,w20],[w180,w3,w2,w162,w4,w18,w20],[w191,w0,w2,w162,w4,w18,w20],[w0,w3,w2,w162,w4,w20,w189],[w0,w1,w136,w162,w138,w18],[w269,w0,w1,w4,w18,w187],[w0,w1,w270,w4,w18,w187],[w0,w1,w136,w162,w18,w22],[w0,w38,w136,w4,w18,w187],[w137,w0,w1,w162,w138,w18],[w137,w0,w1,w162,w18,w22],[w271,w0,w1,w2,w18,w187],[w180,w1,w3,w2,w162,w138,w18],[w191,w0,w1,w2,w162,w138,w18],[w180,w0,w1,w2,w162,w138,w18],[w0,w1,w2,w162,w138,w18,w189],[w91,w0,w1,w2,w162,w18],[w91,w0,w16,w2,w4,w18,w187],[w91,w0,w1,w2,w4,w20,w187],[w0,w16,w2,w4,w18,w92,w187],[w0,w1,w3,w2,w162,w272],[w273,w0,w1,w2,w4,w187],[w180,w1,w2,w162,w4,w18,w42],[w274,w0,w1,w2,w162,w4,w18],[w55,w166,w1,w2,w4,w187],[w55,w0,w1,w2,w162,w22,w187],[w55,w0,w1,w2,w162,w22],[w55,w0,w1,w2,w4,w189,w187],[w275,w0,w1,w2,w162,w4,w18],[w55,w180,w1,w2,w162,w4,w18],[w55,w0,w1,w2,w162,w4,w189],[w166,w16,w3,w2,w4,w18,w187],[w166,w1,w3,w2,w162,w18],[w0,w1,w185,w2,w4,w18,w187],[w276,w0,w1,w2,w162,w18],[w180,w1,w3,w2,w162,w18,w22],[w191,w0,w1,w2,w162,w18,w22],[w277,w1,w3,w2,w162,w18],[w0,w1,w278,w2,w162,w18],[w0,w1,w2,w162,w4,w18,w279],[w188,w1,w3,w2,w162,w4,w18],[w280,w0,w1,w2,w162,w18],[w281,w0,w1,w2,w162,w18],[w0,w1,w2,w4,w192,w193,w187],[w56,w166,w1,w2,w4,w192,w187],[w56,w0,w1,w2,w162,w192],[w56,w194,w1,w2,w4,w22,w187],[w56,w186,w1,w2,w162,w22],[w56,w1,w2,w4,w164,w18],[w0,w1,w282,w2,w162,w18],[w56,w166,w1,w2,w162,w18,w22],[w56,w166,w1,w2,w4,w18,w283],[w284,w56,w166,w1,w2,w4,w18],[w56,w166,w1,w2,w162,w4,w18],[w56,w166,w1,w2,w162,w18],[w238,w56,w166,w1,w2,w4,w18],[w285,w0,w1,w2,w162,w18],[w56,w277,w1,w2,w162,w18],[w105,w0,w1,w162,w4,w18],[w238,w105,w0,w1,w4,w18],[w0,w1,w2,w286,w84,w18],[w287,w0,w1,w2,w162,w18],[w0,w1,w2,w286,w18,w22],[w288,w0,w1,w2,w162,w22],[w0,w141,w2,w162,w84,w18],[w0,w141,w2,w162,w18,w22],[w0,w1,w2,w289,w162,w18],[w0,w1,w2,w162,w290,w22],[w291,w0,w1,w292,w2,w18,w187],[w0,w1,w221,w2,w162,w84,w18],[w0,w1,w221,w2,w4,w293,w18],[w0,w221,w2,w162,w84,w18],[w0,w221,w2,w4,w293,w18],[w0,w1,w294,w162,w84,w18],[w295,w0,w1,w162,w84,w18],[w195,w0,w1,w2,w4,w20,w187],[w195,w0,w1,w2,w22,w187],[w195,w0,w1,w2,w162,w18],[w186,w0,w1,w2,w162,w84,w20],[w186,w0,w1,w2,w4,w293,w20],[w186,w0,w1,w2,w293,w22],[w0,w1,w2,w164,w84,w18],[w186,w0,w1,w2,w162,w144],[w196,w0,w1,w2,w4,w187],[w197,w186,w0,w1,w2,w4,w187],[w107,w0,w1,w2,w162,w18,w33],[w145,w0,w1,w2,w162,w33],[w0,w1,w2,w4,w198,w18,w187],[w0,w1,w2,w4,w199,w20,w187],[w0,w1,w2,w199,w22,w187],[w0,w1,w2,w162,w199,w18],[w41,w0,w1,w2,w162,w84,w20],[w41,w0,w1,w2,w4,w293,w20],[w41,w0,w1,w2,w293,w22],[w41,w0,w1,w2,w162,w144],[w41,w197,w0,w1,w2,w4,w187],[w0,w1,w200,w2,w162,w84,w18],[w145,w0,w1,w200,w2,w4,w187],[w0,w1,w200,w2,w4,w293,w18],[w107,w266,w0,w1,w2,w162,w18],[w296,w0,w1,w2,w84,w18,w187],[w145,w266,w0,w1,w2,w162],[w145,w0,w1,w2,w29,w162,w18],[w135,w0,w2,w162,w84,w18,w20],[w145,w135,w0,w2,w4,w20,w187],[w145,w135,w0,w1,w2,w162,w18],[w135,w0,w108,w2,w4,w18,w187],[w0,w1,w2,w162,w18,w202,w187],[w0,w1,w2,w162,w18,w202],[w297,w0,w1,w2,w162,w18],[w298,w0,w1,w2,w162,w18],[w107,w0,w2,w162,w201,w18],[w107,w0,w1,w2,w162,w18,w189],[w299,w107,w0,w1,w2,w162,w18],[w0,w1,w2,w293,w18,w20,w22],[w0,w1,w2,w84,w18,w20,w283],[w145,w0,w1,w2,w162,w4,w20],[w0,w2,w162,w84,w201,w18,w20],[w209,w0,w1,w2,w84,w18,w20],[w0,w1,w2,w162,w84,w20,w189],[w299,w0,w1,w2,w162,w84,w20],[w0,w1,w2,w162,w84,w18,w208],[w210,w0,w1,w2,w162,w84,w18],[w0,w1,w2,w162,w300,w84,w20],[w0,w1,w2,w162,w18,w20,w144],[w145,w0,w1,w2,w162,w84,w20],[w145,w0,w1,w2,w162,w18,w20],[w145,w0,w1,w2,w162,w20],[w0,w1,w2,w162,w18,w20,w301],[w297,w0,w1,w2,w162,w18,w20],[w145,w0,w1,w2,w4,w20,w187],[w0,w1,w2,w4,w300,w293,w20],[w197,w0,w2,w4,w18,w20,w187],[w145,w0,w1,w2,w4,w293,w20],[w302,w145,w0,w1,w2,w4,w20],[w145,w0,w16,w2,w4,w20,w187],[w145,w0,w1,w2,w162,w20,w187],[w238,w145,w0,w1,w2,w4,w20],[w145,w303,w0,w1,w2,w20,w187],[w0,w1,w304,w162,w84,w18],[w0,w305,w1,w162,w84,w18],[w0,w306,w1,w2,w162,w18],[w145,w26,w0,w1,w2,w162],[w0,w307,w2,w162,w84,w18],[w0,w1,w2,w162,w84,w18,w308],[w309,w0,w1,w2,w162,w18],[w310,w1,w2,w162,w84,w18],[w311,w1,w2,w162,w84,w18],[w145,w0,w1,w2,w162,w18,w71],[w0,w1,w2,w312,w18,w22,w187],[w40,w209,w0,w1,w2,w84,w18],[w40,w0,w1,w2,w162,w18,w144],[w40,w145,w0,w1,w2,w162,w18],[w0,w46,w2,w162,w84,w18],[w0,w1,w313,w2,w162,w18],[w0,w1,w262,w2,w162,w84,w18],[w0,w1,w169,w162,w84,w18],[w213,w0,w1,w162,w84,w18],[w209,w0,w1,w2,w84,w201,w18],[w0,w1,w2,w162,w201,w18,w144],[w145,w0,w1,w2,w162,w201,w18],[w145,w0,w1,w2,w162,w251,w18],[w209,w314,w0,w1,w2,w84,w18],[w314,w0,w1,w2,w162,w18,w144],[w145,w314,w0,w1,w2,w162,w18],[w0,w1,w315,w2,w162,w84,w18],[w0,w1,w2,w162,w84,w18,w316],[w209,w0,w1,w2,w84,w18,w189],[w209,w0,w1,w315,w2,w84,w18],[w209,w0,w1,w317,w2,w84,w18],[w209,w0,w1,w2,w84,w18,w316],[w188,w1,w2,w162,w84,w18],[w205,w1,w2,w162,w84,w18],[w145,w0,w1,w2,w162,w189],[w206,w0,w1,w2,w162,w18],[w0,w1,w216,w2,w162,w84,w18],[w0,w1,w2,w162,w207,w18],[w145,w299,w0,w1,w2,w162],[w0,w1,w2,w162,w84,w318,w18],[w145,w0,w1,w2,w162,w18],[w166,w0,w1,w2,w162,w18],[w197,w0,w1,w2,w162,w18],[w222,w0,w1,w2,w162,w18],[w0,w1,w108,w2,w162,w18],[w145,w0,w16,w1,w2,w162,w18],[w145,w160,w0,w1,w2,w162,w18],[w145,w211,w0,w1,w2,w162,w18],[w98,w145,w0,w1,w2,w162,w18],[w0,w1,w2,w4,w293,w318,w18],[w197,w0,w1,w2,w162,w18,w187],[w0,w16,w108,w2,w4,w18,w187],[w145,w0,w1,w2,w4,w165,w187],[w145,w0,w1,w2,w4,w155,w187],[w0,w146,w2,w162,w4,w18,w20],[w238,w0,w146,w2,w4,w18,w20],[w0,w1,w2,w162,w4,w18,w109],[w238,w0,w1,w2,w4,w18,w109],[w0,w1,w2,w4,w18,w319,w187],[w0,w1,w2,w162,w4,w57,w18],[w238,w0,w1,w2,w4,w57,w18],[w0,w220,w221,w2,w4,w18,w187],[w0,w1,w220,w2,w231,w18,w187],[w186,w1,w220,w2,w4,w33,w187],[w186,w0,w1,w2,w4,w171,w187],[w186,w0,w1,w220,w2,w162,w18],[w0,w1,w220,w2,w162,w18,w33],[w41,w0,w1,w2,w4,w171,w187],[w41,w0,w1,w220,w2,w162,w18],[w266,w0,w1,w220,w2,w162,w18],[w0,w1,w2,w162,w18,w171],[w0,w1,w221,w2,w4,w192,w187],[w0,w221,w2,w4,w192,w187],[w0,w1,w2,w231,w192,w187],[w186,w0,w1,w2,w162,w192],[w0,w1,w2,w162,w192,w33],[w41,w0,w1,w2,w162,w192],[w0,w1,w200,w2,w4,w192,w187],[w266,w0,w1,w2,w162,w192],[w0,w1,w2,w162,w18,w192,w20],[w0,w1,w2,w162,w192,w20],[w26,w0,w1,w2,w162,w192],[w0,w1,w2,w162,w18,w192,w171],[w320,w0,w1,w2,w162,w18],[w197,w0,w1,w2,w4,w192,w187],[w0,w1,w2,w162,w192,w144],[w0,w1,w185,w2,w4,w192,w187],[w166,w0,w1,w2,w162,w192],[w0,w1,w2,w162,w192,w171],[w320,w0,w1,w2,w162,w192],[w223,w0,w1,w221,w2,w162,w18],[w0,w221,w2,w4,w198,w18,w187],[w223,w0,w221,w2,w162,w18],[w223,w186,w1,w2,w162,w33],[w223,w186,w0,w1,w2,w162,w20],[w223,w0,w1,w2,w164,w18],[w41,w0,w321,w1,w2,w4,w187],[w41,w223,w0,w1,w2,w162,w20],[w223,w0,w1,w200,w2,w162,w18],[w0,w1,w2,w162,w18,w20,w171],[w322,w0,w1,w2,w162,w18],[w0,w221,w2,w29,w162,w4,w18],[w238,w0,w221,w2,w29,w4,w18],[w135,w0,w221,w2,w162,w4,w18],[w238,w135,w0,w221,w2,w4,w18],[w0,w221,w323,w4,w18,w187],[w9,w0,w221,w4,w18,w187],[w0,w221,w2,w162,w13,w18,w187],[w0,w221,w2,w162,w13,w18],[w0,w221,w2,w4,w324,w18],[w0,w221,w2,w4,w24,w187],[w11,w0,w221,w2,w162,w18],[w0,w1,w221,w2,w162,w225,w18],[w0,w1,w221,w2,w4,w325,w18],[w326,w0,w1,w221,w2,w162,w18],[w0,w221,w2,w4,w201,w18,w187],[w0,w1,w2,w4,w239,w18,w187],[w0,w1,w221,w2,w4,w189,w187],[w0,w221,w2,w162,w4,w201,w18],[w0,w1,w2,w162,w4,w239,w18],[w327,w0,w1,w2,w162,w4,w18],[w0,w1,w221,w2,w162,w4,w189],[w0,w221,w2,w328,w18,w187],[w329,w0,w221,w2,w18,w187],[w330,w0,w221,w2,w4,w18],[w0,w224,w2,w4,w225,w18,w187],[w0,w224,w221,w2,w162,w4,w18],[w238,w0,w224,w221,w2,w4,w18],[w0,w221,w2,w331,w162,w4,w18],[w238,w0,w221,w2,w331,w4,w18],[w332,w0,w221,w2,w162,w4,w18],[w238,w332,w0,w221,w2,w4,w18],[w228,w0,w2,w4,w225,w18,w187],[w228,w0,w221,w2,w162,w4,w18],[w238,w228,w0,w221,w2,w4,w18],[w0,w221,w333,w4,w18,w187],[w334,w0,w221,w4,w18,w187],[w0,w221,w2,w162,w225,w18,w187],[w0,w221,w2,w162,w225,w18],[w0,w221,w2,w4,w325,w18],[w0,w221,w2,w4,w335,w18],[w326,w0,w221,w2,w162,w18],[w0,w221,w2,w4,w336,w187],[w0,w221,w2,w4,w337,w18],[w0,w221,w2,w4,w338,w18],[w0,w339,w2,w4,w18,w187],[w0,w340,w2,w4,w18,w187],[w0,w221,w2,w4,w239,w18,w187],[w0,w221,w2,w4,w189,w187],[w0,w221,w2,w162,w4,w239,w18],[w327,w0,w221,w2,w162,w4,w18],[w0,w221,w2,w162,w4,w251,w18],[w314,w0,w221,w2,w162,w4,w18],[w0,w221,w2,w162,w4,w189],[w341,w0,w1,w2,w162,w18],[w0,w342,w2,w231,w18,w187],[w0,w343,w2,w231,w18,w187],[w0,w1,w2,w231,w201,w18,w187],[w0,w1,w2,w162,w231,w201,w18],[w314,w0,w1,w2,w162,w231,w18],[w0,w1,w2,w231,w62,w187],[w1,w150,w2,w231,w18,w187],[w344,w0,w1,w2,w18,w187],[w0,w1,w2,w231,w165,w187],[w345,w0,w1,w2,w231,w18],[w341,w0,w1,w2,w233,w18],[w1,w346,w2,w231,w18,w187],[w0,w1,w2,w231,w347,w187],[w0,w348,w2,w231,w18,w187],[w0,w349,w2,w231,w18,w187],[w0,w1,w2,w231,w350,w18,w187],[w0,w1,w2,w233,w231,w350,w18],[w351,w0,w1,w2,w233,w231,w18],[w352,w0,w1,w2,w162,w4],[w238,w352,w0,w1,w2,w4],[w186,w0,w1,w2,w29,w162,w22],[w0,w1,w2,w29,w4,w164,w18],[w135,w186,w0,w2,w162,w13,w18],[w135,w186,w0,w2,w4,w79,w187],[w135,w186,w0,w2,w162,w4,w20],[w135,w186,w0,w1,w2,w162,w22],[w135,w0,w1,w2,w4,w164,w18],[w0,w1,w353,w4,w18,w187],[w0,w354,w1,w4,w18,w187],[w0,w1,w2,w162,w164,w13,w18],[w0,w1,w2,w164,w13,w18],[w186,w0,w1,w2,w162,w13,w189],[w186,w0,w1,w2,w162,w79],[w186,w0,w1,w2,w162,w79,w187],[w0,w1,w2,w4,w355,w18],[w0,w356,w1,w2,w162,w18],[w186,w0,w1,w2,w162,w24],[w11,w0,w1,w2,w164,w18],[w173,w0,w1,w2,w4,w20,w187],[w173,w1,w2,w4,w20,w42,w187],[w173,w1,w2,w4,w20,w187],[w236,w186,w1,w4,w20,w42,w187],[w163,w186,w1,w2,w4,w42,w187],[w186,w1,w2,w162,w4,w20,w42],[w43,w186,w1,w2,w4,w79,w187],[w43,w186,w1,w2,w162,w4,w20],[w174,w0,w1,w2,w4,w20,w187],[w186,w0,w1,w2,w162,w20,w79],[w186,w0,w1,w2,w4,w20,w357],[w161,w0,w1,w2,w4,w20,w187],[w163,w186,w0,w1,w2,w162,w20],[w186,w358,w1,w2,w4,w187],[w0,w1,w2,w162,w4,w164,w20],[w0,w1,w2,w4,w164,w20],[w186,w0,w2,w162,w4,w201,w20],[w186,w0,w1,w2,w162,w4,w208],[w210,w186,w0,w1,w2,w162,w4],[w194,w0,w1,w2,w162,w22],[w186,w0,w1,w185,w2,w4,w187],[w166,w186,w0,w1,w2,w162],[w245,w186,w0,w1,w2,w162],[w186,w0,w1,w2,w162,w201,w22],[w186,w0,w1,w2,w162,w251,w22],[w314,w186,w0,w1,w2,w162,w22],[w0,w1,w2,w4,w164,w201,w18],[w211,w0,w1,w2,w4,w164,w18],[w0,w1,w2,w4,w164,w251,w18],[w314,w0,w1,w2,w4,w164,w18],[w0,w16,w1,w2,w4,w164,w18],[w160,w0,w1,w2,w4,w164,w18],[w0,w1,w2,w4,w164,w239,w18],[w240,w0,w1,w2,w4,w164,w18],[w0,w1,w2,w4,w164,w359,w18],[w360,w0,w1,w2,w4,w164,w18],[w186,w0,w1,w169,w162,w4,w18],[w213,w186,w0,w1,w162,w4,w18],[w135,w0,w2,w162,w13,w18,w33],[w180,w1,w2,w162,w13,w18,w33],[w242,w0,w1,w2,w162,w13,w18],[w0,w1,w2,w162,w18,w24,w33],[w0,w1,w2,w162,w18,w361],[w166,w1,w2,w162,w18,w33],[w245,w0,w1,w2,w162,w18,w33],[w277,w1,w2,w162,w18,w33],[w197,w0,w1,w2,w162,w18,w33],[w0,w1,w362,w2,w162,w18,w33],[w1,w2,w4,w248,w251,w18,w33],[w0,w1,w169,w162,w4,w18,w33],[w213,w0,w1,w162,w4,w18,w33],[w0,w1,w363,w2,w162,w4,w18],[w41,w0,w364,w4,w20,w187],[w135,w0,w106,w2,w162,w4,w18],[w238,w135,w0,w106,w2,w4,w18],[w0,w1,w106,w2,w4,w189,w187],[w180,w1,w106,w2,w162,w4,w18],[w365,w0,w1,w2,w162,w4,w18],[w0,w1,w106,w2,w162,w4,w189],[w41,w0,w1,w2,w162,w122,w20],[w41,w0,w1,w2,w4,w366,w20],[w41,w0,w1,w2,w366,w22],[w367,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w122,w18,w20],[w0,w1,w2,w122,w18,w368,w187],[w40,w0,w1,w2,w162,w122,w18],[w0,w1,w2,w162,w122,w201,w18],[w314,w0,w1,w2,w162,w122,w18],[w369,w0,w1,w2,w162,w18],[w41,w0,w1,w2,w162,w370,w18],[w41,w0,w1,w2,w371,w162,w20],[w41,w0,w1,w200,w2,w162,w4],[w238,w41,w0,w1,w200,w2,w4],[w41,w244,w0,w1,w2,w4,w187],[w41,w0,w1,w2,w162,w252],[w41,w0,w1,w2,w29,w162,w22],[w41,w135,w0,w2,w162,w13,w18],[w41,w135,w0,w2,w4,w79,w187],[w41,w15,w135,w0,w2,w4,w187],[w41,w135,w0,w2,w162,w4,w20],[w41,w135,w0,w1,w2,w162,w22],[w372,w0,w1,w2,w162,w13,w18],[w41,w180,w1,w2,w162,w13,w18],[w41,w0,w1,w2,w162,w13,w189],[w41,w0,w1,w2,w162,w79],[w41,w178,w1,w2,w4,w187],[w41,w0,w1,w2,w162,w79,w187],[w373,w0,w1,w2,w162,w18],[w41,w0,w1,w2,w162,w18,w24],[w41,w0,w1,w2,w162,w24],[w41,w245,w0,w2,w4,w20,w187],[w41,w0,w1,w2,w162,w20,w22],[w41,w0,w1,w2,w4,w20,w283],[w41,w14,w0,w1,w2,w162,w20],[w41,w89,w1,w2,w4,w79,w187],[w41,w89,w1,w2,w162,w4,w20],[w41,w173,w1,w2,w4,w20,w187],[w163,w41,w59,w1,w2,w4,w187],[w41,w59,w1,w2,w162,w4,w20],[w41,w178,w1,w2,w4,w20,w187],[w41,w0,w1,w2,w162,w20,w79],[w41,w0,w1,w2,w4,w20,w357],[w246,w0,w1,w2,w4,w20,w187],[w41,w247,w1,w2,w4,w20,w187],[w163,w41,w0,w1,w2,w162,w20],[w41,w0,w1,w2,w4,w374,w20],[w0,w1,w2,w162,w4,w375,w20],[w372,w0,w1,w2,w162,w4,w20],[w41,w1,w2,w162,w4,w248,w20],[w41,w180,w1,w2,w162,w4,w20],[w41,w0,w2,w162,w4,w201,w20],[w41,w0,w1,w2,w162,w4,w208],[w41,w210,w0,w1,w2,w162,w4],[w41,w0,w1,w2,w162,w25],[w41,w166,w1,w2,w4,w71,w187],[w41,w0,w1,w2,w162,w71,w22],[w41,w40,w0,w1,w2,w162,w22],[w41,w98,w166,w1,w2,w4,w187],[w41,w166,w1,w2,w162,w18],[w41,w245,w0,w1,w2,w162,w18],[w41,w376,w1,w2,w162,w22],[w41,w0,w1,w185,w2,w4,w187],[w41,w166,w0,w1,w2,w162],[w41,w166,w1,w2,w162,w22],[w41,w245,w0,w1,w2,w162,w22],[w41,w245,w0,w1,w2,w4,w283],[w284,w41,w245,w0,w1,w2,w4],[w41,w245,w0,w1,w2,w162,w4],[w41,w245,w0,w1,w2,w162,w187],[w41,w245,w0,w1,w2,w162],[w238,w41,w245,w0,w1,w2,w4],[w41,w303,w245,w0,w1,w2,w187],[w41,w0,w1,w30,w2,w162,w22],[w41,w0,w249,w2,w4,w22,w187],[w41,w37,w0,w1,w2,w162,w22],[w41,w1,w2,w162,w248,w22],[w41,w180,w1,w2,w162,w22],[w41,w0,w1,w2,w162,w201,w22],[w41,w0,w1,w2,w162,w251,w22],[w41,w314,w0,w1,w2,w162,w22],[w41,w250,w0,w1,w2,w162,w22],[w41,w250,w0,w1,w2,w22],[w41,w277,w1,w2,w162,w18],[w41,w0,w1,w38,w2,w162,w4],[w238,w41,w0,w1,w38,w2,w4],[w0,w1,w2,w4,w375,w251,w18],[w0,w1,w377,w2,w162,w4,w18],[w41,w1,w2,w4,w248,w251,w18],[w41,w1,w2,w4,w248,w189],[w41,w0,w1,w169,w162,w4,w18],[w41,w213,w0,w1,w162,w4,w18],[w41,w0,w1,w216,w2,w162,w4],[w0,w1,w200,w2,w4,w378,w187],[w135,w0,w200,w2,w162,w4,w18],[w238,w135,w0,w200,w2,w4,w18],[w0,w1,w200,w2,w162,w379,w18],[w0,w1,w200,w2,w4,w380,w18],[w381,w0,w1,w200,w2,w162,w18],[w0,w200,w2,w4,w201,w18,w187],[w0,w1,w2,w4,w382,w18,w187],[w0,w200,w2,w162,w4,w201,w18],[w0,w1,w2,w162,w4,w382,w18],[w383,w0,w1,w2,w162,w4,w18],[w244,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w252,w201,w18],[w314,w0,w1,w2,w162,w252,w18],[w135,w266,w0,w2,w162,w13,w18],[w0,w1,w2,w162,w267,w13,w18],[w384,w0,w1,w2,w162,w18],[w266,w0,w1,w169,w162,w4,w18],[w213,w266,w0,w1,w162,w4,w18],[w166,w0,w1,w2,w29,w162,w18],[w135,w0,w2,w162,w18,w79],[w135,w178,w0,w2,w4,w18,w187],[w135,w59,w0,w2,w162,w4,w18],[w238,w135,w59,w0,w2,w4,w18],[w135,w0,w2,w162,w18,w20,w22],[w135,w0,w2,w162,w18,w20,w79],[w135,w0,w358,w2,w4,w18,w187],[w135,w0,w185,w2,w4,w18,w187],[w135,w166,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w18,w126],[w0,w1,w2,w162,w126],[w0,w1,w2,w162,w13,w18,w385],[w180,w0,w1,w2,w162,w18,w79],[w188,w0,w1,w2,w162,w13,w18],[w178,w0,w1,w2,w162,w18],[w0,w386,w1,w2,w162,w18],[w56,w178,w1,w2,w4,w18,w187],[w178,w0,w16,w2,w4,w18,w187],[w246,w0,w1,w2,w162,w18],[w56,w253,w1,w2,w4,w18,w187],[w253,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w387,w18,w20],[w67,w1,w2,w4,w18,w42,w187],[w67,w1,w2,w4,w18,w187],[w236,w89,w1,w4,w18,w42,w187],[w89,w1,w2,w162,w4,w18,w42],[w238,w89,w1,w2,w4,w18,w42],[w182,w0,w1,w2,w4,w18,w187],[w89,w0,w1,w2,w162,w18,w79],[w388,w0,w1,w2,w4,w18,w187],[w163,w54,w0,w1,w2,w18,w187],[w163,w0,w1,w2,w162,w18,w42],[w238,w54,w0,w1,w2,w18,w20],[w0,w1,w2,w162,w389,w18,w20],[w43,w59,w1,w2,w162,w4,w18],[w238,w43,w59,w1,w2,w4,w18],[w43,w178,w1,w2,w4,w18,w187],[w43,w0,w1,w2,w162,w18,w79],[w0,w1,w2,w162,w58,w18,w20],[w163,w59,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w4,w390,w18],[w166,w0,w1,w2,w162,w18,w20],[w245,w0,w2,w162,w18,w20],[w0,w2,w162,w201,w18,w20,w22],[w210,w0,w1,w2,w162,w18,w22],[w0,w277,w1,w2,w162,w18,w20],[w0,w391,w2,w162,w18,w20],[w392,w0,w1,w2,w18,w79,w187],[w392,w0,w1,w2,w18,w187],[w178,w0,w1,w2,w162,w18,w20],[w245,w0,w254,w4,w18,w20,w187],[w255,w245,w0,w4,w18,w20,w187],[w245,w0,w2,w162,w18,w20,w79],[w0,w1,w254,w162,w18,w20,w79],[w255,w0,w1,w162,w18,w20,w79],[w0,w2,w162,w201,w18,w20,w79],[w0,w1,w2,w162,w20,w189,w79],[w299,w0,w1,w2,w162,w20,w79],[w210,w0,w1,w2,w162,w18,w79],[w181,w0,w1,w2,w18,w20,w79],[w0,w247,w1,w2,w162,w18,w20],[w0,w358,w16,w2,w4,w18,w187],[w0,w1,w2,w4,w248,w20,w189],[w265,w0,w1,w2,w162,w4,w20],[w0,w262,w2,w162,w4,w18,w20],[w0,w1,w2,w162,w4,w18,w393],[w0,w1,w2,w162,w4,w394,w18],[w0,w169,w162,w4,w18,w20],[w210,w0,w2,w4,w201,w18,w20],[w210,w0,w1,w2,w4,w18,w189],[w188,w0,w1,w2,w162,w4,w20],[w210,w0,w1,w2,w4,w20,w189],[w395,w0,w1,w2,w162,w4,w20],[w210,w0,w1,w2,w4,w18,w208],[w396,w0,w1,w2,w162,w18],[w0,w1,w2,w4,w397,w18],[w398,w0,w1,w2,w4,w18],[w166,w0,w1,w2,w162,w18,w71],[w137,w0,w256,w4,w18,w187],[w0,w256,w2,w4,w257,w18,w187],[w0,w256,w2,w162,w4,w18],[w238,w0,w256,w2,w4,w18],[w40,w166,w0,w1,w2,w162,w18],[w0,w1,w185,w2,w162,w18,w22],[w0,w1,w185,w2,w4,w18,w283],[w284,w0,w1,w185,w2,w4,w18],[w166,w0,w1,w185,w2,w162,w18],[w0,w16,w185,w2,w4,w18,w187],[w0,w1,w185,w2,w162,w4,w18],[w0,w1,w185,w2,w162,w18,w187],[w0,w1,w185,w2,w162,w18],[w238,w0,w1,w185,w2,w4,w18],[w303,w0,w1,w185,w2,w18,w187],[w166,w399,w0,w1,w2,w162,w18],[w166,w0,w1,w2,w400,w162,w18],[w166,w401,w0,w1,w2,w162,w18],[w0,w1,w168,w2,w4,w18,w187],[w166,w0,w1,w2,w4,w165,w187],[w166,w0,w16,w1,w2,w162,w18],[w261,w0,w1,w2,w4,w18,w187],[w160,w166,w0,w1,w2,w162,w18],[w183,w0,w1,w2,w4,w18,w187],[w98,w166,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w167,w18],[w166,w1,w2,w162,w248,w18],[w180,w166,w1,w2,w162,w18],[w166,w0,w1,w2,w162,w201,w18],[w211,w166,w0,w1,w2,w162,w18],[w166,w0,w1,w2,w162,w251,w18],[w314,w166,w0,w1,w2,w162,w18],[w0,w402,w1,w2,w162,w18],[w245,w0,w1,w2,w162,w248,w18],[w180,w245,w0,w1,w2,w162,w18],[w245,w0,w2,w162,w201,w18],[w0,w249,w2,w162,w18,w22],[w250,w37,w0,w1,w2,w18],[w0,w1,w2,w248,w251,w18,w22],[w265,w0,w1,w2,w162,w22],[w0,w1,w262,w2,w162,w18,w22],[w0,w1,w169,w162,w18,w22],[w213,w0,w1,w162,w18,w22],[w250,w0,w1,w2,w201,w18,w22],[w314,w250,w0,w1,w2,w18,w22],[w0,w1,w403,w2,w162,w18,w22],[w404,w0,w1,w2,w162,w18],[w0,w1,w262,w2,w162,w138,w18],[w405,w0,w1,w2,w162,w4,w18],[w0,w1,w406,w2,w162,w4,w18],[w0,w1,w407,w2,w162,w4,w18],[w0,w1,w216,w2,w162,w18,w79]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 222) (nx := s12_x_5) (decHints s12_p_6 3690 [2369268337764335877,2585101379674575118,76034411866416398,2162365685487966980,144132927599488517,10633810434748384558,2547730221622858281,11395119860235313810,16479201220887128377,10633617268027366944,2789611505713882002,16479248062536754073,3644136853373402656,11036434982830285714,4346905077667721954,17502094111192010979,1051557786177123273,2480113622926399794,1721258116396968811,3301668713651030961,15232569560345628433,12835508668395036222,4118878967551079604,4261446877374987042,12705464145321047331,67753054868328624,13839415605822434124,2491108567996435541,12889921925544102731,4118878967551079604,16154473299445947906,3531892616146584102,16150539392031723312,17820477782558114336,3683383954212250345,6582892792616190754,16505170525975565280,4616946090884866865,5721910354425614363,11885604600325152777,13425031650713145341,4541318046949623,3594505838603349506,3463185593739731970,2469999073644654834,14461919536431035204,1098908419821308724,13041667488938669124,17474215460275889423,3526849456163150928,2370062675182936731,17828133476062323362,16149909423463138020,9008358931841105,12805634861516611589,1612536212432642049,301179326688458417,8940736045154365760,1661667815642828544,17402211461670615985,9683162614270583045,9661985330746208536,1045253196439664744,9529863170947145796,7027126161331265025,1288048186267147782,5918933944437180545,16249284667529757198,1253783004947306624,4759744198813697509,2842091190162096420,81066090391768657,16223164404568507532,9292334585319659107,2842091795508109964,1236254668000989713,2453918711887855122,1855784410217060623,2453923453169372961,4688835136136593688,16433097871871099156,1300999612032662544,13987267989179862551,13984240592064933996,8866422532171952425,2457752586863448028,6980775543702686481,12745504996662636726,12610365933921975824,12776150371311943953,13904348251755507984,17649872888168455439,3094361547359785217,7088690741411230815,17429606692883992097,6911937280820108305,8890301455066857412,5414095013048777643,16501377238727520891,4764810605383126560,1020080850871574820,23926356570546859,28743451328711445,16289049542569906453,6071100848795116048,4470965151662695998,17343563240439863135,796475159517458581,10806492656878821878,1613433671695815404,1264965135754166290,2897488094863434776,9430931305465323809,16229549250069010668,2615570034089464193,16222553414164414961,1013947701909439984,8586594692599845222,6981162267339460162,14740547804118249654,17829961759241210635,828963741610680138,3102753579706935307,3598695742164021038,17375203117101395730,2406434199944897253,6859532810233522865,7214325009472681919,12848802083429645126,15150231213920240125,12691192892952272305,462953429084539324,16240526804297581134,1594082888659506240,8003248386093420033,15785435419733410065,5787266396604344178,5764924242850513956,1354214463275865093,382808656709841399,16151034311868498564,305684033092850192,5787127798057665540,63615810114961888,16149945707290435077,2309820086685411059,1778684492791162608,382808794148803057,2455053504932299428,166072513074147552,149218081737301506,2458406845742600272,17662918457466019872,1594029588423315766,15833549640640306526,1689138967702282064,3035164525512955634,11011925484439744,16150486610695030372,3718018582684437333,17529966004573045287,3899575016600167345,13502711841710765921,17685369949976105908,17373593354868192102,1423693070928658865,13473678796969417135,18239315944984883495,2482391114061681617,8015474070689807391,8588612390939463223,1377560198559903137,10642253934797361639,16932882687689060577,4404082241309864819,10455547526201631815,8004747775596990865,2166852516952105144,4933524359337413529,1218532769640575713,1330263912354495246,1017537560125575950,931103784140976139,3725519168697519595,17522205149535744915,8003426474242810373,2248188038031806010,12590853084116354059,1203659231885783267,1016136834716472929,8805348417504095675,16258369526657388055,8015117767281391344,12948892087048944636,8024272345305953974,9308895301751239932,13105315704261734221,17401715480446579895,9166223491130053383,2653679557025146866,3448951626942606206,1584939754597337074,6340909769471000819,8610715342163345183,17303662338934535127,1661600557095248690,8585779692486600561,12066042985324815841,4826199275571767947,9795943891205567791,8826904847857432959,13768424288569032465,1374539040106725142,4233273657747667135,8032153544343105847,3389080801878195973,684272742408602355,15848930149976436747,1261555891112591890,10034269019942822519,4760661050083512706,49554164530990114,10604167718696444486,223882559001797522,4931759218829099556,9156216833933250918,9683280097124114619,8283187395023610081,12685240983893565815,8048208697819148047,9572224752944171,10086809253686948291,4048674432829092067,1301934210069730034,4689400260791116299,12509741613461012,9053063058895680193,15073421521759183485,8863870421439656696,635064459967868829,2483509851236086451,12470479288748155523,9403765486493049093,2486741134497445666,1887878018082458128,17505809621080551203,1702962301941978898,3714215398957790113,4540745026550016546,4540542118796141553,3765312882879735987,1663814058314027071,4547686844183351617,3908935301490179857,16713552070225935687,4896295775388333857,230212588963631633,1243296962694692934,3389943268154151748,11892690929696068605,17866030734083049012,4933524213481977424,825859714732159738,795805038766336864,16143997903680023057,364236587228982098,12875992818059894795,9509420205537775698,2382369457098982848,17420362477745463326,17481678992715140904,2950483318465896984,2729308868404507106,18194264932321992194,1236749448434041928,2381914332493653391,10320913348687439247,11815544817490826230,4879609785776077359,17960098466135069794,17585083155552681891,2891944288519246003,138016388745832306,12831364583859213296,4612445437418283370,3396840188847418884,1098680276554104619,17297832524784074303,505194432707530739,11652117024322342820,2390337316872751344,3115717999613122205,3670645844948043379,1011778353360669999,1085635596419547179,16440234976497831438,12818678651979727392,12467463851480521489,15634628500165450587,5624309534119000304,11212626658929352200,13132583548281000434,17507426410631160353,5699851371318103842,371652585104362737,5693287734522643919,1117455997424581117,2638909211365895413,11482487447526813826,2487693311566053925,10323507780546295654,2663915524716891694,2912134070627525256,17338595664706730114,9005122801130555156,4778114899557087266,1020293079361433826,12253056510278966817,4468203754992214335,382821748224293386,18033572181207681616,7129238874083091779,11093264050526688369,17353846296043495201,3404170047932678009,16144012719430525941,4901158904190970352,7112329365581139457,319006593044]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 1000000 in
theorem s12_n_6 : 683 = s12_d_6.length := by decide +kernel
def s12_p_7 : List (List Nat) := [[10,49,5,50,7,13,51,20,26,2,3,6,53,8,70,0],[1,11,55,75,81,69,25,57,14,24,59,83,129,58,4,30],[54,84,31,96,29,120,116,71,138,127,104,67,94,28,113,86],[109,386,387,240,21,150,301,337,93,73,82,413,221,65,422,190],[193,114,289,331,358,410,524,533,616,623,148,711,158,159,162,164],[166,167,173,174,178,181,187,199,222,229,137,241,245,254,285,293],[298,310,316,328,335,366,370,402,416,420,421,439,440,443,521,523],[525,526,556,560,577,581,582,584,614,615,618,619,620,629,630,632],[646,650,654,655,705,715,723,753,757,784,19,160,161,165,170,171],[172,175,176,177,132,179,184,185,186,189,195,196,198,201,202,203],[204,207,208,210,211,66,214,216,217,220,233,235,239,242,244,251],[252,257,258,260,261,264,265,270,271,272,274,276,278,280,281,282],[283,284,286,287,290,292,294,295,296,297,299,300,302,303,306,308],[309,311,312,321,322,323,324,326,327,330,332,333,334,338,339,340],[346,347,349,353,354,355,359,360,362,139,400,403,409,411,412,414],[415,424,425,426,427,433,436,438,444,447,449,454,456,457,465,140],[491,519,532,537,543,544,545,546,548,551,555]]
set_option maxRecDepth 1000000 in
def s12_d_7 : List (List Nat) := [[w56,w0,w136,w3,w4,w18,w187],[w137,w56,w0,w3,w4,w18,w187],[w56,w0,w3,w2,w162,w4,w18],[w135,w0,w3,w2,w4,w84,w18,w187],[w107,w0,w3,w2,w4,w18,w187],[w0,w1,w136,w4,w84,w18,w187],[w137,w0,w1,w4,w84,w18,w187],[w0,w1,w3,w2,w162,w84,w18],[w0,w1,w3,w2,w4,w293,w18],[w0,w1,w3,w2,w4,w408,w18],[w28,w0,w1,w136,w4,w18,w187],[w28,w137,w0,w1,w4,w18,w187],[w0,w220,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w192,w187],[w0,w409,w1,w3,w2,w4,w187],[w88,w223,w0,w1,w2,w18,w187],[w223,w0,w1,w3,w2,w162,w18],[w0,w221,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w231,w18,w187],[w410,w0,w1,w3,w2,w18,w187],[w411,w0,w1,w3,w2,w4,w18],[w186,w1,w3,w2,w4,w33,w187],[w186,w0,w3,w2,w4,w20,w187],[w186,w0,w1,w136,w4,w18,w187],[w137,w186,w0,w1,w4,w18,w187],[w186,w0,w1,w2,w4,w42,w187],[w135,w186,w3,w2,w4,w18,w187],[w186,w3,w2,w4,w20,w187],[w186,w1,w136,w3,w4,w18,w187],[w137,w186,w1,w3,w4,w18,w187],[w186,w1,w3,w2,w4,w42,w187],[w186,w1,w3,w2,w4,w22,w187],[w186,w1,w3,w2,w162,w4,w18],[w0,w1,w136,w4,w18,w33,w187],[w137,w0,w1,w4,w18,w33,w187],[w55,w0,w1,w2,w4,w33,w187],[w41,w0,w3,w2,w4,w20,w187],[w41,w0,w1,w136,w4,w18,w187],[w41,w137,w0,w1,w4,w18,w187],[w41,w0,w1,w2,w4,w42,w187],[w0,w200,w3,w2,w4,w18,w187],[w266,w0,w1,w136,w4,w18,w187],[w137,w266,w0,w1,w4,w18,w187],[w55,w266,w0,w1,w2,w4,w187],[w135,w266,w3,w2,w4,w18,w187],[w266,w1,w136,w3,w4,w18,w187],[w137,w266,w1,w3,w4,w18,w187],[w55,w266,w1,w3,w2,w4,w187],[w266,w1,w3,w2,w162,w4,w18],[w135,w0,w3,w2,w4,w138,w18,w187],[w135,w0,w2,w4,w138,w18,w187],[w88,w135,w0,w2,w4,w18,w187],[w135,w0,w3,w2,w4,w18,w42,w187],[w135,w0,w2,w4,w18,w42,w187],[w55,w135,w0,w2,w4,w18,w187],[w135,w0,w3,w2,w4,w18,w22,w187],[w135,w0,w3,w2,w162,w4,w18],[w89,w3,w2,w4,w18,w20,w187],[w59,w3,w2,w4,w18,w20,w187],[w0,w136,w3,w4,w18,w20,w187],[w0,w136,w4,w18,w20,w187],[w137,w0,w3,w4,w18,w20,w187],[w0,w268,w3,w2,w4,w20,w187],[w55,w0,w3,w2,w4,w20,w187],[w0,w221,w3,w2,w4,w18,w20,w187],[w0,w3,w2,w412,w4,w18,w20,w187],[w163,w0,w3,w2,w4,w18,w20,w187],[w0,w3,w2,w162,w4,w18,w20],[w0,w1,w136,w4,w138,w18,w187],[w88,w0,w1,w136,w4,w18,w187],[w0,w1,w136,w268,w4,w18,w187],[w0,w1,w136,w4,w18,w42,w187],[w55,w0,w1,w136,w4,w18,w187],[w413,w0,w1,w136,w4,w18,w187],[w0,w1,w136,w3,w162,w4,w18],[w0,w1,w136,w4,w18,w22,w187],[w23,w0,w1,w136,w4,w18,w187],[w0,w1,w136,w162,w4,w18],[w137,w0,w1,w4,w138,w18,w187],[w88,w137,w0,w1,w4,w18,w187],[w137,w0,w1,w268,w4,w18,w187],[w137,w0,w1,w4,w18,w42,w187],[w55,w137,w0,w1,w4,w18,w187],[w137,w413,w0,w1,w4,w18,w187],[w137,w0,w1,w3,w162,w4,w18],[w137,w0,w1,w4,w18,w22,w187],[w23,w137,w0,w1,w4,w18,w187],[w137,w0,w1,w162,w4,w18],[w0,w1,w414,w2,w138,w18,w187],[w0,w1,w3,w2,w162,w138,w18],[w0,w1,w3,w2,w4,w415,w18],[w0,w1,w2,w162,w138,w18,w187],[w0,w1,w2,w162,w138,w18],[w91,w0,w1,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w416,w18],[w88,w417,w0,w1,w2,w18,w187],[w0,w1,w2,w4,w18,w92,w187],[w0,w1,w3,w2,w4,w272,w187],[w0,w1,w3,w418,w2,w4,w187],[w417,w0,w1,w3,w2,w162,w18],[w0,w1,w268,w2,w4,w42,w187],[w55,w0,w1,w2,w4,w42,w187],[w59,w1,w2,w4,w18,w42,w187],[w0,w1,w419,w4,w18,w42,w187],[w236,w0,w1,w4,w18,w42,w187],[w0,w1,w2,w162,w4,w18,w42,w187],[w0,w1,w2,w162,w4,w18,w42],[w238,w0,w1,w2,w4,w18,w42],[w55,w413,w0,w1,w2,w4,w187],[w55,w0,w1,w2,w4,w22,w187],[w55,w23,w0,w1,w2,w4,w187],[w55,w0,w1,w2,w162,w4,w18,w187],[w55,w0,w1,w2,w162,w4,w18],[w238,w55,w0,w1,w2,w4,w18],[w0,w3,w2,w4,w27,w18,w187],[w0,w1,w2,w4,w420,w18,w187],[w421,w0,w1,w2,w4,w18,w187],[w376,w1,w3,w2,w4,w18,w187],[w166,w1,w3,w2,w4,w18,w187],[w0,w1,w422,w2,w4,w18,w187],[w276,w0,w1,w2,w4,w18,w187],[w0,w1,w3,w2,w162,w18,w22],[w0,w1,w3,w2,w4,w18,w283],[w277,w1,w3,w2,w4,w18,w187],[w423,w1,w3,w2,w4,w18,w187],[w0,w1,w278,w2,w4,w18,w187],[w0,w1,w424,w2,w4,w18,w187],[w14,w0,w1,w3,w2,w162,w18],[w0,w38,w3,w2,w4,w18,w187],[w0,w1,w425,w2,w4,w18,w187],[w0,w1,w426,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w427,w18],[w1,w3,w2,w162,w4,w248,w18],[w180,w0,w1,w3,w2,w162,w4,w18],[w180,w1,w3,w2,w162,w4,w18],[w0,w1,w2,w162,w4,w428,w18],[w191,w0,w1,w3,w2,w162,w4,w18],[w191,w0,w1,w2,w162,w4,w18],[w0,w1,w3,w2,w162,w4,w18,w189],[w56,w0,w1,w2,w162,w95,w18],[w56,w0,w1,w2,w4,w429,w18],[w14,w0,w1,w2,w95,w18,w187],[w0,w1,w2,w162,w95,w18,w187],[w0,w1,w2,w162,w95,w18],[w281,w0,w1,w2,w4,w18,w187],[w56,w0,w1,w430,w2,w162,w18],[w0,w1,w2,w162,w4,w18,w99],[w238,w0,w1,w2,w4,w18,w99],[w43,w0,w1,w2,w162,w4,w18],[w238,w43,w0,w1,w2,w4,w18],[w56,w0,w1,w2,w162,w84,w18],[w56,w0,w1,w2,w4,w293,w18],[w56,w0,w1,w2,w4,w192,w187],[w56,w223,w0,w1,w2,w162,w18],[w56,w186,w1,w2,w4,w22,w187],[w56,w186,w1,w2,w162,w4,w18],[w56,w266,w1,w2,w162,w4,w18],[w0,w1,w282,w2,w4,w18,w187],[w56,w166,w1,w2,w4,w18,w22,w187],[w56,w166,w1,w2,w4,w18,w187],[w56,w0,w1,w2,w162,w4,w18,w22],[w56,w0,w1,w2,w162,w18,w22],[w56,w0,w1,w2,w4,w18,w283,w22],[w56,w0,w1,w2,w4,w18,w283],[w285,w0,w1,w2,w4,w18,w187],[w56,w277,w1,w2,w4,w18,w187],[w14,w56,w0,w1,w2,w162,w18],[w0,w1,w2,w162,w4,w431,w18],[w432,w0,w1,w2,w162,w4,w18],[w56,w1,w2,w162,w4,w248,w18],[w180,w56,w1,w2,w162,w4,w18],[w56,w0,w2,w162,w4,w201,w18],[w0,w1,w2,w162,w81,w18],[w238,w0,w1,w2,w81,w18],[w0,w1,w2,w433,w81,w18],[w434,w0,w1,w2,w81,w18],[w0,w1,w2,w162,w4,w18,w435],[w238,w0,w1,w2,w4,w18,w435],[w105,w0,w1,w4,w18,w187],[w133,w0,w1,w5,w162,w4,w18],[w133,w0,w1,w2,w162,w84,w18],[w287,w0,w1,w2,w4,w18,w187],[w133,w0,w1,w2,w162,w18,w22],[w0,w1,w2,w4,w286,w18],[w0,w1,w2,w5,w162,w84,w18],[w0,w221,w2,w5,w4,w18,w187],[w436,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w5,w231,w18,w187],[w288,w0,w1,w2,w4,w33,w187],[w0,w1,w2,w437,w4,w18,w187],[w288,w266,w0,w1,w2,w4,w187],[w40,w0,w1,w5,w162,w4,w18],[w288,w0,w1,w2,w4,w22,w187],[w288,w23,w0,w1,w2,w4,w187],[w288,w0,w1,w2,w162,w4,w18],[w238,w288,w0,w1,w2,w4,w18],[w0,w1,w2,w438,w4,w18,w187],[w0,w1,w2,w5,w162,w18,w22],[w0,w1,w2,w439,w4,w18,w187],[w0,w141,w2,w4,w84,w18,w187],[w0,w141,w2,w4,w18,w22,w187],[w0,w141,w2,w162,w4,w18],[w238,w0,w141,w2,w4,w18],[w0,w1,w2,w162,w440,w18],[w0,w1,w2,w162,w4,w18,w83],[w238,w0,w1,w2,w4,w18,w83],[w134,w142,w0,w1,w162,w4,w18],[w134,w0,w1,w2,w162,w84,w18],[w0,w1,w2,w289,w4,w18,w187],[w134,w0,w1,w2,w162,w18,w22],[w0,w1,w2,w4,w290,w33,w187],[w266,w0,w1,w2,w4,w290,w187],[w0,w1,w2,w4,w290,w22,w187],[w23,w0,w1,w2,w4,w290,w187],[w0,w1,w2,w162,w4,w18,w290],[w238,w0,w1,w2,w4,w18,w290],[w142,w0,w1,w2,w162,w84,w18],[w142,w0,w221,w2,w4,w18,w187],[w142,w0,w1,w2,w231,w18,w187],[w142,w186,w1,w2,w4,w33,w187],[w142,w0,w1,w162,w4,w18,w71],[w0,w441,w1,w2,w4,w18,w187],[w142,w0,w1,w2,w162,w18,w22],[w442,w0,w1,w2,w4,w18,w187],[w0,w443,w2,w4,w18,w20,w187],[w0,w1,w2,w4,w18,w444,w187],[w291,w0,w1,w2,w84,w18,w187],[w291,w0,w1,w2,w18,w187],[w0,w1,w2,w4,w18,w20,w444,w187],[w445,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w408,w84,w18],[w0,w1,w221,w2,w4,w84,w18,w187],[w0,w221,w2,w4,w84,w18,w187],[w0,w1,w294,w4,w84,w18,w187],[w295,w0,w1,w4,w84,w18,w187],[w195,w0,w1,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w84,w20,w187],[w186,w0,w1,w2,w84,w22,w187],[w186,w0,w1,w2,w162,w84,w18],[w186,w0,w1,w2,w4,w144,w187],[w186,w0,w1,w2,w4,w293,w18],[w107,w0,w1,w2,w4,w18,w33,w187],[w7,w0,w1,w2,w84,w18,w33,w187],[w0,w1,w2,w162,w84,w18,w33],[w145,w0,w1,w2,w4,w33,w187],[w0,w1,w2,w4,w293,w18,w33],[w0,w1,w2,w4,w199,w18,w187],[w41,w0,w1,w2,w4,w84,w20,w187],[w41,w0,w1,w2,w84,w22,w187],[w41,w0,w1,w2,w162,w84,w18],[w41,w0,w1,w2,w4,w144,w187],[w41,w0,w1,w2,w4,w293,w18],[w0,w1,w200,w2,w4,w84,w18,w187],[w107,w266,w0,w1,w2,w4,w18,w187],[w7,w266,w0,w1,w2,w84,w18,w187],[w266,w0,w1,w2,w162,w84,w18],[w145,w266,w0,w1,w2,w4,w187],[w266,w0,w1,w2,w4,w293,w18],[w0,w1,w2,w29,w162,w84,w18],[w145,w0,w1,w2,w29,w4,w18,w187],[w135,w0,w2,w4,w84,w18,w20,w187],[w135,w0,w1,w2,w162,w84,w18],[w145,w135,w0,w1,w2,w4,w18,w187],[w107,w0,w1,w2,w162,w84,w18],[w107,w0,w1,w2,w4,w293,w18],[w302,w107,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w202,w187],[w297,w0,w1,w2,w4,w18,w187],[w107,w0,w1,w2,w162,w4,w18],[w107,w0,w1,w2,w162,w18,w187],[w107,w0,w1,w2,w162,w18],[w238,w107,w0,w1,w2,w4,w18],[w303,w107,w0,w1,w2,w18,w187],[w0,w1,w2,w84,w18,w20,w22,w187],[w14,w0,w1,w2,w84,w18,w20,w187],[w0,w1,w2,w162,w4,w84,w18,w20],[w0,w1,w2,w162,w84,w18,w20],[w0,w1,w2,w4,w300,w84,w20,w187],[w0,w1,w2,w4,w18,w20,w144,w187],[w145,w0,w1,w2,w4,w84,w20,w187],[w145,w0,w1,w2,w4,w18,w20,w187],[w145,w0,w1,w2,w4,w20,w187],[w0,w1,w2,w4,w446,w18,w187],[w0,w1,w2,w4,w18,w20,w301,w187],[w297,w0,w1,w2,w4,w18,w20,w187],[w0,w1,w2,w4,w293,w84,w18,w20],[w0,w1,w2,w4,w293,w18,w20],[w0,w1,w304,w4,w84,w18,w187],[w0,w305,w1,w4,w84,w18,w187],[w0,w306,w1,w2,w4,w18,w187],[w26,w0,w1,w2,w162,w84,w18],[w145,w26,w0,w1,w2,w4,w187],[w26,w0,w1,w2,w4,w293,w18],[w447,w0,w1,w2,w84,w18,w187],[w0,w1,w2,w84,w337,w18],[w0,w1,w448,w2,w84,w18,w187],[w0,w1,w2,w84,w18,w368,w187],[w0,w1,w449,w2,w162,w84,w18],[w0,w307,w2,w4,w84,w18,w187],[w0,w1,w2,w4,w84,w18,w308,w187],[w450,w0,w1,w2,w162,w84,w18],[w309,w0,w1,w2,w4,w18,w187],[w0,w1,w39,w2,w162,w84,w18],[w310,w1,w2,w4,w84,w18,w187],[w311,w1,w2,w4,w84,w18,w187],[w0,w1,w2,w162,w84,w18,w71],[w145,w0,w1,w2,w4,w18,w71,w187],[w0,w1,w2,w4,w451,w18,w187],[w0,w1,w2,w4,w312,w18,w187],[w40,w0,w1,w2,w84,w18,w22,w187],[w40,w0,w1,w2,w162,w84,w18],[w40,w0,w1,w2,w4,w18,w144,w187],[w40,w145,w0,w1,w2,w4,w18,w187],[w0,w46,w2,w4,w84,w18,w187],[w0,w1,w313,w2,w4,w18,w187],[w72,w0,w1,w2,w162,w84,w18],[w0,w1,w2,w293,w18,w22],[w0,w1,w2,w84,w18,w283],[w145,w0,w1,w2,w162,w4,w18],[w180,w0,w1,w2,w162,w84,w18],[w0,w1,w2,w162,w84,w201,w18],[w0,w1,w2,w162,w84,w251,w18],[w314,w0,w1,w2,w162,w84,w18],[w209,w0,w1,w2,w162,w84,w18],[w209,w0,w1,w2,w84,w18],[w0,w1,w2,w162,w84,w18,w189],[w299,w0,w1,w2,w162,w84,w18],[w0,w1,w2,w162,w300,w84,w18],[w0,w1,w2,w162,w18,w144],[w145,w0,w1,w2,w162,w84,w18],[w145,w0,w1,w2,w162,w18],[w0,w1,w2,w4,w84,w318,w18,w187],[w145,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w300,w293,w18],[w166,w0,w1,w2,w4,w18,w187],[w197,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w18,w144,w187],[w145,w0,w1,w2,w4,w293,w18],[w302,w145,w0,w1,w2,w4,w18],[w0,w1,w108,w2,w4,w18,w187],[w145,w0,w16,w1,w2,w4,w18,w187],[w145,w160,w0,w1,w2,w4,w18,w187],[w98,w145,w0,w1,w2,w4,w18,w187],[w145,w0,w1,w2,w162,w18,w187],[w238,w145,w0,w1,w2,w4,w18],[w145,w303,w0,w1,w2,w18,w187],[w0,w1,w146,w2,w4,w18,w452],[w0,w1,w146,w2,w4,w408,w18],[w135,w0,w146,w2,w4,w18,w187],[w0,w146,w2,w4,w18,w20,w187],[w0,w1,w146,w2,w4,w18,w109,w187],[w0,w1,w2,w4,w18,w109,w187],[w110,w0,w1,w2,w4,w18,w187],[w0,w1,w146,w2,w162,w4,w18],[w238,w0,w1,w146,w2,w4,w18],[w0,w1,w2,w29,w4,w18,w111,w187],[w160,w0,w1,w2,w4,w18,w111,w187],[w0,w1,w2,w162,w4,w18,w111],[w238,w0,w1,w2,w4,w18,w111],[w0,w1,w113,w2,w4,w18,w187],[w0,w1,w2,w4,w408,w18,w20],[w0,w1,w2,w4,w18,w20,w109,w187],[w0,w1,w2,w4,w57,w18,w187],[w28,w0,w1,w2,w162,w4,w18,w20],[w0,w1,w2,w4,w453,w18,w187],[w28,w311,w1,w2,w4,w18,w187],[w454,w0,w1,w2,w4,w18,w187],[w186,w0,w1,w220,w2,w4,w18,w187],[w0,w1,w220,w2,w4,w18,w33,w187],[w41,w0,w1,w220,w2,w4,w18,w187],[w266,w0,w1,w220,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w171,w187],[w0,w1,w220,w2,w162,w18],[w186,w0,w1,w2,w4,w192,w187],[w0,w1,w2,w4,w192,w33,w187],[w41,w0,w1,w2,w4,w192,w187],[w266,w0,w1,w2,w4,w192,w187],[w0,w1,w2,w4,w18,w192,w20,w187],[w0,w1,w2,w4,w192,w20,w187],[w26,w0,w1,w2,w4,w192,w187],[w0,w1,w2,w4,w18,w192,w171,w187],[w320,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w18,w192],[w0,w1,w2,w4,w192,w144,w187],[w166,w0,w1,w2,w4,w192,w187],[w0,w1,w2,w4,w192,w171,w187],[w320,w0,w1,w2,w4,w192,w187],[w0,w1,w2,w162,w192],[w223,w0,w1,w221,w2,w4,w18,w187],[w223,w0,w221,w2,w4,w18,w187],[w223,w0,w1,w2,w231,w18,w187],[w223,w186,w1,w2,w4,w33,w187],[w223,w186,w0,w1,w2,w4,w20,w187],[w223,w186,w0,w1,w2,w22,w187],[w223,w186,w0,w1,w2,w162,w18],[w223,w0,w1,w2,w162,w18,w33],[w41,w223,w0,w1,w2,w4,w20,w187],[w41,w223,w0,w1,w2,w22,w187],[w41,w223,w0,w1,w2,w162,w18],[w223,w0,w1,w200,w2,w4,w18,w187],[w223,w0,w1,w2,w252,w18,w187],[w223,w266,w0,w1,w2,w162,w18],[w0,w1,w2,w4,w18,w20,w171,w187],[w0,w321,w1,w2,w4,w18,w187],[w223,w0,w1,w2,w18,w20,w22,w187],[w223,w0,w1,w2,w162,w18,w20],[w322,w0,w1,w2,w4,w18,w187],[w223,w0,w1,w2,w25,w18,w187],[w26,w223,w0,w1,w2,w162,w18],[w455,w0,w1,w221,w2,w4,w18,w187],[w0,w221,w2,w29,w4,w18,w187],[w135,w0,w221,w2,w4,w18,w187],[w0,w221,w2,w4,w13,w18,w187],[w11,w0,w221,w2,w4,w18,w187],[w456,w0,w221,w2,w4,w18,w187],[w0,w1,w221,w2,w4,w225,w18,w187],[w326,w0,w1,w221,w2,w4,w18,w187],[w457,w0,w1,w221,w2,w4,w18,w187],[w0,w1,w221,w2,w162,w4,w18,w187],[w0,w1,w221,w2,w162,w4,w18],[w238,w0,w1,w221,w2,w4,w18],[w303,w0,w1,w221,w2,w4,w18,w187],[w455,w0,w221,w2,w4,w18,w187],[w0,w224,w221,w2,w4,w18,w187],[w0,w221,w2,w331,w4,w18,w187],[w332,w0,w221,w2,w4,w18,w187],[w228,w0,w221,w2,w4,w18,w187],[w0,w458,w221,w2,w4,w18,w187],[w0,w221,w2,w4,w225,w18,w187],[w459,w0,w221,w2,w4,w18,w187],[w326,w0,w221,w2,w4,w18,w187],[w0,w460,w221,w2,w4,w18,w187],[w457,w0,w221,w2,w4,w18,w187],[w0,w221,w461,w2,w4,w18,w187],[w0,w221,w2,w4,w6,w18,w187],[w68,w0,w221,w2,w4,w18,w187],[w7,w0,w221,w2,w4,w18,w187],[w0,w221,w462,w2,w4,w18,w187],[w463,w0,w221,w2,w4,w18,w187],[w0,w221,w2,w162,w4,w18,w187],[w0,w221,w2,w162,w4,w18],[w238,w0,w221,w2,w4,w18],[w303,w0,w221,w2,w4,w18,w187],[w0,w1,w294,w162,w4,w18],[w238,w0,w1,w294,w4,w18],[w295,w0,w1,w162,w4,w18],[w238,w295,w0,w1,w4,w18],[w0,w12,w1,w2,w231,w18,w187],[w11,w0,w1,w2,w231,w18,w187],[w341,w0,w1,w2,w4,w18,w187],[w0,w1,w461,w2,w231,w18,w187],[w7,w0,w1,w2,w231,w18,w187],[w0,w1,w2,w162,w231,w18,w187],[w0,w1,w2,w162,w231,w18],[w238,w0,w1,w2,w231,w18],[w63,w0,w1,w2,w231,w18,w187],[w455,w0,w1,w2,w231,w18,w187],[w0,w16,w1,w2,w231,w18,w187],[w0,w1,w2,w29,w231,w18,w187],[w160,w0,w1,w2,w231,w18,w187],[w135,w0,w1,w2,w231,w18,w187],[w0,w464,w1,w2,w231,w18,w187],[w341,w0,w1,w2,w231,w18,w187],[w0,w465,w1,w2,w231,w18,w187],[w456,w0,w1,w2,w231,w18,w187],[w0,w1,w466,w2,w231,w18,w187],[w467,w0,w1,w2,w231,w18,w187],[w0,w1,w462,w2,w231,w18,w187],[w463,w0,w1,w2,w231,w18,w187],[w0,w1,w2,w233,w231,w18,w187],[w0,w1,w2,w233,w231,w18],[w468,w0,w1,w2,w231,w18],[w352,w0,w1,w2,w4,w187],[w186,w0,w1,w2,w162,w4,w33],[w186,w0,w1,w2,w29,w4,w22,w187],[w186,w0,w1,w2,w29,w162,w4,w18],[w135,w186,w0,w2,w4,w13,w18,w187],[w135,w186,w0,w2,w4,w20,w187],[w135,w186,w0,w1,w2,w4,w22,w187],[w135,w186,w0,w1,w2,w162,w4,w18],[w186,w0,w1,w323,w4,w18,w187],[w9,w186,w0,w1,w4,w18,w187],[w186,w0,w1,w2,w162,w13,w18],[w186,w0,w1,w2,w4,w79,w187],[w186,w0,w1,w2,w4,w324,w18],[w0,w356,w1,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w24,w187],[w11,w186,w0,w1,w2,w162,w18],[w186,w0,w1,w2,w4,w20,w42,w187],[w186,w1,w2,w4,w20,w42,w187],[w43,w186,w1,w2,w4,w20,w187],[w59,w186,w0,w1,w2,w4,w187],[w186,w0,w1,w2,w4,w20,w79,w187],[w163,w186,w0,w1,w2,w4,w20,w187],[w15,w186,w0,w1,w2,w4,w187],[w186,w0,w1,w2,w162,w4,w20],[w0,w1,w2,w469,w4,w18,w187],[w186,w0,w1,w2,w4,w336,w187],[w186,w0,w1,w2,w4,w337,w18],[w186,w0,w1,w2,w4,w338,w18],[w0,w470,w1,w2,w4,w18,w187],[w186,w471,w1,w2,w4,w18,w187],[w186,w0,w342,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w368,w187],[w194,w0,w1,w2,w4,w22,w187],[w166,w186,w0,w1,w2,w4,w187],[w245,w186,w0,w1,w2,w4,w187],[w186,w0,w1,w2,w162,w4,w22],[w186,w0,w1,w2,w162,w22],[w186,w0,w1,w2,w4,w283,w22],[w0,w1,w2,w162,w4,w164,w18],[w0,w1,w2,w4,w164,w18],[w186,w0,w1,w2,w162,w4,w201,w18],[w186,w0,w1,w2,w162,w4,w251,w18],[w314,w186,w0,w1,w2,w162,w4,w18],[w186,w0,w1,w2,w162,w4,w189],[w41,w0,w1,w2,w162,w4,w33],[w0,w1,w2,w29,w162,w4,w18,w33],[w135,w0,w2,w4,w13,w18,w33,w187],[w135,w0,w1,w2,w162,w4,w18,w33],[w0,w1,w323,w4,w18,w33,w187],[w9,w0,w1,w4,w18,w33,w187],[w0,w1,w2,w162,w13,w18,w33],[w0,w1,w2,w4,w324,w18,w33],[w0,w1,w2,w4,w18,w24,w33,w187],[w0,w1,w2,w4,w18,w361,w187],[w11,w0,w1,w2,w162,w18,w33],[w59,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w162,w4,w18,w33,w20],[w0,w1,w419,w4,w18,w33,w187],[w236,w0,w1,w4,w18,w33,w187],[w60,w0,w1,w2,w162,w4,w18],[w238,w60,w0,w1,w2,w4,w18],[w0,w1,w2,w4,w18,w472,w187],[w0,w1,w2,w4,w337,w18,w33],[w0,w1,w2,w4,w338,w18,w33],[w0,w342,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w18,w368,w33,w187],[w0,w1,w2,w4,w18,w473,w187],[w311,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w162,w4,w18,w33,w71],[w474,w1,w2,w4,w18,w33,w187],[w40,w0,w1,w2,w162,w4,w18,w33],[w166,w1,w2,w4,w18,w33,w187],[w245,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w162,w18,w33,w22],[w0,w1,w2,w4,w18,w33,w283],[w277,w1,w2,w4,w18,w33,w187],[w14,w0,w1,w2,w162,w18,w33],[w197,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w162,w18,w33,w144],[w0,w1,w2,w4,w18,w33,w475],[w0,w1,w362,w2,w4,w18,w33,w187],[w476,w0,w1,w2,w162,w18,w33],[w0,w1,w119,w2,w4,w18,w187],[w1,w2,w162,w4,w248,w18,w33],[w180,w1,w2,w162,w4,w18,w33],[w0,w1,w2,w162,w4,w201,w18,w33],[w0,w1,w2,w162,w4,w251,w18,w33],[w314,w0,w1,w2,w162,w4,w18,w33],[w0,w1,w2,w162,w4,w18,w477],[w242,w0,w1,w2,w162,w4,w18],[w41,w0,w106,w2,w4,w20,w187],[w41,w0,w364,w1,w4,w18,w187],[w41,w478,w0,w1,w4,w18,w187],[w135,w0,w106,w2,w4,w18,w187],[w0,w106,w2,w4,w18,w20,w187],[w0,w364,w1,w106,w4,w18,w187],[w478,w0,w1,w106,w4,w18,w187],[w0,w1,w106,w2,w162,w4,w18,w187],[w0,w1,w106,w2,w162,w4,w18],[w238,w0,w1,w106,w2,w4,w18],[w41,w0,w1,w2,w4,w122,w20,w187],[w41,w0,w1,w2,w122,w22,w187],[w41,w0,w1,w2,w162,w122,w18],[w41,w0,w1,w2,w4,w366,w18],[w367,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w122,w18,w20,w187],[w7,w0,w1,w2,w122,w18,w187],[w40,w0,w1,w2,w4,w122,w18,w187],[w14,w0,w1,w2,w122,w18,w187],[w0,w1,w2,w162,w122,w18,w187],[w0,w1,w2,w162,w122,w18],[w41,w0,w1,w2,w4,w370,w18,w187],[w41,w0,w1,w2,w371,w4,w20,w187],[w41,w0,w1,w2,w371,w22,w187],[w41,w0,w1,w2,w371,w162,w18],[w41,w0,w1,w200,w2,w4,w187],[w41,w0,w1,w2,w4,w252,w187],[w41,w266,w0,w1,w2,w162,w4],[w41,w0,w1,w2,w29,w4,w22,w187],[w41,w23,w0,w1,w2,w29,w4,w187],[w41,w0,w1,w2,w29,w162,w4,w18],[w41,w135,w0,w2,w4,w13,w18,w187],[w41,w135,w0,w2,w4,w20,w187],[w41,w135,w0,w1,w2,w4,w22,w187],[w41,w135,w0,w1,w2,w162,w4,w18],[w41,w0,w1,w323,w4,w18,w187],[w41,w9,w0,w1,w4,w18,w187],[w41,w0,w1,w2,w162,w13,w18],[w41,w0,w1,w2,w4,w79,w187],[w41,w0,w1,w2,w4,w324,w18],[w373,w0,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w18,w24,w187],[w41,w0,w1,w2,w4,w24,w187],[w41,w11,w0,w1,w2,w162,w18],[w41,w59,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w20,w22,w187],[w41,w14,w0,w1,w2,w4,w20,w187],[w41,w0,w1,w2,w162,w4,w18,w20],[w41,w0,w1,w2,w4,w20,w42,w187],[w41,w89,w1,w2,w4,w20,w187],[w41,w59,w0,w1,w2,w4,w20,w187],[w41,w59,w0,w1,w2,w4,w187],[w41,w59,w1,w2,w4,w20,w187],[w41,w0,w1,w2,w412,w4,w20,w187],[w41,w0,w1,w2,w4,w20,w79,w187],[w163,w41,w0,w1,w2,w4,w20,w187],[w41,w15,w0,w1,w2,w4,w20,w187],[w41,w15,w0,w1,w2,w4,w187],[w41,w0,w1,w2,w162,w4,w20],[w41,w0,w1,w2,w4,w25,w187],[w41,w26,w0,w1,w2,w162,w4],[w0,w1,w479,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w336,w187],[w41,w0,w1,w2,w4,w337,w18],[w41,w0,w1,w2,w4,w338,w18],[w480,w0,w1,w2,w4,w18,w187],[w41,w0,w342,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w18,w368,w187],[w41,w0,w1,w2,w4,w368,w187],[w41,w311,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w71,w22,w187],[w41,w0,w1,w2,w162,w4,w18,w71],[w41,w474,w1,w2,w4,w18,w187],[w41,w40,w0,w1,w2,w4,w22,w187],[w41,w40,w0,w1,w2,w162,w4,w18],[w41,w166,w1,w2,w4,w18,w187],[w41,w245,w0,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w162,w18,w22],[w41,w0,w1,w2,w4,w18,w283],[w41,w376,w1,w2,w4,w22,w187],[w41,w166,w0,w1,w2,w4,w187],[w41,w166,w1,w2,w4,w22,w187],[w41,w245,w0,w1,w2,w4,w22,w187],[w41,w245,w0,w1,w2,w4,w187],[w41,w0,w1,w30,w2,w4,w22,w187],[w41,w37,w0,w1,w2,w4,w22,w187],[w41,w0,w1,w2,w162,w4,w22],[w41,w0,w1,w2,w162,w22],[w41,w0,w1,w2,w4,w283,w22],[w41,w277,w1,w2,w4,w18,w187],[w41,w14,w0,w1,w2,w162,w18],[w41,w0,w1,w38,w2,w4,w187],[w41,w23,w0,w1,w2,w162,w4],[w0,w1,w2,w162,w4,w375,w18],[w372,w0,w1,w2,w162,w4,w18],[w41,w1,w2,w162,w4,w248,w18],[w41,w180,w1,w2,w162,w4,w18],[w41,w0,w1,w2,w162,w4,w201,w18],[w41,w0,w1,w2,w162,w4,w251,w18],[w41,w314,w0,w1,w2,w162,w4,w18],[w41,w0,w1,w2,w162,w4,w189],[w41,w299,w0,w1,w2,w162,w4],[w0,w1,w200,w2,w4,w18,w42,w187],[w455,w0,w1,w200,w2,w4,w18,w187],[w135,w0,w200,w2,w4,w18,w187],[w0,w1,w200,w2,w4,w379,w18,w187],[w381,w0,w1,w200,w2,w4,w18,w187],[w481,w0,w1,w200,w2,w4,w18,w187],[w0,w1,w200,w2,w162,w4,w18,w187],[w0,w1,w200,w2,w162,w4,w18],[w238,w0,w1,w200,w2,w4,w18],[w303,w0,w1,w200,w2,w4,w18,w187],[w244,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w252,w18,w187],[w0,w1,w2,w162,w252,w18],[w266,w0,w1,w2,w29,w162,w4,w18],[w135,w266,w0,w2,w4,w13,w18,w187],[w135,w266,w0,w1,w2,w162,w4,w18],[w266,w0,w1,w323,w4,w18,w187],[w9,w266,w0,w1,w4,w18,w187],[w266,w0,w1,w2,w162,w13,w18],[w266,w0,w1,w2,w4,w324,w18],[w384,w0,w1,w2,w4,w18,w187],[w11,w266,w0,w1,w2,w162,w18],[w0,w1,w2,w482,w4,w18,w187],[w266,w0,w1,w2,w4,w337,w18],[w266,w0,w1,w2,w4,w338,w18],[w296,w0,w1,w2,w4,w18,w187],[w266,w471,w1,w2,w4,w18,w187],[w266,w0,w342,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w267,w18],[w266,w0,w1,w2,w162,w4,w201,w18],[w266,w0,w1,w2,w162,w4,w251,w18],[w314,w266,w0,w1,w2,w162,w4,w18],[w166,w0,w1,w2,w29,w4,w18,w187],[w0,w1,w2,w29,w162,w18,w22],[w0,w483,w1,w2,w29,w4,w18,w187],[w135,w0,w2,w162,w13,w18],[w135,w0,w2,w4,w18,w79,w187],[w135,w0,w2,w4,w18,w20,w42,w187],[w135,w59,w0,w2,w4,w18,w187],[w135,w0,w2,w4,w18,w20,w22,w187],[w135,w0,w2,w4,w18,w20,w79,w187],[w15,w135,w0,w2,w4,w18,w187],[w135,w0,w2,w162,w4,w18,w20],[w135,w166,w0,w1,w2,w4,w18,w187],[w135,w0,w1,w2,w162,w18,w22],[w135,w0,w38,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w126,w187],[w0,w1,w2,w4,w126,w187],[w123,w0,w1,w2,w162,w18],[w0,w1,w323,w162,w13,w18],[w0,w1,w323,w4,w324,w18],[w484,w0,w1,w323,w4,w18],[w0,w1,w323,w162,w4,w18],[w238,w0,w1,w323,w4,w18],[w9,w0,w1,w162,w13,w18],[w9,w0,w1,w4,w324,w18],[w484,w9,w0,w1,w4,w18],[w9,w0,w1,w162,w4,w18],[w238,w9,w0,w1,w4,w18],[w0,w1,w2,w162,w248,w13,w18],[w180,w0,w1,w2,w162,w13,w18],[w0,w1,w2,w162,w13,w18,w189],[w299,w0,w1,w2,w162,w13,w18],[w0,w1,w2,w162,w18,w79],[w17,w0,w1,w2,w162,w18],[w178,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w18,w79,w187],[w0,w386,w1,w2,w4,w18,w187],[w246,w0,w1,w2,w4,w18,w187],[w0,w485,w1,w2,w162,w18],[w253,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w18,w24],[w0,w1,w2,w4,w387,w18,w20,w187],[w89,w1,w2,w4,w18,w42,w187],[w89,w0,w1,w2,w4,w18,w79,w187],[w89,w0,w1,w2,w162,w4,w18,w20],[w89,w0,w1,w2,w162,w4,w18],[w0,w1,w419,w4,w18,w20,w42,w187],[w236,w0,w1,w4,w18,w20,w42,w187],[w0,w1,w2,w412,w4,w18,w42,w187],[w163,w0,w1,w2,w4,w18,w42,w187],[w54,w0,w1,w2,w4,w18,w20,w187],[w0,w1,w2,w162,w4,w18,w20,w42],[w55,w0,w1,w2,w4,w20,w42,w187],[w0,w1,w2,w4,w389,w18,w20,w187],[w43,w59,w1,w2,w4,w18,w187],[w43,w0,w1,w2,w4,w18,w79,w187],[w43,w15,w0,w1,w2,w4,w18,w187],[w43,w0,w1,w2,w162,w4,w18,w20],[w0,w1,w2,w4,w58,w18,w20,w187],[w163,w59,w0,w1,w2,w4,w18,w187],[w59,w0,w1,w2,w162,w4,w18,w20],[w59,w0,w1,w2,w162,w4,w18],[w166,w0,w1,w2,w4,w18,w20,w187],[w245,w0,w2,w4,w18,w20,w187],[w0,w1,w2,w162,w4,w18,w20,w22],[w0,w1,w2,w162,w18,w20,w22],[w0,w1,w2,w4,w18,w20,w283,w22],[w0,w1,w2,w4,w18,w20,w283],[w0,w277,w1,w2,w4,w18,w20,w187],[w0,w391,w2,w4,w18,w20,w187],[w14,w15,w0,w1,w2,w18,w187],[w14,w0,w1,w2,w162,w18,w20],[w0,w1,w2,w4,w486,w18,w20,w187],[w0,w1,w2,w412,w18,w79,w187],[w178,w0,w1,w2,w4,w18,w20,w187],[w245,w0,w2,w4,w18,w20,w79,w187],[w0,w1,w254,w4,w18,w20,w79,w187],[w255,w0,w1,w4,w18,w20,w79,w187],[w0,w1,w2,w162,w4,w18,w20,w79],[w0,w1,w2,w162,w18,w20,w79],[w0,w1,w2,w4,w18,w20,w357,w79],[w0,w1,w2,w4,w18,w20,w357],[w0,w247,w1,w2,w4,w18,w20,w187],[w163,w15,w0,w1,w2,w18,w187],[w163,w0,w1,w2,w162,w18,w20],[w0,w358,w1,w2,w4,w18,w20,w187],[w0,w1,w2,w4,w374,w18,w20],[w15,w0,w1,w2,w162,w4,w18,w20],[w0,w358,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w248,w18,w20],[w180,w0,w1,w2,w162,w4,w18,w20],[w0,w2,w162,w4,w201,w18,w20],[w0,w1,w2,w162,w4,w18,w20,w189],[w0,w1,w2,w162,w4,w20,w189],[w299,w0,w1,w2,w162,w4,w20],[w0,w1,w2,w162,w4,w18,w20,w208],[w0,w1,w2,w162,w4,w18,w208],[w210,w0,w1,w2,w162,w4,w18,w20],[w210,w0,w1,w2,w162,w4,w18],[w0,w487,w1,w2,w162,w4,w18],[w238,w0,w487,w1,w2,w4,w18],[w488,w0,w1,w2,w162,w4,w18],[w238,w488,w0,w1,w2,w4,w18],[w0,w1,w304,w162,w4,w18],[w238,w0,w1,w304,w4,w18],[w0,w305,w1,w162,w4,w18],[w238,w0,w305,w1,w4,w18],[w396,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w25,w18,w187],[w0,w1,w2,w162,w25,w18],[w0,w1,w2,w162,w4,w489,w18],[w26,w0,w1,w2,w162,w4,w189],[w490,w0,w1,w2,w4,w18,w187],[w491,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w492,w187],[w0,w493,w1,w2,w4,w18,w187],[w494,w0,w1,w2,w4,w18,w187],[w495,w0,w1,w2,w4,w18,w187],[w496,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w368,w473,w187],[w497,w0,w1,w2,w4,w18,w368,w187],[w498,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w499,w162,w4,w18],[w238,w0,w1,w2,w499,w4,w18],[w500,w0,w1,w2,w162,w4,w18],[w238,w500,w0,w1,w2,w4,w18],[w0,w1,w2,w162,w501,w18],[w0,w1,w2,w502,w18,w187],[w310,w0,w1,w2,w162,w4,w18],[w238,w310,w0,w1,w2,w4,w18],[w311,w0,w1,w2,w162,w4,w18],[w238,w311,w0,w1,w2,w4,w18],[w166,w0,w1,w2,w4,w18,w71,w187],[w0,w1,w2,w162,w18,w71,w22],[w0,w474,w1,w2,w162,w4,w18],[w238,w0,w474,w1,w2,w4,w18],[w0,w256,w2,w4,w18,w187],[w503,w0,w1,w2,w162,w4,w18],[w238,w503,w0,w1,w2,w4,w18],[w238,w0,w1,w2,w504,w18],[w40,w166,w0,w1,w2,w4,w18,w187],[w40,w0,w1,w2,w162,w18,w22],[w0,w505,w1,w2,w162,w4,w18],[w238,w0,w505,w1,w2,w4,w18],[w506,w0,w1,w2,w162,w4,w18],[w238,w506,w0,w1,w2,w4,w18],[w0,w46,w2,w162,w4,w18],[w238,w0,w46,w2,w4,w18],[w0,w1,w2,w162,w507,w18],[w0,w1,w508,w2,w4,w18,w187],[w376,w0,w1,w2,w162,w18,w22],[w376,w0,w1,w2,w4,w18,w283],[w284,w376,w0,w1,w2,w4,w18],[w0,w1,w509,w2,w4,w18,w187],[w376,w0,w1,w2,w162,w4,w18],[w238,w376,w0,w1,w2,w4,w18],[w0,w1,w185,w2,w4,w18,w22,w187],[w166,w0,w1,w2,w162,w18,w22],[w166,w0,w1,w2,w4,w18,w283],[w284,w166,w0,w1,w2,w4,w18],[w166,w0,w1,w185,w2,w4,w18,w187],[w0,w1,w185,w2,w4,w18,w187],[w166,w399,w0,w1,w2,w4,w18,w187],[w166,w0,w1,w2,w400,w4,w18,w187],[w166,w401,w0,w1,w2,w4,w18,w187],[w166,w0,w16,w1,w2,w4,w18,w187],[w160,w166,w0,w1,w2,w4,w18,w187],[w98,w166,w0,w1,w2,w4,w18,w187],[w166,w0,w1,w2,w162,w4,w18],[w166,w0,w1,w2,w162,w18,w187],[w166,w0,w1,w2,w162,w18],[w238,w166,w0,w1,w2,w4,w18],[w303,w166,w0,w1,w2,w18,w187],[w245,w0,w1,w2,w162,w18,w22],[w245,w0,w1,w2,w4,w18,w283],[w284,w245,w0,w1,w2,w4,w18],[w0,w402,w1,w2,w4,w18,w187],[w245,w0,w1,w2,w162,w4,w18],[w245,w0,w1,w2,w162,w18,w187],[w245,w0,w1,w2,w162,w18],[w238,w245,w0,w1,w2,w4,w18],[w303,w245,w0,w1,w2,w18,w187],[w0,w1,w30,w2,w162,w18,w22],[w0,w249,w2,w4,w18,w22,w187],[w37,w0,w1,w2,w162,w18,w22],[w0,w1,w2,w162,w248,w18,w22],[w180,w0,w1,w2,w162,w18,w22],[w0,w1,w2,w162,w201,w18,w22],[w0,w1,w2,w162,w251,w18,w22],[w314,w0,w1,w2,w162,w18,w22],[w250,w0,w1,w2,w162,w18,w22],[w250,w0,w1,w2,w18,w22],[w404,w0,w1,w2,w4,w18,w187],[w0,w277,w1,w2,w162,w18],[w0,w1,w510,w2,w4,w18,w187],[w0,w1,w391,w2,w162,w18],[w160,w0,w483,w1,w2,w4,w18,w187],[w0,w483,w1,w2,w162,w4,w18],[w238,w0,w483,w1,w2,w4,w18],[w0,w1,w511,w2,w4,w18,w187],[w512,w0,w1,w2,w162,w4,w18],[w238,w512,w0,w1,w2,w4,w18],[w0,w1,w38,w425,w2,w4,w18,w187],[w513,w0,w1,w2,w4,w18,w187],[w0,w1,w38,w2,w162,w4,w18],[w238,w0,w1,w38,w2,w4,w18],[w180,w0,w1,w2,w4,w248,w18],[w514,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w4,w248,w251,w18],[w0,w1,w2,w4,w248,w18,w189],[w265,w0,w1,w2,w162,w4,w18],[w180,w0,w1,w262,w2,w162,w4,w18],[w0,w1,w262,w2,w162,w4,w18],[w0,w1,w2,w162,w4,w18,w385],[w0,w1,w169,w162,w4,w18],[w213,w0,w1,w162,w4,w18],[w188,w0,w1,w2,w162,w4,w18],[w205,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w162,w4,w18,w189,w208],[w515,w0,w1,w2,w162,w4,w18],[w0,w516,w1,w2,w162,w4,w18],[w395,w0,w1,w2,w162,w4,w18],[w0,w1,w216,w2,w162,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 683) (nx := s12_x_6) (decHints s12_p_7 24195 [3596591814453441769,4148718959428068150,6994096490899747683,3535578793086464689,17631622954915902129,17632913007186194449,1535728819752972532,2445702431222206691,10416829446562635793,1009705582028972080,7712046988055806047,6417069839216090704,2176735463607579993,72354147532715269,869532278990263566,17297818327783248159,4183266948029953285,9286174157295809314,4560009744617010,2306441152213364227,18030067418644963,368736892463874276,14105806334026842629,7363448795624935427,459370795646348035,4131366608384090208,390647048980096565,16162016864532365541,16157108631656670002,4612846269519495249,5971825900758687808,9009527965884496,16430257616208265823,361763535799926960,9577846326566914,14883471000777331,14105309385607611423,231055848282387203,3602915231256293377,11037834208439493662,2241441666587380555,1765704915777630518,4847056562200568886,9947872904175360782,799231951207602995,144748739112799044,13018234867679296,2356579631027576900,4615697999457419776,361728348675826688,16442892976567033858,3887084827236741559,3909987641554833715,8943657284924653796,4846791580151689444,12732578154589406019,16803864733191037792,9947877840520276528,3459624792283611187,1959969581538849563,7040025281846003187,2169391020590605155,3501886681017192675,7723729780496535030,3580892884729293787,4914629368613189174,1023515246792491843,13527481367140213606,16262755657396747035,8210538998211393473,4955581610511048571,6657547422956936219,6644036730767694948,3906370608408452891,8870796570010076091,17760819463388363547,13156689313101379205,3524692962859938615,12913613648593558382,17525249645661500977,16265377025894003621,3582019325777877808,17934287421788517147,3522970612432849677,7362879904829562651,7358150749525941859,2191598631720993843,7353904191039563307,13912717090067230943,2191317228597969400,11669080303660557875,10634092966005486438,219748168770565835,11291298783360508774,6931088838876146835,811504481319521846,3754624694474195723,12374683117526860612,17416321647618864314,1961614737972868037,7740283890921220761,7150694975399992112,12221140144835730203,7711060188901095731,7161597717651763307,4907546130363780675,8955342662684532963,813826669434113603,3735163815408146763,6880155588937593012,3675887907405468477,16385075348460975792,12914630016980188003,243357088594313143,3899624365493760051,4734480250928717635,13417941943702537030,13238251698298452903,13524796372539656116,16118936883998867383,4148722593231509120,12933040135094724531,8934010921276028471,16427780798852707219,16361088485919089508,12925580945728320577,17677387983792289378,7719077830539528973,10765348164881999532,3315406777495957514,17294297947405591978,12279926061295927360,1948948063652039499,13959632782867095659,12268600171099700407,14662449880018656164,3174462759750020266,12257406527390489420,1016490030960155547,5026262405248671611,17418163448959842079,3122417331523989697,17298873588805993771,17358545184975691649,3110579997510664256,1030115172469181471,1964725336727845756,13494896504358811572,3768303664841247563,8970104461791310894,10608141938008994281,1023283805281083034,273368629527131247,17511737383834381163,12699222391153177413,433196587568137910,1049580665596899078,2205082349258323632,1004552812634935786,7148936557204136844,3766059383485909395,3690402697863406788,11838754184196655883,3682567033758987450,13021092078442278683,12735828862329111371,1005486001997526081,6137046638352949186,8004700971277186806,2093599908885980690,385087157368686131,3127452963664212656,16155271695192567851,16357239804197209425,651209979535760897,481944959018772880,7052749179539611755,3582951687471183072,10606943806644524319,243224286190070426,3179037992638918707,14642270886757556019,17531684264552853347,483767585077211302,11032468444635261235,3488999997769451946,3778292358297361166,2176986960329644899,3892747111195565947,7053616889283150640,6932412429408646011,3954253932930665990,1010495296882382576,1011349513605015043,16192393405987162377,1004365518727743157,7718610728385052797,18303541484097242800,8060882470628777732,136530805975088645,2176747628144178478,12221095617341338885,12697445410056767893,3338062671399204541,4123383127485324059,1022795649427643283,3906317108500431712,3658017311160471084,11098759198970110000,3499775830205739945,16361044211932345094,5552362175889551794,229743022016023547,16164832167509125995,6225440681387626064,6660633634795775318,6510531975275504901,3481380751653529171,7732768544167777589,6421634258122271707,6250352783692682133,5827708839758335568,3337183060730859534,5787511793438950736,5787213825786642918,1010302575578514693,12704901582680165889,851425749656154166,17513625873164284686,896026494449541921,9286209341366366000,4559872305663544,2306441152213364227,16171136594940772835,12697618167784333425,483767548558882230,16145671846874844208,2162870273861230129,5789146436440453319,15127723643237631239,12682338848163882800,8248107055168173232,16072799458304940839,1005163029422014384,7353818737662785533,225268298250575888,4340377547134869511,153240172695183110,16103784654623424003,12197071925243933408,2717273862746306473,3315493820252946688,144152447454151941,4901043273742552560,5899727898725592640,14055173686663585872,271271539679293440,231055848283966963,3602915231256293377,3522970612432692254,16443560770063884511,7353872698301428912,3767181600008450883,3504693523665838947,1021198597213795936,1024117244432737171,1004920987166031285,4476404699140138935,449230098843582051,16203711916963857670,13129795164324701798,14751274483761503029,3974183838888035075,811504787726274103,13141700956427235556,7148957680477025056,7224854579078750431,3509484877684203743,12990145358402298036,12837266316107934908,16203752313981183413,12781981418690898744,1041213356442146050,2189660780344795683,1005207326075940796,3869537002629162718,3654724847850435427,2251292350956765873,4612871563071196671,4765971710770167838,4950775445504176306,3051921643250123840,6582891238883647520,12291647490142980898,6582891238883721257,11980899576787633218,4933524359506247242,5425561341365799782,1657008961540535466,17539234522706964963,12991533948448551703,801835014817408580,15051986691750497058,12829360236683764632,16367688197044494896,6128842766593225569,17740539206098626550,7043883537866832663,1006027674376058608,3931483107428426303,16145932648797581543,5787935174063185970,14105837156396302368,11867630754184907523,3684513071599984202,11548554012550692898,4764897329901755978,11024864669428089380,2357476839760964186,2644176012556000091,12179422537352676171,13092539672635114138,17510591301537685541,72163405858996754,361745948378949198,301991865939927042,4661423574812986949,8086161312218565529,5027217040716532551,8258092815461632798,7087358641313031207,5423658058376327347,4909617564626301364,18030081085233954,361728348675826692,4326626681591832578,7001693008669197372,3108050139047023072,6931152311823772450,17654165472255608416,224905232355865104,2328889283796013158,1008277597665156878,7016048636786049230,6589616959250585312,14060995077921441200,3110616143877177699,1040150120777252898,573910845347966983,1005675156757045512,18113302050240520221,12334549385159802637,4350583340290400479,1300978510676910336,12754441899919565115,16145406017273905427,1180289525845458978,266471805009204192,12732274298153197636,7740282739322724864,6587360464269442528,1585385176146074475,1297080054957757696,54056872708015638,17356720153328692742,8786768194921803896,4799334492828025380,16075395622209996580,2441074212325521904,16145405779493196288,7350915497356966674,3115131099990269499,12948112540423433116,12883737850129623906,8231215880219802403,3732459124445362961,9419326776555675345,363879744699944173,1234079782930949925,13033763745636970786,6563346899697123603,2071980674236036065,2382972994810080526,1248905640722239712,88680082785415424,4256464743849713680,3110580221365981233,4773851065337397307,4013492911403231,864972981120827204,221715557704925440,1010353582839607297,10251897269858156033,17371582032140693727,1346905122903482658,5848787417741069846,1419445318141927694,2518553297066662081,3110613208096520977,12442384995394141013,1028144850156645691,795775571753405771,13308800295781933234,17358129961411550707,8307369106415779687,17601333202238353636,8231278425805896583,16202975028943745319,4288054920341685856,16108033425477449787,4256943664114565121,4294171795549524527,8153486596262075451,72105128453281975,2887854242250363438,12876830377938846208,12291642817258857650,6582891238883738665,289360675986075650,19327538776130594,2316822590865279615,4252157475239227648,582011224475959552,2499516682518740481,266132400082125355,13259635632893268059,80507362373273619,9312183669907456347,76034390428954113,193983666823299106,12842876607983235422,1157428059485383458,2310944820710947600,12150718901261234,4260969357625139218,2162766859894595073,2306632474445225515,1229448000839901537,7016924887734158870,438556773602910176,11263801988854712062,2317348483615678597,12889337486400160688,2164076726138723077,16793362269433147435,16791309128235509253,51773933617782337,13255506583913890271,360401082765042144,5774178428658909758,5621531708474014469,12198844340541985713,658256769159107738,8517209444539170,4468993649968873540,265749764901826562,486421713698385928,11388975500035297582,16157529740361269727,2157752378169077983,5788216580661108944,5989877824649253166,13493967772394075475,4903037019539749811,5407584051019677963,2842503960013877683,4733815533956405929,3581279925945386510,811786028143493555,12252899593770375297,3910050970851363595,1966741050647842371,2614983505205113675,7233444398625301111,5091969964293796915,9574707647279534134,11683799831293599237,17677836511262095914,4765002694470460871,9227512060073124948,5919227468021716267,6665161308005160229,3134521502164800949,3698903703161416533,10757785272231478757,3036176063217949338,7353820765379255131,13281771873811583027,15014202196321626,12225395801107511563,6135509844186277210,10759263963633156324,2181252396001151642,6189086866431980805,5828788536191853989,13670312752081922037,382811813245685174,5781236198938607440,208573941295677470,361783651008008272,361700865463547141,5827673655925353989,2184487839625203717,5787216643705820416,6126390851855011920,6126398389813846018,2184334125192728656,1248541763137589328,3337929470632266176,13052904319755374672,3843177260254384755,1032086462343970833,51773933758861392,7124714265618285829,2688860452468117984,1514708468665025109,5280827988950012128,13450467943402657038,6135509846191677616,6809254680314581471,6364629870304369669,5788551716478998389,12684868722099949830,7220559466834627392,11043305951368776595,793537380408833094,19195285154575115,308127317120520063,153316675549153684,3106927301290754846,1116716794360234672,9453155697918222368,175080391172972213,2328959151306513922,1216028172068335664,4952606897474514947,3753892174799508321,1459644683666022884,4846304279352357239,12731979900005856798,5779880900317561104,7196841277870080736,10714068668453109984,6568819572207229354,144154634429162075,27145479654440800,13517396814204422,11144521217536141835,10614350944571401,50824482644052811,153126788365595147,12225312851140427840,2717273680672588453,74029990192239918,3326421186356593925,2442082739117170160,16293532932707574814,12818406350797282881,2450004009905336500,2162926681183112011,135703932248663524,2181155100177614599,1996144798484034274,5210979162874228923,3679829827326656782,12988576014309334593,4922865506251043088,1032544384505417285,4662723764773866074,648621381988012212,136243823054480393,12817256926366677232,12769025122601298694,16434234154428246676,16439745788128662048,1244217202348148977,3689278539443541647,3766774619175159695,17370578038152053572,1797093550491492744,10304608197893210129,17370983065892884771,1373935304097083752,7944656571703833391,1455810794246936819,1015296807828332019,1662355276964102419,1040648177806544385,3540417244545748513,10318177993487364371,4266081541806104088,4252254082971021619,3544679403818274896,1202768015233852463,4914628619100270772,3544670530947847239,3713715993071071246,12829422804142289522,5516650864347661344,811223255383386390,797674731146678081,14479736198898388513,17369897639297110768,1228087698063106776,6124916388559458463,3810381636278817056,16434124541476024083,2004405581232947760,8583954348575363854,17938732400195116322,8575382598339968691,1377521158031354352,3593654744590097192,2329768599650251811,12903132000825779003,11471533639095497651,11021456862040110003,1245034404934585099,13847107759838367,1311407460224016469,382862628360370993,12704742854684050126,3406304179790674361,361044965077940150,5787213826235702789,7129202675207242015,16112376958217204192,8080046654900975921,3574468330311931143,5787248728483102737,157070742720180593,504424159332270624,7720773240225795166,3108094023491301483,9397722834423973559,13020209107044499867,5437165167924950201,2159955731669490327,6566558017183145891,4911644417298940507,8282648741789473554,2306456567490423569,1736621579031310880,2481615200581613312,13093846593178635783,15998675593327916470,5768671456004172651,11173662801057812485,2237173797270270431,10308758240174850066,868686613016977178,16070256540480703488,16166521541954047793,9816932427673794,16153051965088177026,97771982811177153,509110852758058875,1918440474318015984,1375057157053167383,216419947270828227,16101791388735459555,16080154342527202625,17343355533841267009,3388147217623642394,13270691367683555447,93296571718777588,2158543051246537515,12731470200557581141,13219396022783226032,4929742098629801140,2157698614036176759,13020542320046628741,1708029924080661680,2717273711765555982,12687168876127622063,12622460579055377202,17939964885604584178,12876882257232539953,4674771735560620530,16475752819233669134,363459010400810321,288481123703305909,280359012137502990,12817256926366690032,12769026604365015814,2644814413611772564,3522313115969674075,12611017593068704531,2157559466007149350,6138459120441876677,12732863272017179451,5135454936374752432,360342065625149238,2306091500723904005,4625956244303131392,6947697436894970404,3316362454552104961,6926800239106945143,2818731120217182288,12836457473516642791,1100023048629985820,4479342330987749618,12704689744693503264,1175851879852016393,11574344545292144864,12778371434492042005,988185760673143577,13045683478150111042,386836637646070365,17662542694591911180,8599347527772280117,11072826117558182545,17294485966165420356,2306562094933214749,3481289237624551168,4766007166345687264,6133421816467575877,11683800725875677359,12614111160688335402,12632878661063882073,16502600694251205976,17993328747237147392,3790528515283440042,5428162817408719535,8882686248726729445,1322751111673721061,11137484361992147600,11579001233724445850,6080386654178844858,2585083988213965042,17310113161030337024,10864858204915914269,8834539304131402394,6510520613201443233,6182023170596907278,13167881774091158539,12197248303429724685,2717274300148370074,5770572260169347557,5932689112884955893,16509643599946012533,5765648764359607553,8289424013398237701,8084112995520733214,7936755437427352176,1216540690518904359,11092489520902185747,2172147914393117232,13268426035644211687,2455043577433207138,1689379236851356391,1040579389763447455,1176847005117458289,5382320862638306,4256483354271212050,144714284792946945,2309114206145605902,3198082530542739200,2157249540345651679,589706989247066323,2441044460330218755,11178024594034533344,360413175382102018,5787160852075709701,153159633862676560,8205473796159643733,382807373283073571,16081827681407540721,2159953279971868001,1379915539048366615,11175526203238979351,2157521263359105457,1216588936691921303,6061267985596265235,8310863120648008603,12042048919674168094,2160918267549692691,16157517086140964851,3616639433290436688,8338164510501835697,86432780172260273,8291743005576950239,17514813614943310606,2464086922740302877,1662411074560799025,282021919346253569,8563328708702708997,3725386410001920302,8339878645169632059,4295205837173536637,13006922589423763699,8327430259204094387,8599656436025504542,2329768463857489773,17399391177599816209,1362072904542917625,8282515667552379169,2157777404457849619,16226805019738796503,17834781508067667762,17734596413817479001,2157698158050247135,8205284871279145896,2158263516349002515,1737810084435538375,12835462038921982209,8233751831355929776,1677393860748860196,13267024033664300909,1301103031625101072,1258517200414785138,804361564106607431,13092539440020107787,5437952751026258725,5423542978901134131,17524169547067792203,4248998611903263261,1690118558305875867,3691764350585812785,3967925513295706939,1306454790239909662,2454024333112115504,8307717544118217629,12851885139440357745,13268425912270026533,1689543790966255922,1156018517264637425,11028815423848586737,2645711615955675706,5418789254503488347,8375169998697483027,16097305364917657073,17878721612265863041,14790688378693623284,8578815379757724851,5899519892028218129,3564333105677545783,16938440005979822867,8583954359819352098,13166119051211118450,1644224762294120998,1027449791444229617,483767985396522603,169829612076316338,16160109545050612800,16429164709466472481,11550408154672679584,16450324527739240613,4661423574119827857,1809883754353673483,14646341798173819908,18171868858261521611,5411992337354175499,5447852839991460878,16263161651394202487,516545898673314624,157080281305833584,11223806046280643104,1288129573428424712,1809868571529651138,12216489800785470176,7465354874652150697,13560104747908317713,2572227975807258722,1041002278065409654,1402408854920546107,362024150366693409,12991493221999126389,13378668677628539972,6582895636997519220,4615697328911566706,2315976246396367328,13236330148717609024,2822238062798484663,13020107260361776631,18242950634416054452,11684405743481714685,6532938915761575330,2717273713069985370,2689249192050312532,43253227021709977,306908171563868345,52793373057212190,2014290369164992261,17584095559423146511,13766097717909193531,17308951037364195508,10377188575186784160,2441182930028997274,16173235785645054811,6626131215965437476,279889497624019170,2171262915374535408,306985704202564068,11664063687656035392,2613977518537057347,12732697542467523634,16442840199167406352,6981744089785188400,811268816388748019,2325335439352940210,1094625554518458945,1027123145448557360,4775539936676258271,3944931219659320097,3797102591867046723,5405638980811141296,13766943319035388995,10326751910240264,4620697912152698434,11868305190979379266,910254000725291018,65963014157962059,12686112707392352921,16086298231278623524,16286511604274433441,13777372449106439987,8481497358234422,2157395689498998719,135910760941170634,3814026637923583312,5787382935475719732,2541213239081132260,12816966579605157554,7720368530177458224,17537935342718366315,3761632662754747307,17356908302343090912,3761422682120268573,144154779588035840,16157541021397300000,17573614537200838128,2164752788073078754,2572082064872374754,8727408394338586654,1881936964336532401,12779841334489628427,2158368487900257051,4905572836628448298,16074597338270745622,811909148749535377,9804530677060853569,8225580993391051825,4686915132567843858,4702149677163809547,8908397754334834964,1027340732790158160,2201997646105994257,135638997513874417,1031621187584637937,1306353618656501761,1374707363360137523,4552914415073882929,4553485789067425571,3625485914416931600,12816964096535630770,4693388910468939578,78407347528274190,17371248052464320531,3810380580483150155,11664176975166124607,811504513819865271,8225580994026156811,3872870770128270114,278079814571602824,12914970310661506384,8367703165259420435,12733007319604593524,5413891901775058096,555033631663465648,12875808720808971022,12816965265891245826,17383628492754834173,2729234377844273443,12683456738808094752,16286337912980220564,4611936869040671552,12988385783759101696,2449991457527870464,66179536997757472,2441039302614004002,17510754770205147648,5601138744224768155,12917251391702219697,10498086141955742609,827284690986711995,4842508822297647233,1998395418789132811,12792493122692100454,13020392206683452596,13372105672592718836,1973157961182946849,2158943197279942267,6975895631583492940,7528925599603515574,12733671144726544776,10020715585814469392,8194037323117171151,810951471904383259,8868064145859905627,6565047249506709985,12858253444377576888,8542134284647788983,10142633143437429533,1998966976290128219,17014021154334425567,18166942946067378715,644772568294103051,2287702080846597055,6975909526373454303,382958502884995468,12402335180212092146,9417792230378041575,6565827052280340238,12771103616089490872,16090500284153657474,8216061187157529281,3148383082255661095,15831422013747409515,4661755007999261460,1029091774696407220,1988826601340214203,17373590840070484286,800249555563797789,7862705622968545547,13238772798318386715,16108564366180725169,12782928651457087953,12474392109584462256,1288509686798864863,12792493140039741798,17417592057697383393,16263680563668307229,9804538362587080209,11032672425042098577,13496078681071669727,13527418073833910625,17528927709245767947,1015018277281168669,7040922690183999926,2158316994575917535,16275751816552736334,13119350459059439237,6992889258447346529,6997216605812908264,12761818244529414427,12731977204642132247,17357184201658566672,12792680675363880477,1205763692824697617,1274949982620815848,16724135600859505019,8868071112443199761,10240613467477336443,7125005877534984977,1953267130004882246,1588475491518570849,13133398218283540959,6992795045565897575,6997293846504759528,1950442306755891526,799583208484954591,1274766145245550721,8897724969448117262,1290299677860815240,16251269018168661121,9345445899724685489,1765940199404136465,1242463468592700913,13295057183635607944,9298538538374920208,16240368802143830366,2159500815080954099,15123031602379218829,17730969829455814431,12370130205683371549,7354711472132448024,4548066845028756353,12379984921377680257,16725827038745924072,15933167935525035505,1612603682687345119,1950535058235409896,1925307225320490929,5949218071852384609,18328156796407080974,17352334218512951314,12324098216013389880,8160885226705375200,799301759203875607,8593172065616861313,1202895456749425073,2819951175631417736,16192494112874119716,2717273711073512208,1474734393010495089,8176139417022869780,8824699600623467275,1251752145327493447,1779123164219039515,8725472606403723531,17372777545947418233,1950489722121584413,8122383453603238267,2199827391368884775,8585956427420492129,13326678040394602114,9996504972846622489,13454537360119036337,8246785266481072010,1374463278913714664,16725931314626698867,12902323780502167153,17428722797864098609,12989297802918016074,1274884920021631409,4662422645186736411,17416279886666156046,1951714173552738077,12803941487629938919,12757302580516691447,2169590557387198081,8870714106592304027,6781071064489991035,1765705152268539761,1689164437681118107,4475197597238917899,11212585914429283195,1948677038371717940,1989251946510355323,12787711745684347771,9804531530816625425,1952156581050257009,1765704729577854897,1474927907056983665,1274949789338840561,9296238326175985947,4689515025907364024,9802954790065516936,1243354210494415115,12733672274363751291,1474665987721726743,17415721037560746305,1202895456749170733,4820841106133832072,1767583350064353601,9300469864009347447,1689280985082970388,1737011873339639819,1765729998544637569,1263278872963591665,13294827866959215387,6998179889407993712,9401026117225242977,1852389978834319382,12793242995216216807,9996504763792895481,16749575821746472839,8291992311544969337,8207843795483617310,17285974302859061278,7354809274781000112,9236311668690094097,4557104136940644833,1094622684679071872,5766063190316089623,11111489254331703045,17599788826325793185,13527602967890475696,2169343733194141872,1980206266002054012,2237586286547811087,3169396164713754871,4576203245147578117,2159395303424218100,6922841298221753916,13116276543891835286,7384529444788003046,1237916071154318107,1975125725140118122,436415997451485663,7040815483627898464,6975948703389850398,17735181991227339446,8503401253389148461,13971911570593154574,17747825104543368184,15218187499499218556,1108217508878070001,8943577943562591852,1297055268687522577,1256836284406698215,1767253910060687650,12787712419986416670,12758146978029409460,12759361141242732724,9308360854465125137,2454780522630599393,12734128117934790833,9308361064750838032,1787800514534969874,3110598852479101726,11614204073671189776,2168677940583277073,4256709978646219660,17710322958548317236,13237704164301062445,17851726722173185607,16103540656050982812,5027244356238855808,13533110288483908430,4849048380340423927,7039605844701743883,8902416854017766659,2512873501927208475,16639949392928114278,14871080266249723696,12877439186494688891,12369996584211102394,12407042736496648927,7007375579713501382,14974279613982505679,17785328418378645736,10706208288593940444,10932401558214376315,16190899024065305114,1322751111673723408,11029756498461817646,12745603735444660498,16076472011260473831,2306140569021258209,2454723141618962033,9827330892440147553,16794395929174184417,16289773919262532880,1590164371488533264,5409285652024420273,12256910646651449777,13447951969468616337,1949514250244021024,12768023875536463329,4472948615560761574,1054293804427713306,1306349495487900049,12759175074362888955,1301798050777379096,16220577065919517217,2382598480921172145,17358573956167246002,17921523910187605773,2512800939831124525,17371531892956531519,795842130731536771,10044748030873910667,2908789590853869451,13120786583145030017,12361777007263049240,13454692640024606891,2512915591829565834,1591483857660671518,652450472140011054,3665673081693532991,10046421811077910002,4840792574309511903,1235078175369095345,12761149853214499106,12831421739881676426,16075091854700179738,2512747680580178450,108981355720678073,13193114245887067397,16096289651957390213,1252389304796125104,9358932053553324511,207045933537106614,3311868673179987450,18100775155434198577,9996340666952696621,3665880815974637995,13306753376277149726,9343712120379149957,17461350690448265695,18226367325244919581,3665795974212563679,3310233820694344690,230491744862057075,9452475420099081477,17357228303485705714,4786259778026781,13111017700078788882,1290346662400423137,1565509608876321707,1278233812188358190,43791292212924496,16575976394234000645,8127755552346052243,11728147947215513200,8102024754877574310,3621702655571329510,13126698553449397859,17465641898344869826,7381453061625361453,361328890595926369,4689287772919466437,12912123747762449907,7226945595294305140,3685551646470022131,4157504446101232742,1779322541503097407,18170894384989212299,4830974181489397840,3781751874349370123,17560298264463685188,16369201646114988160,7350733006476907411,11793998063682126051,3919597516536144684,7362125536681637134,1041371805261104464,16408410805712396859,12948900890261049287,13295386634498718917,2072415003257144114,14761935211752862507,12293310432777286417,1612952063507129508,11574300136548984342,1017165745180059804,11266134673783318038,10019971176503650088,14568197852112074929,1641220883167746706,5348608710407842593,11138181102778069297,12851966159249249434,4914747408974394416,11191554699891586218,5407574876250723584,4279619645177344185,4830964986667552848,4932641481468349195,3311310170188627766,3702214428745678196,523226125982282742,7412193297015645445,1045258645143611186,9927946943512948832,801835395585892881,17538182569889149515,7366832592206967747,7359769333874596972,265817993436168507,2540333321689478405,3725349875125007179,4818626971069792094,3725518351405102009,3544653088754482446,14350479441106317326,17584105746938859913,14097443294991852589,1374639618840802185,12840413793104363747,10915807073357013267,6566886131146996138,12983301265607324251,3901842300370878523,7098143058841249379,12950245536386062370,12683190017773022707,2572183361706665667,3313596952375684113,3311184078118553300,361700864149901492,3128891651212358389,1036869379524113078,9665031955824457563,382853504557773490,2717275522563005286,4818589072407011643,5027215530331977411,16076499431205389132,12939091733856337730,7711060188901095825,3682567227541500011,3906366850626427675,6212049053937179450,12890162069164111155,14180228431613408817,11652977950528942516,373223461721061915,3334286898506060511,5423658608197081395,14138712154017412171,1016462849786190644,1022793973580805795,3892999797408859696,1960090174244458011,15842355292070432995,12837266316146783077,4327417467528750517,13913417170892579512,7277832853877239291,1041213619371909205,6137829266309689891,4359790324100739302,3554149286173422264,3653113228503089166,8443672291033690803,795783515845223517,1373055887653134097,3696913313189532435,2169559840356380145,2383010523501297968,16999742047511568689,8593470750652030769,2457191108045413033,3310551507934534491,6488056297125781,1968881665536246827,1218110548745069070,1604525067924887897,4910931791190247236,3535802015356674338,13212284846301475091,3544668468562458037,16839824401697829345,3310962773807259409,16112493651060192149,4346782448016105042,15125112003421875703,1082603270440682358,4711573767620329648,1373057214629159182,2383091467791897345,7124431152361038129,801098739701508913,17753666578508276747,6791622522579133997,7124431874654875126,1590202145004981781,1541039308388066015,11170423321966155326,11804214170153112560,13024890311169651470,16262692544876590260,17970171551663568816,5766011663833686003,18320372472233516805,14657418770274865139,2188867526314718985,11652680198001485325,7711957476288719206,13035136057478328427,2400244901371165794,15433256368704907056,16626183595224065587,16208708935194440176,8277443723712987622,1670259207029453776,5776735321259404815,6980967692067369477,802215907618109116,5423542978898261835,16240995267492585778,17528331022157426160,2454758807814879021,16073640687964827873,2383093455223067762,1298532213645816082,16077497408888946977,13914069928415982450,3508555029281840075,18918627653169332,8277445430143504196,7228106730197800407,12333976378596843307,12886418545360303713,16432239876206211908,8905637315245881268,14633003506701333215,3766521341183986503,12804916008533930164,4400825508341609313,3312314271071790126,12696554506737082311,16658239526861291623,3314494154510225999,4792638425937173768,6702344568088424550,807101129198699231,1110527494667232779,17677392022538466918,7124524383586965549,8659848562268857009,12046550932074824415,9430524407546306406,16097261266902510537,9430503532485634946,12958612485632101219,9817403547061018800,6705405968954764075,12747095894959471462,5445055408680756019,11116196330333869235,1212279062271830291,14662328514806096537,1630831977643576589,15784590089891392010,16961032724071977691,8586488280555577835,6977780160618261282,1390217734931999723,12871633618566031691,12223081245742015925,1327272312203973274,13055356843991993102,2383154143697716130,1984730735876677914,4875783437485280030,15577374967888284430,6991081999105619190,15037717383902086991,382952140626540096,3695290450372124421,10583248791999145076,1814373837414346224,16079250008897237555,7063139567469626002,4279021140923802171,1814376925555501953,17737759143823881462,9302332449472663412,2381965636604532232,3312416771982566930,4661420359934875255,1410434898577811022,10583251611246872078,16073700301953764148,7543780262977541522,2190599757576292534,16107456083611576496,12733474091704727954,3313403440174855776,3310402109854375881,11736252248230850809,1306345299339513361,7357354429372569198,12370005074257076705,2005829035436892513,1252389242255061238,3310448791342195423,10583275703281374777,16073434966544871670,17789490042825143458,17699954799335668013,11736212374354487853,9956882017297247729,7362842374044717585,5050239553367479007,1202656969305900081,2411344526038412785,1301857316732536962,16999705483297026326,1253214012189039969,7835331724730174219,9827340568540405534,15088934715846172946,2513439695625376109,7314654016261789224,12781744952511865567,2405509845711810933,382853374613072657,4257508794804820753,4256248358849802721,16222547645771546977,2207572403035248224,11736207876655281726,5971633339471331602,4256500959566495763,3310662694017794529,1241355171995401096,16073371271507603755,16961034342689012098,14568569777425785567,3314265454541810098,16081882438460330074,1233987763254138530,3310447134320496930,7273847958216696314,9659691045807513915,1736175112998093160,7197276766449349343,2431864310551296129,807001107031306795,14037914341891247018,13238817619889467831,13309740945872123060,12889138503865578103,2718075404663551623,8911266807178538488,13126698248965923442,9395317701870788450,16918813097256155848,3313720097227737216,12889036561527546587,13455261347925951016,3653311223648770949,3311712390738226680,12878086505134852187,2536133157353599618,813756300811479415,7124566129601809186,9129605184752236404,13310222138544976695,12733791299920181379,9753489979147954032,4279464437124315934,16097742517929730998,13813348452108305762,12370137700402885561,9360515274009850808,8613902538757417899,702474246748664434,11181113160633747791,13373012029465407984,6947764525281511783,13144595154557134459,7351968710473965807,12406113432410437296,171913999369437878,16587791030276198006,6417049917047765697,8216061242612298470,7016954982526333479,11144521728638792328,12829385395393989451,16108121399962052021,14042095592964404162,16769300973225151267,2329771374664660672,12793348624600959883,13236382304445116648,840654256820696247,12851966157742193163,8217557109137893560,1616710976147403303,11054007660440151574,6994771279143709013,18107746198564725115,833360242273766395,12912346959703051178,16876017740131840280,3544890594129154593,11144631990902098742,18097353028543232178,10055407650823778811,2748237793564864735,3137650141384780566,4505012515695801055,12370110236172400475,18099389365445689896,3312595096787148546,5776341890790252364,12186954854787207173,17527734117719732378,2306579711043541971,10930246948494528592,16150717565162621354,4558752093782663200,16144889946808771577,1130678773673361907,554042399759661501,1043613859780231664,3277350028717107659,1953170580769053610,12406847163843943291,5958344814666426635,3098701041432694953,5406495107287539626,8905355855019404107,1010264280537256160,17658600898592911189,17428978023031413805,3098478728743682212,7999728582302214443,9535309792161265,7201469062260786434,11886091215268589647,360458592062511872,14630800038088649227,5425430887465188219,5421778747117396736,2315378702737605808,6582896924556128480,15194890047492169218,195027112464715265,131412586845560875,1010801921577124606,16573807410053775846,510874891864440321,1224423948318533134,136812262579896806,18303163334151045886,16577195099499390522,136830915069738497,459613658992222942,7079097872425878192,7111940305735853570,2746635777725308974,16096624487277072171,17303500599401444050,964578616693284880,15128260428529926688,17747892277140749552,16153007443467568660,12745377187378372646,2189347737956756738,8098231213408059435,2450070360933739264,14275854475110392800,13904313335094267905,13861285749404340070,14366742493626568193,15020918112106242161,3310955449873823242,3099238368289153133,8128962273656991968,2842504366726370487,3628594120778187531,17326156037320331999,6714290319470333229,2163617538966875255,7740330992938069511,3954260921032600320,11728029630115843,2162391218040303794,3796730339335262943,6567112765602436273,16077308714330165851,54338071040170450,13939488652081104208,17412027851066396672,3462144284218858797,10181287587164258786,3508879202246628531,3311031613353824482,4310753217193534381,10024485370019453955,3311116454294583503,17922560974452919111,126593637631966509,2171237155650673803,3312145610266660944,17502161361471278029,12990553680383040813,2174659052301004279,13362988433794294196,17490490913631105463,3310831145900363053,1014403788777381799,2329771343794057515,3110723046117286417,16252380633024793624,14631540651267396530,10439132636199857657,4849864379143926199,17717969234200314482,16347908502972296749,13118473319823060469,1999759823618401539,8192281347766924380,8881854935391415793,16088119070063252191,14917173243070511586,14856796538673487691,16098030338641360081,11398032094563928290,3312251889145144031,17306820938393847006,16347928928739903277,16099650546661272333,9994251110457502178,7072619738119360555,14305136845982425319,12423675312999392058,13483913671089022515,16090122538288280627,10037198689225346080,17922276715736158799,8216970536946469828,4266310408264680050,5700447918453908406,10020087508662955514,17655523808205544684,9507907138348640013,10016603737788915208,693279649928751986,589415293184565163,2440998461752098312,8916230836806955520,689162907387033537,338415708116372233,517365640154186270,17294421163227166478,3110580882203758381,12323539640085654192,6775674770581492815,4705148017841144322,3312101615653662836,2324051148173140095,3313491399314431796,13471075310182379663,10439215344703732600,16199216923733339640,16081781814403765936,2267145878484224,3314494156578382343,17500868265703765566,130308482257514952,6651745378699896326,18298934316882003205,4463326715533328173,2657159230548664080,16070579740723925131,7124801679877076258,2306602428690325600,813798250684297728,12695715468128912095,2336004472355892727,3110814098647956978,17073259402364043712,16347810336039207647,144781529443945998,7080789739824708366,7413032057102530480,8863655480702263392,14898153995936735271,3711579565444237102,2533119324010005579,4463730627653153490,3310259471846137664,3169777939733943928,4464780364394507046,16074842041564867440,3310276538001201155,435616797331169160,4463595071873089487,16077885862183166112,3310711918220217091,3135103647009080047,278988653206351915,156406812456193532,14551218622992675371,12343809469023383824,4463632646050852907,16077903389885378784,4466077878817853040,770303553498689776,16178302125269255694,5781249868536155681,9435607187598402800,4264352589099791344,6560300238337561568,14423637649180556992,279135482022658750,2406628712820827390,279041818935296512,17450088622139115265,829471375196460061,9800944253881540446,13126733449844712374,16659417236730348211,3164739448100758064,9825594030523051974,13601763143524825222,4047376529466873090,6125653480626990059,14029312135123833120,1765807440242327225,3654813520262181217,16970322570598744753,6125428779189277483,362652491509855488,382894274196618757,361701189992383824,5787935106674264757,5773140098422211920,361745944166918149,12663564721480618069,770344099514945030,5755633863445490622,12198906501874901120,12974346107201041050,4464035782127737632,7740284474298169105,13164059094384606176,6919418744627639989,17502962557023223867,632806284021207357,3316912877066024814,8649920065724286213,12349258321698496551,602931151683838011,770215616394757560,1010214426141991467,12698750171942138082,772417925216732083,11144521299140516107,941575259406017602,12291646625124916755,797393529399348009,7139074262796973490,5405639009942679779,2513043914061680864,5404402236300352347,12829534928253393577,6146018868419634613,13092620685507471691,12291648658468057893,6582891261700756777,797394491527083346,3541028439052718923,2167105742445065650,3657685056351341451,5422251158220837483,1054698972766182057,3544890575416926385,16153007479942668342,5917737620401561700,16166521542459911068,9151098560624774,16153004673184217170,11264100832462897185,12710249448110687723,2162484296728730373,16179214672103546882,150305474619695227,2181808400909722626,2180275612801135077,5959759723063139189,1431952404708131509,36632803924649298,4275476206487416408,3548257431852908113,5776804591518987611,9225661587100139806,6137067438532268773,586965646685065259,16529993606337127808,13065704366128084321,4492341188076000514,18267408760797440307,7301380973703545149,3337255415071367067,600426968500818048,195449409757008414,6350077811090129584,16166521544613421189,2306438956058850102,4463605571687908696,136235770257017169,1431865287951543147,3098509806025961479,72817013094080257,6350638905886245422,9079603199237742725,17299087994376269883,2513026369663828285,2143714582409347584,1986210444043419616,434900687694378809,7063092281123004475,16181783076035426992,5998319749229490310,2689217769376131976,16505333919220331826,9821882074751456608,9233876793766401323,6125657810011705579,11241588676823766304,13070542917198565611,6125657809970617173,16539563153223210272,417415297260082435,16501282494600472197,5788538417470039296,361700865459572816,382856890806513157,5788533261158843728,23930892137614853,7386155680909295701,3316062221008989704,2370306284575851781,8519781856854048,801643596899520580,6951024711831784260,3078230712585093179,7006303280745054753,4290652943160631137,16654404880873613079,1596167431727358481,2716334092153393639,13309873089811019958,7503703079995331842,5423654346274432845,12009295100449069892,13092539453592269466,382853342545012261,7503703007908997138,12787708845600174305,3104716334158666517,1621902938516620624,5405571396410937575,13924561685674278388,12827747103039942775,17759570772833501832,16674176157371381351,7437896513725364402,3482690346735829223,11324319827618752290,7356088062931067499,6567857356870742923,4463831906017309490,2558738519048762305,12962335201047053070,16088897612807871988,17450876034583051539,14042189819354059487,2355383371618167454,17303920420506983259,10174262618376573501,6459079124421378891,16108026148828816351,4464390433878095395,13253546095836548065,13340752310175940088,16071557285467536884,12984805448274459427,8634031539088207924,12827747261112114987,1019645726942179976,7003914807439521409,8325879777348520801,2560349318784382579,4265853719351079182,12948750197027181491,16082608386305405747,2584787954140314899,10031244661590581044,2498357821767033823,9167947799885771555,17455375166353914681,12966852832638787387,2584839218016103923,18171456203000655353,17526641123789102907,3737771349521665837,16087207458824732147,3869536782457714963,12907947594666727198,9299409323817981186,7740334473092275699,1018714169881886007,7366535703011112369,2486700242436650811,10049654446079127776,543616486435876910,2450521297037387280,38612617944760352,12851866081898389643,10023894252333525797,7719287868731398963,11037751708131439211,12914547897269971819,3797735950001682292,3628594137926945611,510702480820925283,2307936969518219822,10583330513406861867,8103629992363503114,13165629953289357107,7740293110009890229,13308255008836858080,1043058506960420345,13308287196037383504,23925493749260328,3312591534938272735,10583222926742576915,7890318229637308,5787935359200153372,2030566736998893744,2462096815022347057,3100921915789773611,6582892694649700395,12698849164974546827,2306544535078514168,1010777238373683744,12803912821613637639,723391401590043065,6166340438764915461,7281677098458350848,2019118087270630325,16107983894596637269,6270427629221540258,7070655495201308151,7148947835387777250,7151142516699374559,3613683848093316063,8316111382828723073,4310857369831113486,4289743771846857984,12862247816586834151,3311185018313121795,13037977956441275194,13115520203601949663,18027709394584788739,17500722208157209405,17294394537942916610,17438768154508583741,9225465541535204413,17317750910984978984,3692381828030608173,22766496956555488,361705862904619045,2315446165329552645,17596372230127767632,2441024931521063469,9376850524839629344,382814920077491078,8338312315956638434,10017978760923312695,2892723842143091122,4450571479379611176,8685805348343886812,8207843795457186590,5413972226262425390,12797835016467556609,3764429708722920224,16188172608208953856,16076794250534061392,235276870452525474,16156331005423256912,135724055405796897,4921067365898003717,4661788743237386720,85390282158973108,16302468672300114510,504471494967226369,5419154035380969998,1377665763540375476,382853502385789624,13989906890199546722,6595635421197298457,3654689687009265080,9378789594667953116,13020104746051514033,12219185097196061872,12829422778192140963,5776735322972235189,11244961734238212613,8611296458197504747,1381213593111594417,8280855445779075115,6985282052006561927,5447852839030967107,12829419314495572855,447680981420418485,507396989563396449,8223575247585937214,504441309132619888,3544617740477160206,2441094898510343672,2689247121179877888,16290082897016860193,12836018022491775330,2307814579593469970,16157629038721055618,16070251043693207635,2449994347663194946,17429751833066361056,267406747143156541,2279629970738127648,6125006560527016251,9331777706693550642,3135119633315183281,16650407133624412950,6934964403915792912,3102999673514110486,13983713191327239599,4464158015207975715,307334536715493488,6070280568283734023,1419678834529005576,17489380413888699425,7798915485242458173,8338169397422209851,820182614313214898,12889236360391745294,16186005221368671728,2157575931604889775,18249393849102295238,16070530146039175981,1604371268336750387,1306477860030337067,1725124407394963687,15194885319145152334,7355417314759794452,12827747260981042987,1019645465608987274,7742214851717740161,265824749582947859,3099229755547860469,4260968347236767329,12698791000053776496,9800871691199316915,4279185020852319158,1041213577295646763,9711500986834641443,382853342546108008,13384946654769193234,9723339702542655790,12747190213064810856,2441097097792663034,1017821247865561600,45902605099]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 1000000 in
theorem s12_n_7 : 918 = s12_d_7.length := by decide +kernel
def s12_p_8 : List (List Nat) := [[7,10,5,2,3,6,13,20,51,50,49,0,8,11,53,26],[55,1,30,25,28,31,57,69,19,70,75,58,81,24,59,44],[4,14,48,54,23,84,67,65,66,46,21,109,29,86,22,45],[83,93,197,408,129,160,175,490,492,533,92,674,183,208,211,62],[250,259,260,264,71,306,397,82,436,469,486,85,641,95,104,758],[113,116,858,885,125,126,127,1059,158,159,161,162,165,170,174,179],[180,184,185,189,190,193,194,198,202,206,213,214,225,273,278,279],[283,285,287,293,308,311,312,313,314,318,319,324,326,337,338,340],[342,346,349,355,364,365,367,368,374,377,378,380,383,388,394,395],[396,400,401,402,405,406,407,412,413,416,418,419,425,431,432,433],[434,441,448,460,463,467,468,473,477,509,521,529,531,532,548,549],[550,551,552,553,554,555,556,559,562,563,566,631,632,633,634,635],[636,637,640,645,649,653,663,665,666,96,675,676,677,680,683,684],[685,686,691,696,697,698,699,700,701,703,705,706,718,724,747,748],[749,750,751,752,753,754,757,763,765,766,767,768,778,780,790,791],[793,794,797,806,807,810,812,814,835,836,837,840,843,120,855,857],[861,864,866,35,123,916,917,918,922,924,949]]
set_option maxRecDepth 1000000 in
def s12_d_8 : List (List Nat) := [[w56,w0,w3,w2,w4,w18,w187],[w517,w0,w1,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w84,w18,w187],[w28,w0,w1,w3,w2,w4,w18,w187],[w223,w0,w1,w3,w2,w4,w18,w187],[w186,w0,w1,w3,w2,w4,w18,w187],[w186,w1,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w18,w33,w187],[w41,w0,w1,w3,w2,w4,w18,w187],[w266,w0,w1,w3,w2,w4,w18,w187],[w266,w1,w3,w2,w4,w18,w187],[w135,w0,w3,w2,w4,w18,w187],[w0,w3,w2,w4,w18,w20,w187],[w0,w1,w136,w3,w4,w18,w187],[w0,w1,w136,w4,w18,w187],[w137,w0,w1,w3,w4,w18,w187],[w137,w0,w1,w4,w18,w187],[w0,w1,w414,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w138,w18,w187],[w0,w1,w2,w4,w138,w18,w187],[w88,w0,w1,w3,w2,w4,w18,w187],[w88,w0,w1,w2,w4,w18,w187],[w417,w0,w1,w3,w2,w4,w18,w187],[w0,w1,w268,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w4,w18,w42,w187],[w0,w1,w2,w4,w18,w42,w187],[w55,w0,w1,w3,w2,w4,w18,w187],[w55,w0,w1,w2,w4,w18,w187],[w413,w0,w1,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w19,w4,w18,w187],[w0,w1,w3,w2,w4,w18,w22,w187],[w14,w0,w1,w3,w2,w4,w18,w187],[w23,w0,w1,w3,w2,w4,w18,w187],[w0,w1,w3,w2,w162,w4,w18],[w56,w0,w1,w2,w4,w95,w18,w187],[w0,w1,w2,w4,w95,w18,w187],[w97,w0,w1,w2,w4,w18,w187],[w56,w0,w1,w430,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w99,w187],[w43,w0,w1,w2,w4,w18,w187],[w56,w0,w1,w2,w4,w84,w18,w187],[w56,w223,w0,w1,w2,w4,w18,w187],[w56,w186,w1,w2,w4,w18,w187],[w56,w266,w1,w2,w4,w18,w187],[w56,w0,w1,w2,w4,w18,w22,w187],[w14,w56,w0,w1,w2,w4,w18,w187],[w56,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w4,w81,w18,w187],[w0,w1,w2,w81,w18,w187],[w518,w0,w1,w2,w18,w187],[w0,w1,w2,w4,w18,w435,w187],[w519,w0,w1,w2,w4,w18],[w133,w0,w1,w5,w4,w18,w187],[w133,w0,w1,w2,w4,w84,w18,w187],[w133,w0,w1,w2,w4,w18,w22,w187],[w133,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w5,w4,w84,w18,w187],[w28,w0,w1,w2,w5,w4,w18,w187],[w186,w0,w1,w2,w5,w4,w18,w187],[w0,w1,w2,w5,w4,w18,w33,w187],[w41,w0,w1,w2,w5,w4,w18,w187],[w266,w0,w1,w2,w5,w4,w18,w187],[w40,w0,w1,w5,w4,w18,w187],[w520,w0,w1,w2,w4,w18,w187],[w288,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w5,w4,w18,w22,w187],[w23,w0,w1,w2,w5,w4,w18,w187],[w0,w1,w2,w5,w162,w4,w18],[w0,w141,w2,w4,w18,w187],[w0,w1,w2,w4,w440,w18,w187],[w0,w1,w2,w4,w18,w83,w187],[w134,w142,w0,w1,w4,w18,w187],[w134,w0,w1,w2,w4,w84,w18,w187],[w134,w0,w1,w2,w4,w18,w22,w187],[w134,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w4,w521,w18,w187],[w0,w1,w2,w4,w18,w290,w187],[w142,w0,w1,w2,w4,w84,w18,w187],[w28,w142,w0,w1,w2,w4,w18,w187],[w142,w186,w0,w1,w2,w4,w18,w187],[w142,w0,w1,w2,w4,w18,w33,w187],[w41,w142,w0,w1,w2,w4,w18,w187],[w142,w266,w0,w1,w2,w4,w18,w187],[w142,w0,w1,w4,w18,w71,w187],[w142,w0,w1,w2,w4,w18,w22,w187],[w23,w142,w0,w1,w2,w4,w18,w187],[w142,w0,w1,w2,w162,w4,w18],[w0,w1,w443,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w522,w187],[w517,w0,w1,w2,w84,w18,w187],[w517,w0,w1,w2,w4,w18,w20,w187],[w28,w0,w1,w2,w84,w18,w187],[w186,w0,w1,w2,w4,w84,w18,w187],[w0,w1,w2,w4,w84,w18,w33,w187],[w41,w0,w1,w2,w4,w84,w18,w187],[w266,w0,w1,w2,w4,w84,w18,w187],[w0,w1,w2,w29,w4,w84,w18,w187],[w135,w0,w1,w2,w4,w84,w18,w187],[w107,w0,w1,w2,w4,w84,w18,w187],[w107,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w84,w18,w20,w187],[w26,w0,w1,w2,w4,w84,w18,w187],[w0,w1,w2,w84,w6,w18,w187],[w7,w0,w1,w2,w84,w18,w187],[w0,w1,w449,w2,w4,w84,w18,w187],[w450,w0,w1,w2,w4,w84,w18,w187],[w0,w1,w39,w2,w4,w84,w18,w187],[w0,w1,w2,w4,w84,w18,w71,w187],[w40,w0,w1,w2,w4,w84,w18,w187],[w72,w0,w1,w2,w4,w84,w18,w187],[w0,w1,w2,w84,w18,w22,w187],[w14,w0,w1,w2,w84,w18,w187],[w0,w1,w2,w162,w4,w84,w18],[w0,w1,w2,w162,w84,w18],[w0,w1,w2,w4,w300,w84,w18,w187],[w0,w1,w2,w4,w18,w144,w187],[w145,w0,w1,w2,w4,w84,w18,w187],[w145,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w293,w84,w18],[w0,w1,w2,w4,w293,w18],[w28,w0,w1,w146,w2,w4,w18,w187],[w0,w1,w146,w2,w4,w18,w187],[w28,w0,w1,w2,w523,w4,w18,w187],[w28,w0,w1,w524,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w111,w187],[w148,w0,w1,w2,w4,w18,w187],[w28,w0,w1,w2,w4,w408,w18],[w0,w1,w2,w4,w408,w18],[w28,w223,w0,w1,w2,w18,w187],[w28,w0,w1,w2,w29,w4,w18,w187],[w28,w135,w0,w1,w2,w4,w18,w187],[w28,w0,w1,w2,w4,w18,w20,w187],[w28,w0,w1,w2,w4,w18,w71,w187],[w40,w28,w0,w1,w2,w4,w18,w187],[w28,w0,w1,w2,w162,w4,w18],[w0,w1,w220,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w192,w187],[w0,w1,w2,w4,w192,w187],[w0,w409,w1,w2,w4,w187],[w223,w186,w0,w1,w2,w4,w18,w187],[w223,w0,w1,w2,w4,w18,w33,w187],[w41,w223,w0,w1,w2,w4,w18,w187],[w223,w266,w0,w1,w2,w4,w18,w187],[w223,w0,w1,w2,w4,w18,w20,w187],[w26,w223,w0,w1,w2,w4,w18,w187],[w223,w0,w1,w2,w6,w18,w187],[w223,w0,w1,w2,w18,w22,w187],[w223,w0,w1,w2,w162,w18],[w0,w1,w221,w2,w4,w18,w187],[w0,w221,w2,w4,w18,w187],[w0,w1,w294,w4,w18,w187],[w295,w0,w1,w4,w18,w187],[w0,w1,w2,w4,w231,w18,w187],[w0,w1,w2,w231,w18,w187],[w410,w0,w1,w2,w18,w187],[w411,w0,w1,w2,w4,w18],[w186,w0,w1,w2,w4,w33,w187],[w186,w0,w1,w2,w29,w4,w18,w187],[w135,w186,w0,w1,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w13,w18,w187],[w11,w186,w0,w1,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w20,w187],[w186,w0,w1,w461,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w6,w18,w187],[w68,w186,w0,w1,w2,w4,w18,w187],[w7,w186,w0,w1,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w22,w187],[w186,w0,w1,w2,w162,w4,w18],[w41,w0,w1,w2,w4,w33,w187],[w0,w1,w2,w29,w4,w18,w33,w187],[w135,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w13,w18,w33,w187],[w11,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w18,w33,w20,w187],[w0,w1,w2,w4,w18,w33,w42,w187],[w60,w0,w1,w2,w4,w18,w187],[w0,w1,w461,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w6,w18,w33,w187],[w68,w0,w1,w2,w4,w18,w33,w187],[w7,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w18,w33,w71,w187],[w40,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w18,w33,w525,w187],[w526,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w18,w33,w22,w187],[w14,w0,w1,w2,w4,w18,w33,w187],[w0,w1,w2,w4,w18,w33,w144,w187],[w476,w0,w1,w2,w4,w18,w33,w187],[w118,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w18,w33],[w41,w0,w1,w106,w2,w4,w18,w187],[w0,w1,w106,w2,w4,w18,w187],[w41,w0,w1,w2,w527,w4,w18,w187],[w41,w0,w1,w528,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w122,w18,w187],[w0,w1,w2,w4,w122,w18,w187],[w41,w0,w1,w2,w371,w4,w18,w187],[w41,w266,w0,w1,w2,w4,w187],[w41,w0,w1,w2,w29,w4,w18,w187],[w41,w135,w0,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w13,w18,w187],[w41,w11,w0,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w18,w20,w187],[w41,w0,w1,w2,w4,w20,w187],[w41,w26,w0,w1,w2,w4,w187],[w41,w0,w1,w461,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w6,w18,w187],[w41,w68,w0,w1,w2,w4,w18,w187],[w41,w7,w0,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w18,w71,w187],[w41,w40,w0,w1,w2,w4,w18,w187],[w41,w0,w1,w2,w4,w18,w22,w187],[w41,w0,w1,w2,w4,w22,w187],[w41,w14,w0,w1,w2,w4,w18,w187],[w41,w23,w0,w1,w2,w4,w187],[w41,w0,w1,w2,w162,w4,w18],[w0,w1,w200,w2,w4,w18,w187],[w0,w1,w2,w4,w252,w18,w187],[w266,w0,w1,w2,w29,w4,w18,w187],[w135,w266,w0,w1,w2,w4,w18,w187],[w266,w0,w1,w2,w4,w13,w18,w187],[w11,w266,w0,w1,w2,w4,w18,w187],[w266,w0,w1,w461,w2,w4,w18,w187],[w266,w0,w1,w2,w4,w6,w18,w187],[w68,w266,w0,w1,w2,w4,w18,w187],[w7,w266,w0,w1,w2,w4,w18,w187],[w266,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w29,w4,w18,w22,w187],[w23,w0,w1,w2,w29,w4,w18,w187],[w0,w1,w2,w29,w162,w4,w18],[w135,w0,w2,w4,w13,w18,w187],[w135,w0,w2,w4,w18,w20,w187],[w135,w0,w1,w2,w4,w18,w22,w187],[w23,w135,w0,w1,w2,w4,w18,w187],[w135,w0,w1,w2,w162,w4,w18],[w64,w0,w1,w2,w4,w18,w187],[w123,w0,w1,w2,w4,w18,w187],[w0,w1,w323,w4,w13,w18,w187],[w0,w1,w323,w4,w18,w187],[w9,w0,w1,w4,w13,w18,w187],[w9,w0,w1,w4,w18,w187],[w0,w1,w2,w162,w4,w13,w18],[w0,w1,w2,w162,w13,w18],[w0,w1,w2,w4,w18,w79,w187],[w17,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w324,w13,w18],[w0,w1,w2,w4,w324,w18],[w0,w485,w1,w2,w4,w18,w187],[w529,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w24,w187],[w11,w0,w1,w2,w162,w18],[w89,w0,w1,w2,w4,w18,w20,w187],[w89,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w20,w42,w187],[w43,w0,w1,w2,w4,w18,w20,w187],[w59,w0,w1,w2,w4,w18,w20,w187],[w59,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w20,w22,w187],[w14,w0,w1,w2,w4,w18,w20,w187],[w0,w1,w2,w412,w4,w18,w20,w187],[w0,w1,w2,w4,w18,w20,w79,w187],[w163,w0,w1,w2,w4,w18,w20,w187],[w15,w0,w1,w2,w4,w18,w20,w187],[w15,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w18,w20],[w0,w487,w1,w2,w4,w18,w187],[w488,w0,w1,w2,w4,w18,w187],[w0,w1,w304,w4,w18,w187],[w0,w305,w1,w4,w18,w187],[w0,w1,w2,w4,w25,w18,w187],[w26,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w530,w4,w18,w187],[w531,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w336,w187],[w532,w0,w1,w2,w4,w18,w187],[w533,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w6,w18],[w447,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w337,w18],[w0,w534,w1,w2,w4,w18,w187],[w535,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w536,w187],[w0,w1,w2,w4,w338,w18],[w68,w0,w1,w2,w162,w4,w18],[w0,w471,w1,w2,w4,w18,w187],[w537,w0,w1,w2,w4,w18,w187],[w0,w342,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w368,w187],[w0,w1,w2,w499,w4,w18,w187],[w500,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w501,w18,w187],[w0,w1,w39,w2,w162,w4,w18],[w310,w0,w1,w2,w4,w18,w187],[w311,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w71,w22,w187],[w538,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w18,w71],[w0,w474,w1,w2,w4,w18,w187],[w503,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w504,w18,w187],[w40,w0,w1,w2,w4,w18,w22,w187],[w40,w0,w1,w2,w162,w4,w18],[w0,w505,w1,w2,w4,w18,w187],[w506,w0,w1,w2,w4,w18,w187],[w0,w46,w2,w4,w18,w187],[w0,w1,w2,w4,w507,w18,w187],[w72,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w4,w539,w18,w187],[w540,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w27,w18,w187],[w376,w0,w1,w2,w4,w18,w22,w187],[w376,w0,w1,w2,w4,w18,w187],[w166,w0,w1,w2,w4,w18,w22,w187],[w166,w0,w1,w2,w4,w18,w187],[w245,w0,w1,w2,w4,w18,w22,w187],[w245,w0,w1,w2,w4,w18,w187],[w0,w1,w30,w2,w4,w18,w22,w187],[w37,w0,w1,w2,w4,w18,w22,w187],[w0,w1,w2,w162,w4,w18,w22],[w0,w1,w2,w162,w18,w22],[w0,w1,w2,w4,w18,w283,w22],[w0,w1,w2,w4,w18,w283],[w0,w277,w1,w2,w4,w18,w187],[w423,w0,w1,w2,w4,w18,w187],[w0,w1,w391,w2,w4,w18,w187],[w14,w0,w1,w2,w162,w18],[w0,w483,w1,w2,w4,w18,w187],[w512,w0,w1,w2,w4,w18,w187],[w0,w1,w38,w2,w4,w18,w187],[w0,w1,w2,w4,w427,w18],[w23,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w162,w4,w248,w18],[w180,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w162,w4,w201,w18],[w0,w1,w2,w162,w4,w251,w18],[w314,w0,w1,w2,w162,w4,w18],[w0,w1,w2,w162,w4,w18,w189],[w299,w0,w1,w2,w162,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 918) (nx := s12_x_7) (decHints s12_p_8 22640 [16193783395932917259,17603760860486034480,11651298349172761569,11664396991059936067,12961540257380768685,1167632543307051024,76579748289299168,1591492572408438800,72358933806719250,12878483905501880545,15783950163401093122,1004757609824836363,15790342990762251834,1202722443665024889,9379638067935191307,10461748242306777915,14509588707600800009,1225173282890716613,1156963575868175427,1288136150586204383,17401913056499346176,8584311749506140685,13668856026654449154,12732251238689861904,4830967197538704144,17298812212882759732,3319170611070224909,1598242478578274320,10389136795472371990,1382339111450382857,795730573241921537,9224269299549976496,2162203768207225055,10028956378880544348,4823365135324743856,12950294281356624096,10786366554464661256,674002454983865273,9262298371908960527,12734131014801754889,12971572832050580624,12361264732458977475,17503434430252878992,8284592210102356834,12325775704916528011,17945025414876230585,12819931783655901965,13372788784878565509,17884039912819456003,16181592375752104338,2162905458381883824,12731688244351795371,11095477481750003897,382973749357502220,11171654642295254793,4869715805182406667,1568872116063932483,796582639551154944,1009097701141821616,16183597828541602908,4291942741504669620,12199140831081513183,14036124649239698057,14049735548836776098,11212556456220625664,1189007764178535685,12324860005760483552,10511555464336019600,1005913504586858640,10995706444371499388,13022538482429003088,12369990468143978644,12734696163778801675,10090323798864989184,15200469737731559563,12324868633090072235,13897893614742100766,1006990579388160156,13852096478820994268,16071236268030888136,10415753775118744624,3522013116567446416,2239383089191990334,18137046515501962175,17380308929974743506,12762372259353459725,5552361865996996083,2247043202126295483,2103426333492375995,224690759009415601,3386833332568262921,17942507838794402827,4166075091252186381,10967317385208058079,15928661878864998552,5827822139630214992,4914627049543545273,16071236296651256883,1437791227241009104,121612632562015003,2242286903961010425,16837566995364941373,17718025917701033456,3766948402025456593,4471502881735381470,17968814927662414097,2173850478234398221,16073784735600574689,16075567064369143600,16094473024393048992,3105162533113036720,431847283051344171,1004775566791806449,1347333986059227582,16437633074539147492,10847309908386526265,7812831517836292319,16087776252730295916,1006948430771403728,17153640775931525326,1006852544397184505,17768531105678124575,14323241496640630541,4876909174986064998,16098575223893128756,1005640681022944944,4846791580746958476,5696479854371160899,14294496545513344502,16216055639629194950,2169063810243527057,108105307224916248,16075904629393966529,1234287695117752048,15823694255020413403,13331492570192018873,14847794671388586397,10524375189533094289,3763095829325459742,691285910953247892,14252024265274658969,9057044931985387797,2139511856662745569,15787328752919383822,7166103047720803761,16653772756150936340,1517606481776023312,6322787730176045425,1636696911705219697,13884609793075391250,9285176977861446409,14767548472561008904,14455579096376023065,16203697044908000185,1835094930689583203,9805095812530565343,11272704622786033447,13218931752653861127,12832178651631940989,13916810503632153458,1004600070749886921,16256887632004507866,11248233849150049776,1663849259737160129,15842274991309680919,1217119634291044113,17298888079185023283,3321983161814024221,2384117439984148889,2383000816532265234,626246712093962721,687644124202973360,792840038777588782,923483152078909664,16145545626082048782,11046782276419831232,16071544526516313915,9262016896663814657,16111922958430149385,16112472828883344560,16203912499104027344,11063525683860916629,10740528825388506608,10989224309607863070,698228372389239163,14990443630022953225,11209618287442365447,16184700118404108078,15856049249436428721,880815694141144512,9800054468599881204,1112422056845611648,436703584061356440,8863812739736443145,8866192916650462731,1770253592242991328,16694979064437152185,8863326019116415888,13365412508504521531,10444092982942371315,134836825952917656,827390542640324250,8866315912518269707,10681211427595804795,11076057455846199939,554078005215456146,45863430464801033,17503161925252006111,8863338810276793613,13550139065554746414,2157377061671418777,16112155561298091968,18064108532110757633,229699250005061826,12325790726352666888,13522935329054562992,16085900735739705600,16071382588963983856,76008728990292481,80484322843746321,99468286009323531,2315164602528106786,3761087489424625934,1215990987769118980,9437444298118332673,2159634982658605192,5479557549483884609,16098233282572340235,16072930733797282800,8680570710777158401,4846755774870059159,9529410163326189825,14251742730436837656,2157243536481259541,6050887443053349793,14711195499500050,10583741704653509825,2405312396665030785,1157708851878318609,16135272328930092017,4580249128527728145,235366002572939351,1305464453164294220,13970320035962425568,17768580754747427774,17334448434826006285,9227878020912889885,1360573998273380793,3611308703518626278,3670857212312691167,62906233952703224,1946664562619169497,1980477417052639665,16203696131017883516,7129443463159930648,2159545849138770143,17356734503118298978,9376777956846014327,2069650448104618187,1738916194809157230,15784562969322715160,3111426660635775072,49551750760292368,4313054103562083086,12187267988382299194,1991077164914187786,15780631099091910939,16150201845620080896,800991049888629426,133715722301987803,5057901036204815329,2157636667251425632,2099204926150742194,5828253788281008497,1636696911705219697,4612541175944981250,3316071750247121924,2450075873868513797,16167379367655124960,5620898153833176593,5620811197643075841,72251155612180498,16155611490973453102,2157523292449872659,5767704505300816370,11169031096463851696,16838959765253042656,289125382034082737,157063911849047043,17946566467456598535,7710828929207099280,4629753722547865264,12691671656715788336,425502684357880582,11664511823299640094,16116871212605029179,15789908424476631857,1009372230515232800,12731723425845993569,11664396992678572221,5989208757033931770,1216212761452853787,1297355414153859088,76001835121447088,16145881513370989023,17370384939053220112,796574940189954467,805582140331821824,26612502196666592,746255729839628427,1011971813287377438,13177717506269955066,4611880494731230730,2209893052917080128,12953955479844502619,10668461543279952837,14186597916058665183,23116164408346116,12906753246553906693,12966672984604541618,13888311663001466336,17356890574127677620,1219283688529849315,1004779088353706463,4746513769777798084,16155570680214069282,1157428695643787441,1162211282879847195,82472520901140959,5697335088963980802,6995720624192729360,1511613112663466270,15140529729229693217,18355750840509002106,1953379076273734429,1233530118620294524,18019328848376897018,16982718226485942931,4746531984632823103,8940128775318258105,1972971230400838683,2251768966879817998,1225103345039880271,16361598200076837184,1153273223959163066,3322040101408604439,1513516328753512927,1162328286436200993,1165075510553076496,2036153766746566627,3594453229495393777,16365555343448072798,10232427959220576335,3512494477468239108,505016688704686862,17590480831835475970,2335968185290853937,16149386972801393454,4891827501778927153,4170577554265100767,1235377309123608830,148636469548630239,13907711612004991089,1153204276680597519,2162911105585852688,1347105282543800081,508943046089244971,3474368989889581600,2310277349089607600,4846738596599562498,16213262463331598592,3319629430001439410,16236916951960641819,2169118596801892897,2067400598834176290,13406674373672324910,6980936701961169838,7017137088845906182,5062964775164601187,5062929056746579606,2500256496483451667,6960601731265620224,445857927206284129,14029803967396135987,1215989568355307526,12834698625730765153,5899498920956273330,17943238178136535047,6989750577626383645,10511566525859803616,16157573558870073488,9965141772534974882,11075442820161509760,4846721120144178075,6219199528853608512,13022515951638168403,72815022660751508,17943260125200582960,10449108561850053917,4286186260605735392,3216977897682296891,229749758011410988,307726930112872676,16181717894815580211,16193725566038347921,14203773302489057665,4481132453885070229,12889320347118353972,424555404102349058,136249217857294360,4662388009480884267,7305089502823058222,3128712437777655566,9662039886963827051,1589999246934978846,10736910450603136534,4846069891562013587,2742202235538793262,650176574887062380,7785687874042916870,496836284899124320,2159019044847440351,1013327570091640342,7161674904114333801,7302066049304987136,4783350047445213062,81824221999101510,7016914331684441601,3486663527973481515,4991119806922023939,14029241018333656580,6989604290644283398,17320937635658719329,6922035011699209501,4473870091130365462,16221550338307920230,1253092949996495282,8426629000719635990,7066682320284967446,1612682318033512139,1023520399976437270,7795174625211515716,4846791970990736224,17727969261961560899,486503529325164061,3469513408313843270,16432348890888593441,6966579402137026736,1590217198870267415,12876396156349277446,4684500220001346230,4746882175683125358,1027927101583657934,17726203799323819587,64294362794075677,16083535173557879342,16430226615233818705,712586890232152884,16149698115590746398,2333105468834176869,194250723844743266,7162429922044141666,11886795882320039523,7794442513667973222,342555485246201345,4631108144545095718,12891023967405492080,3906421739837481474,13039716286555501622,1640074161711091814,7018426940271237934,2387222684022242331,16582923871164690662,1289749889397693936,17731065433633678862,6995812859332925092,7016913978535273697,17732384868196770785,1305506305346527668,832657824059494932,8167525391631692003,13164328135817253089,17294113964969300502,10737871244996051140,796627771912628996,16069167955102969827,8205302962319397745,193670389054697748,1590358575240360465,4837747883032838174,2382968871931024198,1374047647002791952,7118527166352915,2166399650830945817,3675271573508632875,1013312876431082308,1234514205516766736,10453101094470811906,628599091344252400,741769735680202912,63895331316936752,38032072848376036,40831475397025809,16157509071415578633,43802110966988928,6004706524018346377,10715393120549421123,16156999980151857296,684574648401408048,3461106334270761742,74594459491435273,556541428576037646,733009926541711520,3835237848688836105,10789130008433538052,1665751962245202091,410672629708051712,1009096601291866163,10974719239969640491,650175599029924915,16361624733357448705,1293924105188802575,16433682323084431583,17876230657112151569,1402610782701692701,1157461468499539987,4834635174732924953,6778021966046626115,15500810488556728619,4626042555966096645,1153679196984389646,17299769904808726542,16145441026742433565,1275329150950707221,1013923521261081118,10734015024114987487,12673444365290764001,1153168920390268144,72252207781642496,4477670180228439585,3535855676896173840,12829363507321443347,1019222064790569504,1144478424579355243,16165354263766261248,805583454024622672,3666033588223088112,7721053292951777344,9358249320498987490,2729302458476535280,16186344846945017870,16149382561387322913,17366073689585229345,1167631918104110877,1581469213971861509,1160525185310982658,1215989496238051552,2382984805451177488,49788145872658462,6774081381113799230,16653813480723185890,2162263488649633281,153657994988474306,468901405775749152,17366012233217268496,16113916852123633693,10529433257645181313,11005159260086470912,11532198753410087563,746090518575859184,5469654709793983247,10655675670277174458,9230425961749256624,2513032784710973023,5807802908940445472,175766083462957573,5446175288500770050,1193700330020276509,16113915615091101792,11574497471109268625,9265587217117520352,12249973439343532458,12273716965232257887,1011669636519399903,535964665328079327,153210723804271136,10417072847340972832,17922389154791658208,15418497599368944581,11051430922745630873,434961627008176607,3319347588021596385,1388871284528661315,14101088269489948227,2157723060996607505,1274996645769075482,3612193738478125408,2312040287070086193,823617432281281041,2260543890545242561,8002353120074220302,16238654373885227280,13187137919262044592,13838173112839005725,1664884501822251169,9060593153674688270,6493621639873697306,8265972145628805751,1358692748204564267,1469408357719411474,14240576669056961299,12832193598280310257,12695606745317422770,16114299141246540573,16225109479943810945,14114803627727892852,1663849259731829020,2063176094772273631,12876330223961513457,6860654456544803090,854289705468496137,4846942800761127387,8230031927627833702,1135176966424784754,6565682074072325628,16094639641540866527,8046558120793569457,14636120149987908465,12876369753764794139,986815397010530338,5917738088765972240,1130930861082374224,792651199082933024,3764103295209769947,382974704597786724,12880821709095165705,1612591822857247633,12834837895484281058,3322749528618115762,8516701831040238028,7149202798336676066,1329321339645276422,13969927614297403766,2323332608636907796,13969922348161312606,1018207216709234214,1282419659575551482,13964568198960845260,16312426403514621484,144927710494828449,2369228990753857954,2310839491002173201,1238832330461745681,8825385644561850743,7354415579908977121,7070905243619869151,2335611045341634566,5071301057651551019,7453816104980375110,8825479309208643191,1504227301087426070,8143088750348537872,18015246744098644480,4846736453419449373,1513298640180956673,1013328152903101214,17014026067452747616,4831906519696237414,2838998517576433987,2157722740896884262,4928140983120864525,16243405699602802535,8461948897930016,1402610781846073618,1810748733757717011,4846733099069739024,1976814268134064400,3106944351331028817,1155122586827362993,289393661433766107,12826406898639307895,6946299059364561410,14336755178261460022,14030615776433538406,6845720544131715094,2841779546257485828,14010419057927135484,13843628735470888705,3445186422169970417,1010870612300559728,14114860102802417445,16289093043567927823,16317139782608347652,2440966533032249603,16285358134677135646,12056169325628102161,6997047075162808912,2168668646706373142,1952153969089475810,8422436394838400503,7017001919332819570,1019852156655596258,14780234430441524775,17532334764364619127,16345519984429649748,17716421744289338865,2728849180485180901,11664140644662703965,15122849432994248156,16102475460743405055,18189958602406951617,17450918531609599517,8494315898800324125,16174926411710988047,11393527479061717104,6964539411248151041,1009371948467583489,8104049537325205255,6125019128197677261,10409143338910474151,49803961616601232,8206061036669595789,12747169846443175966,2196289396358111088,14155786092919452096,2159319755230661018,8721510731477880814,2316938642614612519,16173035487447650562,505013572564484128,8744616063046428583,16115983993996474282,2160169821332273121,11719781366810441726,1655670026604881154,536671164422135993,3056720090600731150,6845647838925328528,17428825695913373704,5340692953286974962,17848292449402791802,8838765189243359005,11098789087629144231,16126578802152665257,8570877476599625201,7354845595758490079,2441402461075217953,17395749457659105630,7354745596463397661,5630573629858211345,16100899093943054887,16075458003008912353,6782814738391627424,17983400223476449759,14636119750621657373,7720882894417960433,352034064995347234,4469542280481538398,716599075691159339,8591632238253187104,3108011677884768512,11250009503233962539,74029044167942155,17357326035155168046,2159968701704679197,3550602540566036927,2158632358614102193,2400681513310908367,1585796077459303211,1296788138654440976,450361073792451295,16198427723335736836,16149943474161369779,7061756367536743953,3460561301227560998,16145932512118506241,16230412314988260115,1234287692969222148,5773702821729800448,12827059949288534496,16640812915511229131,13740516556535759024,12971215763461031803,152567137913471483,18070465003952013831,482002818040283181,12745275103689514498,2441074156289393408,18303227048688839424,12887646277195414276,16189230897462110115,2157470572812975729,148865494383911071,63857465074263538,2441054497638581474,1187276779398750302,1288115402959884384,6782445240407417374,2341351402874470752,2801348782185349599,3017412841801916430,16293462572550709534,3675856696784236821,16085472154430473286,16216929180069376258,148944110992033280,307989704212553750,17428670732553105732,4256943178251284762,1013558073754336187,2312037731307422048,16265697917846925841,12685498718116425728,16163425500843487408,16094490740686597617,206901707344447490,72263873767484934,18406056037672093198,7133739960641811725,5766120670092329776,721384494883684832,4467902908901802672,27409729239133686,12876371938571849217,217228510577754914,1234006162660254030,229699249892306946,16145686324052295761,1950307201294798354,2189050347798863351,17358910527036879377,7354844507653222445,2441384798559096353,1576965717139269438,1310284769076848150,2171826883181742878,18375495583562269407,2167324601961546029,796612753234269154,2670089767077683378,16216935721589697294,1193574993877765665,179864155122176096,15659149290501959917,1359823334092643885,12795058525445369335,3312691166396362224,7139895454871184049,3175845904081249044,11592003923286360574,9159795414380256763,2174696423043444209,3310692380715131361,2512883411326460418,75612173428420129,5972426378562117894,2157400486466949346,13442027740669348425,6124921815551728547,16078464136545350842,2382411212283446050,12875826528151371632,324010726502047746,12249905269798098928,13393755842232887167,179872749516819609,10759134861783803216,3315914992628878155,8215144069356879897,3107494293465992706,74606302824734752,3107486002158108934,13437526340064184864,11912037303679237027,12108348977595427884,5956775744205651722,18064102276752855186,5766218567862780205,5425594347029716745,2379590609043131913,3107486079585017712,10953030837591869728,4830973767903190143,9308367665268850740,572013086338340113,1953173773588566546,651191636814004625,2125520975713799705,2383000269161894418,2451371358264820261,17366461806419120864,81084585072415533,17299733768076726539,1157901954404356397,17866079751250121696,3522432705594073617,16721884137677267234,2171264221195607585,16318197399871690257,432636951485621596,31772209282711297,1661860693829295657,2765603865456927483,2390833212862692590,13920047978034673378,1891286379692892895,13256485656334571105,9159898406902963327,15613981979901500975,12682339616875393035,396843449119867064,3665653776172327647,16769209146117131863,13417031493454343664,12747638743430459624,4878308530847803572,13245981447425340475,815346030923145075,3312033272786205525,6565777346621977331,16070019887321008971,4818609906107330882,8439165756751486547,3310260203914993136,16088034278948070706,3312189578180162882,4818750643672113028,5464042764872461819,5971760109293068107,16077378235642752496,17430413996488700754,3311470321191572781,16071064614276882293,18322339556215883649,3311950380633548044,9358199031250966181,16545715968620253448,5892166201052946193,33496074140287006,136558245312477175,16705308932186087499,17801337829396393458,16103266205827462445,8391175200186462306,8711550150341710963,5412890670633725431,8453909672078107359,16512284668086415911,16070359555270303489,6016535360041847121,8515733374936330270,18042228893308969695,16077389299484964397,7124666220576816482,1670257002794579839,8277367979593648971,6293549533343722995,72533540846166558,2442391435075277062,3102399656922047774,2441265810045427728,6133377010461959454,280743998778441296,5184453395039142640,11665370117300945125,5425607060315179656,46360607641471146,16090036595638274831,12948050911101495376,12901418251501907448,6071893763699707459,9668649797828164420,16263538028353502011,12950392136543572912,12950298300903568309,5450863234481955304,10740507383871109707,10395789236413088595,12949441614476688137,4254629769078159957,3508507213242228619,16076789723463476283,4258913970753354338,13127864524616699419,12950298312932833464,13010718503391000760,11893433286528661688,13311007584346486712,8656824542728073400,1753966754156128270,13308743889889438593,16767903665306011912,17895963002687622048,10085580434693482285,6379225404979341451,2895245586091548552,3313138951718746187,12158041827787842104,3314572740986780219,13239075150736239176,12734131060541983648,5971625922633026096,3030389984745106046,16769869728950302898,6320057332087563185,4991130026758038795,10039359955206322149,17310433647421753135,17370216834306404405,688869908455389229,2200933051024789579,12949453896528998629,12949173521094128565,6609082966807686645,18251765104068297439,6603309483521956861,16116750649058607839,4183362528842768002,6602886665862085155,11574433226970508194,2187527542460294586,6534585480164780682,9477911880913341349,1029088150688030523,5211036575839298360,9287187865695437908,4264496569056999458,16900385988503189643,12723477811407699584,4050572478035741572,12289063036493825366,16116146984151713160,9805794297050071442,9288535914192339171,6593876845748455458,6061434136818987496,11553321444061346468,17562502531856805370,11937506094247201069,5425611984841400315,16404965471943274730,1598205718809339040,2495243482655498919,4296684435462548027,12562462762690390587,4491939166252314194,11565385178633744256,17873396590324614239,17406382933002203320,2274241432901379341,12270984797091789697,6506377304754600584,5425668710524844558,13023164236667265567,14635374069838127604,14648913460948295627,16099450237604338446,13055356752409966930,15649441987932430923,8987536354044463947,13020518652014977759,10105982110486629884,9763709803303701130,18343103333703397519,10369870170523864872,14648952822550203054,18416027759131015823,13599943688001817133,13597697796541821668,13023489663564550020,6764418796575788636,14990944538547314702,11664508348393983495,12250065924632087193,6574007041585668319,11221578956944399163,4846733683058215867,4828806307992340700,885885161051493193,8873795507048944065,11221573410900521275,241993391268215566,5425636060783921475,12347528066394471180,13380369983599254363,11172077158332938683,11509812794430298891,1274995038550887921,12727062091964911760,9921634147759784169,17873811010745842444,8246824958819531309,1551587389670297080,16135130857959036672,12864453296567663010,13892401675639988657,6542220488875817904,7926532325622274,12392692016986409963,12734403733098109947,14611690552474779849,1953201574061558266,17704740912200830978,792833213180123993,4846806432376425371,12394417378924629179,8864586059520903880,2164465261678889397,13021242090081749771,844906102038216206,3312884650717780750,689063035067472378,733964130839988632,12723993556315802523,4625367241796683008,49575744226996288,16150025940219464494,13483385025083322511,14677455150429027084,1121662057778454016,13443406382416735737,13527577277533936549,13046008416516817884,4122939474953067451,9852727318428713147,12298394289985242043,14188749576464413362,10065760134792710576,9738797267488869390,295289876458604632,2110926761983208324,14533284232117821672,3473832601468836749,12814069699775641238,12935251298690788228,16749575597365901451,13891828696813873953,9843631886598614512,4631121515012012987,12736180590509422860,18135919474052609204,13478201399393975100,12442445705598176184,1031417773738341034,3822444183612142560,13498901732718740236,79944751791747125,389013787883129019,229758366043540405,842186647850913835,6168730670783663007,3748173797219141819,5768746861044433968,5781992849412083726,16208525716537693627,193660788575870721,13374288554691743233,473124527582088121,4109059193684134296,13398377440096945856,17336774509968612507,10609927991126657476,16183686987005494019,4467822641331372720,3312881976792373752,6365007429750579435,16861116730368487938,16174398925425149320,877637569174244897,16211252768421492811,6161144998339054001,16937477458086724184,9227400708931210059,176205901747806209,194223815788509198,13374294036143754754,907962449640828409,11046254535698845920,10416871054047743232,11033057764204273422,14527370786733029872,13362341168717806480,144502222961546420,43202208338075794,793202003437290162,289075560763370992,9045545266971396,503842544886508395,16941980943002639547,14677759082156376095,16941983139927866289,3312656524151328440,9754531307045514140,13258870853891295224,18414992362697711500,12907241962799734577,11494487712231033550,1983852685781643766,16126314937633136619,18059305624705875394,16273452793608452297,2889894990466247552,790638988376596459,17478205498711310984,13835074739208617005,651052410071629320,16163507062369552649,10376525396810381236,3255526083999751995,14579559905709689257,8863219309146055362,10416838562359769936,10416979930012225680,2196416510831341792,12819408908727285680,15194928853351738867,793363092905104454,10860757103731521977,847714924619377003,17857580700081559996,10416977476895477037,256868189416231936,361695759202911753,11109821401186007854,10955185051080328616,2164317190620222208,5621905276841885961,12216592348355443579,10955006792631472133,11575342378777612512,12889390438230396418,11072804115132873623,16116695029018304522,12273716965232258258,651381666330039007,177055458812037385,3346704255983420021,16073015977242060555,3310963391690035154,3310638613196650254,3310399842330189854,8422539711288406062,8225668643785482286,16186095559749891947,730154473638334608,17849137858754032174,4296555188266425901,6125156121772198587,11531434818489467594,7434867964543643130,11398035957331394789,4313890877583783653,12144700441290639902,16090036810396513466,827390246063417696,3716666255758865475,1274995449791754689,4255474328922722448,14102363119350922107,12635680739728476763,10682613715089886710,15194999161298303795,2023035633533433779,11025123165988958523,13491476651580044208,12746233352939121829,8897840693158066101,12662885166012215227,13238243937098272250,538462740547847216,10385777596364298503,13406788908800403600,17500860280995543975,9779484071083358339,17907869829988146958,9423767787711858753,644823618475928620,827390246070135306,1953200742897693763,8915899908643400194,12299099658916963707,13437610022188272213,13067947137170649575,4913621463466998528,795735261279608579,121609332315503024,16094525885877473281,4268945933233274098,18279921478159545788,6319973023649146346,12686176346123064589,51711887501293488,16071890075506705467,8897714081940309730,12895969627893402379,675262524568352688,17329020070971509119,15006062072349794365,5901888899230928128,13563641667501587214,16085657458830982203,8087888921423115523,15113813787644789727,796574940513981920,8876120243442025472,8925576896045774309,13491527447527246702,17632914978417363787,11758963207176775181,3765259567514009082,721186354749908850,13599647924726641130,279148022125476796,5666577455052577454,1042622089560556424,9302541290505830952,3353221329702300456,9960699808764689211,279126800066314474,461956555565990607,3765919375820011782,689088893882476402,11927880965633391739,13972419209624347336,18060630905574886027,11795959060742803773,3058193596439282739,8866074887319588002,9978705370001830842,12268154974153713066,1025689586594138709,12922285986555343802,1160806308887147267,12696496448553037904,16085518686627037442,4286084871197275411,17917752794356726613,11728158735978258251,14075212303767438128,16347788677310591755,16072133278689460481,6159723333553096723,5767470843063675018,17677672368225105232,577956572901930331,360886136461133313,144872623242178594,12771637063553388112,4465240395409775349,4289884622025389505,11927919947032713813,14424151362873479893,578721382584918722,179631587104841634,9268584105002438018,12103998354342576256,161557878538321392,17631401200530301919,4753639543166054225,3255437480121482744,2584934529223002282,7893677711446322597,9384932547367709119,2165345223530959576,17798806682101372194,144874195266842157,8910507231685107466,11728158950641994378,12273898185555248384,16151843534412622527,12843688777781207072,6556042453384091365,5425617680070766815,13528719046012995754,1215914356341863604,13303908783521012651,2584963525766447521,8994497295419228077,9378995674217243359,18061871747906523151,13110235814921171517,4249147316992966570,18062519870321729483,18053716541272167229,3168390028791052490,12144698788340252154,18354998815703911416,10085993007708521277,12735045788847830975,3737718356450525946,6558297325923142070,17430569027560349168,16533626759267327533,16509821864155212464,12996040225719630515,6591356563136666437,5815566649962741239,3737824187407607221,13092497639134223147,4466501963824219316,17527444823538879443,8103954885063999973,16563520380842418911,2169750180191940081,305671976590029543,8299711577393705445,18107650268690936692,8233669821795366629,13196241065727812910,11194574638287337334,12913284969118018315,1563242971992970309,10424613854963141435,6561370115451599760,13059462946771131307,18284399306231993781,4853530589998044941,9825463141168418885,4344649121181054268,13273198453850872667,6565143540394932922,18067229060103713713,12347528066395515858,18065550808688864091,12369993564106579963,8612313121579877131,12833881424823158133,13744892735394482874,4465419346086953194,12370108611009742948,9622037914136808952,2903497418186416107,12896948428914555685,4340444933033362783,5470571449362918235,840953821784697675,1953199643386065987,12360902937078839986,13813050213280791723,6571687933101454783,1023923894291259227,12838402624864068420,13453864364679955893,6580820876745620149,13296243158216455515,3765915544710004661,1262209956163430258,650915041753870984,9634266922371264137,16135136910537931790,9670697670888701251,9636208523978618934,16481069657009535147,4060901672679893888,2500257040991138883,4342948782376125880,383866156563554299,14605177753473775932,12370047030255285187,5421300203013233544,4842429266857290571,4333222271912473140,16415544756936662844,2146967700966704561,13597701205433981771,12811444301239464380,3223650111294786340,9748925666942485067,10284832727405109963,13324900846987558447,13582725453623913358,17496426531500297396,17533603978920775643,2089591117979577132,17605661570003356491,14649078778713298237,13279791264891292619,1797248582958173068,16241455748050302127,1235169582345031859,7219609282578552402,17371986142287761700,4256378503885545788,3508603948732273631,12912176735393633092,432593014929169941,1608366871316985265,12759174800770994469,1017355423534435857,1953396715956007567,1950534843923280305,1016425593263168273,16222776340177300705,4392101512321491296,16376463794481541345,17357190670696985668,1953188671145418552,17645400257002253873,12889708896483744588,16375986662537040305,16376300132656799920,13525593202370764565,3529506951750454011,3538451740709837755,16074949457709249774,17434909657888063059,1011930513844935532,99098646679761329,7219610047634022881,13975498749122982196,16085481536412290833,17420217021944959331,12745542375757122417,3106162232167324437,3550055066760190747,16074948730863465395,1563668471541207907,1159114920698784542,13484078900122292766,16238591964996154801,1301788442121789796,1015014237263761966,502398864804745654,13816950136534266081,1950369876437701041,12745498437707963153,16216929948801617681,2314862431960136947,793199800152686768,7710731207222362288,1792457803290511024,16149364969145753694,2381029474341764625,1302406793691967777,5061466629033996555,1635124789172855775,17410882206051672427,8175407018348209725,3545205794923472913,1685436212084688094,1757493531213961054,8581014520877801262,4552565977743044081,936239834015876063,7196490135262818673,3522995664146575643,5625915357770166756,3693850962323117847,1023500414138532884,8133912014561866977,16590683654078722273,3678951674142933985,17811157595046819300,1676429017478570719,3761688987579788075,4463383219505927956,1274819622153687303,8174280861742850590,6782721966000433169,2399892051579953691,16090827534887686689,4477054886438903651,16244731730877014555,17444236977346714480,8435085019875055421,18135760367683780081,12764554918773922572,2383103610320526881,7045386771851787761,4463690919871126369,13940457098591564103,1294810667343221956,4465038547824680840,2237748884324659575,7932893332979330583,1473911917275977238,2271852668398278446,8147771152927912216,1303430039994051362,2381014480738049808,1302406793691967777,1635124909230305547,17419889404970869099,2166707585382704957,1954141224496403938,1976554334347926289,4463314956403741105,1018343301041152390,2788207428021135567,8970074729447743774,16080153003609710875,1277126596526733730,16319949369532883227,1865170991255524885,11140284941421584091,7138400155464307170,10781814191844168804,7714144557031465887,12815856827477665458,10242898664281095725,16184811919430611935,16288150977469677744,12856385114107871410,2162821070866874918,423934308363669986,7354743556043432478,12262726203340430881,13905985004245742303,16341097941317728753,14177696991540289041,16306491961320934164,10242420391760238101,3275206743238435339,3131091486543866830,1019698539320102702,1980594391779996639,14624489300501337697,8942809796983239119,8486125532511259,235366615956213771,12731688606294242271,17919840625637371984,17703667993464044813,626006639020930877,16114923675113765646,12037542927721537667,3129254572042416,3476849487417200725,792827392612659232,12745222589504299088,16767429584340975112,11940091675274853281,12037552954935321056,16108364513869897226,17815665839560193922,4465800319054338960,15856061848654748597,4846779462702652428,9502460540208055263,9502445946213429638,13367773840950402296,12804187811432304135,17308533119714910225,700785396800333885,13033567052523114523,16175523291865824757,4465947655838303152,1008388364006456008,13381806571003556039,1388288140431634618,12745392232375223263,18066490835050825045,279042151200558349,508725958027376050,12324863143867309915,16105034855693529312,2276951879488500115,5790134586964381593,9408964416767234224,12731881457639917463,7752587395812229306,10417014689215721513,4463166120617087120,3362940495129141040,12730456796414366687,12707850845363220970,10655395705642011029,8019935708331506066,15055674845217282034,16507194358021832176,18425563858039259312,5860664446768207532,18144815387771348402,12777092709734993825,797338846121560914,17400006745638243873,17298803056650717501,12762584591143901501,795770532682543280,12804027357766776001,9259659172187674641,5859712328434537745,1277120094784266533,18234496621680336591,5782047637399396097,815346239432834554,6779100744312892949,1274995327489847477,16222298545407594843,4466025876064178466,17333374061799268192,2185335765896917094,14918804837159960908,3760967342911526506,2203350224987635188,12822772743769191863,1319021563809670111,7655540311488277291,8808460404993498907,5480338980372156673,16203689439186436428,4466005392006242064,18095378507390384744,1775508260336509921,16069425257627926001,3765866173296917155,6562326645291961435,13747442637753486875,14472385539451403765,7560560725577352638,12787328020859196950,580397707760909813,15725997083598172385,3533941926748291303,797338490285147718,1635570510562271521,8579750992292876839,1769982791275175809,17671545365990550315,7934992813345806097,1709465640859735574,17852745196837630231,4463373313650686995,17685432263139123178,12639909324700250614,2899739283794107391,11600854686117692383,12789126905772217311,13956853015877439249,1953291278934416151,2368749142422526844,1612594749161479349,4463546476343178849,12961114790922334507,8880525292647611636,17446028853277342961,17444727560347269693,5828141472044718653,382856927586746382,4625208972229479214,816595055763533888,481920393171494155,13022637595234607211,5456988705800305076,5443512738722942027,12685238159323422539,2319424452523920903,2308990158128603248,6404253910594946736,5438974329288253502,5425608183845124939,16090037292562521690,17302340778577996723,4854999153704491805,5639425114568344387,7407082139420845107,2157327789906047967,8062305534824747243,1291193823977071440,6922116198291190751,8574945147295854608,12699572490309859072,798475339789511429,7164683733720674679,8173560401042367252,6275503487479563231,12876397237317739787,13020439929403699894,12961232960416374668,7833467577257736138,16950970427049292767,1305116676208970529,14634248167554009986,1612600363047590690,13798774682533620609,1274830179196767412,8940128775317860635,16247891361837882139,4466639604592023142,5461490550198022476,3328690753244114147,16303614483982508811,6439089713230469698,801145826388127970,5783433646173106915,16366761809738355424,2364358047949667881,13799837790657438654,18136096149583297467,3594554465965882233,16288110487418375150,13033995896155595332,805652516126747430,13566874515334196,482002816549651714,792151811168435778,16432260933675258336,1374462184867971250,1302963162426840338,2203352575105216875,4476665857576944097,1290300403176508967,12745498179761594910,16293481264112090641,16317140950744882962,14114017444114075152,4846069891561688600,2381913902617334574,2157529766044571313,936258207674851644,5630838598218436065,18375776418588037855,7719850499937457213,12762797953690515170,1577116587523248818,14114015585802413154,3609268649135838569,12760405704144129278,16360220858031215282,373241325333774853,432519501925346050,1590158924926935950,6945087283202503136,3542972925812367374,6992680856525671374,1252359280110167574,12876373161709462294,3311801995196019382,4890629085974421273,7937227272552644158,1958522341485011169,1013893078461845986,9287112797669690902,2441248008950636830,1019904932411482446,17989973056142846692,4662039301316543805,11499276642113760835,12856385115949096872,801161217937654310,2315733315002348260,7710411407636837166,2309827519599522411,13700178645663080478,17623393612387856868,16290995337007426349,3762163972576502833,2730516336797299764,6426073378505629170,12975960353970565855,14114151475913363391,13611037160024046349,16442893198294715968,2370122808557784611,5899942226648263534,3508553746880782398,2369016688050244350,2335968185246999877,954183814804869605,16360220858031218257,301270936479793669,5899889449553128194,16073880380439126078,16365607350665548243,5841176482018259205,796627754732752926,4412948060096765923,1306347710715286241,5625529341261320555,8042885586209457119,1013786329102355992,16222285683072426267,16240281667996827120,801149122249628855,9060311948636900,217582501517671927,30125204214777091,12541893701054161954,7376119891977367524,16432260933677929439,7464578269879419058,14318845804378559746,1063376799259584182,1431873785038570207,468386448459350021,13864564409310723574,9250459559712548358,1591193891034300864,4898562780159161910,8530488818604000835,3553716597793187413,3110619705492399154,6944951034136191330,4846069891561711374,2387243386119537454,4766522212443665963,4695894392372093278,1590159234545290494,17369927561560371889,14655110589531447796,16599491931739519647,1607246380923698674,1951854903061537121,16578255239565939046,7359275559653828114,2406647773296582497,11457175666151186790,806428763349049099,2411810784678032099,3128641788219836752,16073373461315264875,1165026909624540115,2179130750256853475,504971481237883659,7710731026817155598,4314481636376970928,17374557367473016062,16244789396107296061,16365537784326353153,8147328260893454520,1446801244755458017,2408136148314628370,8147668263474037217,4833284079267947025,6626231491194065474,1374461132864020720,1537129639146902805,5842594981888463077,13636321196140311009,1958522343839887585,1234796780288287201,1016528659530333718,12767671732424974283,784767709364588060,805652525687760158,3828306455446086708,16438256316371186405,4485011414031028335,801150237214498662,504969605450609380,12712256585868726798,4746862528628146694,17754847654537661694,235367936361393725,3893010164433277407,3761686444943229764,9096697432480429108,6944060129014964070,136627515870437639,16432243336500482091,17753539766167594046,5931895288402910781,7740388921387918867,1036922886383854881,9096691693445833695,2189330950966174054,7018471058175303969,1612594747818500386,16234219139125505889,7385365046514553191,2068865362943920913,16230449575392305254,3098694361554465,16519256485442494949,7714144879057944097,784715954145601202,6188561890473413390,2729219217792492126,16509670535280715070,16073350360598928929,1153451538200461329,4472604524792513087,1374744779555755746,16288128010951990868,7714144240297250391,1179961248075097778,5917770936462927106,16174397145115450736,8591493731447815667,13190488056193858555,16420026867903249918,801086434822829948,289075560769797616,5773620242664260356,2335968185247866912,4304886531611549440,12266448183355734558,11664511823299611255,2163714904844919775,2960660561273942391,16164968147901042770,2196685554281294624,8575107682596232841,506649975849711611,13220447750933427982,16667608887578279423,17973652764426701713,10321673723890097971,361821323430589588,10304959623959909634,16109421409171220827,8111141933715227665,4463306858642315015,17572923219358506754,1602714067257343482,17572827209221765115,17364604712398748428,18129797760493264189,17239214172520777840,5617959395066377183,1612701019975749648,12876366453626185042,8645541559346902818,1689147215026288635,351275404138059286,13198696244260706162,351030149682056690,5057839731186073525,5479496965772357958,7722302317488393227,1612592976861686571,16946474282571732849,12876349002835825631,13955798455467593234,1663849259737158852,1730753830254413023,12876249066254650865,12980464820528644114,5912684334151612283,12759279542243304741,1256910983020376351,9228633386256106719,7260197050425696518,12876408251445564710,13219108496948815650,1469334227362661999,7855649281207787895,1255426139713790230,2821309596924240888,16419975308981866370,8422327367130623615,1689326506019463794,2482174860261717787,8566521666124996961,15051718418035056863,17892595684549280761,17315775439186190260,13384552951102110898,3404149507682614780,2868684372874097631,13392807863379825887,5616557043123976668,14637284687208116864,351222695426970591,16126023378586695547,1018962367763837716,2819840922827743105,9809930191658416142,17572815384956858850,2888940272268484115,16298612774999101726,7354771890179020305,7937398788294079458,1230641549467915959,18208302595338019174,16221452102723898413,6785993941548342817,6784305768027021665,1158341955350028176,4463342039976775942,16115356732296667282,16298885793715000596,2787977006017910021,11042245873590411883,1504077069024616961,1010799589389803046,16285264949435969547,2789610594002404612,1576437019532452459,2167324601642778850,3450353275136508386,16302485384566156816,17371476943964348033,1243331120743899612,12763776528955879748,7721053096067864336,16321412255908238306,16321412230142840312,17743923944247469750,17343304020296864004,12820887350936718251,16144933945931275820,805587225546907767,289359577560937456,1031928298974151171,13483894960816137552,8623473619260429279,8916763000626603436,16567418442846460615,12776136787442400947,1012206964273335895,16172461653495918603,7712045063989437728,12817313056580689952,11868315557557674467,2187143357252609914,6332428264510934522,66446653560635422,2656942362676106463,2584818044492645888,1017462833065144411,16230499654760096735,12762762300352775730,12876374422449771088,2166764813057176246,2471896826431607269,1179960772368801361,2442461872522155490,5828338663341286750,16072918350192080098,12787709793009343764,2820610653996081425,16291315486624375373,5457228656700088947,5412395526538535393,9299413703324997090,7353840813234856415,6783497335108395537,16253249023736209290,9345266238611209761,4463421608376866879,1246974987120837098,13975481501557854566,4405201162754907938,16162840592465179197,8236514287280693474,16105520917883268280,1289737151240448292,4408301822254260001,2657101565079761378,17519529340000059306,1612536624153510429,3327438012515552801,16934447170683010746,17369858693876556257,16312426382450883133,16072803571551194614,17086080713806166337,17370752203300409570,16074259646530971949,1954035648194261843,12732765838665454306,2656857788026855697,12889898189714312731,2788446086588214817,1013558411388904043,17447338451858759631,1216813154414252621,14042216138878096910,2467431996304080380,1949515140841942561,1015018068157277153,16315149634452460258,1015014231693676017,12889613390050627094,16243127224773975585,16086331640470626656,15865601644613738721,4477670210764223455,1255977690664603169,1216571468081663510,16078438226049114591,14631671692392277540,14646618577469285087,13829176762168565739,16086332173062110908,12961108205446767475,2656872081171401490,16285946433800109311,2765516252420071701,4477933602002357102,16315176622322688619,10138923501764785330,12913192095003587807,14636999943757962420,13164552006870919970,4476971731734564390,16107347590510862815,5133527302765065523,14648823876227371234,16342224006065231330,3026099]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_x_8 := toC16 s12_d_8
set_option maxRecDepth 1000000 in
theorem s12_n_8 : 338 = s12_d_8.length := by decide +kernel
def s12_p_9 : List (List Nat) := [[2,5,3,6,0,7,10,1,20,13,8,21,24,4,29,11],[26,18,14,19,28,36,48,25,27,30,32,9,22,31,44,45],[23,158,249,326,35,37,177,183,194,197,273,283,401,46,159,160],[161,162,163,164,165,166,167,168,169,170,187,188,189,190,191,198],[199,200,201,202,203,204,210,211,212,213,214,215,216,217,218,219],[220,223,224,225,229,230,231,232,235,236,237,238,239,240,241,242],[243,244,247,248,250,251,252,253,254,255,258,259,260,261,264,265],[266,267,268,269,270,271,286,287,288,289,290,291,292,297,298,299],[300,301,302,303,304,305,314,315,316,317,318,319,320,321,322,323],[324,325,327,328,329,330,331,334,335,336,337,338,339,342,343,347],[355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370],[371,372,373,376,377,378,379,380,381,382,383,384,385,386,387,388],[389,390,391,392,399,400,408,415,416,422,428,434,441,449,452,454],[458,459,464,476,477,483,488,171,172,173,174,175,176,178,179,180],[181,182,184,185,186,192,193,195,196,205,206,207,208,209,12,221],[222,15,226,227,228,16,233,234,17,245,246,256,257,262,263,272],[274,275,276,277,278,279,280,281,282,284,285]]
set_option maxRecDepth 1000000 in
def s12_d_9 : List (List Nat) := [[w0,w1,w3,w2,w4,w18,w187],[w56,w0,w1,w2,w4,w18,w187],[w133,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w5,w4,w18,w187],[w134,w0,w1,w2,w4,w18,w187],[w142,w0,w1,w2,w4,w18,w187],[w517,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w84,w18,w187],[w28,w0,w1,w2,w4,w18,w187],[w223,w0,w1,w2,w4,w18,w187],[w186,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w33,w187],[w41,w0,w1,w2,w4,w18,w187],[w266,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w29,w4,w18,w187],[w135,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w13,w18,w187],[w11,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w20,w187],[w26,w0,w1,w2,w4,w18,w187],[w0,w1,w461,w2,w4,w18,w187],[w0,w1,w2,w4,w6,w18,w187],[w68,w0,w1,w2,w4,w18,w187],[w7,w0,w1,w2,w4,w18,w187],[w0,w1,w39,w2,w4,w18,w187],[w0,w1,w2,w4,w18,w71,w187],[w40,w0,w1,w2,w4,w18,w187],[w72,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w19,w4,w18,w187],[w0,w1,w2,w4,w18,w22,w187],[w14,w0,w1,w2,w4,w18,w187],[w23,w0,w1,w2,w4,w18,w187],[w0,w1,w2,w162,w4,w18]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelN true s12_T 9 s12_d_9 := levelStep_fast (nl := 338) (nx := s12_x_8) (decHints s12_p_9 2707 [15262732260722786788,15842214164586485204,16491388291975865020,16346361072628682451,12614774974993066480,6553101343277120449,4156693777497221875,2314897674076622379,1220493078857523232,13971395483607937551,12658195028609466438,14256977178858085467,13899252798326920030,1104524645389831750,890119598535741269,5909287868710391268,912718830463154191,4818922107482514700,860502056529229024,536456331156779232,3317762240777490439,18304410862823522549,13791958257491834124,12749692615366325603,2274352931655254560,10932410313368084977,2314885539945399008,153157709647061024,5472122114731418911,8219318204462412002,9365642215998169714,4746960822596976537,17573683600761286882,3522549317444362891,2368926527094157538,12890874031251201794,144680337589537111,144680345676153346,12392107509154520914,301182631726644057,918468246700277566,2264748792308695822,215925864977790473,5755711051092128047,7291156476454777584,1606460597236819503,1158566529358632625,1373069842635035154,7319868083388487438,2189278414234546929,6238996304826946017,1120060352683315169,9327783662384574716,3437084547872907644,3426063907109407516,17621385244472555550,1170808303810367244,17455697154756676363,4554249991748747308,7746484976299758580,10660451597517029756,3805291072731103004,1715611452776972232,796599961423153359,15878231709268959499,9281059369274856540,1391847429840903292,14924593914310997681,2170541640929074527,6246807494399720577,5874977871881303489,1765717502820994623,9301822953053221877,1543346448850284881,4675108176742390798,7070076237265314049,16249583335525261791,11053611356511105392,5707453049358724630,5720100522344666356,10812606483986337638,16259388704906535318,16078728025032733494,2157843260584637233,3680376708540867395,16073878628625428959,1384636378324547633,14654983175505785311,2663196339683529205,18211911871993459955,5749941123427584964,13597982117824164671,2176469205231015421,1023829166624824283,2179106382852546523,17654943015449090517,16396572379988686242,6889229770315610962,13501574390186637752,17674865798056723769,18185319358251389981,3562073475147259861,2667628373115789061,16074810997456707131,5899523737773918289,4089749078077273018,3547558271241139003,14255333165053723918,16079308973765119678,1593694146304216913,1529970778582151381,17720357029991110427,3694347743315293489,16941224262011664581,18354543338452858479,13578140376298353558,3494783408521277921,17545797518701883775,1979316327373176647,17528919265341715230,226062903179175709,1288892487500165907,14343785437440734067,5718497656881553234,3241278593597124149,17494935531978672255,14411437124601635767,6627924534683499903,6582865174626302811,2316222528934378491,8501757522914506240,4901011966220826223,2368929551194574400,1798660768483254496,6998839743126841590,16430293487550753446,1009384668472151553,1030713269788544514,6905415519028863456,4615704365829682936,16162932593938173742,18061843980519640937,153155676185960973,15892016265770178689,17901691963311660534,1433350789456896423,16068880862986256708,16078413769052388225,2314885534173756801,12175984683994583268,2158945521622948881,5268632366711126057,17429399010400651898,293975453002193181,10511135521013505568,2180049082411847191,10879113355501568544,2452460775480892287,10326210795440046624,17303393701544095259,17320622408645685122,16111942074478784437,14740809125732416145,13450772770830491134,16443842349048475210,153124724363362817,17571071638135505440,11664073626641046045,10352467253146017555,13453275793664424622,11664057166405990938,3602953681128853047,12258217850301980146,3522959378776716051,17654708803561010993,6508764628686009603,2450523367275029676,12650519123995001376,15716987518009920202,17392653356654796272,1009934285672378309,1126426633075949060,16145405793817985806,4575941032883043865,17501563325165924737,15564000326924049181,4621258516447147185,9042521604898850,16149943586101534721,7065568444105103376,17374363659300381473,13020225892779182877,2157470903459438612,17356911310475903083,506498690809101085,6852369073916993296,1492012986547561971,11463939333704142816,2399093764804964625,842699857233829646,2612653124814310948,1021668262055829518,2449995585636732451,18401503503330832656,2306406097111449351,2449993519639568898,16194401109903802624,6044106805945769460,290012362884666175,1009019480170169358,3738005765833629697,2368724259429037536,3386955409981039464,1725000951979589523,10647036383325183779,144678275502406523,144717729641930786,144926628462592514,13969935288992243506,1011500180040884117,1009412315497969587,290695339722654175,76008971990598702,5905309897623396384,17397183280477855968,219266834867381031,16097670424277152542,13969900126382287392,16072823761637674540,13969952894573752001,1329248956227587631,16399123522093318688,153157721499466577,9570287186092066,16112043252755071491,7319868908035611424,16225657953898590433,2157577295234145843,2378711073040711997,16228405827078267137,68622587405627760,3436798607170455567,17680913673955309588,16090549974386048806,16099557163189175761,4330479052156245969,4338035781471311503,11321478618557193604,11473468812273168561,15122815041806655285,3328462550733992235,5482218962207672817,16077518475755565537,16081817109603520465,16074492631799697633,1158007914452882145,1222183527800458286,1015631059990505743,16221510527728170739,16228320339538317105,16072844462978556215,16083539413473047777,3472893445269239521,17379799392796415171,6277827480912231965,12769533561109222703,9806464137745846608,16363971154734554673,17379693537654410001,13480172119415263673,2270375030697292559,1937075184946209532,6891898402183812081,12938765901645170422,10309227447248324859,13731400191879915769,2153248173218461947,11477971890339777009,16077536067936811510,11504992366698110945,11]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_x_9 := toC16 s12_d_9
set_option maxRecDepth 1000000 in
theorem s12_n_9 : 33 = s12_d_9.length := by decide +kernel
def s12_p_10 : List (List Nat) := [[1,0,158,159,160,161,162,163,164,165,166,167,168,169,170,171],[172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187],[188,189,190]]
set_option maxRecDepth 1000000 in
def s12_d_10 : List (List Nat) := [[w0,w1,w2,w4,w18,w187]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_10 : LevelN true s12_T 10 s12_d_10 := levelStep_fast (nl := 33) (nx := s12_x_9) (decHints s12_p_10 52 [12803938904597336865,12784335817678304178,13475053394451335959,16153316805562850251,423474733502481345]) s12_cfg s12_l_9 s12_n_9 rfl (by decide +kernel)
def s12_x_10 := toC16 s12_d_10
set_option maxRecDepth 1000000 in
theorem s12_n_10 : 1 = s12_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 11 := lowSearch s12_B s12_l_10 (by decide +kernel)

def T_raw : Nat := 18440797716904329425
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.not, [16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s12_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 41) (p3 := 45) (by decide +kernel) (by decide +kernel) s12_B (by change LowN true s12_R s12_T 11; exact s12_L) h hlt

end PEqualNP.Outside.V_meta_130315__k13

theorem PEqualNP.Outside.V_meta_130315__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440797716904329425 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440797716904329425 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130315__k13.upper, PEqualNP.Outside.V_meta_130315__k13.lower⟩
