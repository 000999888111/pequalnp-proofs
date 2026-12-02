import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129500__k13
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
def rdK (raw : Bool) (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK raw tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK raw tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK raw tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK raw tab n r ((bif raw then v else get16D tab (Nat.add 585 v)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK true tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK false tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
def goG : Nat → List Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | n + 1, o :: i :: j :: bs, acc => goG n bs ((o, i, j) :: acc)
  | _ + 1, _, acc => (acc.reverse, [])
def goC : Nat → List Nat → List (Nat × List (Nat × Nat × Nat)) → List (Nat × List (Nat × Nat × Nat))
  | 0, _, acc => acc.reverse
  | n + 1, x :: y :: g :: bs, acc => match goG g bs [] with | (l, r) => goC n r ((Nat.add (Nat.mul 16 x) y, l) :: acc)
  | _ + 1, _, acc => acc.reverse
def decC (n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) := goC n (unpack16 ws) []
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
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : (Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 && T.testBit p0 && !(T.testBit p1)) = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt2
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
theorem tooSmall_any {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8],[0x3232323232323232,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 15 [0x1319213092130433,0x5930491323913292,0x2653017930691301,0x302a930299308923,410190521]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_P_3 : List (List Nat) := [[9,14,0,1,2,3,4,5,6]]
def s0_d_3 : List (List Nat) := decS s0_W 12 [0x21c940421402134,0x214021e94021d94,0xa140216402154f9,0x184021741a021402,2]
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decH s0_P_3 17 [0x800f700f8765432,0xfc00fb00fa00f0,285]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s0_d_4 : List (List Nat) := decS s0_W 1 [531]
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decH s0_P_4 12 [0xf900f876543210,721146]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)
def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s1_P_2 : List (List Nat) := []
def s1_d_2 : List (List Nat) := decS s1_W 1 [258]
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)
def s2_T : Nat := 12602952913042976486
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (52428,5,[2,3,0],true) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
theorem s2_s_1 : SliceProp true s2_R s2_T (15,3,[0,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(52428,5,[2,3,0],true),(15,3,[0,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 8 [0x203100010201100,2280896205072,0x3032112003132012]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,5,6,7,9,10,11,13,15],[0,3,4,8,12,14])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,32,64,128,512,1024,2048,8192,32768]
def s2_QM : List Nat := [1,8,16,256,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 8 8 63 10 6 64 18300341342965825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0xffaaffaaffaaffaa,0xa0a0a0a0a0a0a0a,0xfa00fa00fa00fa,0xaa00aa00aa00aa,0xf0a0f0a0f0a0f0a]]
def s2_P_4 : List (List Nat) := [[1,6,7]]
def s2_d_4 : List (List Nat) := decS s2_W 6 [0x1074431075241065,0x9452100955310853,8448]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_4 4 [8208]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 6 = s2_d_4.length := by decide +kernel
def s2_P_5 : List (List Nat) := [[1,8,11,2,4,0,9,10,3]]
def s2_d_5 : List (List Nat) := decS s2_W 4 [0x3105231065243105,588285266]
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 6) (nx := s2_x_4) (decH s2_P_5 25 [0x820310137610510,0x422042d00fc00f]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 4 = s2_d_5.length := by decide +kernel
def s2_P_6 : List (List Nat) := [[5,1,8,9,10,11]]
def s2_d_6 : List (List Nat) := decS s2_W 1 [143620]
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 4) (nx := s2_x_5) (decH s2_P_6 8 [273953296]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)
def s3_T : Nat := 273034893591184330
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,64,128,256,512]
def s3_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s3_P_5 : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := decS s3_W 1 [205060]
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_5 1 [0]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)
def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (15,3,[0,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(15,3,[0,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_3 : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := decS s4_W 1 [8451]
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_3 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)
def s5_T : Nat := 13599952493558414524
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (85,3,[1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(85,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,128]
def s5_QM : List Nat := [1,2,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_2 : List (List Nat) := []
def s6_d_2 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)
def s7_T : Nat := 9852900428109088956
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (255,4,[0,1,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(61680,3,[3,1,0],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [72920710665797664]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7,11,15],[0,1,6,8,9,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128,2048,32768]
def s7_QM : List Nat := [1,2,64,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffc0ffc0ffc0ffc0,0xbabababababababa,0x4444444444444444,0xc0c0c0c0c0c0c0c0,0x3030303030303030]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 2 [141822267444]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[2,3,4,5]]
def s7_d_4 : List (List Nat) := decS s7_W 3 [0x1038521073521064,2]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decH s7_P_4 5 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[2,4,5,0,6,1]]
def s7_d_5 : List (List Nat) := decS s7_W 1 [135220]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decH s7_P_5 6 [5517840]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)
def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_2 : List (List Nat) := []
def s8_d_2 : List (List Nat) := decS s8_W 1 [8451]
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_2 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)
def s9_T : Nat := 12299014913706090726
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9),(4,3,19)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
theorem s9_s_1 : SliceProp true s9_R s9_T (3435973836,6,[3,4,2,0],true) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
theorem s9_s_2 : SliceProp true s9_R s9_T (252645135,6,[4,0,1,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
theorem s9_s_3 : SliceProp true s9_R s9_T (13369548,5,[2,4,0],true) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
theorem s9_s_4 : SliceProp true s9_R s9_T (202116108,3,[3,0,4],true) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_5 : SliceProp true s9_R s9_T (1145324612,3,[4,3,2],true) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
theorem s9_s_6 : SliceProp true s9_R s9_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s9_B s8_B s8_L (by decide +kernel)
theorem s9_s_7 : SliceProp true s9_R s9_T (15,3,[0,1],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(16711935,7,[0,1,2,4],false),(3435973836,6,[3,4,2,0],true),(252645135,6,[4,0,1,3],false),(13369548,5,[2,4,0],true),(202116108,3,[3,0,4],true),(1145324612,3,[4,3,2],true),(3422604288,3,[0,2,4],false),(15,3,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_7
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 68 [0x212100302100020,4504712292536848,0x1101001032000101,0x2202200210120321,0x1111043110020041,0x1002004123022003,0x301100201100433,0x1312020111031211,0x2004311032000402,0x212103200433103,0x1020120031210320,0x2122003013022004,0x1200410301200301,9327166265500464,0x4002122003123022,0x212110403212200,9307435775955488,0x4013122002123122,0x2100060402312200,0x30111021110020,0x2102204211002000,0x1210301312210431,0x2343110030042330,0x2132204332012005,0x531103212300401,0x1230052143310330,0x2111032005331032,0x410321210103120,0x54030121230005,0x2123005124233013,0x2312302300512302,0x50131221230021,0x2012105214023123,0x313201230070211]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,5,6,7,13,14,15,17,18,19,21,23,25,27,29,31],[0,3,4,8,9,10,11,12,16,20,22,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,32,64,128,8192,16384,32768,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s9_QM : List Nat := [1,8,16,256,512,1024,2048,4096,65536,1048576,4194304,16777216,67108864,268435456,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 68 68 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xcccc0000cccc,0xfffff0f0fffff0f0,0x4444444444444444,0xfff0fff0fff0fff0,0xffffaaaaffffaaaa,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c,0xfafa0000fafa,0xaaaaeeeeaaaaeeee,0xff88ff88ff88ff88,0x8888888888888888],[0xaaaa0000aaaa,75058848482372,0xf0f00000f0f0000,0x404040404040404,0xa0a0a0a0a0a0a0a,0xf080f080f080f08,0xfafa0000fafa0000,0xcccc8888cccc8888,0xc8c8c8c8c8c8c8c8,0xffff8888ffff8888,0xaaaa2222aaaa2222,0xf8f8f8f8f8f8f8f8,0xffc8ffc8ffc8ffc8,0xffff0404ffff0404,0xf0f0fcfcf0f0fcfc,0xf0f0a0a0f0f0a0a],[0xfff8fff8fff8fff8,0x5555000055550000,0xc0c00000c0c,0xfffffafafffffafa,0xae00ae00ae00ae,0xaeaeaeaeaeaeaeae,0x888800008888,0xffff0a0affff0a0a,0xf0f0fafaf0f0fafa,0xcccc4444cccc4444,0xff00ff88ff00ff88,0xffff4444ffff4444,0xffff0c0cffff0c0c,0xfafaf0f0fafaf0f0,0xaaaa0000aaaa0000,0xc0c4c0c4c0c4c0c4],[0xa0a0e0e0a0a0e0e,0xfffa0000fffa,0xff08ff08ff08ff08,0x7777000077770000,0xf4f4f4f4f4f4f4f4,0xfbfb0000fbfb0000,0x8888cccc8888cccc,0xc000c000c000c,0xc0c0ccccc0c0cccc,0xc8c80000c8c8,0xa0a00000a0a,0xcccc0404cccc0404,0xc4c4c4c4c4c4c4c4,0x5555aaaa5555aaaa,0x808080808080808,0x4444cccc4444cccc],[0xcccc0000cccc0000,0x44cccc0044cccc,0xfff8f0f0fff8f0f0,0xf000f080f000f08,0xff00ffc8ff00ffc8,0xaaaa6666aaaa6666,0xf0a00000f0a,0xfffff8f8fffff8f8,0xf8f80000f8f8,0xffff0808ffff0808,0xff880000ff880000,0xff880000ff88,0xf0f08080f0f0808,0xf0f0f8f8f0f0f8f8,0x7770777077707770,0x8f8f88888f8f8888],[0xf4f40000f4f4,4415226381316,0xf0f04040f0f0404,0xf0f0f4f4f0f0f4f4,0x4040444440404444,0xffffc8c8ffffc8c8,0xfafafefefafafefe,0xfafa3232fafa3232,0xccccc8c8ccccc8c8,0xc4c40000c4c4,0xcccc0808cccc0808,0xa0acece0a0acece,0xc0c08080c0c0808,0xfcfcf8f8fcfcf8f8,0xf0f0aaaaf0f0aaaa,0xc0c0c4c4c0c0c4c4],[0xc0c04040c0c0404,0xc0c0c8c8c0c0c8c8,0xaeae0000aeae,0xffffa2a2ffffa2a2,0x5555040455550404,0xaaaaaeaeaaaaaeae,0xfafaf2f2fafaf2f2,0x5050545450505454,0xaaaeaaaeaaaeaaae,0xaaa2aaa2aaa2aaa2,0x8c8c88888c8c8888,0xeaeaeeeeeaeaeeee,0x4444000044440000,0xffaaff00ffaaff00,0xa2a2a2a2a2a2a2a2,0xeeeeaaaaeeeeaaaa],[0x2222aaaa2222aaaa,0xfffafffafffafffa,0xa000a000a000a,0xafafaaaaafafaaaa,0xa0a0aaaaa0a0aaaa]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := decS s9_W 2 [0x60ba54d910c94]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_P_4 : List (List Nat) := [[69,68,67,66]]
def s9_d_4 : List (List Nat) := decS s9_W 38 [0x953207c9537a2075,0xc95637a10532a10c,0x39559d9210531910,0xc9535926b0559210,0x8c531099c95326b0,0x10539c5910535920,0xa20753210ac560a8,0x42e9495640a95533,0x6810895640298953,0x953ad92105680755,0x531f90c953a2103,0x39564191495633a1,0xb95bc2103954211a,0xa55681e905344929,0xca0556310ba5320b,0xb214956449029564,0x38107b53421cc531,0x8108bdc56814905]
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decH s9_P_4 6 [3145761]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 38 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[66,58,40,46,6,68,83,85,86,71,48,51,84,87,67]]
def s9_d_5 : List (List Nat) := decS s9_W 176 [0x63592075342a2076,0x6382069760a34207,0x7a2106963592a210,0xa2a21066342a1063,0xc34210637a210537,0x39b210534210fc6e,0x359210600d342106,0x69c96359210ab60a,0x1063591921063210,0x63592108a6093592,0x63210c95359210c9,0x3592109966359210,0x1020d635910d2106,0x21060a3821063592,0xd60a421099660a4,0x53440d2106342103,0x9638210da631b210,0x4210693964d92106,0x81069632106950d6,0xb20563421060d663,0x90763421070d634b,0x10764a421076342f,0xa96342f90a964cb2,0x54a3421064a4210,0x963421080d64a421,0x63420a9564cb210a,0x63420db7663410a9,0x2b3821062b342029,0x42e90763421090d6,0xe908963421498963,0x989634a0d2106342,0x8963821089634202,0x7642109989664210,0x76421073964d9210,0x96342079a63b3420,0x5634249756634072,0x56345a20763421a7,0x9956642075638207,0x107638207eb64207,0xb07634210b0d6638,0xb96ea3419106342f,0x1910b9396419d910,0x9106a66094191064,0x2106094210396341,0x964d921f90633a19,0x33a21f906421f903,0xc0d34210633a2105,0x6341f906342100c6,0x9210a964a4192106,0x214964210a93964d,0x1063419211a63419,0x634e0d210634d0d2,0x6421039566419105,0xa421039664191039,0x4106a63421f0d06a,0xc0641910391c6aa3,0x964210390c634212,0x3421001d64212c03,0xa34102963423c056,0x29b956342111d06e,0x9b963421021d6340,0x550944b10534214,0x4c50942104c644b1,0x796094fa21064210,0x63421031d6098210,0x4106a29660941029,0x4211a60934214963,0xd2106342e9056093,0xe9063821e9063441,0x105421e909966421,0x1066094106a66098,0x342161d06094251d,0x20b02963421071d6,0x210b063420b05634,0x21056342181d0638,0x57963b42107964fa,0x9634214979642029,0x6821057964214957,0x63210ba539b21029,0x342ca0563421091d,0xa42102966341ca06,0x10b1d6a1d3421064,0x9a63421c1d06342,0x56342490296345a1,0x566402955345a029,0x6342149da631b210,0x638214906342107b,0x4214909966421490,0xd1d210634211a896,0x5a1056382101a634,0x8105534210e1d664,0x821f1d0682108b56,0x1012d63821002d63,57321389581122]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 38) (nx := s9_x_4) (decH s9_P_5 209 [0x950640f5540f525,0x31023092352640f,0x40f840f3640f540f,0x192b40ff20fa40f9,0x3840f540f192c40f,0xf1d40f09d40f319,0xf050f050f3f40fe4,0x940f0150f2102130,0x250f050f0092a40f,0xf393929430f66029,0x12987087630f0530,0x710f0730f4964907,0x950f850f840f4980,0x50f2a50f950f850f,0xb50f02023b50f232,0x1d50fc50f0930f59,0xf0590d50f16c50f0,0xf14f50f1e50fd50,0x917b30f0101010f5,0x60f0060f060f393,0x45902d30f29c30f8,0x60f410f192e30f01,0xf360f0160f4260f1,0x10ff50f59360f260,0x7460f01460ff30f4,0x1560f01046360f04,0x410f760f560f660f,0x60f0c50f860f760f,0xf0040f660f1860f4,0x2960f049140f8860,64]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 176 = s9_d_5.length := by decide +kernel
def s9_P_6 : List (List Nat) := [[66,58,20,40,12,56,19,6,17,9,8,114,34,71,24,188],[36,46,99,18,110,116,117,123,124,126,127,128,129,133,169,171],[67,50,223]]
def s9_d_6 : List (List Nat) := decS s9_W 113 [0x2a21069734206976,0x2105c6342a210634,0x9210535921069634,0x21060a3421069735,0x9ab734210da60a34,0x3419210697342106,0x698a70934210697,0x697382106963421,0x6342106999763421,0x342107a9734bb210,0x210732d734210a96,0x1078972b34210634,0x2107734210896342,0xa770934210773419,0x5634207296342108,0x1077382107634207,0xb963421079976342,0x934192107341910,0x21f9073419210797,0xa973421f9063419,0x6341921057341921,0x419d921066341910,0xa341921074d92105,0x9210397aa342106a,0x396419210396341,0x13c0642103953421,0x106ea34210b97342,0xb97342101c6ea342,0x341029b960934210,0x42106c634210b957,0x5344b10534206c53,0x942105b6342d210,0x3421079742105b56,0x1029709421079609,0x709342105709342,0x3421e906093421e9,0x3821060934210897,0x2109966094210609,0x6a7aa09342107094,0x6342106a60934210,0x4fa21079734210b0,0x108a79634fa21063,0x796342102979742,0x963421057974217c,0xb638210796421057,0x34210295c734210d,0x21029a973421ca06,0x421063421052d634,0x9a634210299a73b3,0x2963420295634210,0xd634262d10663410,0x342105da73421072,0x4214906342149057,0x101a573421058973,0x21057342101a6342,0x59a7345a2106345a,0x1056382105634210,0x8210642109956642,0xeb63821092d6382d,0xa2d0663810538210,0xb0634210b2d63421,213535]
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 176) (nx := s9_x_5) (decH s9_P_6 970 [0xf540f700f1440f7,0xf01440f700f49164,0x40f19940fd20f840,0x20fa40f091192014,0xfd40f0c40fb40fd,0xf40f020f1d20f1e4,0xf540f10910050f1,0x50f150f1500f8984,0x40fb20f350f940f2,0x500fb20f89450f15,0x389b20f650f550f1,0xf89850f750fc40f,0xfc50f3b50fa50f95,0xf401b00f150f640,0xfb00fd50f404164,0xf060fd40f0f50fe5,0xfe00f10160f1b00,0x250f4e00f9914126,0x560f460f0450f210,0x649380650f48550f,0x660fc40f3940f009,0xf500f49a999d50f0,0xf0950fa40f09760,0x860f760f01d40fe5,0x6960f1f50f0a50f1,0xfb60f2a60f103061,0xf109b921d60fc60,0x9170f070ff60f012,0xf4d96c9191370f2,0x870f1510f770f167,0x10f970f1330f510f,0x4f98e91a70f80145,0x10f0a410329d70f0,0xf1b60f6213a2a1a6,0x140a70f40380f280,0xf710f121016670f,0xf610a770f6124a48,0xf1010106680f710,0xf7594a980f880f78,0x9a80f101059c9960,0x609493c80fb80f5,0xfa96a9491a870f03,0x96e80f596a80fd80,0xab80f680f2912a0d,0x90ff80f10e80f4,0x90f101190fc80f3a,0xf590f0490f390f2,0x9190790f15050169,0xf1920990f890f1b,0xa90f910f096b91b6,0xf09d90fc90f0b90f,0xf90f12e90f09910,0xa0f1a0f0a0f119b9,0xf294a0fd90f3a0f2,0xf7a0f06a0fc975a0,0xf6a0fd9e90f01490,0x30f890f290f018a0,0x460f05290f00a0f9,0x55a590f0280f930f,96166173872922864,0xf50ca0f55a058a0f,0xf51a0f7a990f390,0xa0da0f2d90f08a39,0x507a0f7a05690f5,0x60f8a5fa0f7aea0f,0x6158a58a5380f7a5,0xa00f160b0f10a00f,0x190f01190f61b0f1,0xb0f13b0f2b0f01,0x2b0f017101010101,0xb0f5b0f4b0f10121,0x4b0f11b0f76b0f0,0x18b0f7b0f010101,0x1ab0f9b0f7b0f01,0xf01598b0f071018,0xdb0f0a10f69101bb,0xf0eb0fb10f0a292,0x2c0f411c0f0c0ffb,0x4f91a70f4041f941,0xf41403db0f3c0f0,0xf5c0fc10f4c0f2c,0xf69014f910c0f6c,0x490f697c0f01a34c,0x7c0f2a5c0feb0f01,0xf059c0f01018c0f,0xd10f01690f6a3a6c,0xac0f1db0f06a8c0f,0xd10ffb0f590f06a,0xf1410d00fbc0f101,0xec0fdc0f1d00fcc0,0xbb0f01bb0f51d00f,75733311891307535,0xfbc0f2101ab0f015,0x10f2d0f01d0f1cc0,0xfdc0f4101010415e,0xd0f00d0f171013d0,0x5d0ff10f2d0f1014,0xd0f69690ec0f2990,0x9601670f80481055,0x72126020f206d0f1,0xf8d0f207d0f3202,0x20bd0f1091ad0f9d,0x101cd0f03201120f,0xdd0f211d0f0480f2,0x9ed0f1320f239020,0xa0e0f04a7929a02,0xf020c99d0f71e0f,0xf2e0f0520f2d0f4b,0xb0f680f7902d9ad0,0x104012e0f079010e,0xfdc0f4010101040,0xfe94e0f14e0f403e,0xa0f8e94074d0f780,0xf0c0f1620f6b0f2,0x81035e0f4a0f083d,0x7e0f6e0f620f0e0f,0x89e0fe92c0f18e0f,0xe0f0880f1079e0f1,0x720f3a0f1070301a,0x9a0720fbe0f11c0f,0xf1980f39ce0f1e0f,0x9a29a039de0f4a0,0xfa93be0f1a6e0f99,0xfee0f035d0f0a80,0xfb80f79ce0f2a7e,0xf012e0f0790106a,0x90390103a8e0f2ee,0x920f303030c80f3,0x3f00f03fe0f0303,0xf01f0f0f0f30303,0xf03030d80f303a2,0xe80f140f760f020,0x80f12f0fee0f7c0f,0xf3f0f1010101010f,2431885184]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 113 = s9_d_6.length := by decide +kernel
def s9_P_7 : List (List Nat) := [[66,58,6,0,5,1,16,4,3,68,99,128,129]]
def s9_d_7 : List (List Nat) := decS s9_W 14 [0x6342107634210696,0x634210b963419210,0x609342106342105b,0x6342108a63421079,0x634217c063421029,0x2106382105342105,3582281213492]
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 113) (nx := s9_x_6) (decH s9_P_7 359 [0xf1640f540f01092,0x1940f840f4900f74,0xfc40f1b40fa40f0,0x4900fe40f10920d4,0xf150f42050ff40f1,0xf0924350f250f900,0x650f550f450f1310,0x950f850f10750f70,0x10fb50f10920a50f,0xe50f2d50fc50f173,0xf310f060f7f50f27,0x800fe40f7260f160,0x460f0f00f193b50f,0xf760f660f3560f,0xf0f00f650f860f8,0xfa60f193960f80,0xfd60fc60fb60f0f,0xf170f070ff60fe6,0x3370f1212740f127,0x1570f470f0920f19,0xf1920f19310670f,0xf10920f870f3077,0xb70fa70f02050397,0xf0104d70f03c70f,0xfc00ff40ff70fe7,0x70f06770f460f0c5,0xf06280fc00f3929e,0xf580f480f380fc00,0xf06780f0a50f680,0xfe60fa80f980f88,0xf10395296c80fb8,0xfe80f0d80f1212c4,0x16392950670f1f80,0x1090f3929050560f,0xf390f1290f05190f,0xf0830f5590f0490,0xf690f0110f06083,0xf090f0d50f110f05,0xf890f410f740f790,0xf23a90f650f990,0xfc90fb90f410f02,0xf870f3e50f20d9,0x3e90f2190f280f02,0xf0a0f0f90f3200f,0x2a0f0202290f021a,0x5a0f4a0f3a0fc40f,0x8a0f7a0f6a0fa50f,0xf28d90faa0f9a0f,0x70f08970f960f0f5,0xf2490f390f380ff,0xca0f08ba0f0208e9,0x60f210f150f8da0f,0xf780ffa0fea0f030,0xf00b0f210f03590,0xf01b0f343ba0f21,0xfa60f0160f420f25,0xff90f670fe60f880,0xb0f1b0fd90f02ca0,0xf4b0f0220f3b0f2,0xf980f0260f220f35,3488]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
theorem s9_n_7 : 14 = s9_d_7.length := by decide +kernel
def s9_P_8 : List (List Nat) := [[44,6,0,68,69,70,71,72,73]]
def s9_d_8 : List (List Nat) := decS s9_W 1 [3416325]
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 14) (nx := s9_x_7) (decH s9_P_8 24 [0x40fa40f870652413,0x40f1d40f0c40f12b,94839822638911246]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)
def s10_T : Nat := 17291834621746016248
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (4369,3,[2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(4369,3,[2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,14,15],[0,1,2,12])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xf000f000f000f0,0xf000f000f000f00,0xaafaaafaaafaaafa,0xccfcccfcccfcccfc,0xafaaafaaafaaafaa,0xcfcccfcccfcccfcc,0xf000f000f000f000,0xfafafafafafafafa,0xffaaffaaffaaffaa,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc],[0x5500550055005500,0x5050505050505050,0x3300330033003300,0x3030303030303030,0x3232323232323232,0x3322332233223322,0x5454545454545454,0x5544554455445544,0xff00ff00ff00ff0,0x3222322232223222,0x5444544454445444,0xfa00fa00fa00fa00,0x5000500050005000,0xf0a0f0a0f0a0f0a0,0xfc00fc00fc00fc00,0x3000300030003000],[0xf0c0f0c0f0c0f0c0,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xcc0ccc0ccc0ccc0c,0xaa0aaa0aaa0aaa0a,0xc0ccc0ccc0ccc0cc,0xa0aaa0aaa0aaa0aa,0xaffaaffaaffaaffa,0xcffccffccffccffc,0x3332333233323332,0xcdcccdcccdcccdcc,0xccdcccdcccdcccdc,0xefccefccefccefcc,0xecfcecfcecfcecfc,0x5554555455545554,0xabaaabaaabaaabaa],[0xaabaaabaaabaaaba,0xefaaefaaefaaefaa,0xeafaeafaeafaeafa,0xfffafffafffafffa,0xfa00fa00fa00fa,0x500050005000500,0xff50ff50ff50ff50,0x50005000500050,0xaf00af00af00af00,0xf0a0f0a0f0a0f0a,0xf5f0f5f0f5f0f5f0,0xa0f0a0f0a0f0a0f0,0xfffcfffcfffcfffc,0xfc00fc00fc00fc,0x300030003000300,0xff30ff30ff30ff30],[0x30003000300030,0xcf00cf00cf00cf00,0xf0c0f0c0f0c0f0c,0xf3f0f3f0f3f0f3f0,0xc0f0c0f0c0f0c0f0,0x5550555055505550,0x3330333033303330]]
def s10_P_2 : List (List Nat) := []
def s10_d_2 : List (List Nat) := decS s10_W 4 [0x341ea3411a3400a3,20384]
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_2 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := by decide +kernel
def s10_P_3 : List (List Nat) := [[2,1,3,4]]
def s10_d_3 : List (List Nat) := decS s10_W 63 [0xb94439179432174,0x442a10430b95443,0x3210943200b43398,0x2b044103a4321b04,0x44491894323b0432,0xc964420c9438089,0x4492190444a1042,0x31d942190794324b,0x9943280431d9544,0x435917445a104459,0x219043216b43215b,0xb143217b44106a43,0x317a944690a94328,0xa10421e964421e94,0x4329b14692109447,0xa1043200a4210999,0x449a1043211a448,0x310f94210f944291,0x174410f942910f94,0x9044310944280442,0x6432aa7432874431,0x5428064328ba4217,0x2190943190543109,0x3219da432ca0943]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decH s10_P_3 5 [204801]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 63 = s10_d_3.length := by decide +kernel
def s10_P_4 : List (List Nat) := [[1,8,23,29,45,10,30,2,13]]
def s10_d_4 : List (List Nat) := decS s10_W 89 [0x3392179533921895,0x5320b9433920b95,0x2105339105543391,0x210bb5ab3210532a,0x532103a53210cb53,0xb053210eb5db3210,0x89549321895321f,0x3217953108955431,0x320c9449320c9549,0x549210654492105,0x210532100c5324a1,0x21079532102c531c,0x35921d9521079654,0x9535920a95321d94,0x554359105359209,0x3210535a21053591,0x32105c532104c53c,0xc56c3210532106a5,0xa95328c10532107,0xa9554310a956932,0x321e9469321e9531,0x5469210569320995,0x9c5327a105692106,0x1bc053ac21053210,0x2109965421099532,0x5539a210538a2105,0x9106532105532910,0x5422910532106522,0xcc5429104432910,0x4210553210dc5321,0x1705321755431065,0x55321ba553217432,0x5328043281053280,0x105322910532aa05,0x5310655210655432,0x943210905321096,0x219065321da65321,0x6532190432191053,208032]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 63) (nx := s10_x_3) (decH s10_P_4 145 [0xf7400f300f70000f,0xf400f600f500f300,0xf05900f10700f500,0xe00f8581c00f1b00,0x10ff00f8010ff00f,0xf01110f010f210f1,0x10f510f410f75310,0xf810f510f810f26,0xf910f610fa10f91,0xf2f10f63c10f2b1,0x20f120f6120f3302,0x20f320f420f320f2,0x20f420f620f520f1,0x820f810f62720f35,0xc20fb20fa20f920f,0xff20fe20f314204,0x130f030f6c20f5a2,0x30f430f4330f230f,0xf230f730f630f45,0xf0830f230f220fa1,0xf330f930f630f930,0xfa30f330fe00f600,0xf830fe20f442730,0xfc30fb30ff20fa3,0xf620f430fe30fd3,0xff30f1b30f430f82,0xf210f530ff30fd30,0x3e30fc30f530f410]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 89 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[1,18,31,48,59,61,68,69,8]]
def s10_d_5 : List (List Nat) := decS s10_W 12 [0x532108953392105,0x2105321079549321,0x9321053210a95359,0x5322910532109956,0x2106532105543210,3]
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 89) (nx := s10_x_4) (decH s10_P_5 159 [0xf300f200f00000f,0xf8700f600f500f40,0xc00fb00f0a00f900,0x10ff00f0e00fd00f,0xf310f11f00f110f0,0x8710f610f510f410,0x10fb00f1810fd00f,0xf1200fa10fa00f9,0x22e10fd10fc10fb1,0x320f220f120f020f,0x20f2620f520f420f,0xf2a20f920f820f7,0xfe20fd20fc20fb2,0x230f130f33b20ff2,0x430f920f420f330f,0x30f620f530f720f3,0xf830f730f3020f6,0xf4720fa30fb00f93,0x40ff30fe30f5c30,0xf010f500f54140f,0xf120f240f8b10f51,0xf420f730f130fc20,0x6140f040ff30f340,0xf640f6c30f7e30f7,0xf940fd00f840f740,0xf920fc40fb40fa40,0xff40f6e40f4d40,0xf64d20f220f110f6,0xf350f250f150f050,0xf650f550fa00f450,0x7950f620f850f750,0x10f610fe40f5f40f,0xf050f75830f230fc,336]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 12 = s10_d_5.length := by decide +kernel
def s10_P_6 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s10_d_6 : List (List Nat) := decS s10_W 1 [205060]
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 12) (nx := s10_x_5) (decH s10_P_6 13 [0xf900f876543210,51556057338]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)
def s11_T : Nat := 162695019067736642
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (255,5,[1,2,0],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(255,5,[1,2,0],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,6,9],[0,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,64,512]
def s11_QM : List Nat := [1,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 8191 3 13 8192 67117057 549755813887 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P_5 : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decS s11_W 1 [205060]
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_5 1 [0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)
def s12_T : Nat := 17219512629504507776
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) s12_B s10_B s10_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (252645135,7,[3,4,0,1],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (4294901760,6,[3,0,1,2],true) := mkSlice (w := 16) s12_B s11_B s11_L (by decide +kernel)
theorem s12_s_3 : SliceProp true s12_R s12_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) s12_B s5_B s5_L (by decide +kernel)
theorem s12_s_4 : SliceProp true s12_R s12_T (13369548,3,[2,4,0],false) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
theorem s12_s_5 : SliceProp true s12_R s12_T (11141290,3,[2,4,1],false) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
theorem s12_s_6 : SliceProp true s12_R s12_T (16843009,3,[3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(4042322160,7,[0,1,3,4],false),(252645135,7,[3,4,0,1],false),(4294901760,6,[3,0,1,2],true),(808464432,4,[0,3,4],false),(13369548,3,[2,4,0],false),(11141290,3,[2,4,1],false),(16843009,3,[3,4],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 134 [72356662006054912,0x310010210021112,0x1002011102001002,0x202100101120201,4505867655447057,0x1102131003031003,0x302110211100301,0x311031310031011,0x3032002112102201,0x312110212110100,0x2310032010010011,0x2012004032112003,0x2220401212220413,0x43210220040221,0x4012132202011022,0x1200200402213220,9574689257168961,0x1204322002004221,0x1300200102120100,0x320020121221020,0x2102112012002013,0x423101220433201,0x1020121020131221,0x1032104302012004,0x3220432201200423,0x1043220320010210,0x4213002004122022,0x1303200422300200,0x1221043121221041,0x1204213032004012,0x3200301212210103,0x2030332320030331,0x4122002204112002,0x1200202120200120,0x1041020122040021,0x4132012204233012,0x1313200301312210,0x1030121020112021,0x1032104302112004,0x3220432211200433,0x1043221320020220,0x4013132004123022,0x1312210421312210,0x312042131320040,0x1002103133232002,0x210401320200421,0x1041132020043110,0x4311032104211032,0x1100303300060040,0x2042010122002052,0x5411002033002101,0x303313300213120,0x1210321021212010,0x2003121032100502,0x411323200401323,0x1231054320130030,0x4332013102012123,0x543201312310512,0x1231052310331231,0x2123123105312123,0x543301212310501,0x1231030121231231,0x2123123105331032,0x501312212310421,0x330053110321231,0x4233013105113233,0x501323313300512,0x2320052110331231,0x4004123232004023,0x2210621100303313,135729]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,5,6,19,24,28])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s12_QM : List Nat := [1,2,4,8,16,32,64,524288,16777216,268435456]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 134 134 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff000000ff0000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0x3333000033330000,0x5555000055550000,0x8888888888888888,0x7777000077770000,0x5500550055005500,0x3322332233223322,0x3300330033003300,0x5544554455445544],[0xaaff0000aaff0000,0xcc88cc88cc88cc88,0xaa88aa88aa88aa88,0xccff0000ccff0000,0xeeeeeeeeeeeeeeee,0xaaffaaaaaaffaaaa,0xccffccccccffcccc,0x2222222222222222,0x4444444444444444,0xff88ff88ff88ff88,0xff000000ff000000,0x55ff000055ff0000,0xffaa0000ffaa0000,0xaa00aa00aa00aa,0x33ff000033ff0000,0xffcc0000ffcc0000],[0xcc00cc00cc00cc,0xff77ff00ff77ff00,0xff33ff00ff33ff00,0xff55ff00ff55ff00,0x55000000550000,0x33000000330000,0x88ff888888ff8888,0xdddd0000dddd0000,0xbbbb0000bbbb0000,0xeecceecceecceecc,0xaaaa0000aaaa0000,0xddddccccddddcccc,0xbbbbaaaabbbbaaaa,0xaa00aaaaaa00aaaa,0xeeaaeeaaeeaaeeaa,0xcccc0000cccc0000],[0xcc00cccccc00cccc,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0x7700000077000000,0xeeff0000eeff0000,0x77000000770000,0x1100110011001100,0x1111000011110000,0xdd88dd88dd88dd88,0xbb88bb88bb88bb88,0x44cc44cc44cc44cc,0xccdd0000ccdd0000,0xccddccccccddcccc,0x22aa22aa22aa22aa,0xaabb0000aabb0000,0xaabbaaaaaabbaaaa],[0xaa000000aa0000,0xcc000000cc0000,0xaa55aaaaaa55aaaa,0xcc33cccccc33cccc,0xff880000ff880000,0x88ff000088ff0000,0x8800ff008800ff00,0xff888888ff888888,0xffee0000ffee0000,0xdd000000dd0000,0x22ff000022ff0000,0xffddff00ffddff00,0x22ff222222ff2222,0xbb000000bb0000,0x44ff000044ff0000,0xffbbff00ffbbff00],[0x44ff444444ff4444,0x55aa55aa55aa55aa,0x5500ffaa5500ffaa,0xcc88ffaacc88ffaa,0xddcc0000ddcc0000,0xeeccffcceeccffcc,0xaa88ffccaa88ffcc,0x33cc33cc33cc33cc,0x3300ffcc3300ffcc,0xbbaa0000bbaa0000,0xeeaaffaaeeaaffaa,0x3322222233222222,0x5544444455444444,0xcc88cccccc88cccc,0xaa88aaaaaa88aaaa,0x7700770077007700],[0xffeeffeeffeeffee,0xff22ff22ff22ff22,0xdd00dd00dd00dd00,0xff44ff44ff44ff44,0xbb00bb00bb00bb00,0xff550000ff550000,0xddccddccddccddcc,0x5500000055000000,0xffaaff00ffaaff00,0x5500ff005500ff00,0xaa00ff00aa00ff00,0xff330000ff330000,0xbbaabbaabbaabbaa,0x3300000033000000,0xffccff00ffccff00,0x3300ff003300ff00],[0xcc00ff00cc00ff00,0xffaaaaaaffaaaaaa,0xffccccccffcccccc]]
def s12_P_4 : List (List Nat) := [[132,99]]
def s12_d_4 : List (List Nat) := decS s12_W 14 [0x8a1a04350a100985,0x10d93295104c9295,0x210bb1958a043ab5,0x5103da85104da095,0x569a040952108979,0xc5210a99957aa038,36330110324809]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_4 2 [16]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 14 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[99,109,98,2,134,136,137,106,143]]
def s12_d_5 : List (List Nat) := decS s12_W 117 [0xa10409620a10b95,0xbc1043620a103862,0x1043cc621043cb62,0xa04329628a104362,0x329ab61043295611,0x9cb68a1043296104,0xb51043dc29610432,0x5621019eb521019d,0x96210fb45210b919,0x6101909852104791,0x62100c3510419095,0x10319856210a9319,0x21043da62ec10436,0xd931962104c9196,0xbb4362fc1043621,0x310d62104300d621,0x4362610ea462104,0xb4610ea4356220d1,0xd6210a93e962610f,0x2104340d62104330,0xd104362104350d6,0x4fa3562710fa3626,0xc36210479f9610,0xb52104370d6271,0x31c562100b356261,0x32a56261042a6210,0x480d561042a5104,0x893952610479621,0x1b4962610490d621,0x986210890952610,0x35623a1089366104,0x4962102c43621089,0x62102c349623a103,0x6269a04362103495,0x10438ba62104a0d3,0x62103c353a104356,0x10b0d4362104794a,0xaa0436102b309862,0xc0d35aa10438627,0x3098621043d0d621,0x986104309ca6710,0x569a10430961043b,0x10d9430961044b09,0x62105b45627105b5,0x6271035a621044c5,0xd571035a510435a5,0x96210995952103e0,0x56210998526a1049,0x9621045c36210499,0x26a10469627106b6,0x104695621045c696,0x103f0d62710a9362,0x1046c56a10435627,0x401d36210a937a62,0xc938621011d45210,0x321d5107b3856104,0xc97c6210431d5210,0xd3562103c3562104,0xc621044bba621041,0x621046c56210d938,0x107b3ca6210451d5,2]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 14) (nx := s12_x_4) (decH s12_P_5 220 [0x460f40230310101,0x30560f03401560f,0x36503780f780f03,0xf036503a80fa80f,0xb80f10103760f076,0x2020101010101010,0x60f070960f2860f0,0xc80f0740580f070b,0xd80f1301010c60f1,0x80fc80f30302e60f,0x80f16070f15f60fd,72903125023785483,0xf010e80f10e80f21,0x1010270f81010170,0x70f0470f3028370f,0x70f090f1670f0215,0x870f1030212090f7,0xf0a70f0970f090f,0xe70fd70f08c70fb7,0x2010190f1012020,0xff70f0f70f20202,0xf0080f121213019,0xf290f01290f21218,0x3390f02390f280]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 117 = s12_d_5.length := by decide +kernel
def s12_P_6 : List (List Nat) := [[99,109,98,2,101,22,29,31,30,10,78,71,133,43,48,74],[103,42,183,56,70,220,85,147,148,105,200,51,52,64,57,211],[79,80,90,84,111,112]]
def s12_d_6 : List (List Nat) := decS s12_W 118 [0x104361d620a10436,0x1043295210432962,0x10419396210b9195,0x3195962104190962,0x4319721031986210,0x46210431957211a0,0x362710b9362610b9,0x621043db6271d104,0x210b9435721043eb,0x91d436281d10436,0x104e96210ea43621,0x38e96210359e9626,0x43621043e957210,0x362104b1d362a1d1,0x6210439f962104fa,0x27103f96210409f9,0x2100b3521043f957,0x5210432a621031c5,0x57261048b610432a,0x626104396210438b,0x726104096261041b,0x5261089362761043,0x6261043497210893,0x5261034962104349,0x5726104387210349,0x6263a10437261043,0x621043ba623a1043,0x104394a62c1d1043,0x4354a72104094a62,0xe1d6210d1d436210,0x6210479339721043,0x2104339572104793,0x4302d62f1d10436,0xb4362102b4309721,0x12d62aa104362102,0x8627104309721043,0x4510430956104309,0x35a621044c52105b,0x9b3610435a52104,0x499621049b357271,0x4369721049952710,0x4696210436962710,0x359621046952710,0x1038627106b36271,0xa104372710435727,0x43ca626a10436276,0x97a6222d10436210,0x7a7210387a621035,0x6210432d36210435,0xa9435972104342d,0x435957210a943621,0x62d6252d10436210,0x3621043b38721043,0x3629a1043621043b,0x361043856210472d,0x292d10436282d104,0x104357c711a04356,0x4c9362104c93572,0x34b57210435ba721,0x3572104358c72104,0xa7210d9436210d94,0x21047b357210435c]
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 117) (nx := s12_x_5) (decH s12_P_6 1265 [0x101780f0202680f0,0xa80f4980f30880f3,0xf103030b80f41030,0x79d80f030a80fc80,0xf090ff80f030e80f,0x9e9680f03290f190,0xf02590f710f103f,0xf201020790fe9269,0x9020810ff9010b60,0x890f790104780f03,0x90f01990f790810f,0xa101010b90fe91a,0x880f0390103f9020,0xf7903890f790204,0x1d90f0c10fb10fc9,0x80fe90f0312d80f4,0xe80f4650a0ff90fa,72841612820961551,0x1017281201020101,0xa0f41032141a0f13,0x102f90103212e902,0x32020720165590f0,0x210103a0f42020f0,0xf0120f14a0f4103,0x220f3a0f6a0f25a,0x90f8a0f27a0fb60f,0x10320f020205a0f6,0x42390b60f9a0f107,0x3a0faa0f2020202,0x303108127a0f456,0xf41031ba0f41420f,0xfda0f10520f2ca0,0x81fa0f0a0ea0f3ba,0x101413900a0b0f20,0xea0fa90f1b0f1010,0x1ba0f2b0f301010,0x20f3b0f01fa0f456,0xf10304b0f720f106,0x6b0f014905b0f820,0x998910998910920f,0x13b0f0920f8b0f01,0x49108b0f6b0f9b0f,0x202994565b0f4b0f,0x1cb0f02bb0f1ab0f,0x40c20f0c20fdb0f0,0xf10e20fd20f0412,0x141d20f1fb0f09eb,0xf107030f20f2010,0xc0f1310107010bb,0x3eb0fbb0f01660f,0x75920721c0f660f1,0x902c0f4203207010,0xdb0f105972020275,72360025167697753,0x17594c0f130f2597,0x5c0f130f15971010,0xf27c0f1216c0f072,79449619338166192,0xc0f655c0f1c0f101,0x3a2a3c0f0c0f1049,0x203a2a1093a2a14,0x219c0f090092a3a2,0x109101630f01ac0f,72367696633615119,0xbc0f219b0f201031,0x14a101013901730f,0x2320202082010165,0x12a910132124cc0f,0xf14915aa94ab0f2,0xfab0fa95a0b0f79,0x92a95a14030201bc,0x90a30f01568915aa,0xf1010490b30f010,0xf1010c30f01491b3,0x20420f00fdc0fd30,0xfe30f1202c30f020,0xc0f4a1021ec0ff30,0xf21894a101f30f1f,0x92120141013100d0,0x11d0f212ec0f0318,0x4f00f02d0f10140f,0xd0f0240f44d0f06a,0xf0240fdc0f046a5,0x9fb0f039890f1afc,0xf1990240f2d0f03,0xf990f1246a7d0f6d,0xf01340fc60f1c60,0x309d0f440f1038d,0xf01290ad0f540f1,0x1c9b910c9b9103bd,0xed0f28d0f03dd0f0,0xf9d0f29dd0fbd0f,0xfd0f2080c9456ad,0x940f0e0f2840f202,0x20840f1e0ffd0f02,0x86910312e0f940f,0x6903e0f410801802,0xe0f2069810101018,0x202b40f5e0f28694,0x8696e0fb40f16980,0xe0fb40f169820202,0xf0fd0f28e0f1017,0x421430329e0f014e,0x91e0f20d40fc40f0,0x20242c40f22d0f1,0x4ae0f6527e0f2e0f,0x248a7a205e0f0e0f,0xa2198a7a10108a7a,0xf12ae0f190197a8,0xf150f192023202be,0xf102032026a19250,0x902350fce0f12ed0,0x102026529a202023,93978493758935056,0xa48e0f2129101321,0x10109a0fb90f1d9a,0x8e0faad92291aad9,0x91d9aa1b9d92ce0f,0x202903119030156b,0x4d0f20650f022913,0xa010101750f03020,0x50f850f101650f00,0x25d0f9a10126c0f9,0x10ee0f19a202950f,0x20c9b92014101324,0x90f2140f0f1afe0f,0x912e60fb50fe60fc,0xf121010d50fc50f0,0x50f109131c50f1f0,0x92f0f212020f50fe,0x912119232e50f21,0x51ba013f0f03f0f1,0xa0120491baf90f16,0xfe0f49ba060f491b,0xf4a565f0f4f0f01,0xf9916f0f06f0f19c,0x7f0f21926d0f280,0xa0f2652ca027f0f,0x27d0f29ca160f120,0x2292ca160f292ca,0xae0f9a569f0f8f0f,0x80fc92af0f0af0f2,61683]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 118 = s12_d_6.length := by decide +kernel
def s12_P_7 : List (List Nat) := [[99,109,101,98,22,29,12,9,19,18,2,171,6,15,25,216],[16,21,26,27,28,241]]
def s12_d_7 : List (List Nat) := decS s12_W 18 [0x210b943621043196,0x21043f9621043e96,0x62610436210438b6,0x621043396210434a,0x621043096210431b,0xa6271043621049b3,0x3621043596210437,0x436210438621046b,36301959205280]
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 118) (nx := s12_x_6) (decH s12_P_7 479 [0xf02780f680f05040,0xfb80fa80f980f880,0xf019e80fd80fc80,0xfa80f0090f760ff8,0x90f0300f4290f190,0x300f590f02490f3,0x40500f0690f400f1,0xf0b60f890f790f0,0xfc90fb90fa90f99,0x4050d90fb60f3050,0xf0960ff90fe90f0,0x193a0f2a0f1a0f0a,0xf5a0f04a0f960f10,0xf0206040700f6a0,0x10700f9a0f8a0f7a,0x90f190f0aa0fa20f,0x962919a0f07800fa,0xfda0f101ca0f02,0xb0ffa0f01ea0f078,0xf2b0f1b0f0390f10,0x75b0fa00f4b0f3b0,0xf6b0fa00f107800f,0xf409b0f18b0f7b0,0xfab0f0040f070b0,0x40f10b00fcb0fbb,0xfeb0f307291db0f,0xb20ffb0f10639049,0xa0fb80f01c0f0c0f,0x101bb0f029103961,0xb20f163930303396,0xf024c0f3c0f02c0f,0x20e00f02ca0f0d00,0x90590f16c0f5c0f0,0x9b0f7c0ffb0f1594,0x9592a0fc80f08c0f,0x495920cb0fda0f14,0x25949ac0f219c0f0,0x405dc0fcc0f0bc0f,0xffc0fec0f192080,0x90f01d0f640f100d,0xea0f009110f3a0f2,0x390f33d0f2d0f03,0x7d0f6d0f5d0f4d0f,0xf009110f9c0fe40f,0x39d0f06986930d0,0xf3009110f09ad0f3,0x3dd0fcd0fbd0fe40,0xa50f00905040ed0f,0x191e0f0e0ffd0f0,0xf3e0f102e0fa50f3,0xf10879096930490,0xf06e0f5e0f740f4e,0x810101798b90fd80,0x793030e0f0693079,0xf8e0f07e0f740f18,0x1929d0f0410f29e0,0x590f3be0fae0f020,0xfce0f4e0f3998920,0xc90fe80f0de0fed0,0x9ac0f235b0f08999,0x89201e0fad0f3899,0x9a913f80fee0f299,0x92fb0f10fe0f101b,0x4e0f300f0f301b9a,0xfc9c92a9b9a9b92,0xf5f0f4f0f3f0f02f,0xf8f0f7f0f6f0f9b0,0x4bf0fed0faf0f9f0,0xfd90f690f090fc92,0xb0f6b0faa0f544a0,0x1d0f54bc0f22c0fd,0xe0f27e0f2e0fbd0f,13182046]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 18 = s12_d_7.length := by decide +kernel
def s12_P_8 : List (List Nat) := [[1,0,101,134,135,136,137,138,139]]
def s12_d_8 : List (List Nat) := decS s12_W 1 [2163765]
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 18) (nx := s12_x_7) (decH s12_P_8 27 [0xd80fc80f87106543,0xf090f10f80f2e80f,0x2490f390f290f190,0x790f2690f01590f]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)
def s13_T : Nat := 12302896009364417212
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (255,4,[0,1,2],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
theorem s13_s_2 : SliceProp true s13_R s13_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
theorem s13_s_3 : SliceProp true s13_R s13_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(13107,3,[0,2,3],false),(3855,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [1100317065216]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,7,9,11,13,15],[0,1,6,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,64,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfcfcfcfcfcfcfcfc]]
def s13_P_4 : List (List Nat) := [[1]]
def s13_d_4 : List (List Nat) := decS s13_W 1 [3416325]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[0,1,4,2,3]]
def s13_d_5 : List (List Nat) := decS s13_W 1 [205060]
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decH s13_P_5 5 [274960]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)
def s14_T : Nat := 12163282290579646668
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 1 [205060]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)
def s15_T : Nat := 211109453807616750
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512]
def s15_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 1 [205060]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)
def s16_T : Nat := 12153157042615922672
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s16_B s13_B s13_L (by decide +kernel)
theorem s16_s_1 : SliceProp true s16_R s16_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
theorem s16_s_2 : SliceProp true s16_R s16_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
theorem s16_s_3 : SliceProp true s16_R s16_T (4278255360,4,[4,2,1,0],true) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
theorem s16_s_4 : SliceProp true s16_R s16_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s16_B s8_B s8_L (by decide +kernel)
theorem s16_s_5 : SliceProp true s16_R s16_T (17476,3,[2,3],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(858993459,6,[0,2,3,4],false),(16711935,4,[0,2,1,4],false),(4278255360,4,[4,2,1,0],true),(168430090,3,[1,3,4],false),(17476,3,[2,3],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 25 [76578996573241344,9307435202314273,0x2121002121102111,0x1110213100213110,0x3121021032111031,0x400204312102004,0x2110030433211210,0x1121040331121032,0x3213222100503213,17233482256]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s16_QM : List Nat := [1,2,4,8,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 25 25 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xff00ff00ff00ff00,0xffffff00ffffff00,0xfffff0f0fffff0f0,0xff000000ff00,0xf0f0f000f0f0f00,0x5555550055555500,0xfffff000fffff000,0x5555505055555050,0xf0f0fff0f0f0fff0,0xf0f0f000f0f0f000,0xf000f000f000f000,0xfff0fff0fff0fff0],[0xf000f000f000f0,0xf000f000f000f00,0xaaaaa000aaaaa000,0xfff00000fff0,0xffff00f0ffff00f0,0xffff0f00ffff0f00,0xf0f000f0f0f000f0,0xfafafafafafafafa,0x5050505050505050,0xffaaffaaffaaffaa,0x5500550055005500,0xf0f00000f0f0]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := decS s16_W 1 [6293892]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := by decide +kernel
def s16_P_4 : List (List Nat) := [[25,22]]
def s16_d_4 : List (List Nat) := decS s16_W 8 [0x5194109955191025,0x255610095561029,0x3910255602855649,822122581]
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decH s16_P_4 4 [1]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 8 = s16_d_4.length := by decide +kernel
def s16_P_5 : List (List Nat) := [[22,15,16,12,18,25,19,31,13]]
def s16_d_5 : List (List Nat) := decS s16_W 22 [0x6194102519341026,0x6369102765315902,0x6b934102634102a9,0x6c93410263102797,0x5634102965310289,0x255641026341029,0x4102863410095561,0x2653100955102753,0x265310286531490,0x2763391027634391,204176]
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 8) (nx := s16_x_4) (decH s16_P_5 97 [0x10f201503e00f820,0xf60530152e00f8a,0xf02101060403411,0x10f010202b10f041,0xf0510f0510fc10fb,0x103020215e10fd10,0xf0810f0710f0407,0x40020f40c10f4081,0x20f1034d10f0530,0x606077130e10f]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 22 = s16_d_5.length := by decide +kernel
def s16_P_6 : List (List Nat) := [[22,16,15,18,12,10,40,19,6]]
def s16_d_6 : List (List Nat) := decS s16_W 14 [0x34102f9634e91026,0x341021a630a41026,0x3694102634159026,0x3410289634102796,0x6341022a66341026,0x276531025534102,13155914561]
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 22) (nx := s16_x_5) (decH s16_P_6 183 [0x1200f01013204101,0x41010101200f023,0xf101010101410101,0x400f300f1300f400,0x10f210a10f910f21,0x8500f813018500fb,0x1d10f30c10f3231,0x700f10e10f31700f,0x235010f10f31800f,0x900f515900f0020f,0x20f220f0120f2125,0x20f010b00f0b00f3,0x23141013232520f4,0x4040620f3010101,0x310420f120f3b10f,0x4920f026020720f,0xb20f3a20f520f04,0x10f207021c20f276,0x20fd20f2760f10fc,30222]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 14 = s16_d_6.length := by decide +kernel
def s16_P_7 : List (List Nat) := [[0,1,22,25,26,27,28,29,30]]
def s16_d_7 : List (List Nat) := decS s16_W 1 [3412005]
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 14) (nx := s16_x_6) (decH s16_P_7 21 [0xf10f870106543201,0x20f220f120f2020f,0x620f520f420f3]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)
def s17_T : Nat := 17215836378016444408
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
def s17_Z : List SliceD := [(65535,7,[0,1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,12,16,18,20,24,28])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s17_QM : List Nat := [1,2,4,4096,65536,262144,1048576,16777216,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s17_P_7 : List (List Nat) := [[0]]
def s17_d_7 : List (List Nat) := decS s17_W 1 [4399365]
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_7 1 [0]) s17_cfg (LevelN_nil true s17_T 6) rfl rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)
def s18_T : Nat := 16928163402653428460
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_s_0 : SliceProp true s18_R s18_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,2,16,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_4 : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_4 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)
def s19_T : Nat := 16918030148870662856
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 1 [205060]
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)
def s20_T : Nat := 16918030020021643946
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (4042322160,5,[1,0,3,4],false) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
theorem s20_s_1 : SliceProp true s20_R s20_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
theorem s20_s_2 : SliceProp true s20_R s20_T (16711935,4,[1,0,2,4],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(4042322160,5,[1,0,3,4],false),(4294901760,4,[0,1,2,3],false),(16711935,4,[1,0,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [0x3100321100020010,50]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,6,8,10,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s20_QM : List Nat := [1,4,16,64,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 5 5 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c0,0xff000000ff0000,0xffffff00ffffff00,0xffccffccffccffcc,0xcc00cc00cc00cc,0x5050505050505050,0xff88ff88ff88ff88,0x7777000077770000,0xffccff00ffccff00,0x8888888888888888,0x2222222222222222],[0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0xcccc0000cccc0000,0x3333000033330000,0x7070707070707070,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee,0xeeee0000eeee0000,0xd0d0d0d0d0d0d0d0,0x4040404040404040,0x8c8c8c8c8c8c8c8c,0xf050f050f050f050,0x5050f0f05050f0f0,0xff55ff00ff55ff00,0xeaeaeaeaeaeaeaea,0xf0c0f0c0f0c0f0c0],[0xc0c0f0f0c0c0f0f0,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xaaaa0000aaaa0000,0x5555000055550000]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := decS s20_W 5 [0x8504250394329504,925034034366791]
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 5 = s20_d_3.length := by decide +kernel
def s20_P_4 : List (List Nat) := [[7,8,5,6,9,4]]
def s20_d_4 : List (List Nat) := decS s20_W 30 [0x9532941053210b95,0x9105325059524103,0x4e91053410d9532c,0x5325069532f91052,0x19532101a532100a,0x4106521019657210,0x7410895322a10579,0x534a410532103a5,0x50095382505325a1,0x3250a95329950532,0xa105215065721505,0x4106095784105326,0x3217a053494105]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 5) (nx := s20_x_3) (decH s20_P_4 13 [0x4101041032532]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 30 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[1,4,0,14,3,8,13,16,17]]
def s20_d_5 : List (List Nat) := decS s20_W 17 [0x3248a10632410596,0x324109a632410696,0x6379241063210195,0x632410aa63241089,0x10632150532410ba,0x9906324100963824,0x410532410a963241,0x241065324106672]
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 30) (nx := s20_x_4) (decH s20_P_5 68 [0x5700f20600f500f1,0x12b00fa00f01900f,0x10f87f00f336c00f,0x10f510f410f310f2,0xf810f1653710f06,0xfc10fb10fa10f91,0xff10fe10f810fd1,0xfa10f0120f020f91,0x10f07b10f220f200,0x20f10f200fc10f4,0xf04d10f0210f842,1026]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 17 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[4,1,0,5,6,7,8,9,10]]
def s20_d_6 : List (List Nat) := decS s20_W 1 [3293445]
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 17) (nx := s20_x_5) (decH s20_P_6 26 [0xc00fb00f81706543,0xff00f1e00f0d00f2,0xf210210f2110f010,5570372367120]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)
def s21_T : Nat := 200976200024851146
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : SliceProp true s21_R s21_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s21_B s8_B s8_L (by decide +kernel)
theorem s21_s_1 : SliceProp true s21_R s21_T (255,3,[1,0,2],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(43690,3,[3,2,1],true),(255,3,[1,0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 2 [65536]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,64,128,512]
def s21_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s21_P_3 : List (List Nat) := []
def s21_d_3 : List (List Nat) := decS s21_W 2 [69612998724]
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := by decide +kernel
def s21_P_4 : List (List Nat) := [[0,2,1,3]]
def s21_d_4 : List (List Nat) := decS s21_W 1 [135220]
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decH s21_P_4 4 [12816]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)
def s22_T : Nat := 12451517064844979404
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_3 : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := decS s22_W 1 [205060]
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_3 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)
def s23_T : Nat := 12304021926451391168
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(52428,3,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P_3 : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := decS s23_W 1 [205060]
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_3 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)
def s24_T : Nat := 12298416667711291596
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,10,14),(3,2,10),(4,5,21)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (3435973836,5,[3,4,2,0],true) := mkSlice (w := 2) s24_B s21_B s21_L (by decide +kernel)
theorem s24_s_1 : SliceProp true s24_R s24_T (2863311530,5,[4,1,2,3],false) := mkSlice (w := 1) s24_B s18_B s18_L (by decide +kernel)
theorem s24_s_2 : SliceProp true s24_R s24_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
theorem s24_s_3 : SliceProp true s24_R s24_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s23_B s23_L (by decide +kernel)
theorem s24_s_4 : SliceProp true s24_R s24_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s24_B s8_B s8_L (by decide +kernel)
def s24_Z : List SliceD := [(3435973836,5,[3,4,2,0],true),(2863311530,5,[4,1,2,3],false),(16711935,4,[0,1,2,4],false),(4278255360,4,[0,1,2,4],false),(252641280,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 7 [0x40310100010000,137976938499]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,6,7,14,15,18,19,21,23,25,27,29,31],[0,1,4,5,8,9,10,11,12,13,16,17,20,22,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,64,128,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s24_QM : List Nat := [1,2,16,32,256,512,1024,2048,4096,8192,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 7 7 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xaaaa0000aaaa0000,0xfff0fff0fff0fff0,0xf000f000f000f00]]
def s24_P_5 : List (List Nat) := [[3,4,6,1,2,5]]
def s24_d_5 : List (List Nat) := decS s24_W 3 [0x375261035241055,33]
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_5 11 [141772722243]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 3 = s24_d_5.length := by decide +kernel
def s24_P_6 : List (List Nat) := [[3,4,6,1,7,0,8,9]]
def s24_d_6 : List (List Nat) := decS s24_W 1 [2363445]
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 3) (nx := s24_x_5) (decH s24_P_6 12 [17731543958851]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)
def s25_T : Nat := 2907503881507932
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,3,11),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (858993459,6,[2,0,4,3],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
def s25_Z : List SliceD := [(858993459,6,[2,0,4,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,6,10,12,14,17,19],[0,1,5,7,8,9,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,64,1024,4096,16384,131072,524288]
def s25_QM : List Nat := [1,2,32,128,256,512,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s25_P_6 : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := decS s25_W 1 [4399365]
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_6 1 [0]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)
def s26_T : Nat := 12306273760625339080
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s26_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P_3 : List (List Nat) := []
def s26_d_3 : List (List Nat) := decS s26_W 1 [205060]
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_3 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)
def s27_T : Nat := 17213583384201326306
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(3855,3,[3,0,1],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s27_QM : List Nat := [1,4,8,16,256,4096]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P_3 : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := decS s27_W 1 [205060]
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_3 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)
def s28_T : Nat := 17220338886723170042
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 100000 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s28_QM : List Nat := [1,4,256,4096]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 15 12 4 16 18764998447377 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P_3 : List (List Nat) := []
def s28_d_3 : List (List Nat) := decS s28_W 1 [205060]
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_3 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)
def s29_T : Nat := 17213581176588135648
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_s_0 : SliceProp true s29_R s29_T (252645135,4,[3,0,4,1],false) := mkSlice (w := 0) s29_B s23_B s23_L (by decide +kernel)
theorem s29_s_1 : SliceProp true s29_R s29_T (16711935,4,[2,0,4,1],false) := mkSlice (w := 0) s29_B s26_B s26_L (by decide +kernel)
theorem s29_s_2 : SliceProp true s29_R s29_T (65535,4,[1,2,0,3],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
theorem s29_s_3 : SliceProp true s29_R s29_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s27_B s27_L (by decide +kernel)
theorem s29_s_4 : SliceProp true s29_R s29_T (2863311530,4,[2,3,4,1],false) := mkSlice (w := 1) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(252645135,4,[3,0,4,1],false),(16711935,4,[2,0,4,1],false),(65535,4,[1,2,0,3],false),(4294901760,4,[0,1,2,3],false),(2863311530,4,[2,3,4,1],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [2199828627520]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
set_option maxRecDepth 100000 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,64,128,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s29_QM : List Nat := [1,2,4,8,16,256,512,4096,65536,262144,524288,1048576,16777216,268435456]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x2222222222222222,0xcc00cc00cc00cc]]
def s29_P_4 : List (List Nat) := []
def s29_d_4 : List (List Nat) := decS s29_W 2 [36302760382549]
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_4 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 2 = s29_d_4.length := by decide +kernel
def s29_P_5 : List (List Nat) := [[0,5,1,6,2,3,4]]
def s29_d_5 : List (List Nat) := decS s29_W 1 [2297925]
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 2) (nx := s29_x_4) (decH s29_P_5 7 [106181136]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)
def s30_T : Nat := 12158778622231750844
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_s_0 : SliceProp true s30_R s30_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxRecDepth 100000 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,16,32,128,2048,8192,32768]
def s30_QM : List Nat := [1,2,64,256,512,1024,4096,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s30_P_4 : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := decS s30_W 1 [205060]
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s30_P_4 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)
def stop_T : Nat := 17216961208309489792
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[5,4,1,3,0],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[0,1,2,5,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,5,4,3],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,1,4,5,3],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[5,0,2,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,7,[2,4,1,3,0],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,3,5,2,1],true) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966859414961920,6,[1,0,5,2,4],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (71776119077928960,6,[5,0,1,2],true) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (361700864190383365,5,[1,4,5,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (4042322160,5,[0,4,1,3],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (264913582878960,5,[0,5,1,3],false) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (4294901760,5,[3,0,1,2],true) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,4,[3,5,2,0],true) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,4,[0,5,1,2],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (844437815230467,4,[0,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (52982716575792,3,[0,5,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (4278190080,3,[2,1,0],false) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (252641280,3,[0,3,1],true) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (11141290,3,[2,4,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (3422604288,3,[2,4,0],false) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (1080863910820577280,3,[5,1,0],false) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (4503668347895824,3,[4,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[5,4,1,3,0],false),(71777214294589695,9,[0,1,2,5,4],false),(3689348814741910323,8,[0,2,5,4,3],false),(17361641481138401520,8,[0,1,4,5,3],false),(281470681808895,7,[5,0,2,1,3],false),(4294967295,7,[2,4,1,3,0],false),(18446462603027742720,7,[0,3,5,2,1],true),(18374966859414961920,6,[1,0,5,2,4],false),(71776119077928960,6,[5,0,1,2],true),(361700864190383365,5,[1,4,5,3],false),(4042322160,5,[0,4,1,3],false),(264913582878960,5,[0,5,1,3],false),(4294901760,5,[3,0,1,2],true),(3689292520605548544,4,[3,5,2,0],true),(280375465148160,4,[0,5,1,2],false),(844437815230467,4,[0,4,5],false),(572662306,3,[2,4,3],false),(52982716575792,3,[0,5,3],false),(4278190080,3,[2,1,0],false),(252641280,3,[0,3,1],true),(11141290,3,[2,4,1],false),(3422604288,3,[2,4,0],false),(1080863910820577280,3,[5,1,0],false),(4503668347895824,3,[4,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 432 [0x30421100010000,0x211010212042310,0x1204101004001102,0x402110401110301,0x310040311041310,0x1103011103001104,0x321100303110302,76563470266536208,0x1103211102021002,0x2100020432110430,90654734801764418,0x3011303011012104,0x3200401160311140,76847075547160896,0x2100502014212001,0x34212000a0311101,90654733978632272,0x2000404311012101,72412951314829571,0x216031214010210,0x4232005014232004,0x3200101423200401,0x53120221042310,0x2104012022104121,0x301202210403202,0x3041113030320221,0x2022103111302111,0x200433202210431,0x1050141020052141,0x4022000605314002,0x200321410200410,0x40141321020141,0x5234112004112122,0x1401210513401210,0x320032140121031,0x2004014332104111,0x533401210503411,90408444482556704,0x4132005314022105,0x2200521412200321,0x53140321050141,0x4024122004004122,0x3411210211412200,0x321031140321040,0x2004314032103214,0x511300210101412,0x3140020052140020,0x3002105114002005,0x210512400200541,0x1040121120054230,0x5133012103113012,0x1301210523401200,81351916957863986,0x2104011032004313,0x540301210301433,0x1340120054330121,0x4032005214032005,0x3200321403200511,0x1010140320021240,0x1034032004313022,0x1402200433302210,0x4132120010211052,0x4131205423212005,0x1200431120211120,0x1111041311051132,0x1104211204321204,0x422120311110313,0x32012050232120,0x3211032001013212,0x543211200322120,0x1110320050341121,0x2112004114332102,0x2200533411210503,0x1053141321054121,0x5402012004314132,0x1321210503311210,0x320010120120031,0x2105102012002011,0x511201200540311,0x1320120051220120,0x3132105412022005,0x321210400100501,0x3321043132121050,0x2105411002003214,0x521100200501430,0x4010120051143021,0x1012005034312105,0x3200513431210523,0x50143321054110,0x5114332105211032,0x1432210541102200,0x3221052110220050,0x1000902011205114,0x2421200103100101,0x2220040130226041,0x2002014222003214,72411782816477697,0x2142120042210320,0x2404013214213003,0x411401260431311,0x330061040142130,0x1203031203214214,0x1210542101210203,0x1053210121054110,0x3003211205311012,0x431110101321421,0x2142110330032312,0x5432122004331103,0x3401260543202200,0xb053310124053,0x2000316105014213,0x412423200531100,0x2330065340142330,0x1014233006104014,0x2401200401100623,0x114012003121c051,0x3106312023113105,0x2431310611531202,0x3120243331063120,0x3106415312023106,0x321130642531202,0x1221220032141220,0x2006134012023104,0x533201230412103,0x1141120032141120,0x4022001014112002,0x402212200011321,81915897703432753,0x2003214012003213,0x413202210401212,0x1320221041120221,0x2022103112022103,0x2210321102220430,0x1054121120020243,0x2012004314132023,0x2310321311230541,0x4310120065131320,0x2023105133212305,0x1202432310613431,0x61143220231065,0x3213006214103213,0x401411210601410,86152302431372052,0x6134014333106134,0x1310650311401310,0x213000c065032140,0x4123213006214133,0x13100e0431140601,0x331131063140341,0x4123002031406314,0x2300411160621400,0x341321064032141,0x3006113214123004,0x1403310101321412,0x5332140331065331,0x3214033102011306,0x613431403310600,0x1321032315032115,0x2003014112103014,0x501321200512321,0x1130061040132130,0x4012123006504012,0x23001011400d0653,0x2330123062340121,0x3105135233013105,0x3301310540513301,0x1330132131051354,0x3106133014313106,0x1301310613301433,0x3132130131060032,0x4012001014012004,0x543523301310510,85575133082943792,0x5114013006235114,0x621513401300633,0x320062140332130,0x6514022123005124,0x1102200100321200,0x1221052141322032,0x2203214132205312,0x500211220413322,0x2141121032141321,0x2112203213132103,0x640511321300321,0x1132130050343122,0x2204133122106435,0x1321103300431323,0x3122041343321061,0x6035113213005234,0x2321300521432220,0x2043141121060151,0x5013213003214322,0x1300503421220640,0x32130064350132,0x3005413202206411,0x1321300651100321,0x4110232130064310,0x3006034314133106,0x301140643101212,0x1121051154020130,0x5405122013005423,0x201101300102140,0x64020110330064,0x2013005115432013,0x1543201300543512,0x4061254320130061,0x6432011013001001,0x1300643201103300,0x4120230062310120,0x6003214313106105,0x321433310400150,0x2061350143031060,0x1003006005413203,0x540313210623531,0xf052110222043314,0x3214124213000710,0x2300411401302360,0x2210330010132142,0x3214214000513214,0x2260302160710401,0x3120241331040230,0x2024113103211a06,0x613531202310631,0x2121123032141123,0x2024105312112303,0x312170711642531,0x243331041130226,0x3104223122804132,0x1411330651430202,0x341331002161332,0x3214124000616314,0x501212200723101,0x3132141010121220,0x4011013007133014,0x2320431302240610,0x1132132065141332,0x6034314113106002,0x741623101321400,0x76351154020140,0x4007402015231014,0x41761540512201,24339849355568]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,13,15,16,17,18,20,21,22,23,26,29,30,31,32,33,34,35,36,37,38,39,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,61,62,63],[0,1,2,3,4,5,6,8,9,10,11,12,14,19,24,25,27,28,40,44,48,52,56,60])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,8192,32768,65536,131072,262144,1048576,2097152,4194304,8388608,67108864,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,16384,524288,16777216,33554432,134217728,268435456,1099511627776,17592186044416,281474976710656,4503599627370496,72057594037927936,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 432 432 16777215 40 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xffffffff00000000,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffccffccffccffcc,0xeeeeeeeeeeeeeeee,0xffffffffaaaaaaaa,0xa0a0a0a0a0a0a0a,0xffffffffffff0000,0xfffffffff0f0f0f0,4294901760,0xffffffffcccccccc,2863311530,0xffffffff0a0a0a0a],[0x5555000055550000,0x2222222222222222,0xaaaaaaaaa0a0a0a0,0x3333000033330000,0x3333333333330000,0xffffaaaaffffaaaa,0xf0f0f0f0a0a0a0a,0xf0c0f0c0f0c0f0c,0xffffffffeeeeeeee,0x5555555544444444,0xffff0000aaaa0000,0x3333333322222222,0xffffccccffffcccc,0xffff0000aaaa,0x5555555500000000,0xffffffff55550000],[0xaa88aa88aa88aa88,0x33000000330000,0xffffffffaaaa0000,0x5555555555550000,0xffff00000000,0xe0e0e0e0e0e0e0e,0x5544554455445544,0xffffffffffccffcc,0xffffffccffffffcc,0xffff000000000000,0xaaaa0000aaaa0000,0xf5c4f5c4f5c4f5c4,0xaaaaaaaa88888888,0x5555554455555544,0xaaaaffffaaaaaaaa,0xffffffff33330000],[0x5555555555445544,0xffffaaaaaaaaaaaa,0xffffffff22222222,0xffffff00ff00ff00,0xaaaa0000aaaa,0xaaaaaaaa00000000,0xeeeeeeeecccccccc,0xcccccccceeeeeeee,0xccccffff8888aaaa,4294945450,0x5555444455554444,0xbbbbaaaabbbbaaaa,0xffffffff00330000,0xfffffffff5c4f5c4,0xffffffff0f0c0f0c,0x3333222233332222],[0xddddccccddddcccc,572662306,0xffffffffffffcccc,858980352,0x3333333300000000,0xffffffff55445544,0xffffffccffccffcc,0x3333330033003300,0xffffffffffff0a0a,4126474240,0x55555555aaaaaaaa,0xffffcccccccccccc,0xffffffff0000aaaa,0xffaaffaaff00ff00,0xbbbbbbbbaaaaaaaa,168430090],[0xf0f3f0f3a0a2a0a2,0xf5f5f5c4f5f5f5c4,0xbbbbbbbbbbbbaaaa,0xeeeeeeeee0e0e0e0,4294967244,0x5555aaaa5555aaaa,0xffffaaaaf0f0a0a0,0xaaaaffffa0a0f0f0,0xa0a2a0a2a0a2a0a2,0xffccffccf0c0f0c0,4291624908,0xddddddddcccccccc,0xffffeeeeffffeeee,0x33003300000000,4008636142,0xccccffffcccccccc],[0xffffaaaaffff0000,0x55550000ffff0000,4294954188,0xaaaaaaaaffffaaaa,0xeeeecccceeeecccc,0xcccceeeecccceeee,0xffffffffffffaaaa,0x3333333333330202,0xa3b0a0a0a3b0a0a,0xf5f5f5f5f5c4f5c4,0xffffffffaa88aa88,0xffffffff0e0e0e0e,0xaabbaaaaaabbaaaa,0xaabbaabbaaaaaaaa,0x1111111111110000,0xffff0000eeee],[0xf0f0f0f0e0e0e0e,0xf5f5f5f5a0a0a0a0,0x7777555533330000,0xffff0a0a0a0a0a0a,0xa0affff0a0a0a0a,0x3333333311110000,0x3333333333332222,0xff00ff00ff00aa,0xccccffffcccceeee,0xf5f5f5f5f4f4f4f4,0xffff5555ffff4444,0x1111000011110000,0x1111111100000000,0xccccccccffffcccc,0xffffffffeeeecccc,0x3333333322220000],[0xffff5555aaaa0000,0xffeeffeeffccffcc,0xffffccccaaaa8888,0xaaaaaaaaaaaa0000,1431633920,0xffff0000ffffaaaa,0xffcc0000ffcc,0xffaaffaaff88ff88,0xffff0000cccc0000,0xffff0000cccc,4126537156,0xffffffff0a3b0a0a,0x3333333331003100,0xfffff5c4f5c4f5c4,0xf5c4fffff5c4f5c4,0x3131310031313100],[0xfffffffff5f5f5c4,0x3131313131003100,0xffffa0a2a0a2a0a2,0xffffffffffceffce,4126524612,0xffffffff3b3b0a0a,0xccccccccfdfdcccc,0xa3b0a3b0a0a0a0a,0xffffffff5555aaaa,1431677610,0xf0f3a0a2f0f3a0a2,0xffffeeeefcfcecec,0x5f5d0f0c5f5d0f0c,0x55550000aaaa0000,0xffffffccaaaaaa88,0xffccffffaa88aaaa],[0xffff5555aaaa,0x5f5d5f5d0f0c0f0c,0xffffaa88aa88aa88,0x5577557755770000,0xaa88ffffaa88aa88,0xaabbaabbaabb0000,0xffffffffa0a2a0a2,0xffff0f0c0f0c0f0c,0xf0cffff0f0c0f0c,0xffffffccf0f0f0c0,0xffccfffff0c0f0f0,0x1111110011111100,0xf5f5f5f4f5f5f5f4,0x1111111111001100,0xf5f5f5f5f5f4f5f4,0xaaaabbbba0a0b0b0],[0xbbbbaaaab0b0a0a0,0x5555555566666666,0x5555555577774444,0xaaaaaaaabbbb8888,0xffff3333cccc,0xeeeeeecceecceecc,0xffff0000eeee0000,0xffffeeeeeeeeeeee,0xeeeeffffeeeeeeee,0xdddddddd88888888,0xffff222222222222,0xdddddddddddd0000,0x2222ffff22222222,0xffffffffcececece,0x3b3b3b3b0a0a0a0a,0x5555ffff4444cccc],[0xbbbb3333aaaa0000,0xffffaaaa55550000,0xffffffff33332222,858989090,0xffffaaaacccc8888,0xffffffffcccceeee,0xffff5555cccc4444,0xffffffffddddcccc,3722300620,0xfffffffff5f5f0f0,0xaaaaffff8888cccc,0x7777333355550000,0x1111000033330000,0x3322332233003300,0x55445544ffccffcc,0xbbbbaaaa33330000],[0x33003300220022,1431651396,0xffffffffbbbbaaaa,0xffffcccceeeecccc,0xffffcccc55554444,0x33330000bbbbaaaa,0xffffaa88ffffaa88,0x5577000055770000,0xffffffff00220022,0xffffffffffcc0000,0xaaaaaa88aaaaaa88,0xffffffff0000ffcc,0xffffffccffff0000,0x330000ffff0000,0xaaaaaaaaaa88aa88,0xffccffccffcc],[0xffffffffaaaa8888,0xf5f5f4f4f5f5f4f4,0xffffffff55554444,0xb0b0a0a0b0b0a0a,3149638314,0xffffffff8888aaaa,0x5555555511110000,0xffffaaaaffff8888,0x5555000077770000,0xaaaa0000bbbb0000,0xffffff00ffccff00,0xb0b0b0b0a0a0a0a,0xbbbb0000aaaa0000,0xffffaaaaffffa0a0,0x555500005f5f0000,0x3333222222222222],[0xf0f0a0a0a0a0a0a,0x5555444444444444,0xaaaaaa00aa00aa00,0x5555550055005500,0xddddddddddddcccc,0xf5f5f5f5f5f5f0f0,0x2222222233332222,0x4444444455554444,0x2222333322222222,0xa0a0f0f0a0a0a0a,0x4444555544444444,0xffff2222ffff2222,0xdddd0000dddd0000,0xdddddddd00000000,0xffff000055550000,0xffeeffeeffeeffee],[9570295239278626,0xffcc0000ffcc0000,0xffccffcc00000000,0xaaaa8888aaaa8888,0x8888aaaa8888aaaa,0x88888888aaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaa0000aaaa,0xaaaa0000aaaaaaaa]]
def stop_P_5 : List (List Nat) := [[415,431,390]]
def stop_d_5 : List (List Nat) := decS stop_W 32 [0x2981676801670d76,0x165760167d94a619,0x3260163214d619cc,0x624d016326693c16,99890452756521657,0x234d64c01637b669,0xa6194c163264c016,0x3c012b3264c1632b,0xd163261902b328a6,0xd3260162b2b96044,0x1680d264d601654,0xd3239674d016326,0x4d6190632f1d6068,0xa5c1632601602d28,0xb9e960657a79b966,0x96298162b9606279,0x94d16326014fb39,0x299b9601690d2e96,441194493141014]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_5 5 [65794]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 32 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[390,431,395,415,248,220,429,407,413,143,412,222,433,400,434,458]]
def stop_d_6 : List (List Nat) := decS stop_W 208 [0xc916709669016726,0x1672097801670960,0xca60167209397190,0x67680167e9680167,0x57780167d9629801,0x7801657397198016,0x16574a78011a657,0x4a0d362949814768,0x4a71929814737801,0x90165759701473d9,0x5759701657395971,0x712d016576194914,0x577a39719016577a,0x57da6cc016576016,0x971901657da7ea01,0x2d01672601657da3,0xca3971901672ca72,0xe975c01672601672,0x1672e93971901672,0x7239719290167270,0x2d6016574b629016,0xd6016577b6016573,0x608b165760165742,0x165252d60dc1572,92901199197861302,0x3271929491472749,0x272d62d71929f914,0x719299b143270143,0x1438970142b98909,91067983827407512,0x90143270152ec896,0x43266914320c69a6,0x196914325976a691,0x3259769143239597,0x143200d597fc6914,0x28a7690fa1632769,0xea69016327690163,0x16327a4d69016327,0x7690163239719690,0x63200d7fc6901632,0x6903a43200d76901,0x143276901432b4d7,0xc4d690143276b690,0x32a9719690432a97,0x6901432b97fc6904,0x4d3276901432e1d7,0x11a482d32769014d,0xa9097014fb320970,0x143292d09701422a,0x2b328a64c0163260,0x2b327ea012b32601,0x7190162b327010b6,0x2b32ba70162b3239,0xb09601680d326016,0xfa6320939701634,0x2f1d60163209b0d7,0xa73c016320970163,0x602d326190632098,0x2e4d601637b09601,0x960a2d163260163,0x60162b90960dc132,0x142b909701632b2d,0x39960132ec096490,0x4d04532c0d79a014,0x32604532c0d05d7f,0x70d0d1632601615d,0x2c2d6025dd0d1432,0x276a01632e970165,0xa01439966a0fa653,0x35d61906537a7976,0x75c0163279701632,0x3e0d2619063279e9,0xb0d7016399796016,0x65279b960653279,0x3e0d2603a4399796,0xd719043997961904,0x10d45d711a453210,0x2785c01632714532,0x1670d326801670d3,0x9816327801639960,0x32701632d94a7192,0x83c165327055d165,0x652b970165d65327,0xd972986b14327801,0x9014fb327014fb32,0x9a9701422aa9d972,0x9298432a97801439,0x2997192914322a71,0x8011a43997198143,0x1a43272981432b97,0x60142d2dd9619298,0x2d32d970132d9e2d,0xb270453275d6014f,0x165eb2397190165e,0x285d601652b95970,0xd7095d1653270163,0x6537aaa7016532a5,0xb5d7016527ab9701,0x16535b7a7016532,0x3c5d2719cc165327,0x2601652dab970165,0xb632f0d7d5d0163,0x32601632f0d39701,0x8b1632e970e5d16,0x2b9e9601632aae97,0x2e9701632f5d6016,0x190163299701635b,0x1634b60163299397,0x6326006d16326290,0x60101d328a60116d,72571229864813435,0xb26d6290162b96ea,0x601636d34b601654,0x534b39601534b11d,0x46d606532aa8a706,0x1656d37b601657b,0x4366d26016590d26,0x2c9960143991c601,0x997014376d260143,0x43299a976b01432,0x296d70145386d619,0x7014523bb9701453,0x403d32701453a6d2,0xa70143990a6013d1,0x1432997192914320,0xaa604532b6d61949,90962165707654041,45925297446]
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 32) (nx := stop_x_5) (decH stop_P_6 521 [72471143823446032,0x1981f0881f10101,0xb1f020101a81f01,0x9105910101010139,0x25939010159c81f3,0x1f21212020581f20,72638390102663227,0x2121212121039202,0x6215095121210121,0x1010101010561610,0x1f191f4b1f49f81f,0x1f10610496b1f15b,0x391f48b1f7b1f029,0xb1f7b1f5591f491f,0xfab1f9b1f01691f8,0xf04db1f04cb1fbb1,0xfb1f047070704eb1,0x47eb1fbb1f0c1f07,0xc1f07cb1f0701c1f,0xf891f074b1f3c1f2,0x91f4c1f1010104c1,0x1f046b1f044b1f09,0xf6b1f5b1fdb1f45c,0x1f070eb1fa91f5c1,0x743106104901016c,0x1f0c1f1931916171,0x50671416101017b,0x2037c1f210108108,0x1f56129c11f0e91f,0x7c1f430430c11f8c,72340210434918706,0x9019c1f0a1f8c1f1,0x6129129561510502,0x4693904010b1f025,0x6910092009259009,0xc1fbc1f11a1f0193,0x20f23a1f5b61f24b,95879607092679257,0x902080092011931,0x5a1f81932431f320,0x1203b1f820098c1f,0x920420cc1f301319,0xdc1f231920303234,0x923026a1f209c1f8,0x214ec1f1017a1f0,0x1818020812020202,0x121213219ec1f269,0x121308a1f2181210,0x1dc1f9a1f101012,0x61f1011a1f129141,0x1ca1fba1f8aa1f1b,0xf7a1ffc1ffc1f150,0x1fea1f0610291fc1,163993219450]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 208 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[431,390,395,220,280,413,429,248,222,230,143,41,407,199,275,308],[415,188,284,201,283,289,299,195,389,210,214,400,403,363,397,259],[200,408,251,430,364,229,388,267,300,340,65,477,231,309,433,434],[435,436,187,439,441,442,445,447,449,450,451,465,466,472,473,215],[476,33,481,487,488,530,417,264,533,381,562,573,358,385]]
def stop_d_7_0 : List (List Nat) := decS stop_W 159 [0x14578979b0145727,0x3981901457289880,0x9014732701457289,0x730970c914730976,0x2097016720968014,0xf901432097490147,0x939819014732098,0x70c9165727014732,0x14577c270145726c,0x1657270165727970,0x165760145722a780,0x572a749801457780,0x737801473ca78014,0x8801473d97298014,0x4573398198014573,0x4a88011a45738801,0x7016575968014573,0x4573598490145759,0x7014573395981901,0x65725a70145721d2,0x657da6016577a601,0x16572701672ca601,0x2701657223d7031d,0x1657233d7f901657,0x901672601672e960,0x5728a70fa1657272,0x41d7ea0165727016,0x7010b65727016572,0x1657239719016572,0x4573b7016572ba70,0xa749014570a74901,0x490147274901472c,0x3981949014572829,0xd014732749014572,0xca7031d1432ca722,92098162957751346,0xa7014732ca39819,0x9014522a7f901453,0x272d729f9014327f,0x9f90145328f90143,0x5328f90145323981,0x453262d8f901d6d4,0x1901453251d8f901,0xd3260145323951d8,0x19290147328014a0,0x4573729014732398,0x27020d14572708b1,0xab1573270e6d1453,0x735b701453252d70,0x270145761d270145,90952250411054803,0x5328299b0143279b,91534589999820820,0x8c8190145328c89b,90961046504026681,0x970c91438909769,0x1432890988014389,0x7014328909398190,91067565987923923,0x8988014389d97298,0x4538939819801453,0xa88011a453898801,0x5389598801453894,0x1453893959819014,0x3981929014328980,0xd145327290143289,0x89708b1453897017,0x14527d3270ab1532,0x237d701452b98970,0x7014535b89701453,0xc91432769014321b,0x7976901432bb7690,0x691432cb66901432,0x4325966901432597,0x1432769016326691,0x76901432a976903a,0x9014327496901432,0x97196901432747d6,0x6901432769014323,0x97690143200d7fc,0xc916320979a01432,0xc0970c9432a90970,0xc943209397014326,0x3209701432090c70,92256862127312916,0x2790976a01432097,0x703a432790970163,0xdb20961904327909,0x960140d32096014,0x43281d096071d432,0x32097801482d3270,0x8803a14320988016,0x22a097801432a909,0x8198014320980143,0x4320988014320939,0x801432094a88011a,0x9598190143209598,0x21d3209701432093,0x98016325a097014,0x162b326014325aa9,0]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 208) (nx := stop_x_6) (decH stop_P_7 1297 [0xf101010401402010,72340172838101169,0x1610105b10fb0f01,0x10c0f0106b601010,0x7b06b5b0b1f11c0f,72445725983699339,0xb104c0f1090310e9,0x8b05c0f101010107,0x4610101490105b1,0x781f101491010123,73941371005763841,81357883909116161,0x9b010101015b1f49,0x1218b1fab6b1f490,0x1f0bb1fcbbb21012,0x1020db61040401cb,0x10dbab20105b1f20,0x1f601010ebeb1f10,0xeb014bb0c1f0108b,0x4cb1fac0fbb1fcb4,0xfb01bc0f19b10c1f,0xc1011cfb1c210c,0x17aa92491019b24,0xc1f5c1f2f94c1f12,0xc1f08c1ff97c1f16,0xf05b1fbc1f1ac1f9,0x212cc0f01dc1fcc1,0x1010900f01214901,84936105317761353,0x910109b0a907a149,0xfec1f121217aa924,0xab10d1ffc1f26b1,0xf213d1f214913c2c,0x1f12121214921ec0,0x121249121fc0f24d,0x15d1f2128c1f1212,0x7a0121492120d0f2,80236890329000594,0xd1f020217aa92491,93489894387618327,0x7b3d0f0a0a905d0f,0x101fbbb09c1f5c1f,0x1a9101bcc1f3d0f0,0xcfc1f3d0f5ca9010,74215457164435746,0x1f8b1a7a901211a1,0xc1f1a0ccb0ac1f6c,0xa923c0d1f1a06cd,0x920a92490101ad1f,0xf101db021012010a,0x47c0141c107cbd1,0x10101010101bc1f2,0x9d0f010108d0f010,0xcc1f191ad0f0310,0x9010dc1f81010101,0x32b20bd0f612e90e,0x310190101701f040,0x1034143192bed1f0,0x83043dd0fbd0f438,0x804104103190ed1f,0xb8119bd1feb1f103,73204952323310286,0xc08c07d1f23803c4,0xc210101901904c28,0x68c030fd0f4c208,0xf20405c201421901,0xf21019042404ad1,0x2fd1f10903101022,0x4102034fd1f2120,0x1010101010101042,0x1f0101010100e0f0,0x10100e1f101010e8,72349793564877040,0x1f2e0f49c2012e1f,0x414fd1f0420142e,0xf03202020204029c,0x2119103e1f202230,0x2330f790a2420141,81100038318460704,0xf294e1f31042042,0x290960090131294e,0xf0910ca0295e1f0,0x96e1f0360131294e,0x9129160302903b02,0xbcac602912901012,0xe1f9e1f291291291,72340176479395610,0xbe1f1da830f0cf0f,0x2aee1f10de1fce1f,0x2f1f1f1f0f1ffe1f,0x9191f3da1010101,0x31014f1f09293f1f,0xf1f295f1f3f81f09,0xf7f1f313da102936,0x1030908e0f2908f1,0x939e0f29da010129,72367296227641648,0x917f1f09ae0ffe1f,0x2932909ae0f9f1f0,0x90293be0f1309101,0x9309be0f0f1f8bc2,0xf1f1f03b9e1f2930,0xaf1f0918f1f09ce0,0x3bf1f1030929ce0f,0xf293ee0f293de0f1,0xf1fde0f2f1fcaae1,0x134e1f1293de0f33,0xf0101015b0fe0f0,0xf0f101010131300f,0x2f0f03030960091,0xf03f0f80960ca016,0x17010910910965e1,0x6033b036e1f03030,0x3010101014f0f013,0x6f0f301301015f0f,0x912912913605a603,0x2912912912912912,0x18cf1f610020f013,0x18a0716b07f0f010,0xdf1f039f0f090708,0xf1009031010ef1f1,0x930189aef1f0af0,0xcf1f09381010101,0x101ac01010193083,85726794469114640,0xf10178a0101cf0f,0x2f135a0ff1f3df,0x402f302f202f102f,1613713455]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 139 [0x2098a70fa1632097,0xd7ea016320970163,0xb632097016320941,0x3971901632097010,0x163209ba70163209,0x9397014321c0970,0x14320991d703a432,0x3209701432c20970,0x190432a90976b014,0x432098014320a097,90952235761617153,0xc89c490143209849,0x3257d6490143209a,0x26014350d2097014,0x8b14320970a2d143,0x2096020d14320970,0x701432aa0970ab13,0xa1d209701432b909,0x601443d320970143,0x435b209701432b2d,0xd2601461d3209701,0x90145b1d270165b1,0x4532753d01453274,0x789a01453289a0c9,0xa01453289a016532,0x853d9a0145328499,0x263d79a01453263d,0x6299a01432701453,0x4532c0d6299a1432,0x267d7073d1453270,0x60145377d2701453,0x145320c70143991b,0x32e97087d1453278,0x7290c9163270c916,0x65323970c965328a,0x53270165320c70c9,0x90c9432a976b0c94,0x4532704532a90c72,0x7014532a7d797d01,0x326c39729014326c,0x9970b7d145327045,0xd0d143260c91432,0x45c1d270165c1d26,0x97c7d01453274901,0x16532730d045327,0x278073d14532830d,0xd01453270d7d1453,0xc327014532f7d7e7,0x190457c327290147,0x45325a786a145327,0x53276a01653276a1,0x496a1453276a03a4,0x32c2d76a14532bc7,0x27296a0143270145,0x5db279708d6a0143,0x970140d532797014,0x65379da7016537a7,0x27970163279e9701,0xfa6532797290163,0x4327971906532797,0x45327991d72903a,0x3228d70145318d27,0x7970143e0d260145,91085164059570841,0x79b9719290432797,0xa970165db2604532,0x183d53260145db2,0xb238d70183d5db26,0x970153248d60145d,0x1d653260140d532a,0x210d70653281d607,0xb81453210d681453,0x53258d6811a4532c,0x25980145368d2701,0x4532395981981453,0x598811a453259881,99974844976017994,0x632d972980163278,0x8a880fa165328801,0xa801653288016532,0x5328801653278d8e,0x8016532398198016,0x5324a88011a65328,0x8803a1432d988016,0x1453278093d14532,0x2801453288d7093d,0xd014532786b01453,0x80145fb32898]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 208) (nx := stop_x_6) (decH stop_P_7 1121 [0x2f391be1f702f391,0xf8a1391ef0f39180,0x7b02f1a02f390902,0x2f10c02f739ff0f,0x2f17d02f139ce1f1,0xf391e02f39de1f20,0x970139001f391f02,0x101f01012f2a18a3,0x2f7071390178a39,0x1cc0390601112f3,0xe1f402f3a1907071,0x8a6a1b010106a7bf,0x7391391d02f312f,0x71a197013971078a,0x240f708b0f1f502f,0x13901412f2a902f7,0x7060602f2a790190,0x30710101501f010,0x729709709383093,0xd0f0170978093971,73730998594966280,0x1f34a33913916a01,87433577478303871,0xc01309010e91701f,0xfc0309109309fc0e,0xa01012912906a097,0x1000d0129901f29d,0x12fb91f013600903,0xd03029b91f031,0xc039030290293603,0x63029fd0f297101c,0xb2930612f6cc3903,0x60090129604a3b03,0xf091019f1feaaaea,0xa00e1f6a1315ac01,0x36afc09312fc01f6,0x36009600960ca030,0x939109701010938,0x2fd01f05a6029129,0xd029029d01f05a41,0x2902905a60096000,0x105ae01f09e01f60,0x121712121b91f01f,80810329388417466,0x1043121212121b91,0xf0131440f3712f12,0xa14141891912f812,0x1031712f3141410b,0x1a12f51016891460,0x5179b12f10101517,0x50505051515111f1,0x5130505050510190,0x2120240695010101,0x11f1210420120459,0x910511f202041084,0x304611f590611f01,0x2f10821f41010310,0x1f48c12f14711fb1,0x14179415911f1471,0x1204101895151014,0x2010101207270ba2,0x6060990304b60320,0xe12fa11fd12f010,0x199b9f12fa11f101,0xf04d11f040b99912,0x21901060990bae11,0x360022f3d12f6014,0x360022f30190950f,0x1018910193f11f30,0x561018916040021f,0x22f1221f1c912991,0x7010101051c90991,0xe12f215322f1222f,0xf101017422f15127,0xf996910622f10522,0x199321fc91c91f12,0x20722fc9199421f,0xf822fc906122f0c9,0x2f1040990422f521,0x21f1910740101492,0x4619010621f0ba06,0x22f1019303131640,0xa22f3721f03721f5,0x36010101010821f1,0x2f181022f313821f,0x921f0922f3921f62,0x4a22f30360b22f3,0xa1f09940360b22f3,0x91d910822fa21f00,0xd915d9142141415d,0x21fa142141215d91,0x890d91b95d914141,0x4d22f189140c22f1,0xa42141d910c22f10,0xe22f1404211f0109,0x57126b1f032ff22f,0x7010d132f10ab157,0x8b1f04901cf0f050,0x49d21f012332f071,0x21f20432f9951791,0x2632f020532f491e,0x1491791601275179,0x1bb0179621491612,0x15b93a1910d732f0,0xfbb1f571acb10105,0x32f79cb1f7057131,0xf207231f09070803,0x404712147407231,0xc832f20a20461901,72497506130759741,0x2f331f3069596101,147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 147 [0x522aa980145fb327,0x98014522aa978014,0x32a9d9829801432a,0x719804532a988014,91532863397450555,0x1432749014522a78,0x8f901432d9729498,0x5324a8f9011a4532,0x8014322ad97f9014,0x22a4a8011a45322a,0x829014322a701453,0x22a398190145322a,0x9680143299701453,0x1929814327801439,0x32d98298011a4328,90966529412792340,0x2d978011a432d988,0x1432d94a8d1d0143,0xa3d701432d94a780,0x8801453aa7801453,0x1a453288014532b9,0x780a8d1453281980,0x52d2d7d1d01a4532,0xd7801532e2d78014,0x5f2d328045324ab3,0xeb270165eb268014,0x90145eb328490145,0x95960145eb323981,0xc3d143260d701439,0xd819014325960d80,0x3259801432395960,0x1653239598190165,0x2c8d70b8d1453270,0x6b01453259801453,0xa5971904532a9598,0x4914532598014530,0x959801453aa59719,0x16537a5a7014532b,0x5ae97016535ada70,0x601453292d701632,0x6532e8d60d8d6532,0x327a812d01653270,0x90165327a8010b65,0xaba80165327a3981,0x8d01653270165327,0x532da7cc0165327f,0x819016532da8ea01,0x32f0d6016532da39,0x32e975c016326016,0x71901632e97010b6,0x32e9ba701632e939,0x1632701632996016,0x729016328a7290fa,0x601d326ea2901632,0x2397192901632701,0x9d0165327290163,0x65324b70165319d6,0x3211d7016534b601,0x70fa65323970fa15,0x165327016532b0d,0x27ea01532d3d729d,0xc01653270165332d,0x6532619065328a73,0x9d60653249d6039d,0x60165327b7016535,0x165342d27016537b,0xc1532608b1653270,0x32aa70153269d60d,0x1d2701652b960165,0x7016535b2701653a,0x9d321c779d014532,0xc799d01453270148,0x5321c39729014321,0xa9d703a143299704,0x14532b9d701432c2,0x32c272901432c270,0x7c9d014532719045,0xb014327014532d9d,0xa970143299a97296,0x532aaa9719290432,0x3274901e3d532704,0x4532f9d7490e9d45,0x3b8f9014533b7490,0x5323bac89c014532,0x23b801e3d5326014,0x45323b3981901453,0x20a8014530a8c701,0x45320aac89c01453,0xa801403d320a701,0x20ad0a8013d14532,0x829014320a701453,0x20a398190145320a,0x7490143299701453,108066837554]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 208) (nx := stop_x_6) (decH stop_P_7 1400 [0x1690df1f331f04b2,0x1fa32f0136912119,0xb32f631f104b6933,0xf1f631f042162420,0x2fa32f030832f20e,0x2f03970f020d21c3,0xd20a06930b32f193,0xe901018904034a20,0x101db02010106e90,0x310f90101e91014,0x731f87693141f109,0x2f0831f100903101,0xf021412931f043b3,0x2f21b31f10420a31,0x32f212c31f0421e3,83615741120553230,0x9818030f32f10101,0xc32f81e31f132f12,0x3042f8e31f01010,0x19af32f409ceb183,0x2f2b20d4f31f10d4,0x4242f3f31f142fe3,0x4e0f4319a041f09a,0x3141f0242f41042f,0x101010109301199a,0xca0ca009141f0938,0x9442f616342f010,0x9542f101731f083,0x9731f09809241f1,0x41f332f02e1f0c1f,0x801014189141092,0x20a732f21020464a,0xa1f242f0eaaa142f,0x3341f270211f434,0x441f642f04b60414,0x2f0541f0604342f6,0x9269060642f40444,0x41f10542f641f316,0x42f21842f742f017,0x8842f10104103197,0x41f0181020f13103,0x1019a0ac81901018,0xa742f10101bc8010,0x42f01fb05103a190,0xc1071a7842f0519,73143916240855440,0xaec01e91034a021,0xa0101640404a1c0,0x2151942f20eaaa2,0x5121a42f2a252159,0x941f42941f690121,0x5f91c91c9120ff1f,0xf912124c1f1f91b9,0x42f7561f02157571,0x90a1b159f912751b,0x5c1fc42f51b953a1,0x159e42fd42f1122f,0x6c1f99571a76c575,0x7902f9052f1f42f0,0x1f051921212b952a,0xff9101a80f01597c,0x8c1f159150750152,0x193a1b0a15906010,0x1f252f515152fb95,0x76c7575352f0109c,0x2f452f1ac1f9951a,0x41fec1f1652f7955,0x79121e22f322f51c,0x1215c41fd41f12a1,0x72552f71795031f2,0x25921852f721752f,0xe41ffc1f3a793a51,0x5e41f952f51422f5,0x7571757a52f5e41f,0x957570d1f575652f,0x5212c52f1b52f2a9,0x1f11915f41f2792a,0xd52f0132f622f105,0x151f21f52f21e52f,0x215251f212062f15,0x2f212262f15162f1,0x1f15462f15351f36,0xc5462f262f119103,0x513ad52f510d00b2,0x3a5d9562f50b5fa0,0xf03c757101195195,0xa80f517575257e52,0x1ec0f015551f1791,0x1f1651f3d1f01190,0xf651f0105802f175,0xc959762f751f662,0xf751f59651f390f1,0x1962fc9862f59f52,0x5b952851f862f212,0x202902fa51f951f2,0x12192012b51f962f,0xf5a02fd51fc51f25,0x15151515f9152722,0x1011901fc0f04d1f,0x95c02ff51fe51f20,0xf51f1212102532fb,0xf79161f25061f205,0x91c915152a62fd02,95246233485680031,0xd1f1750119010d0f,0x5f02f1461f1361f5,0xf461fb62f361f010,0xfc90f10995059c62,0xf15362f461f59361,0x57119011d0f06d1,0x2f561f06077d1f01,0x30d4c0b920101085,0x5930d059b9cc761f,0xd91d95d959761f0,0x7901512119015c01,0x61f0605d42f0861f,0xf692a62fc90952f8,0xa2c912aa695c2d62,0xc9352f2e42f312fa,0xfaa942f732f2822f,0x510190505562fa52,0x905052fad1f05050,0x2f961f6051210101,0x10119101418910c5,0x1010461901910107,0x2070f62f141e62f7,0xf62f81922f318106,0x190169019018131,0x72f130690211f61,0x694669030172f10,0xf219010694b18913,0x272f0102832f0071,0x3072f1313dc32323,0x2f310f0f10272f31,0x4323203372f131c3,0x469323203372f20d,0x4102012104a0a61f,0xf28901472f010ba1,0x72fd61f572fbaa91,0xf61f34e61f2772f6,0x1f071f41341b5891,0x1f346c534672f117,0xf08591f01472f027,0x471f3572f371f772,0x13872f61910471f0,0x3571f308872f06e9,86695420019894047,0x10a72f972f101891,0x871f771f410a0193,0x1971f0831341a72f,0x1972f0101051f1e9,0xf2b00b7c0380b72f,0x24180b0ecb72fa72,0xe940b190ec03045]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 28 [0xd153274901452b97,0x9c0f3d453274901a,0x22ad70453204dac7,0x350d3ad28014350d,0x704ad14329970145,0x43299701432995ad,0xa701432993971901,90964345705546538,0x7ad70145326ad729,0x145328ad708b1432,0x9ad70dc20d153270,0xb1532aad70ab1532,0x2ec60ab1532ec70a,0xa70145bad3270153,0x5390d27014cad32a,0xad7014532dad7014,0x14532fad7014532e,0x1bd701435b20bd70,83250]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 208) (nx := stop_x_6) (decH stop_P_7 317 [0x92672f0fca71f120,0x20202020fa202427,0x102c72f4c72f2020,0x3b71f40090310190,0x8381318183131810,0x8037a1f819838181,0xf8010181f32fb22f,0x372f8c71fd52fd72,0x3c71fe72f81b72f,0x8e71f1381301800d,0x38e71fe52f830783,0x72f8048901046038,0x20bea421014a60d,0x562f2eae72f4142f,0x71f20120120aa484,0x190103603019030f,0x20fa272060710590,0xd06f72f260212720,0x6081f63646383630,0x606340fd0f030659,0x40d2596324283260,0x7281f40d596381f2,0xf40d3e1f30d2381f,0xfa40dfa70381f612,0xf012964a0330f210,72497675178150401,0x120d62f606959201,0x4201204619010420,0x105a6009607b0f20,6906256]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 473 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[390,431,280,220,395,39,41,46,275,187,70,62,299,210,289,188],[429,283,397,413,143,213,309,34,228,195,205,51,47,204,32,65],[9,240,5,64,364,245,33,238,222,274,131,296,215,248,389,247],[263,183,50,108,145,156,433,434,435,223,63,381,627,708,709,110],[109,308,142,186,266,441,30,494,495,496,498,499,519,520,55,66],[82,89,165,146,170,178,179,184]]
def stop_d_8_0 : List (List Nat) := decS stop_W 53 [0x4732097014572897,0x27980c9145732801,0x7801457328014573,91606195533596019,0x16572601457325a8,0x732ca74901457270,0xd8031d1457328014,0x1457328014573223,0x51d7f90145327f90,0x14573233d8014532,0x4573282901473270,0x981901457328010b,0x45732ba801457323,0x9802bd1453289801,0x53289801453bd328,0xc79b01453279b014,0x54bd328980145328,0x8980143289097014,0x532798980c914532,0x8978014532898014,91541582573999187,0x328970145325a898,75229902139461652,0x8939819014532898,0x1453289ba8014532,0x321b097690143260,0xbb70c91432097014,0x1432790970143209,0x3209701432cb0970,0x9701432095978014,99959445370643872,0x2a909703a1432097,0x49014320970143]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 473) (nx := stop_x_7) (decH stop_P_8 1255 [0xbeb1069db0b1f050,0xf5b1f4b1f0c10f0f,0x30998b1f7b1f6b1,0x1f0bb1fab1f106cc,0xca0db1f1cb1f015b,0x3a101317ae902b0,73361687492628601,0xb1f0101fb0f0103a,0x9079010308a01f,0x79101016b1f0dcdb,0x5a0f901c1f100c1f,0xa0dc121091010120,0xc1ff10fdb090e91d,0xc1fdc4c1f3c1f092,0xc210921012010105,0x1f1f10f7c1f6c1fd,0x90bc1fac1f9c1f8c,0x320f02dc1fcc1f00,0xd1f109fc1fec1f10,0xae943a0101a09100,81170806000972829,0x1f07b1f6c0f49101,0x1ffb1fcb1f3d1f2d,0xf1d1fcc1f2c1f0c,0xd1f06a03b04d1f6c,0xc0f8d1f7d1f6d1f5,0x1fbd1f0ad1f9d1f6,0x1ffd1fed1fdd1fcd,0x620f492e1f1e1f0e,0xdc1f3c1f10108b1f,0x620f4e1f1013e1f0,0x5021012010105e1f,0x820f6e1f620f2101,0xf0b90148e1f7e1f1,0xf5e1f4d1f5c1f9e1,0xce1f106be1f03ae1,0xdb1f5d1f44ade1f,0x3a10131ae1f0501f,0xa0102eb1f17a1040,0x308d0f06d1f4103,0xb01c1f7d1f41a101,0xa101210101be1f07,0x1010cc7b0e91da03,0xf1f00d7bfc09ec0a,0x1f20d10d11d0f291,0x20f025f1f312134f,0xa20f00903020290a,0xd1f1097f1f6f1f10,0xf41dae943a010090,72374668338596049,0x26e1fad1f6c1f01,0xf10298f1f0200d03,0xbf1f13a0af1f9f1,0x4310c10cf1ffd1f4,0x1690101da0df1f10,0x91e91c910ef1f43a,0x8c1f1ab1fc20feb4,0xd20feb491010ec1f,0x1fc20f7e1f490e1f,0x2731e9d20fb9eace,0xe91e90e906f1f10d,0xd20fc20f9f1fff1f,0xa21da0401dae91e9,0xafbc9e91030f3a0d,0xc9fc1f9c1f1bb1f3,0x98e1f41e1f030ffb,0x13030ffa3de1f3ac,0xaaf1f7f1f20d2312,72885526343051587,0x43a101012202f1e9,0x1e94618b2e1f41e9,0x10102101013101e9,0x121010100b1f1010,0xf090b1f041404090,0x910101010302f430,0x40402f430f09210,0x602f502f48408104,0x9009030202431213,0x101200940d30d106,0x19b2a4690100910,0xf06302f03099902f,0xd02fc02f1b02fa02,0x691a02f014a12a0,0xf01069010107a101,0xdb01a120101010e0,0x6910101b02f0530f,0x2101009db02a19b0,0xf530f09e02f1a121,0x2f4104040012ff02,0x412f1312f212f11,0xf512f10690200905,0x2a46900912009612,0x2f02402f0302019b,0x41690812f712f1f0,0x12f19b0912f10413,0xb12f46916901010a,0x630feb4912a1c910,0x502f27312a6aa96a,0xc12f2a12a02a030d,0x12f1c02f630feb49,0x12f2a491010512f1,0x2a40404630f712fd,0xd040109b219b2a1,0x3b50dfbc92a10405,0xd602f2312133ba9,0x12f1d02f50dfbc94,0xa450d812fc9612f2,0xf12f1012e12f1012,0x12413412a4691010,0xf902f4b1f481f12a,0xf222f122f022f830,0x2f522ff9422f6322,0x1f722f830f6f9662,0xf6a22f922f822f48,0x22f6830f6481fb22,0x29f22fe22fd22fc,0xca30306032f3022f,0xf0122f2b930f992b,0x132f01399a02f5b1,0x32f990232f99a30f,0xf996432f99a30f13,0x222f06632f990532,0xf38a3d10f36e0f03,0x3b30f0732f399322,0xf932f0130306832f,0x2f3b30f1a32f3b30,0xf0422f60290f90b3,0xf9906ad32f09ac32,0xf960606f32f30e32,0xf0420f042f5af95a,0xf06060101b02f6b1,0x342f242f1c30f142,0xf1c30f442f10cc10,0x19913742f642f542,0x990e00f099842f3,0x606622f522f0f903,0xf966b6f9a42f942f,0x36996d30f0b42f6,0xd30fc42f0606101,0xb96d30f1d42f6e0f,0xa7b1f0722fe42f29,0x2f142f932f132f09,0xf052ff42f09a6ac4,0xf452f352f252f152,0x822f1cca652f552,0x2f0752f990a32f99,0x9ff0f9a39a6e0f24,0x38a3952f996852f9,0xef0f9930a52f922f,0x42f0232f306b52f3,0xf3ef0f9a39ad42f3,0x8b1f0a22faa0ac52,0xd52f10cc1010109a,0xf52fe52f1101f69a,0x9913162f99062f3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 51 [0x43209701432bc097,0x971901432097010b,0x43209ba701432093,0x53270145b1d32701,0x80c945321b79a014,0x321b5a880145321b,0x1b80165321b70145,0x5321bbc849014532,0x32829014321b7014,0x91453259880c9145,0x32a970c91653270c,0x280145326c70c945,0xc914327490c91453,0xc70c94532397290,91692480067618098,0x279bb730d0145327,0xb78014532bb80453,91535148320183083,0xc3272901432bb749,0x986a014532701457,0x4532798014532cb7,0x9801453279598801,0x65327970145325a7,0x279803a453279701,0x453279bc84901453,0x2797290143279701,0x60145db327190453,90306404884438450,0x53281d6071d45326,0x32cb7814532cb704,0x8014532cba980165,34381050457]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 473) (nx := stop_x_7) (decH stop_P_8 1111 [0x362f62c629262f6,0x101036996001f9a6,0x62f30c6001f6069a,0xf130562f37916294,0xf630662f3352f201,0x6363201f762f3201,0xab1f301fc22feab9,0x42f6b32f996ac02f,0x6a862f99099942f5,0xfe52f6c52f99452f,0x6a962f99301f6301,0xb62f30a62f39963,0x4bd22f33a36a360d,0x432f360dd02fbb1f,0x552f60da42f642f6,0x60d64bf52f6852f3,0xf60d62f629c62f63,0x9168b699401f0e62,0xf199652f401f1997,0x72f03f62f0636401,0x70340f02172f070,0xc0272f70032f440f,0x540f472f0253c023,0x172f672f02572f07,0x972f440f872f772f,0xb72f1907540fa72f,0x10796901903272f0,0x20d906902020203c,0xf020206902c72f0,0x49f62f020202074,0x840f089039472f89,0x572f1049072f0890,0x20d72f10172f4010,0x72f020ba0940f020,0x20202069020202e,0x305a72f972f30202,0xf9169121693f72f0,0x2b101ca1fa15a101,0x3125082f15271279,0x12182f1202b0ca02,0xf0f7acb1f0279069,0xf7a0189590132f4,0x2959282f4f0f7aa0,0x90482f59382f4f0f,0x2f5939582f59a985,0x782f70a40f320768,0xf7a130232fb40f0,0xa40f882fb40f19b4,0xc40f20317a982f19,0xb82fa82f1219d40f,0x332fc40f7adb1f02,0xf27a19d40f7a120,0xd82f19d40fc82fc4,0xa01aa1010a10a121,0x12e82f1712e40f0f,0xf82f2b13202b82f,0xf20882f2f40f382f,0x2092f2b2f40f0c82,0x32f050f1272727ca,0x582f150ffa313794,0x2150f2050fd82f2,0x290270db82f20232,0x79532f70d12350f2,0x682f350f70d082f2,0xf02350f270d982f2,0x392f019292f02192,0x32f550f020450f02,0x92f020520492f206,0x550f20392f2650f5,0xb72f719650f550f2,0x692f2069072492f0,0x2f0206902020c72f,0x59039592f5904919,0x2049292f0a9750f0,0x2020792f10392f4,0x214aeb1f02020202,0x4a3170732f850f4a,0x1217081840850f13,0x92f850f2992f892f,0x832f80d1b92f747a,0x1012d92fc92f1779,0x2f7e92fa50f80d19,0x92f101a2f0a2f1f9,0x2f3a2f80d2a2f108,0x82f17a50f80d294a,0xa0304a5a2f106901,0x132192d00f6a2f08,0xf915a179101b50f0,0x915d925c92f1d979,0xd97931018a169127,0x901010308a021191,0x2311912791079106,0x312d92f12796b161,0xc50ffa13219798a1,0xf290894a5979121,0x9e92f890898890fe,0x932ffe0f4afb1f03,97115020092482288,0x2f9a2ffe0f4ad00f,0x910c11f0ba2f89aa,0xf92f7074a2ca2f8,0x134a1190a32fd50f,0x2f19e50fda2fd50f,0x2f10f50f0a1aa1ea,0xfa2f13892f13150a,0xa19121f50f069012,0x98a131320b2f121b,0x27990dfa16132197,0x92f327912121a2f1,0x329323a2f3060f0a,0x2f2b2f3120201b2f,0xda2f3060faa2f03b,0xf728a4b2f3060f31,0x60f119727160fb92,0x260f1901979b32f2,0xf5b2f191ca2f160f,0xf0503160f4b2f260,0x57b2f020360f6b2,0x2050530206a8b2f,0x55a2f20c32f460f,0xf5ab2f20360f9b2f,0x2f560f02360f5460,0x2f8b2f056a2f20d3,0x8205560f5cb2f2bb,0x51920e32f660f05,0x5660f519760fdb2f,0xf32f860f072760f,0x2f0505960feb2f05,0x11c2f069020c2ffb,0xf0b90290496b2f02,0x890db2f592c2f8b2,0xa9390390390eb2f,0x97b2f0204033c2f4,0x2680fcb2f08a0304,0x205a0f9024023219,0x210b5c4c1069051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 50 [0x165327814532597,0x32a98803a1453288,0x8498014532880145,0x45322a8f98014532,0x43270145322a7801,0x28801432d9729801,0x1453239819801453,0x53288011a4532880,0x14532b3d8d1d8014,0xb32780145324a880,90957743878313054,0x25980c3d14532598,0x5325a597015bd453,0x3259801653259714,0x14532a959803a145,0x2597490145325980,0x9014532598290143,0xd327014532395981,0x80165325a7014521,0x5327a70145325aa9,0xbd7016bd65327016,0x16532da70165327,0x2901632601632e96,0x1653270168bd5327,0x8a7016532d3d70fa,0x169bd5327016532,0x53211d7ea0165327,0x32701653241d7016,0x7190165327010b65,0x16532ba701653239,87294655856]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 473) (nx := stop_x_7) (decH stop_P_8 1353 [0xc2f16c2f06905050,0xfcf0f2c1f090c1f7,0x6c03903901010142,0x2f9c2f8c2fcf0f09,0xc2fcc2fbc2f029ac,0xfc2f18ec2f08101d,0x891591891d2f0d2f,0x242fa60f40592d2f,0x60f09d9092021201,0xe21f1c3d2fa60f2a,0xd2f15d2f4d2f2712,0xf1d21fdf0f201026,0xfd98d2f1d91d97d2,0x342fdf0f4ad2f9d2,0x2fbd2f0920920201,0xf3ed2fdf0fdd2fcd,0x10d9191d9fd2fd21,0xf1091e2f0e2f3c1f,74890639878193890,0x21bab60f06901aa1,0x1091e2f10091d921,0x694e2f1017b17bfc,0x2f5e2f795a101f91,0xab7c12109021d96e,0xf1ab794c1f1012d9,0xb7e2f17c109fcbd2,0x921099e2f18e2fa,0x931242134ab7cfc,73257125799903728,0xc2e2fcd2f09ab091,0xce2fbe2f1abae2f7,0x5a205120f02f6c1f,0x6c9c2f0ee2fde2f,0xd103e2f5dd2f2,0xf2ffe2f56c0ae2f1,0xaf95af905a231230,85423390790627221,0xf60fac2f06060101,0x4e2f10ed2f3d2f1,0x2f1f2f1f60f7e2f1,0xf2f34f2f133f2f2f,0x1f112f8c1f06f2f5,0x7f2f204c21542f04,0xf2070ffc2f8f2f21,0x2f20be2f10d49fd2,0xf041ffe2f2bf0f9f,0x2f2070f041fea1f2,0x212d9273c4c27af,0x9202270f170f0d92,0x2f170f212f9c1f2d,0x92270f0d2f5c2164,0xf170f2ce2f20d4bd,0x1f5c2d92270f32f2,0x10742f141f312fac,0xf1d2f6c2f21c2f12,0x5e2f4bd9bf2f0370,0x3f2f0f2f141f8e2f,0xd9af2f203c1370f3,0x2f16c2f0bd9cf2f1,0x2f17e0fdf2f1098f,0xf796c795a17e0f4f,0x3082f12cf2f12ef2,0xc92f1d979f915a12,0xf2f1d979315e0f12,0xf570f02003f010f,0x70f412fbc1fd9247,0xf2d2f7c2f21842f5,0xf29e2f6e2f8c470,0x12470f6f2f5f2f57,0x3f103f07c2f2ff2f,0x903020290670f20,0x3f303f10670f020,0x22f522f503f0b904,0x3f10605a03603f6,0x1603f0770f0803f7,0x30841f027906913,0x2f50107969010102,0x70f49103f050500c,0x1f00908905902908,0xf903f10870f039cc,0x20720201c0ca0a03,0x2020202020b03f20,0x308a030c03f8c020,0xd03f102009030190,0xe03f970f0202010b,0xaa00a049203f00b,0xdc1f14910091012,75190108018377713,0x20e00f0b9050302,0xd303f4920502503f,0xfb9ea703fa70f30,0xf72123024c7212b7,0x1942fa70f512fec1,0x3f113f2120204c2,0x20013fe03f2b70f9,0x3025b70fa70f213f,0x70f40d403f4b2312,0xc312d70ffa3803fc,0xfc70f00b20212025,0xc70f612ffc1f2d70,0xd70fa03f5c21a42f,0x911a0d1f10b20b2,0x1a5120b42fe70f1a,0x34231081840e70f2,0xa0939124205e70f5,0x390398406b290391,0xf6b1a1d1f0893959,0x91a9413f313f0c42,0xf6b1a210f1a03903,0x23613f42a939513,0x48a2340924fa0401,0x21d42f9f0f03219,0x90290b904903b024,0x13f0813f890713f5,0x313f7a2f2d1f0399,0x3fc13fb13fa13f5b,0x290080f0f70f0d1,0xa9808080808080f,0x890590b90290520f,0x90a9180f039e13f0,0x890590b902906a04,0x8a2f3d1f039f13f0,0xf123f1023f5b413f,0x23f29b9323f29223,0xf282f0280f9d1f04,0xfd41f513f8c2f9a2,0xf523f80808080280,0xad1f0823f723f623,0x99c2faa2f382f01b,0xa23f01b6c923f293,0xd23f2939c23fb23f,0xb0b929f23fe23f39,0xf0a989039033f895,0xf42f580f480fbd1,0x233f133f80ba2f59,0xf780f04bc2f0333f,0x98580f84680f8480,0x33f8590a23f580f2,0x633f5939533f594,0x3f0595b039733f59,0x780f840933f8a983,0x9a33f898f21f2908,0x2ff21f880fcd1f03,0x4cc2f0482f89005,0x23ff21f8880f680f,0x29089b33fa9598b,0x3f890c33f595b0b9,0x980fdd1f039080d3,0xa90023f8152f031f,0xe33f804dc2f0c11f,0x80fb80f0043ff33f,0x8c23f031f8a80f89,0x9889a9839833f829,0x80890590290b905,91189823171411803,0x98d80f2908b80f81,0x80fc80fed1f08985,0xfa80f01a90252fd,0xd1f139839f91f8c8,0x4a13f352fa41f9cf,0x10f9c1890243f391,0xf2939523fa41f9c9,0xf890343f39839a41,0xe1f49395989a9443,0x23fa9b13f452fb90,0x3ffc2fa9ca2f591,0x496a49543f590599,0xe23f623fb9643f59,0x59a98590a9b33f59,0x90fc90743f895939,0xe1fc9b9890898890,0xfa9c13f552f090f1,0xf0d2fa9582f89223,0x23f090fc93bc9a03,0x9a989533fa9f23f7,0xf29039bb0843f398,0x1f13959039839b41,0xd13f652fb41fbb2e,0xfb41fbbacbb15914,0x301903959a939823,570166038053872]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 40 [0x3a143270145321c7,0x1d703a4532397290,91535178116387625,0x145327014532bbd7,0xa972901432a976b0,91534598589138226,0x453280145323b749,0x90145328c8f94901,0x20a7490145320a84,0x8294901432701453,0x5323981949014532,0x901f3d4532849014,0x2ac89c4901453284,0x1453204d84901453,0xbd70145350d27490,0x701432996014532c,0x1432397192901432,0xdbd708b145327290,0x20d145327014532,0x4532a3d70ab15326,0x32b97014532aa701,0xd701453a1d270145,0x4543d327014532eb,0x2fbd7014535b2701,5724182934459475]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 473) (nx := stop_x_7) (decH stop_P_8 945 [0xfa0d29a43fa0d4a2,0x26d2fb43f1219390,0x119390f752fa0d4a,0xf19390fc43fa0d4a,0xcc43f20da2f20d43,0xc2251f1b31be43f1,0x52f490fc9272ca21,0x90f2c9d43f2590f8,0xfc96d2f202590f24,0x2f690fc92790f690,0x90fc9ea2f2790f95,0x170a52f890f7a326,0xb9129f43f890f7a,0x3f8d2f1217087981,0x797153f890f7a205,0x302353f070253f7,0xfb52f1a1f497069,0xd03f7d2f4782f799,0xf49453f408d2f8c0,0x53f37990f553f1a1,0x3032553f3151f201,0xb653f32dd2f0882f,0x8a753f3151f31b21,0x19727a90f32253f7,0xf2a90fc52f2a1f49,0xf49853f19e03ffd2,0x90503a90f753f2a1,0xa53f20b80f953f04,0xf3e1f00a1b53fba0,0x53f1010c53f10b90,0x206af53f050e53fd,0xb90f02049073019,0x163f063f10690e2f,0x4aa17b2e2fecc53f,0x912203f021ba141,0x11a1410263f10091,0xf101ba21cb0aaa12,0xa263fec1cb10a4e1,0x9ec463f363f1cb0,0x31cb0a29563f0a1a,0xa01a3763f212663f,0xe2f1010cbd52f0a1,0x1cb863f0a1af03f1,0x201b6e1fa63f963f,0x63f1000d1053e2f1,0xd90faa21bb63faa8,0xf0aa234231c63f5,0x2fe90f497e1faa61,0xd10d063f013f21e5,0xf249249120963f30,0xe90fc63f2801fd63,0x2712420a96aa96a4,0xf90fc9201ba49249,0xff90f8e1fc920240,0x3f40d20d163f1f52,0x3ba93b4f90f2c9a6,0xf310a014b2ba2a9,0x2141a0fe63f1400a,0xa0f4941baf63f121,0x363f4d53f1062f2,0x3f4242a0fd63f412,0x3a0f201032c942f6,0x62f3a0fc94249414,0x43a0f463f4e53f11,0x312045b01073f4ba,0x121a91fa9144a0f1,0x20362f90d092073f,0xb9129173f90d0951,0x50953123273f6a0f,0x290b9026a0f590d,0x73f0292050205302,0x51f02c7a0f473f3,0x2ff82ff72f0051f0,0x3fee2fde2f3b2f2b,0x3f08a0f923f02c50,0x8a0f2cb63f653fe4,0x1f451f673f573f2c,0xf4b2f29a0f712f9f,0x773f202573feafe2,0x63f753f2e23f9a0f,0x259a0f873f202eac,0x23232323ea2b92ea,0xd812faf1f4b32b0d,0x23fb0d673f3232b0,0xf1f13232b0d3232f,0x779562fba0fa12fb,0x17243fca0fba0f5,0xfba0f973f10df1f1,0xb9057ca0f529a73,0xf1f1205053057029,0x7ea0f662fda0f9cc,0x39cb73f10df1f101,0x3fc73fea0f5da0f5,0xb12fef1f661f5734,0xe73f8d73f7762f0c,0x73f343f8661f70c5,0x301905750c5083ff,0x7f2f020fa0f02070,0xff1f183f1012069,0x190b0fbc29283fbc,0x979862fbc1231712,0xb0fbc113f8f2f11,0x73fbc1853f19543f,0xf4383f8c0420b0f7,0x19c0d1b0f208cff1,0x2f1b0fd12f493449,0x9f2f25b2f19c0d96,0xc0d494ea1f49213f,0x1b0fd63f4919643f,0x62fd0d132c0d873f,0x902d0d483f20279a,0x3f4b0fd0d24b0f22,0x2024b0f2d0d17274,0xf583f202c9202025,0x932726b0fb62f5b0,0x25b0f26b0f5b0f2c,0xdd62f8bf12f002f1,0x683f202f101519e0,0x9e0db9129783f8b0,0x8b119843fe0d8b51,0x5190290b905e0d5,0x1bb102f12050202,0xf9b0f883f10202f1,0xf519acbb519ace62,0x5ac59b0f519ac9b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 194 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[39,70,46,390,27,280,3,210,228,143,17,215,432,29,57,13],[535,536,18,43,25,190,26]]
def stop_d_9 : List (List Nat) := decS stop_W 21 [0x1453289701457327,0x45321b7014320960,0x32bb70c914532701,0xcb70145327970145,0x9780145327014532,91534731439788837,0x3a1453270165326,91534824389683863,0x14326014532bc749,0x5327010b45327290,0xa701453239719014,1332011]
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 194) (nx := stop_x_8) (decH stop_P_9 717 [0x2b1f31b1f200f394,0x6b1f5b1f4b1f3b1f,0x48b1f520f3947b1f,0x936ab1f200f9b1f,0xb1f131bb1f23520f,0xb1f3eb1fdb1f032c,0xf1c1f200f00c1ff,0x1f4c1f3c1f2c1f52,0xf23f70f400f3945c,0xc1f0327c1f1316c1,0x40bc1fac1f39c1f8,0xfdc1f3cc1f400f39,0xf1d1f0d1ffc1fec1,0xf70f3d1f400f42d1,0x7d1f6d1f5d1f4d1f,0x1f1b1f500f8d1f68,0x1fad1f9d1f600fcc,0x1fed1fdd1fcd1fbd,0x1f500f1e1f0e1ffd,0xf5e1f4e1f3e1f2e,0x1f8e1f7e1f6e1f60,0xf800f7ae1f219e,0x9d1f800f30be1f27,0xfee1fde1f3ce1f23,0xf1f0f1f32700ffe1,0xf2700f2f1f800f1,0xad1f49dc1f2b1f90,0xf3f1f52ce1f1a00f,0x1f15f1fa00f494f1,0xf8f1f57f1f176f,0xa00f9f1f49614959,0xf1f12bf1f10af1f1,0xdf1f1b00fc00f7c,0x3ef1f13bd1fc00f3,0x31b00f002f35ff1f,0xf202fc00f5102f,0xf26959627302f21b,0xec1f3b1fcc0f0402,0x2fef1f269cd1f59,0x959802f702f602f5,0x2fcc0fa02f2902f6,0xf269d02f59c02fb0,0x4012ff02f0190e02,77404523118760032,0xa0f30312f20212f1,0x412f0502f53dd1f7,0x612f53f00f512f3,0x1fbb0f5f00f07a0f,0xf80d1ffc1f5b1f4b,0xf3f1fde1f010fed1,0x8979412f0602fff1,0x12fbb0f912f010f8,0x2fbb0f0c12fb12fa,0xf8f12fe12feb1fd1,0x22f0010f6122f022,0xf1522f2422f322f2,0x8919791722f2622,0xe00f7ac1f822f373,0xa22f23190936922f,0x1f3889792b22f131,0xf3fd1fe00f1d1f6b,0xc22f89790702f4f1,0xf22fe22f319d22f3,0x19132fe00f0032f,0x7432f08332f232f,0xdc0f020109980906,0xe1f420f2d1f7b1f,0xc22f0802f5ee1f99,0xf5dc0f532f99420f,0xb1f45990420f0632,0x32f732f1e1f310f8,0xf1ffe1fa32f932f8,0x12f512f902f002f5,0x310f429532fd22f9,0xe32fd32fc32fb32f,0x242f142f042ff32f,0x642f542f442f342f,0xe1f410f4842f742f,0x2f942fa02f1780f2,0xf424e22fa12f5a4,0xc42f1780fb42f41,0xf1f42fe42f2d42f1,0xf40052f2680f510,0xf6f1f2680f3e1f51,0x4632ff22fb12f612,0xf2680f152f510f41,0x4e1f610f9b1f4252,0x102f8f1f0f1fb80f,0x52f032fc12f0b02f,0x52feb1f552f452f3,0xf04852f752fac1f6,0xa52f0b80f952f610,0x2f1d52f2c52fb52f,0x2f062f071f52f2e5,75014146596668438,0x1fa80f5e1f710f42,0x710f4040c02f51f,0xd1f1c1f380f5a80f,0x2f9f1f2f1f810f3,0xf6132f022f0d02f2,0xf380fc32f810f262,0x10f60952f152fb42,0xe80f86462f362f08,0xb96e1fa94d1f2c1f,0x2fb9a90662f562f2,0xa960a9027762f054,0xf70102b9862f0b90,0xf7e1fdb0f5d1f3c1,0x32f222f5e02f14d0,0xfdb0fa62f962f12,0xa52f5252f1642f4d,0x362fdb0fb62f1757,0x62fc62f210154d0f,0x5d0f1229c97e62fd,0x298e1fc96d1f4c1f,0xc9332f322f5af1f2,0xb52f5c42f2742f29,0xf0229462fc955d0f,0x90607172f072ff62,0x1f5c1f190f01d980,0xf01d99e1f130f7d,0x90130f01842fd913,269]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[0,1,27,432,433,434,435,436,437]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [1332006]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decH stop_P_10 29 [0xb1f6b1f876150432,0xf10ab1f9b1f8b1f7,0xeb1fdb1fcb1f2bb1,0x1f1c1f10c1f0fb1f,326941548332]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 17216961208309489792
def wit : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [2,5]⟩, ⟨.and, [0,7]⟩, ⟨.and, [4,5]⟩, ⟨.or, [3,9]⟩, ⟨.not, [1]⟩, ⟨.and, [11,10]⟩, ⟨.or, [12,6]⟩, ⟨.and, [8,13]⟩, ⟨.or, [4,5]⟩, ⟨.not, [13]⟩, ⟨.and, [16,15]⟩, ⟨.or, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 26) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129500__k13

theorem PEqualNP.Outside.V_meta_129500__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961208309489792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961208309489792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129500__k13.upper, PEqualNP.Outside.V_meta_129500__k13.lower⟩
