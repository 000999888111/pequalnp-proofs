import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130069__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 18446462603027742720
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 12297829382473034410
def w5 : Nat := 18229723555195321596
def w6 : Nat := 18085043209519168250
def w7 : Nat := 3689292520605548544
def w8 : Nat := 18374686483949813760
def w9 : Nat := 18229445395933298688
def w10 : Nat := 1085086035472220160
def w11 : Nat := 18432388630850633676
def w12 : Nat := 18226345803934399728
def w13 : Nat := 13527593556008217258
def w14 : Nat := 3674993371882992384
def w15 : Nat := 17578658688232845552
def w16 : Nat := 17216961135462248174
def w17 : Nat := 57421771435671756
def w18 : Nat := 217017207094444032
def w19 : Nat := 1080880403494997760
def w20 : Nat := 14699973487531969536
def w21 : Nat := 18432332555757604044
def w22 : Nat := 14757170082422194176
def w23 : Nat := 18389041707765399552
def w24 : Nat := 216176080698999552
def w25 : Nat := 18442521884633399280
def w26 : Nat := 14700029562624999168
def w27 : Nat := 278159262022908
def w28 : Nat := 18158790778715962368
def w29 : Nat := 18422724877122972330
def w30 : Nat := 17294086455919964160
def w31 : Nat := 18442505391958978800
def w32 : Nat := 14468089757945101050
def w33 : Nat := 18432107379212156928
def w34 : Nat := 868082074056920076
def w35 : Nat := 18446687779573189836
def w36 : Nat := 71776119077928960
def w37 : Nat := 12370168451504515754
def w38 : Nat := 9838263505978427528
def w39 : Nat := 18389322083230547712
def w40 : Nat := 3674937296789962752
def w41 : Nat := 57646071807790284
def w42 : Nat := 17362485906068730096
def w43 : Nat := 18226067696211984384
def w44 : Nat := 18445899635894321148
def w45 : Nat := 17197820544983690922
def w46 : Nat := 18014673391583296000
def w47 : Nat := 18445618178097414144
def w48 : Nat := 3746713415867891712
def w49 : Nat := 3617008641903833650
def w50 : Nat := 18229710309516177648
def w51 : Nat := 723401728380766730
def w52 : Nat := 220394906815758336
def w53 : Nat := 18446740762289765628
def w54 : Nat := 18157382278550649594
def w55 : Nat := 795740797412248074
def w56 : Nat := 2459565876494606882
def w57 : Nat := 18373277983784500986
def w58 : Nat := 70644695842880250
def w59 : Nat := 14355223815585792
def w60 : Nat := 273597852134671308
def w61 : Nat := 70932776479359228
def w62 : Nat := 18445896337359437052
def w63 : Nat := 1084258154755919628
def w64 : Nat := 18442240478376099840
def w65 : Nat := 18374689782484697856
def w66 : Nat := 71209853409623292
def w67 : Nat := 18070969245931993800
def w68 : Nat := 14757451334060670924
def w69 : Nat := 18446727516610621680
def w70 : Nat := 18158794077250846464
def w71 : Nat := 9838301035402668714
def w72 : Nat := 3688501078391795760
def w73 : Nat := 17578393774649966592
def w74 : Nat := 57702146900819916
def w75 : Nat := 18427509951728167594
def w76 : Nat := 17149969068787297792
def w77 : Nat := 18445331179792694010
def w78 : Nat := 3689517697150995660
def w79 : Nat := 48038393173158570
def w80 : Nat := 14973571339666640844
def w81 : Nat := 18226345855474007292
def w82 : Nat := 3688448095675219968
def w83 : Nat := 6144129543616877892
def w84 : Nat := 18350759642045021866
def w85 : Nat := 18158791861047721212
def w86 : Nat := 18230289820863627264
def w87 : Nat := 17365019232399323388
def w88 : Nat := 18226349102469283824
def w89 : Nat := 18443349816889307376
def w90 : Nat := 216172782164115456
def w91 : Nat := 3689345503322124336
def w92 : Nat := 3472328296227680304
def w93 : Nat := 3673304496252531450
def w94 : Nat := 18374910784321932288
def w95 : Nat := 18230567980125650172
def w96 : Nat := 12297922102227042046
def w97 : Nat := 18084767257870336000
def w98 : Nat := 8574984534393648896
def w99 : Nat := 275951648832250
def w100 : Nat := 70369817935872250
def w101 : Nat := 18229726853730205692
def w102 : Nat := 17365863605790044400
def w103 : Nat := 17577814263302516976
def w104 : Nat := 280375465148160
def w105 : Nat := 278107722415344
def w106 : Nat := 225176545447116
def w107 : Nat := 1085099281151364108
def w108 : Nat := 1080863910820577280
def w109 : Nat := 11574427654092267680
def w110 : Nat := 14468034567615334600
def w111 : Nat := 868068828377776128
def w112 : Nat := 1084254856221035532
def w113 : Nat := 17072280789786094828
def w114 : Nat := 12249977906276641280
def w115 : Nat := 287948901242044416
def w116 : Nat := 18360329937284300492
def w117 : Nat := 14771750482783227084
def w118 : Nat := 14714384786440584960
def w119 : Nat := 17365032426538859772
def w120 : Nat := 13522808481403021994
def w121 : Nat := 18446740710750158064
def w122 : Nat := 18216212550151634124
def w123 : Nat := 13522827173100698538
def w124 : Nat := 216453157629263616
def w125 : Nat := 287108857178358780
def w126 : Nat := 14699974363705298124
def w127 : Nat := 18445242875265067690
def w128 : Nat := 18446686903399861248
def w129 : Nat := 18226332609794863344
def w130 : Nat := 14974412466062085324
def w131 : Nat := 2497847057451721386
def w132 : Nat := 1224997790627664128
def w133 : Nat := 18374963560880077824
def w134 : Nat := 18389266008137518080
def w135 : Nat := 18158513701785698304
def w136 : Nat := 14754073788958179312
def w137 : Nat := 14973568041131756748
def w138 : Nat := 3746767223218188528
def w139 : Nat := 868085372591804172
def w140 : Nat := 18157293974023023274
def w141 : Nat := 17582036387954159856
def w142 : Nat := 1081708335750905856
def w143 : Nat := 16927600444109941482
def w144 : Nat := 768438411859724970
def w145 : Nat := 217295366356466940
def w146 : Nat := 3688504376926679856
def w147 : Nat := 13527611216913742522
def w148 : Nat := 18375530908880142336
def w149 : Nat := 1084241610541891584
def w150 : Nat := 17510259238084079616
def w151 : Nat := 17361654726817545468
def w152 : Nat := 16204198715729174752
def w153 : Nat := 7378697629483820646
def w154 : Nat := 16208139425533583598
def w155 : Nat := 3978648796731473920
def w156 : Nat := 14757450449297407742
def w157 : Nat := 191968863329059498
def w158 : Nat := 17364467268972116730
def w159 : Nat := 38468243962768042
def w160 : Nat := 18374742559042843392
def w161 : Nat := 18445843354642861260
def w162 : Nat := 4222124651642880
def w163 : Nat := 17506321826814554866
def w164 : Nat := 12731870419501494448
def w165 : Nat := 13889313184910721216
def w166 : Nat := 3526372316402430192
def w167 : Nat := 17510262536618963712
def w168 : Nat := 15982393049595305420
def w169 : Nat := 18374403900871474942
def w170 : Nat := 432064089351454720
def w171 : Nat := 18376093858833694720
def w172 : Nat := 18230554734446506224
def w173 : Nat := 18373185281210362538
def w174 : Nat := 14699976786066853632
def w175 : Nat := 18374967735588290508
def w176 : Nat := 3732415143318664140
def w177 : Nat := 3746714292041220300
def w178 : Nat := 18446650250148948650
def w179 : Nat := 6148820867675914240
def w180 : Nat := 6148633211964773716
def w181 : Nat := 12658117352746560170
def w182 : Nat := 12153151244410071722
def w183 : Nat := 4919150444686890308
def w184 : Nat := 18378077429350272012
def w185 : Nat := 146932179850101258
def w186 : Nat := 864707621330882304
def w187 : Nat := 3473119738441433088
def w188 : Nat := 17365598692207165440
def w189 : Nat := 18446742978492890880
def w190 : Nat := 3038287259199220266
def w191 : Nat := 4539697694678990592
def w192 : Nat := 11577242446809702570
def w193 : Nat := 66992066674950382
def w194 : Nat := 18302908165848628736
def w195 : Nat := 17908837185407744136
def w196 : Nat := 17289019829028581358
def w197 : Nat := 3396328892856938274
def w198 : Nat := 1157442765409226768
def w199 : Nat := 6076574518398440532
def w200 : Nat := 18062524867779689130
def w201 : Nat := 17577817561837401072
def w202 : Nat := 57699054524366076
def w203 : Nat := 216454239961022460
def w204 : Nat := 18374691981507953920
def w205 : Nat := 274438978530115788
def w206 : Nat := 345656545701004492
def w207 : Nat := 18442518586098515184
def w208 : Nat := 2825787833715210
def w209 : Nat := 1083689698654292490
def w210 : Nat := 14757394382794312704
def w211 : Nat := 3689348595698578176
def w212 : Nat := 14757170958595522764
def w213 : Nat := 18229446478265057532
def w214 : Nat := 14771525306237779968
def w215 : Nat := 578723590317804042
def w216 : Nat := 12302614457078229674
def w217 : Nat := 17361657973812822000
def w218 : Nat := 14920368394347727872
def w219 : Nat := 19234048966939972
def w220 : Nat := 18445883091680293104
def w221 : Nat := 68399450148765936
def w222 : Nat := 5787213827046133840
def w223 : Nat := 12658122850304700330
def w224 : Nat := 13892690936171643084
def w225 : Nat := 17582321230185296896
def w226 : Nat := 10342674360942759816
def w227 : Nat := 17654379923751630080
def w228 : Nat := 795460421947099914
def w229 : Nat := 47851476196393130
def w230 : Nat := 6124988953138320640
def w231 : Nat := 16928726361196915438
def w232 : Nat := 1012762419733073422
def w233 : Nat := 9847833801217706154
def w234 : Nat := 13474975696904305408
def w235 : Nat := 13455272147882261178
def w236 : Nat := 17447774138291909154
def w237 : Nat := 12587190073825341102
def w238 : Nat := 18084769465483526658
def w239 : Nat := 14829509151453675520
def w240 : Nat := 18445612654769470202
def w241 : Nat := 18389318990854093872
def w242 : Nat := 18389318784695663616
def w243 : Nat := 214487205068538618
def w244 : Nat := 14468089543196736200
def w245 : Nat := 18432385332315749580
def w246 : Nat := 17361376567555522560
def w247 : Nat := 12369886976527739562
def w248 : Nat := 12297922085047172858
def w249 : Nat := 18085324684495944442
def w250 : Nat := 18373278000964370174
def w251 : Nat := 18229722472863562752
def w252 : Nat := 217020505629328128
def w253 : Nat := 3002396888967850
def w254 : Nat := 13892704130311179468
def w255 : Nat := 14758239683897969868
def w256 : Nat := 14754017559246326988
def w257 : Nat := 18445898553562562304
def w258 : Nat := 18375811284345290496
def w259 : Nat := 844424930328576
def w260 : Nat := 14754004313567183040
def w261 : Nat := 18378344610675883788
def w262 : Nat := 52636550801588394
def w263 : Nat := 18389305796714557488
def w264 : Nat := 17577549349719638016
def w265 : Nat := 18432387754677305088
def w266 : Nat := 18230514997409074380
def w267 : Nat := 14973342864586309632
def w268 : Nat := 13474957005206628864
def w269 : Nat := 1081724828425326336
def w270 : Nat := 4554000141936430848
def w271 : Nat := 18443366309563727856
def w272 : Nat := 3674990073348108288
def w273 : Nat := 18389322289388977968
def w274 : Nat := 14355429974016048
def w275 : Nat := 14699749187159851008
def w276 : Nat := 3675217672255110912
def w277 : Nat := 12297904441321516782
def w278 : Nat := 15914838024376868060
def w279 : Nat := 864704322795998208
def w280 : Nat := 7349986743765984768
def w281 : Nat := 9866974391696263406
def w282 : Nat := 17298590124267859984
def w283 : Nat := 67555025218437360
def w284 : Nat := 12176793295623334140
def w285 : Nat := 12316969972951591662
def w286 : Nat := 65866149587976426
def w287 : Nat := 12538212680541974016
def w288 : Nat := 12610271374108307200
def w289 : Nat := 17269879238550024106
def w290 : Nat := 18369900232523579118
def w291 : Nat := 1075813776603614958
def w292 : Nat := 1369115177760330496
def w293 : Nat := 14916149568230969088
def w294 : Nat := 2449995581255328256
def w295 : Nat := 12727366751153598624
def w296 : Nat := 3458817291183992832
def w297 : Nat := 13902824189954408688
def w298 : Nat := 3612504973555937826
def w299 : Nat := 2531624570060940066
def w300 : Nat := 18431257216205519560
def w301 : Nat := 273874929064935372
def w302 : Nat := 18143027054735063802
def w303 : Nat := 273822152506789836
def w304 : Nat := 17508573660988502778
def w305 : Nat := 18431202240624117960
def w306 : Nat := 18432112893950166276
def w307 : Nat := 18432110677747041024
def w308 : Nat := 56570947004070650
def w309 : Nat := 57696864091044606
def w310 : Nat := 18360324663064459776
def w311 : Nat := 14973346163121193728
def w312 : Nat := 14482163506783910650
def w313 : Nat := 18070969460680358650
def w314 : Nat := 18101086209453586944
def w315 : Nat := 86412817870290944
def w316 : Nat := 3689570679867571452
def w317 : Nat := 18360049785157451776
def w318 : Nat := 18100811331546578944
def w319 : Nat := 18432614030734380236
def w320 : Nat := 18432333655269232076
def w321 : Nat := 287949983573803260
def w322 : Nat := 18432335854292488140
def w323 : Nat := 17365035725073743868
def w324 : Nat := 91199284044890436
def w325 : Nat := 17363904319018564346
def w326 : Nat := 18442243776910983936
def w327 : Nat := 17940365071456205562
def w328 : Nat := 283731105917436912
def w329 : Nat := 18445621476632298240
def w330 : Nat := 220673014538173680
def w331 : Nat := 4268016110923352586
def w332 : Nat := 1083971173631068682
def w333 : Nat := 9852656259218254506
def w334 : Nat := 795459322435471882
def w335 : Nat := 18086730985638001152
def w336 : Nat := 70651292912648442
def w337 : Nat := 9847871184613059242
def w338 : Nat := 722838778427214346
def w339 : Nat := 17651003272002336244
def w340 : Nat := 18084822448200102450
def w341 : Nat := 3616953451574067200
def w342 : Nat := 14757174497648575492
def w343 : Nat := 281457796907004
def w344 : Nat := 18374967941746720764
def w345 : Nat := 18085042135777344000
def w346 : Nat := 18158777584576425984
def w347 : Nat := 216189274838535936
def w348 : Nat := 14771469222554815742
def w349 : Nat := 18229723503655714032
def w350 : Nat := 18229710361055785212
def w351 : Nat := 217242383639891148
def w352 : Nat := 70931694147600384
def w353 : Nat := 18443084903306428416
def w354 : Nat := 17509995355293351936
def w355 : Nat := 864971504121609984
def w356 : Nat := 868349255382531852
def w357 : Nat := 1085099229611756544
def w358 : Nat := 220394958355365900
def w359 : Nat := 18443363011028843760
def w360 : Nat := 147117584998378154
def w361 : Nat := 18373273585737988858
def w362 : Nat := 17723060866057041396
def w363 : Nat := 12658398827723336362
def w364 : Nat := 18374873400926579200
def w365 : Nat := 13527668614856699630
def w366 : Nat := 18442465603381939392
def w367 : Nat := 13527312081031441066
def w368 : Nat := 4553983649262010368
def w369 : Nat := 18216215848686518220
def w370 : Nat := 3390945400458252
def w371 : Nat := 13527329741936966330
def w372 : Nat := 72056494543077120
def w373 : Nat := 6148914326164296960
def w374 : Nat := 1085102528146640640
def w375 : Nat := 18374950366740541440
def w376 : Nat := 4919131752989213764
def w377 : Nat := 11719107999768421026
def w378 : Nat := 13835269164735971328
def w379 : Nat := 922126094231669964
def w380 : Nat := 12153149036796881064
def w381 : Nat := 17726438617317963264
def w382 : Nat := 17755149503035799142
def w383 : Nat := 14766965554206919918
def w384 : Nat := 17795682518166861558
def w385 : Nat := 10416984888683040912
def w386 : Nat := 11024980115648977152
def w387 : Nat := 8536140394893047414
def w388 : Nat := 71495735022846206
def w389 : Nat := 10995706271387654296
def w390 : Nat := 8603695420111484774
def w391 : Nat := 17357137812790505696
def w392 : Nat := 1084821113299406606
def w393 : Nat := 17365582190942810366
def w394 : Nat := 11063261296606091656
def w395 : Nat := 8606510212828919664
def w396 : Nat := 9869789184413698296
def w397 : Nat := 1880844493789993498
def w398 : Nat := 2170205185142300190
def w399 : Nat := 17492247863227380416
def w400 : Nat := 3390136348878581516
def w401 : Nat := 17601461820663854148
def w402 : Nat := 5711777382218878788
def w403 : Nat := 1513232564892996864
def w404 : Nat := 4179404226847324672
def w405 : Nat := 11745567051312308992
def w406 : Nat := 12749885092893077744
def w407 : Nat := 11072831591845370282
def w408 : Nat := 11957239463663412720
def w409 : Nat := 11596945995831746800
def w410 : Nat := 14829453952533974476
def w411 : Nat := 6072070850050544708
def w412 : Nat := 18441958926089912302
def w413 : Nat := 16348879061405328098
def w414 : Nat := 2516987647930278638
def w415 : Nat := 17438203843052630528
def w416 : Nat := 18422818335611355050
def w417 : Nat := 15046755950319947984
def w418 : Nat := 3386758597617659648
def w419 : Nat := 15924971278159633664
def w420 : Nat := 12682330067674640384
def w421 : Nat := 792645629229665024
def w422 : Nat := 16861734294521965056
def w423 : Nat := 17005851681654631424
def w424 : Nat := 18441395967546425324
def w425 : Nat := 13811061947366031274
def w426 : Nat := 4195730024608447034
def w427 : Nat := 16915778314696714944
def w428 : Nat := 12943542831852598176
def w429 : Nat := 3602934678316659200
def w430 : Nat := 12322036599842974464
def w431 : Nat := 17207390840222969548
def w432 : Nat := 14902075604643794638
def w433 : Nat := 3530875984750326016
def w434 : Nat := 18134583561346022314
def w435 : Nat := 12541590431802895884
def w436 : Nat := 4254277713131092746
def w437 : Nat := 13402917003337972224
def w438 : Nat := 2522054274821661440
def w439 : Nat := 13416428008381659696
def w440 : Nat := 8309268101867795280
def w441 : Nat := 17505758868271067888
def w442 : Nat := 15055763287015739632
def w443 : Nat := 12369888076039367594
def w444 : Nat := 12153711995340368042
def w445 : Nat := 12605204747216924398
def w446 : Nat := 17072843748329581806
def w447 : Nat := 3036035425025272354
def w448 : Nat := 73184610653307140
def w449 : Nat := 3977809886539154692
def w450 : Nat := 14468652707898653434
def w451 : Nat := 18070916469373848264
def w452 : Nat := 17508010702445015800
def w453 : Nat := 14756324549390302974
def w454 : Nat := 14684210648314334152
def w455 : Nat := 14685051774709778632
def w456 : Nat := 18084769499843265034
def w457 : Nat := 3964299087653897476
def w458 : Nat := 14467868996626035250
def w459 : Nat := 14482444981760686842
def w460 : Nat := 182398568089780872
def w461 : Nat := 219553831959921420
def w462 : Nat := 1085097073538173450
def w463 : Nat := 268811531988959914
def w464 : Nat := 287385934108622844
def w465 : Nat := 191405904785572520
def w466 : Nat := 95702952392786260
def w467 : Nat := 216450941426138364
def w468 : Nat := 12370261171258523390
def w469 : Nat := 287384851776864000
def w470 : Nat := 67818908009165040
def w471 : Nat := 18159638502181175040
def w472 : Nat := 18373008672155109898
def w473 : Nat := 14756324532210433786
def w474 : Nat := 18372999876062085642
def w475 : Nat := 18432110729286648588
def w476 : Nat := 219271248881582602
def w477 : Nat := 795745212638629390
def w478 : Nat := 13311420773844101802
def w479 : Nat := 794896372481919498
def w480 : Nat := 52823467778353834
def w481 : Nat := 933107071479648240
def w482 : Nat := 18173149301066432256
def w483 : Nat := 17149987760484974336
def w484 : Nat := 14714332216040869680
def w485 : Nat := 3691892023792254012
def w486 : Nat := 17940928021409757946
def w487 : Nat := 18159916695802936324
def w488 : Nat := 18229449811159680004
def w489 : Nat := 3674655821813186560
def w490 : Nat := 14700029536855195386
def w491 : Nat := 3745588589702611194
def w492 : Nat := 3675218771766738944
def w493 : Nat := 14843808076837932236
def w494 : Nat := 3745587515960786944
def w495 : Nat := 14916990694626413568
def w496 : Nat := 216454033802592204
def w497 : Nat := 287949777415373004
def w498 : Nat := 3655858983337212
def w499 : Nat := 18375807985810406400
def w500 : Nat := 71213151944507388
def w501 : Nat := 18423006352099748522
def w502 : Nat := 18350667283068267178
def w503 : Nat := 6148632851187520768
def w504 : Nat := 18229725771398446848
def w505 : Nat := 18442508690493862896
def w506 : Nat := 12298110857449810602
def w507 : Nat := 6076575617910068564
def w508 : Nat := 18350760002822274814
def w509 : Nat := 191968141774553602
def w510 : Nat := 3658126726070028
def w511 : Nat := 18445524350241843882
def w512 : Nat := 18086643024707758592
def w513 : Nat := 70650949315264682
def w514 : Nat := 18134494500904151722
def w515 : Nat := 4543019370846882828
def w516 : Nat := 17564250481700683968
def w517 : Nat := 289449751794177284
def w518 : Nat := 18372997634089156608
def w519 : Nat := 280349695344378
def w520 : Nat := 17582036439493767420
def w521 : Nat := 18427584718518873770
def w522 : Nat := 1081721529890442240
def w523 : Nat := 3394243935342348
def w524 : Nat := 11576690491972430506
def w525 : Nat := 2262837880162826
def w526 : Nat := 18427597981377886906
def w527 : Nat := 18157012499046247082
def w528 : Nat := 579463149326609066
def w529 : Nat := 18157100803573873402
def w530 : Nat := 18350755243998509738
def w531 : Nat := 17578671933911989500
def w532 : Nat := 217030452773587980
def w533 : Nat := 3675162473335409868
def w534 : Nat := 18445317916933680874
def w535 : Nat := 18445335577839206138
def w536 : Nat := 18432369939152957132
def w537 : Nat := 18393826782370594816
def w538 : Nat := 18134582461834394282
def w539 : Nat := 12320629199189289722
def w540 : Nat := 723683203357542922
def w541 : Nat := 1229764173535182848
def w542 : Nat := 9838863985356221098
def w543 : Nat := 70369474338488490
def w544 : Nat := 13815823932227037866
def w545 : Nat := 6072071949562172740
def w546 : Nat := 18374961361856821760
def w547 : Nat := 17215830820328762090
def w548 : Nat := 9838828663545170570
def w549 : Nat := 24018831514359040
def w550 : Nat := 289361790863934724
def w551 : Nat := 3963228146148325120
def w552 : Nat := 14772032181098302720
def w553 : Nat := 14701099404618943492
def w554 : Nat := 17581771474371280896
def w555 : Nat := 18378064183671128064
def w556 : Nat := 1011636502646099466
def w557 : Nat := 864691128656461824
def w558 : Nat := 18432372086636605632
def w559 : Nat := 18432108255385485516
def w560 : Nat := 868913253308104704
def w561 : Nat := 18085047624745549566
def w562 : Nat := 1080867209355461376
def w563 : Nat := 3692670220326862848
def w564 : Nat := 17510275730758500096
def w565 : Nat := 3377751260921868
def w566 : Nat := 18446475848706886668
def w567 : Nat := 281251638476748
def w568 : Nat := 57420895262343168
def w569 : Nat := 18446463479201071308
def w570 : Nat := 71776995251257548
def w571 : Nat := 14754017507706719424
def w572 : Nat := 281406257299440
def w573 : Nat := 14757382013288497344
def w574 : Nat := 71777149870080240
def w575 : Nat := 13889326430589865164
def w576 : Nat := 18379188984066604800
def w577 : Nat := 17294102948594384640
def w578 : Nat := 18446744069414584320

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w2,w163]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w16,w3],[w51,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w152],[w278,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w16,w3],[w56,w2,w3],[w109,w2,w3],[w222,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w164],[w143,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w16,w3],[w376,w4,w3],[w4,w165,w3],[w92,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 2170205185142300190
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16]
def s3_QM : List Nat := [1,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,2,5]]
def s3_d_1 : List (List Nat) := [[w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w4,w16,w3],[w16,w3],[w56,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_1 : List (List Nat) := [[w377,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w109,w4,w2],[w51,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3240389376311045368
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,4,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(2,[]),(3,[]),(1,[(0,1,2)]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,10,11,13],[0,1,2,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,1024,2048,8192]
def s5_QM : List Nat := [1,2,4,256,512,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[4,3,0,1,10,2,8,9,5,11,22,13,12,15,20,14],[16,17,6,7,18,19,21,23,24,25]]
def s5_d_3 : List (List Nat) := [[w34,w166,w4,w0],[w4,w2,w30,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w165,w2,w143,w3,w0],[w190,w165,w2,w3,w0],[w34,w4,w165,w3,w0],[w4,w378,w2,w3,w0],[w191,w4,w2,w3,w0],[w279,w4,w2,w3,w0],[w4,w2,w3,w167,w0],[w34,w4,w20,w3,w0],[w20,w2,w45,w3,w0],[w131,w20,w2,w3,w0],[w4,w2,w3,w12,w0],[w166,w4,w2,w3,w0],[w4,w20,w2,w30,w3],[w379,w4,w2,w3,w0],[w19,w4,w2,w30,w3],[w19,w223,w2,w3,w0],[w19,w192,w2,w3,w0],[w4,w224,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 26 [518588035927188786,241097443425]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 18 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w4,w165,w2,w3,w0],[w34,w4,w2,w3,w0],[w4,w20,w2,w3,w0],[w4,w2,w30,w3,w0],[w19,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 18) (nx := s5_x_4) (decHints s5_P 106 [12761231037157226034,1202461384833515521,6571317761228690609,13331089274896018211,4251679707898753209,1241598975364244257,2511657552977191329,4813773876166667]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 5 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 5) (nx := s5_x_5) (decHints s5_P 24 [506147199297663538,7266173188]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 1736164148113840152
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s6_d_2 : List (List Nat) := [[w38,w16,w3],[w4,w2,w163],[w4,w164,w2],[w4,w113,w3],[w190,w2,w3],[w380,w2,w3],[w49,w4,w3],[w51,w222,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 8 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w38,w4,w2,w3],[w4,w2,w16,w3],[w56,w4,w2,w3],[w109,w4,w2,w3],[w4,w2,w3,w6],[w51,w4,w2,w3],[w92,w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 8) (nx := s6_x_2) (decHints s6_P 10 [581519483136]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 7 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 7) (nx := s6_x_3) (decHints s6_P 12 [451118976617130256]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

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
def s7_d_2 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 1945021767747508990
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(6148914691236517205,3,[2,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,2048,4096]
def s8_QM : List Nat := [1,256,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s8_d_3 : List (List Nat) := [[w16,w3,w6,w0],[w4,w76,w16,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w4,w16,w3,w0],[w4,w2,w3,w6,w0],[w222,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 9 [14046864128]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 16 [6773943126940713728,481]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 10272304543006887566
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,128]
def s9_QM : List Nat := [1,16,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1796400712266946798
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,5,[0,1,2],false),(1085102592571150095,4,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(1,[(0,0,2)]),(0,[(3,0,1)]),(2,[(0,0,2)]),(0,[]),(1,[(3,0,2)]),(3,[]),(1,[(1,0,1)]),(4,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1)]),(2,[(3,0,2)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(3,[(1,0,1)]),(3,[(0,1,2)]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(2,1,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(3,[(3,1,2)]),(3,[(1,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[1,2,3,5,6,7,11,12],[0,4,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,2048,4096]
def s10_QM : List Nat := [1,16,256,512,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 28 28 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,9,7,5,11,0,19,2,6,17,13,14,4,16,22,18],[10,28,33,34,29,15,25,30,32,40,47,56,8,31,35,36],[61,62,63,64,65,76,77,78,84,21,24,39,41,44,45,46],[53,57,60,70,72,73,89,91,103,3,37,38,43,48,49,52],[54,69,71,75,95,99,102,109,26,50,51,55,66,145,74,79],[159,161,86,87,164,90,166,169,172,97,174,246,82,42,58,143],[151,152,157,167,176,177,179,232,234,85,88,94,105,106,108,116],[140,141,23,183,59,144,68,150,156,158,92,168,170,67,178,163],[216,218,247,223,83,251,93,96,100,101,104,107,112,115,117,118],[119,121,290,130,20,137,138,139,146,320,155,162,154,331,173,180],[186,185,188,189,12,160,221,225,226,233,228,222,219,230,238,235],[80,81,231,252,263,264,265,110,111,113,114,286,288,123,125,126],[127,294,129,131,132,133,300,299,135,302,285,124,122,291,297,308],[270,310,313,148,315,224,306,301,316,314,318,153,322,324,134,326],[317,321,333,334,165,325,336,171,312,175,337,27,181,182,329,184],[275,351,353,280,305,355,283,190,357,192,359,284,120,136,147,149],[98,187]]
def s10_d_2 : List (List Nat) := [[w280,w16,w30],[w281,w16,w30],[w98,w16,w282],[w153,w16,w381],[w16,w382,w0],[w38,w154,w30],[w144,w76,w122],[w4,w383,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [1365]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 8 = s10_d_2.length := rfl
def s10_d_3_0 : List (List Nat) := [[w280,w16,w3,w0],[w281,w16,w3,w0],[w98,w76,w16,w3],[w193,w98,w16,w3],[w98,w16,w30,w3],[w98,w16,w30,w0],[w98,w16,w30],[w283,w98,w16,w3],[w19,w98,w16,w0],[w153,w16,w384,w0],[w153,w385,w16,w0],[w386,w16,w3,w0],[w153,w16,w30,w0],[w19,w153,w16,w0],[w387,w16,w3,w0],[w38,w16,w3,w194],[w388,w38,w16,w3],[w389,w16,w3,w0],[w38,w76,w16,w30],[w390,w16,w3,w0],[w38,w16,w391,w0],[w392,w38,w16,w0],[w38,w16,w393,w0],[w38,w16,w282,w0],[w193,w132,w38,w3],[w193,w38,w16,w30],[w394,w16,w3,w0],[w16,w3,w195,w0],[w19,w38,w16,w30],[w16,w30,w195,w0],[w395,w16,w3,w0],[w396,w16,w3,w0],[w38,w196,w3,w0],[w38,w154,w3,w0],[w19,w38,w196,w0],[w19,w38,w154,w0],[w226,w4,w2,w30],[w38,w192,w80,w0],[w114,w16,w3,w28],[w284,w16,w3,w0],[w397,w2,w16,w0],[w14,w16,w3,w227],[w51,w16,w122,w0],[w228,w14,w16,w0],[w398,w4,w2,w0],[w4,w2,w152,w194],[w4,w76,w3,w122],[w4,w76,w30,w122],[w144,w2,w76,w30],[w4,w2,w154,w30],[w144,w16,w122,w0],[w4,w2,w399,w0],[w114,w4,w2,w225],[w229,w4,w2,w225],[w400,w4,w2,w0],[w4,w164,w168,w0],[w14,w4,w401,w0],[w56,w402,w4,w0],[w197,w230,w2,w0],[w19,w56,w231,w0],[w285,w113,w3,w0],[w123,w113,w3,w0],[w286,w403,w2,w3],[w404,w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_0 : LevelN true s10_T 3 s10_d_3_0 := levelStep_fast (nl := 8) (nx := s10_x_2) (decHints s10_P 47 [8455990664083650229,14657903243245736647,6320054073655252379,14463231831718254061,90103507]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_1 : List (List Nat) := [[w191,w4,w2,w46],[w405,w4,w2,w0],[w49,w285,w3,w0],[w4,w287,w2,w30],[w4,w288,w2,w167],[w51,w2,w289,w0],[w4,w406,w168,w0],[w407,w2,w3,w0],[w408,w4,w2,w0],[w409,w4,w410,w0],[w144,w411,w2,w0],[w19,w14,w231,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_1 : LevelN true s10_T 3 s10_d_3_1 := levelStep_fast (nl := 8) (nx := s10_x_2) (decHints s10_P 1 [27]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3 : List (List Nat) := (s10_d_3_0 ++ s10_d_3_1)
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := (LevelN_append s10_l_3_0 s10_l_3_1)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 76 = s10_d_3.length := by decide +kernel
def s10_d_4_0 : List (List Nat) := [[w98,w16,w3,w0],[w98,w4,w2,w30,w3],[w98,w4,w2,w30],[w153,w16,w3,w0],[w38,w152,w16,w3,w0],[w38,w16,w3,w169,w0],[w232,w38,w16,w3,w0],[w198,w38,w16,w3,w0],[w38,w76,w16,w3,w0],[w38,w16,w3,w0,w412],[w193,w38,w16,w3,w0],[w132,w38,w16,w3,w0],[w38,w16,w30,w3,w0],[w38,w16,w30,w0],[w38,w16,w3,w0,w25],[w283,w38,w16,w3,w0],[w19,w38,w16,w3,w0],[w19,w38,w16,w0],[w4,w2,w3,w195,w0],[w19,w38,w4,w2,w30],[w4,w2,w30,w195,w0],[w226,w4,w2,w3,w0],[w38,w4,w80,w3,w0],[w19,w226,w4,w2,w0],[w19,w38,w4,w80,w0],[w49,w4,w16,w3,w0],[w114,w16,w3,w5,w0],[w14,w16,w3,w6,w0],[w4,w152,w16,w5,w0],[w4,w16,w30,w5,w0],[w4,w16,w3,w28,w0],[w4,w413,w16,w3,w0],[w4,w16,w3,w167,w0],[w51,w92,w2,w16,w0],[w51,w20,w16,w3,w0],[w51,w14,w16,w3,w0],[w51,w198,w2,w16,w0],[w51,w2,w16,w30,w0],[w4,w278,w16,w3,w0],[w414,w4,w16,w3,w0],[w4,w168,w16,w3,w0],[w14,w4,w2,w76,w3],[w14,w123,w16,w3,w0],[w14,w233,w16,w3,w0],[w14,w4,w76,w16,w3],[w4,w2,w152,w169,w0],[w4,w2,w16,w3,w194],[w232,w198,w4,w2,w0],[w132,w4,w2,w76,w3],[w4,w2,w76,w16,w30],[w4,w2,w76,w30,w3],[w4,w2,w76,w30],[w132,w4,w168,w3,w0],[w4,w16,w3,w122,w0],[w4,w2,w3,w290,w0],[w291,w4,w2,w3,w0],[w19,w4,w2,w16,w30],[w4,w16,w30,w122,w0],[w144,w2,w16,w30,w0],[w4,w2,w30,w290,w0],[w291,w4,w2,w30,w0],[w4,w2,w196,w3,w0],[w4,w2,w154,w3,w0],[w19,w4,w2,w196,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 76) (nx := s10_x_3) (decHints s10_P 227 [8924776336960363371,12805761081952451723,15469881579371759480,15064297715587473072,18108353337236477186,14920391414502191631,8797145546965234,8871659014892346197,4576553357952241035,5820152410206881545,2255320280010835653,17117094933346618400,5773734490072991699,8199435702385057541,5917453954506158161,14245999843000472667,17304272671776738641,15252941044390154864,5977177341975219497,17296305487061979052,1087562190102344241,2690850415553137784,7444717765724]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w19,w4,w2,w154,w0],[w4,w2,w163,w0,w11],[w14,w4,w2,w163,w0],[w4,w2,w415,w0],[w4,w164,w2,w0,w416],[w14,w4,w2,w417,w0],[w418,w4,w2,w0],[w14,w4,w2,w419,w3],[w4,w420,w234,w2,w0],[w421,w4,w234,w2,w0],[w56,w2,w30,w6,w0],[w56,w2,w3,w46,w0],[w56,w199,w2,w3,w0],[w56,w235,w2,w3,w0],[w56,w123,w2,w3,w0],[w4,w2,w3,w236,w0],[w56,w2,w3,w200,w0],[w19,w56,w4,w2,w30],[w4,w2,w30,w236,w0],[w4,w2,w236,w0],[w56,w2,w30,w200,w0],[w197,w4,w2,w3,w0],[w56,w4,w80,w3,w0],[w19,w197,w4,w2,w0],[w197,w4,w2,w0],[w19,w56,w4,w80,w0],[w19,w56,w4,w224,w0],[w114,w2,w143,w3,w0],[w4,w113,w3,w0,w11],[w229,w2,w143,w3,w0],[w14,w4,w113,w3,w0],[w4,w2,w422,w3,w0],[w292,w4,w2,w3,w0],[w19,w4,w2,w143,w0],[w4,w423,w113,w3,w0],[w4,w113,w3,w0,w424],[w286,w2,w143,w3,w0],[w292,w4,w113,w3,w0],[w19,w4,w113,w0],[w19,w190,w2,w0],[w4,w425,w2,w3,w0],[w191,w4,w2,w6,w0],[w426,w4,w2,w0],[w109,w4,w2,w28,w0],[w4,w2,w427,w3,w0],[w4,w428,w2,w3,w0],[w109,w123,w2,w3,w0],[w109,w4,w2,w80,w0],[w14,w4,w2,w3,w28],[w429,w4,w2,w3,w0],[w4,w430,w2,w3,w0],[w49,w4,w3,w0,w11],[w229,w199,w2,w3,w0],[w49,w4,w2,w30,w0],[w4,w431,w3,w5,w0],[w93,w4,w2,w3,w0],[w114,w4,w2,w3,w28],[w284,w4,w2,w3,w0],[w4,w2,w3,w84,w0],[w114,w237,w2,w3,w0],[w14,w4,w432,w3,w0],[w4,w287,w2,w3,w0],[w433,w4,w2,w3,w0],[w4,w237,w2,w30,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 76) (nx := s10_x_3) (decHints s10_P 138 [15272242022440074428,10876283252521514799,2239468454457581585,86596399634849973,830926778640370434,12912017433751058449,13624876646531604304,11669201095352140320,2382873179244851389,6583068571916517325,12266627825267126043,3460371669459350274,10446397454236455411]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w92,w4,w2,w227,w0],[w4,w2,w3,w434,w0],[w14,w4,w2,w3,w227],[w51,w4,w2,w293,w0],[w4,w435,w2,w3,w0],[w51,w2,w45,w3,w0],[w436,w4,w2,w3,w0],[w51,w4,w2,w122,w0],[w4,w437,w2,w3,w0],[w438,w4,w2,w3,w0],[w19,w4,w235,w2,w0],[w14,w4,w2,w293,w3],[w4,w2,w289,w3,w0],[w4,w439,w2,w3,w0],[w440,w4,w2,w3,w0],[w92,w4,w168,w3,w0],[w14,w4,w2,w441,w0],[w14,w4,w2,w442,w0],[w294,w123,w2,w3,w0],[w14,w4,w295,w2,w0],[w228,w14,w4,w2,w0],[w4,w295,w123,w2,w0],[w228,w4,w123,w2,w0],[w132,w233,w2,w3,w0],[w296,w4,w2,w201,w0],[w14,w443,w2,w3,w0],[w14,w444,w2,w3,w0],[w24,w4,w297,w2,w0],[w298,w4,w2,w3,w0],[w144,w4,w2,w122,w0],[w298,w4,w2,w30,w0],[w4,w445,w2,w30,w0],[w299,w4,w2,w3,w0],[w192,w4,w2,w80,w0],[w19,w299,w4,w2,w0],[w19,w4,w2,w231,w0],[w19,w4,w446,w0],[w19,w447,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 76) (nx := s10_x_3) (decHints s10_P 71 [2261071115391728671,12696083972680045052,18018637260826484522,4120689141938592753,1138314532085758511,14600863723161866107,17687136811104799625,1983151902750788]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ (s10_d_4_1 ++ s10_d_4_2))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 (LevelN_append s10_l_4_1 s10_l_4_2))
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 166 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := [[w98,w4,w2,w3,w0],[w38,w16,w3,w0],[w38,w4,w2,w30,w3,w0],[w38,w4,w2,w30,w0],[w19,w38,w4,w2,w3,w0],[w19,w38,w4,w2,w0],[w4,w2,w16,w3,w6,w0],[w4,w16,w3,w5,w0],[w51,w2,w16,w3,w0],[w92,w4,w2,w16,w3,w0],[w114,w2,w16,w3,w0],[w14,w4,w2,w16,w3,w0],[w14,w4,w16,w3,w0],[w4,w2,w152,w16,w3,w0],[w4,w2,w16,w3,w169,w0],[w232,w4,w2,w16,w3,w0],[w198,w4,w2,w16,w3,w0],[w4,w2,w76,w16,w3,w0],[w4,w2,w76,w3,w0],[w132,w4,w2,w16,w3,w0],[w132,w4,w2,w3,w0],[w4,w2,w16,w30,w3,w0],[w4,w2,w16,w30,w0],[w19,w4,w2,w16,w3,w0],[w19,w4,w2,w16,w0],[w4,w2,w16,w3,w0],[w4,w2,w163,w0],[w4,w164,w2,w0],[w4,w234,w2,w3,w0],[w56,w2,w3,w6,w0],[w56,w230,w2,w3,w0],[w56,w4,w2,w3,w5,w0],[w56,w92,w4,w2,w3,w0],[w56,w14,w4,w2,w3,w0],[w56,w4,w2,w30,w3,w0],[w56,w4,w2,w30,w0],[w19,w56,w4,w2,w3,w0],[w19,w56,w4,w2,w0],[w4,w2,w143,w3,w0],[w4,w113,w3,w0],[w190,w2,w3,w0],[w191,w4,w2,w3,w0],[w109,w4,w2,w5,w0],[w109,w4,w20,w2,w3,w0],[w14,w109,w4,w2,w3,w0],[w19,w109,w4,w2,w0],[w14,w4,w2,w3,w5,w0],[w49,w4,w2,w3,w0],[w114,w4,w2,w3,w5,w0],[w14,w4,w2,w3,w6,w0],[w4,w2,w30,w6,w0],[w4,w2,w3,w46,w0],[w4,w237,w2,w3,w0],[w4,w2,w3,w167,w0],[w51,w92,w4,w2,w0],[w51,w4,w20,w2,w3,w0],[w51,w14,w4,w2,w3,w0],[w51,w4,w2,w30,w0],[w4,w235,w2,w3,w0],[w4,w288,w2,w3,w0],[w92,w114,w4,w2,w3,w0],[w92,w230,w4,w2,w3,w0],[w92,w14,w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 166) (nx := s10_x_4) (decHints s10_P 1080 [4611707120711369248,12879365545035685995,13670313693949378562,16937194872396564663,346844435074658077,13229319419762651921,13196148009025539860,17306202482109283506,1382972386999993136,1118668985549978413,12836020592879336356,3557075147137735298,5766016981451150388,1153204427200853263,7999551845795458372,7808149183125193996,363717732455960956,7999551836692168723,2769554689271136350,1100077197673297506,5909320847330955302,2749964788579638853,15207600444563895906,17382440822996564762,9291864511957173809,17377131206907395119,14279173081871174784,6926576356455361482,4753211215616087567,3416755278509322086,7379923364612666544,15305476497356574699,1382914387990378486,13020389333347975884,9215200012900738289,2264116486972839528,13633879342703584804,6755737067984888307,4442921769287602974,442028312821910440,1604495353956271134,12818297899119173939,2177788594706167029,10951272494264107489,2442261559544922436,17303405359662391883,5412835493286187476,6582867379523440715,3098685247820070980,11024824030818599008,220481775716204853,4568376301313061169,6846599805816463856,17848029429149929728,9043166440830711744,8169278449020735767,17343366459712868249,6862376977608938743,17536748153690406786,9881626020591439685,10328427270159047304,5647367698081264,4468572585824758001,7563108692697107969,1721709900728244111,2468102310506041134,1913823211449950484,4904775245432230372,2031617991239241521,5732872219873087249,3534022788885377043,3535673562122895775,2394219630092787473,1225634348285378242,2478092891663319856,3690053018230051999,3552600349945230383,17380105597595807792,12752029214801081187,3540378176917147904,1312761538400107313,5593263797006449426,3467810961491621439,18011354181335769915,16569341915094335492,517634334182424415,4774453608168291935,2177278433722580772,2107460604740440900,17342056297128858027,1399500315588247626,16425267959035856624,3544811653643205681,1373955165209295906,229712928796820209,2806350732010914881,13263983995648039697,12826614232027265787,842702729600107051,17469211918346492959,4699558039103026378]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w19,w92,w4,w2,w0],[w4,w2,w45,w3,w0],[w294,w14,w4,w2,w3,w0],[w14,w4,w123,w2,w3,w0],[w4,w123,w2,w3,w0],[w132,w14,w4,w2,w3,w0],[w14,w233,w4,w2,w3,w0],[w296,w14,w4,w2,w3,w0],[w14,w4,w2,w3,w201,w0],[w24,w14,w4,w2,w3,w0],[w14,w4,w297,w2,w3,w0],[w4,w2,w3,w200,w0],[w19,w4,w2,w30],[w4,w2,w30,w200,w0],[w144,w4,w2,w30,w0],[w4,w223,w2,w3,w0],[w19,w4,w223,w2,w0],[w19,w192,w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 166) (nx := s10_x_4) (decHints s10_P 271 [1737016239496803091,7060992335463522835,3342275737330778726,17433700213850570015,17767543508619296815,5474964683066519298,3697227807622045771,17730548911040504851,8139177907508162306,1389062822204214259,4554616764813482993,1662166874760409400,17587388033122646801,3612796296085246539,1567183391692038766,4256208484992438110,6264991000392626491,8932627292957684081,8176038816280310199,3745888124141551889,15329051495157724495,1306327716806817531,12390391598016051647,12374690831837379507,4051041890067070925,18284482768735012595,14956104863761205483,970432]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (s10_d_5_0 ++ s10_d_5_1)
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append s10_l_5_0 s10_l_5_1)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 81 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := [[w38,w4,w2,w3,w0],[w4,w2,w16,w3,w0],[w56,w4,w2,w3,w0],[w109,w4,w2,w3,w0],[w4,w2,w3,w6,w0],[w51,w4,w2,w3,w0],[w92,w4,w2,w3,w0],[w114,w4,w2,w3,w0],[w14,w4,w2,w3,w0],[w4,w2,w30,w3,w0],[w4,w2,w30,w0],[w19,w4,w2,w3,w0],[w19,w4,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 81) (nx := s10_x_5) (decHints s10_P 509 [2305860602205061856,6794208470263836704,12970503108079332555,17636170876169633801,28694844109025349,6867940362875461440,1094989413201532005,18424897210716073265,4683479072023711520,1288118498538935008,4470490042346767055,5278011159021539332,14468262157881742461,14934464288651169289,16196052705720930308,14343702136483078163,4897858852614692558,12695101996090521296,3760843467347943171,13563500067730437171,2540579065514692608,18014819212866339,342274048455213059,5697881680746774894,1382954932663996361,1460346124250849040,1476614705493709329,15929180201457626910,11670182281154204747,15463532106404577,17294387786802004032,2282307895144275968,1081972995542676217,14925528269860095225,4764332580545367829,13591236903795625282,11670007458971078620,1454500162318164546,16353076220169752336,3320305484477620753,5629884505471784223,17412033048734391585,6266318054130532340,3689080521014193697,2386384654934422576,2178283313625501659,15068535756339466737,3485560586561990188,12888502166740742975,103548970615031]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
theorem s10_n_6 : 13 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 13) (nx := s10_x_6) (decHints s10_P 26 [13239935021802560363,10037746408782701519,946319970487378447,235]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 790393795055717112
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,512,2048]
def s11_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 272471935047697352
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,256,512]
def s12_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 287671815721845758
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s13_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2272]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12172852585818925294
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,2048,8192,32768]
def s14_QM : List Nat := [1,16,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w4,w2,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [992]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 272748135804632828
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (1085102592571150095,7,[0,3,1,4],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (6148820867675914240,5,[1,2,3],false) := mkSlice (w := 16) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (2459565876494606882,3,[3,2,4],false) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (6148914691236517205,8,[1,2,3,4],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (71777214294589695,5,[1,2,0,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(3674993371882992384,4,[0,2,4],false),(1229782938247303441,4,[3,2,4],false),(361700864190383365,4,[3,1,4],false),(12297641735351828480,4,[1,2,3],false),(1080880403494997760,4,[0,1,4],false),(1085086035472220160,4,[0,3,1],false),(6124988953138320640,4,[1,2,4],false),(723401728380766730,4,[1,3,4],false),(1085102592571150095,7,[0,3,1,4],false),(6148820867675914240,5,[1,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(2459565876494606882,3,[3,2,4],false),(23925738098196565,4,[1,2,4],false),(6148914691236517205,8,[1,2,3,4],false),(3689348814741910323,5,[3,0,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,5,[0,1,2,4],false),(71777214294589695,5,[1,2,0,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[(0,0,2)]),(2,[(2,0,1)]),(2,[]),(2,[(1,0,1)]),(3,[(1,0,1)]),(4,[]),(2,[(1,0,1),(0,3,2)]),(5,[(3,0,2)]),(4,[(2,0,2)]),(6,[(1,0,1)]),(7,[]),(4,[(1,0,2)]),(8,[]),(6,[]),(9,[(1,0,1)]),(9,[]),(0,[]),(1,[(1,0,1)]),(5,[]),(10,[(1,0,1),(0,4,3)]),(11,[]),(8,[(0,1,3),(1,4,2)]),(10,[(1,0,1),(1,0,2)]),(12,[]),(13,[(1,0,1),(1,0,2)]),(8,[(2,1,2),(0,1,2)]),(8,[(0,1,2),(0,4,3)]),(8,[(0,1,3),(3,4,2)]),(0,[(2,0,1)]),(8,[(3,2,3),(0,2,3)]),(8,[(3,2,3),(3,4,0)]),(8,[(3,2,3),(1,4,0)]),(8,[(2,1,2),(0,4,3)]),(8,[(2,1,2),(0,1,3)]),(13,[]),(10,[]),(9,[(0,0,2),(1,3,1)]),(3,[]),(9,[(2,0,1)]),(3,[(3,1,2)]),(2,[(3,0,2)]),(14,[]),(15,[]),(15,[(1,1,3),(2,4,2)]),(16,[]),(17,[]),(15,[(2,1,3),(3,1,3)]),(0,[(1,0,2)]),(7,[(0,0,2)]),(8,[(3,2,3),(3,4,1)]),(0,[(2,0,2)]),(8,[(0,2,3),(0,1,3)]),(8,[(0,1,2),(1,4,0)]),(9,[(2,0,2)]),(10,[(1,0,1)]),(8,[(2,1,2)]),(8,[(0,1,2)]),(13,[(2,0,2),(1,0,1)]),(8,[(3,2,3)]),(13,[(0,0,3),(1,0,1)]),(8,[(0,2,3)]),(13,[(1,0,1),(3,0,3)]),(13,[(1,0,1)]),(13,[(1,0,1),(2,1,2)]),(13,[(1,0,1),(0,4,3)]),(13,[(1,0,1),(0,1,3)]),(13,[(1,0,1),(3,4,3)]),(8,[(0,1,3)]),(13,[(0,0,2),(1,4,1)]),(8,[(0,1,2),(3,4,0)]),(13,[(0,0,2),(3,4,3)]),(8,[(0,1,2),(3,4,3)]),(13,[(0,2,3),(1,4,0)]),(10,[(1,0,2)]),(8,[(2,1,2),(3,4,3)]),(10,[(3,0,2)]),(13,[(0,0,3),(1,4,1)]),(13,[(3,0,3),(3,4,1)]),(9,[(0,1,2)]),(8,[(0,1,3),(1,4,0)]),(8,[(0,1,3),(3,4,0)]),(15,[(0,1,3),(1,4,2)]),(15,[(0,1,3)]),(15,[(1,1,3)]),(15,[(2,1,3)]),(15,[(3,1,3)]),(13,[(2,0,1),(3,0,3)]),(4,[(1,0,1)]),(13,[(2,0,1),(3,4,3)]),(1,[(0,0,2)]),(9,[(0,0,2)]),(9,[(3,0,1)]),(9,[(1,0,2)]),(13,[(3,0,3),(0,4,2)]),(13,[(3,0,3),(2,4,2)]),(13,[(2,0,2),(3,4,3)]),(9,[(1,1,2)]),(13,[(3,0,3),(0,4,1)]),(13,[(3,0,3),(3,4,2)]),(13,[(3,0,3),(1,4,2)]),(9,[(3,0,2)]),(5,[(1,0,1)]),(13,[(1,1,2),(0,4,3)]),(13,[(3,0,2)]),(13,[(0,0,2)]),(13,[(3,0,3)]),(13,[(0,0,3)]),(13,[(0,2,3)]),(13,[(3,0,2),(1,0,1)]),(13,[(1,1,2),(1,0,1)]),(13,[(1,0,1),(3,1,3)]),(13,[(1,0,1),(0,4,2)]),(13,[(1,0,1),(1,4,2)]),(13,[(1,0,1),(2,4,2)]),(13,[(1,0,1),(3,4,2)]),(13,[(1,0,1),(0,2,3)]),(13,[(3,2,3),(1,0,1)]),(13,[(2,0,1),(1,0,2)]),(13,[(2,0,1),(0,2,3)]),(13,[(0,0,2),(3,4,1)]),(13,[(0,0,2),(1,1,2)]),(13,[(3,1,3),(0,0,2)]),(13,[(1,0,2),(3,0,3)]),(13,[(1,0,2),(2,4,1)]),(13,[(0,2,3),(1,0,2)]),(13,[(1,0,2),(0,4,3)]),(13,[(2,0,2),(1,4,1)]),(1,[(2,0,1)]),(13,[(2,0,2),(3,1,2)]),(13,[(3,0,2),(1,4,1)]),(13,[(3,0,2),(3,4,3)]),(13,[(3,0,2),(3,0,3)]),(13,[(3,2,3),(3,0,2)]),(8,[(0,2,3),(3,4,1)]),(13,[(3,0,3),(1,4,1)]),(13,[(3,0,3),(2,4,1)]),(13,[(1,1,2),(3,0,3)]),(13,[(3,1,2),(3,0,3)]),(13,[(1,1,2),(2,4,0)]),(13,[(0,2,3),(1,1,2)]),(13,[(3,1,2),(1,4,0)]),(13,[(3,1,2),(3,4,3)]),(13,[(3,2,3),(3,1,2)]),(13,[(3,1,3),(1,4,0)]),(13,[(3,1,3),(2,4,0)]),(13,[(3,1,3),(0,4,2)]),(13,[(3,1,3),(2,4,2)]),(13,[(0,2,3),(1,4,1)]),(13,[(3,2,3),(1,4,0)]),(13,[(3,2,3),(1,4,1)]),(13,[(2,0,1)]),(13,[(2,0,2)]),(13,[(1,0,2)]),(13,[(1,1,2)]),(13,[(3,1,2)]),(13,[(3,1,3)]),(13,[(3,2,3)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,9,10,11,12,13,14,15,19,22,23,24,25],[0,1,8,16,17,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,64,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,16777216,33554432]
def s15_QM : List Nat := [1,2,256,65536,131072,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 159 159 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[43,18,7,47,1,17,44,46,20,14,4,37,25,12,15,36],[39,22,0,60,16,58,49,6,62,69,33,23,73,57,83,56],[85,21,5,84,31,87,11,34,86,64,28,29,2,40,70,95],[75,81,9,77,3,68,13,26,51,53,45,171,63,72,74,96],[166,50,107,32,38,333,165,167,168,169,170,175,219,229,235,317],[360,368,66,97,160,163,164,10,173,174,176,177,178,183,207,220],[250,252,48,126,159,180,181,182,188,208,214,215,234,245,246,296],[334,358,373,54,94,136,172,179,184,24,187,190,194,196,200,202],[204,210,211,212,213,236,247,251,255,256,264,270,276,283,287,292],[294,299,307,331,350,357,369,370,941,127,162,189,203,205,206,209],[27,218,221,224,225,226,227,228,232,233,238,254,258,277,35,281],[284,295,297,300,301,312,313,316,319,322,325,326,327,328,330,361],[374,383,413,76,491,105,106,109,161,185,186,191,193,197,198,216],[217,222,223,231,240,241,242,243,244,248,249,253,266,269,274,278],[279,286,291,293,298,302,304,309,311,315,321,336,337,339,341,342],[344,345,351,352,354,356,359,363,365,366,372,391,404,406,424,434],[613,715,778,850,100,104,192,195,199,201,230]]
def s15_d_3 : List (List Nat) := [[w67,w5,w94,w1],[w67,w9,w5,w8],[w67,w5,w133,w1],[w67,w5,w65,w1],[w27,w67,w5,w8],[w5,w8,w300,w1],[w60,w5,w57,w1],[w448,w60,w5,w1],[w301,w6,w5,w1],[w238,w5,w0,w33],[w202,w24,w6,w1],[w302,w5,w0,w1],[w32,w95,w0,w1],[w449,w5,w0,w1],[w32,w5,w0,w47],[w32,w85,w0,w1],[w203,w2,w6,w8],[w450,w5,w0,w47],[w303,w6,w5,w1],[w451,w5,w65,w1],[w32,w81,w0,w1],[w60,w304,w5,w1],[w60,w452,w5,w1],[w96,w5,w23,w25],[w202,w24,w10,w4],[w453,w81,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [123]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 26 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w155,w6,w9,w5,w0],[w155,w6,w5,w8,w0],[w454,w6,w5,w0,w1],[w455,w6,w5,w0,w1],[w6,w5,w0,w305,w1],[w239,w6,w9,w5,w0],[w49,w6,w5,w0,w47],[w49,w6,w95,w0,w1],[w49,w6,w85,w0,w1],[w93,w7,w5,w0,w1],[w24,w93,w2,w5,w1],[w6,w5,w0,w134,w1],[w32,w20,w5,w0,w1],[w67,w5,w0,w1,w35],[w6,w5,w94,w11,w1],[w32,w5,w0,w11,w1],[w7,w67,w5,w0,w1],[w7,w6,w5,w0,w33],[w2,w67,w5,w8,w1],[w60,w2,w6,w5,w1],[w58,w2,w5,w11,w1],[w170,w6,w5,w11,w1],[w46,w6,w5,w33,w1],[w67,w9,w5,w0,w1],[w67,w5,w0,w1,w53],[w27,w67,w5,w0,w1],[w18,w67,w5,w0,w1],[w67,w5,w8,w1],[w97,w6,w5,w0,w33],[w6,w5,w204,w11,w1],[w6,w5,w0,w306,w1],[w99,w6,w5,w0,w33],[w28,w5,w57,w11,w1],[w60,w6,w28,w5,w1],[w60,w6,w5,w1],[w6,w135,w5,w11,w1],[w115,w6,w5,w11,w1],[w6,w9,w5,w8,w11],[w6,w9,w5,w0,w33],[w6,w5,w133,w11,w1],[w238,w5,w0,w11,w1],[w6,w5,w65,w11,w1],[w6,w5,w0,w307,w1],[w27,w6,w5,w8,w11],[w27,w6,w5,w0,w33],[w6,w70,w5,w11,w1],[w5,w8,w11,w77,w1],[w58,w5,w8,w11,w1],[w58,w5,w11,w1],[w66,w6,w5,w11,w1],[w74,w6,w5,w8,w1],[w14,w6,w5,w23,w1],[w17,w32,w5,w0,w1],[w5,w0,w23,w240,w1],[w308,w5,w0,w23,w1],[w24,w6,w5,w23,w1],[w6,w9,w5,w0,w23],[w27,w6,w5,w0,w23],[w309,w6,w5,w0,w1],[w24,w60,w6,w5,w1],[w17,w24,w6,w1,w53],[w27,w17,w24,w6,w1],[w17,w124,w6,w5,w1],[w6,w5,w0,w241,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 26) (nx := s15_x_3) (decHints s15_P 75 [14674920542513742292,16117462306836878074,6857428818237454336,2237758715098669567,2281011642355589625,5835481815190666188,1129717121605701500,2268737857453225469,18003875211500831195,21409557201429728]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w17,w238,w5,w0,w1],[w17,w6,w5,w65,w1],[w205,w6,w5,w0,w1],[w14,w32,w5,w0,w1],[w58,w14,w2,w5,w1],[w32,w22,w5,w0,w1],[w7,w32,w22,w5,w0],[w6,w5,w310,w0,w1],[w311,w6,w5,w0,w1],[w58,w22,w5,w0,w1],[w54,w5,w0,w39,w1],[w59,w54,w5,w0,w1],[w7,w54,w9,w5,w0],[w40,w32,w5,w0,w1],[w32,w5,w0,w39,w1],[w59,w32,w5,w0,w1],[w32,w26,w5,w0,w1],[w7,w32,w9,w5,w0],[w27,w7,w32,w5,w0],[w32,w28,w5,w0,w1],[w32,w5,w0,w44,w1],[w61,w32,w5,w0,w1],[w24,w32,w5,w0,w1],[w32,w9,w5,w0,w1],[w32,w5,w8,w0,w1],[w36,w32,w5,w0,w1],[w7,w312,w5,w0,w1],[w40,w6,w5,w39,w1],[w7,w313,w5,w0,w1],[w7,w6,w95,w0,w1],[w6,w314,w5,w0,w1],[w315,w6,w5,w0,w1],[w7,w6,w5,w0,w171],[w6,w5,w0,w242,w1],[w243,w7,w5,w0,w1],[w7,w6,w5,w0,w47],[w7,w6,w5,w86,w0],[w7,w316,w6,w5,w0],[w58,w7,w5,w0,w1],[w7,w6,w85,w0,w1],[w6,w5,w317,w0,w1],[w6,w5,w116,w8,w1],[w36,w6,w5,w116,w1],[w6,w318,w5,w0,w1],[w24,w206,w6,w5,w1],[w2,w46,w6,w5,w47],[w46,w6,w5,w21,w1],[w2,w46,w6,w95,w1],[w6,w5,w0,w319,w1],[w100,w6,w5,w21,w1],[w6,w5,w0,w320,w1],[w243,w24,w2,w5,w1],[w125,w2,w6,w5,w1],[w321,w2,w6,w0,w1],[w203,w2,w6,w0,w1],[w2,w6,w9,w8,w44],[w58,w2,w5,w44,w1],[w82,w6,w5,w0,w47],[w61,w124,w2,w6,w1],[w2,w6,w86,w0,w53],[w27,w24,w2,w6,w8],[w41,w24,w6,w5,w1],[w58,w24,w2,w5,w1],[w66,w24,w2,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 26) (nx := s15_x_3) (decHints s15_P 51 [18208826317811788412,2284445051752812528,1128963077781052605,2513565846809647648,11169480987941255114,13848289522140958751,7]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w24,w2,w6,w85,w1],[w145,w2,w6,w5,w0],[w6,w9,w5,w0,w21],[w2,w6,w9,w0,w62],[w68,w6,w9,w5,w0],[w2,w6,w9,w101,w0],[w6,w5,w65,w322,w1],[w41,w6,w5,w65,w1],[w27,w6,w5,w0,w21],[w5,w0,w21,w77,w1],[w58,w5,w0,w21,w1],[w41,w58,w5,w0,w1],[w244,w68,w5,w0,w1],[w32,w2,w12,w0,w1],[w2,w456,w12,w0,w1],[w2,w3,w67,w94,w1],[w457,w2,w3,w0,w1],[w32,w2,w3,w0,w33],[w2,w3,w8,w300,w1],[w2,w323,w6,w8,w1],[w32,w2,w87,w0,w1],[w156,w87,w6,w0,w1],[w2,w46,w6,w172,w1],[w32,w2,w50,w0,w1],[w6,w50,w116,w0,w1],[w6,w50,w0,w21,w1],[w58,w2,w50,w0,w1],[w78,w458,w2,w3,w0],[w78,w32,w2,w3,w0],[w459,w2,w3,w0,w1],[w2,w42,w54,w0,w1],[w2,w3,w302,w0,w1],[w2,w54,w88,w0,w1],[w32,w117,w3,w0,w1],[w32,w2,w42,w0,w1],[w32,w2,w88,w0,w1],[w32,w126,w3,w0,w1],[w32,w2,w102,w0,w1],[w118,w2,w3,w6,w1],[w26,w2,w42,w6,w1],[w36,w2,w6,w88,w1],[w26,w2,w102,w6,w1],[w7,w119,w6,w0,w1],[w7,w6,w81,w0,w1],[w58,w2,w119,w0,w1],[w244,w2,w101,w0,w1],[w4,w3,w9,w0,w21],[w66,w63,w4,w2,w1],[w324,w60,w2,w3,w1],[w60,w10,w4,w5,w1],[w60,w4,w6,w5,w1],[w60,w3,w5,w84,w1],[w304,w28,w5,w11,w1],[w157,w60,w3,w5,w1],[w60,w4,w12,w5,w1],[w460,w60,w3,w5,w1],[w324,w60,w3,w5,w1],[w461,w60,w4,w5,w1],[w301,w4,w3,w5,w1],[w4,w3,w9,w0,w245],[w158,w5,w8,w11,w1],[w74,w4,w5,w31,w1],[w4,w97,w5,w0,w33],[w10,w14,w4,w5,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 26) (nx := s15_x_3) (decHints s15_P 27 [11939598070209560879,71000967391211770,11743751465791044671,14704060321848556303,471]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_3 : List (List Nat) := [[w5,w23,w75,w25,w1],[w10,w5,w0,w23,w75],[w325,w5,w0,w23,w1],[w159,w10,w5,w0,w23],[w462,w4,w5,w0,w23],[w4,w9,w5,w23,w25],[w27,w4,w5,w23,w25],[w24,w10,w4,w5,w23],[w202,w24,w4,w3,w1],[w96,w3,w5,w0,w23],[w17,w4,w9,w25,w53],[w4,w5,w241,w25,w1],[w17,w96,w5,w25,w1],[w17,w4,w5,w326,w1],[w205,w4,w5,w25,w1],[w17,w37,w5,w25,w1],[w27,w17,w24,w10,w4],[w4,w2,w103,w9,w0],[w4,w22,w246,w0,w62],[w4,w2,w9,w0,w207],[w463,w2,w3,w0,w1],[w13,w2,w3,w86,w0],[w4,w2,w15,w86,w0],[w4,w103,w5,w39,w1],[w71,w136,w5,w0,w1],[w4,w5,w242,w25,w1],[w7,w327,w9,w5,w0],[w157,w328,w2,w5,w1],[w96,w2,w5,w0,w64],[w82,w5,w0,w127,w1],[w125,w2,w3,w84,w1],[w464,w4,w2,w3,w1],[w157,w125,w2,w3,w1],[w465,w125,w2,w3,w1],[w466,w125,w2,w3,w1],[w203,w4,w2,w3,w8],[w96,w2,w3,w0,w47],[w4,w2,w3,w65,w47],[w4,w2,w3,w8,w329],[w37,w2,w3,w0,w47],[w4,w2,w3,w70,w47],[w66,w146,w4,w3,w1],[w4,w2,w3,w194,w47],[w247,w2,w3,w0,w47],[w4,w137,w3,w9,w0],[w467,w4,w2,w3,w0],[w37,w2,w3,w86,w0],[w303,w4,w3,w5,w1],[w145,w468,w2,w3,w0],[w469,w4,w2,w3,w1],[w3,w9,w0,w29,w21],[w41,w3,w9,w0,w29],[w2,w9,w0,w29,w31],[w79,w3,w9,w0,w21],[w79,w2,w9,w0,w31],[w4,w9,w0,w21,w31],[w470,w4,w9,w0,w21],[w3,w6,w9,w0,w21],[w51,w3,w9,w0,w21],[w41,w4,w9,w0,w31],[w2,w9,w0,w31,w77],[w208,w2,w9,w0,w31],[w145,w37,w2,w3,w0],[w37,w2,w42,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_3 : LevelN true s15_T 4 s15_d_4_3 := levelStep_fast (nl := 26) (nx := s15_x_3) (decHints s15_P 16 [2521469484133445962,140784917615198964,47]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_4 : List (List Nat) := [[w4,w2,w3,w471,w1],[w4,w2,w42,w70,w1],[w158,w5,w0,w21,w1],[w72,w5,w0,w77,w1],[w2,w158,w0,w62,w1],[w66,w2,w158,w0,w1],[w202,w4,w12,w0,w1],[w55,w2,w12,w0,w1],[w2,w12,w472,w0,w1],[w330,w4,w2,w3,w0],[w473,w2,w12,w0,w1],[w2,w12,w474,w0,w1],[w12,w173,w0,w11,w1],[w248,w12,w0,w11,w1],[w4,w12,w0,w475,w1],[w476,w2,w12,w0,w1],[w330,w4,w2,w12,w0],[w63,w138,w4,w2,w1],[w331,w2,w3,w0,w33],[w332,w2,w0,w89,w1],[w2,w325,w0,w89,w1],[w477,w78,w2,w3,w0],[w55,w78,w2,w3,w0],[w478,w2,w3,w0,w1],[w13,w118,w2,w3,w1],[w333,w26,w2,w3,w1],[w55,w2,w103,w0,w1],[w13,w26,w2,w42,w1],[w55,w2,w42,w0,w1],[w479,w2,w42,w0,w1],[w480,w26,w2,w3,w1],[w7,w13,w81,w0,w1],[w55,w2,w0,w31,w1],[w334,w2,w15,w0,w1],[w55,w2,w15,w335,w1],[w336,w55,w2,w15,w1],[w41,w19,w4,w15,w1],[w481,w4,w2,w3,w1],[w209,w2,w15,w0,w1],[w4,w2,w3,w482,w1],[w120,w118,w2,w3,w1],[w71,w118,w2,w3,w1],[w337,w118,w2,w3,w1],[w51,w118,w2,w3,w1],[w51,w26,w2,w42,w1],[w331,w2,w42,w0,w1],[w4,w2,w483,w42,w1],[w71,w26,w2,w42,w1],[w247,w2,w42,w0,w1],[w26,w2,w42,w249,w1],[w338,w26,w2,w42,w1],[w7,w249,w95,w0,w1],[w136,w2,w327,w0,w1],[w7,w81,w250,w0,w1],[w146,w2,w158,w8,w1],[w147,w2,w42,w0,w1],[w147,w2,w88,w0,w1],[w4,w484,w2,w3,w1],[w4,w174,w2,w42,w1],[w72,w2,w158,w0,w1],[w485,w4,w3,w0,w1],[w72,w2,w486,w0,w1],[w139,w2,w339,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_4 : LevelN true s15_T 4 s15_d_4_4 := levelStep_fast (nl := 26) (nx := s15_x_3) (decHints s15_P 10 [1215923460765430827,2855341555]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := ((s15_d_4_0 ++ s15_d_4_1) ++ (s15_d_4_2 ++ (s15_d_4_3 ++ s15_d_4_4)))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append (LevelN_append s15_l_4_0 s15_l_4_1) (LevelN_append s15_l_4_2 (LevelN_append s15_l_4_3 s15_l_4_4)))
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 319 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := [[w155,w2,w6,w5,w0,w1],[w7,w110,w6,w5,w0,w1],[w155,w6,w5,w0,w1],[w110,w6,w28,w5,w0,w1],[w24,w110,w6,w5,w0,w1],[w110,w6,w9,w5,w0,w1],[w18,w110,w6,w5,w0,w1],[w110,w6,w5,w8,w0,w1],[w49,w6,w5,w0,w11,w1],[w49,w14,w6,w5,w0,w1],[w49,w7,w6,w5,w0,w1],[w239,w6,w5,w0,w1],[w49,w6,w28,w5,w0,w1],[w49,w6,w5,w0,w44,w1],[w61,w49,w6,w5,w0,w1],[w24,w49,w6,w5,w0,w1],[w49,w6,w9,w5,w0,w1],[w18,w49,w6,w5,w0,w1],[w49,w6,w5,w8,w0,w1],[w36,w49,w6,w5,w0,w1],[w93,w2,w5,w0,w1],[w48,w2,w6,w5,w0,w1],[w7,w20,w6,w5,w0,w1],[w24,w20,w2,w6,w5,w1],[w6,w5,w0,w11,w1,w35],[w7,w6,w5,w0,w11,w1],[w2,w46,w6,w5,w11,w1],[w2,w67,w5,w0,w1],[w2,w6,w28,w5,w11,w1],[w2,w6,w5,w8,w11,w1],[w2,w6,w5,w0,w33,w1],[w46,w6,w5,w11,w1],[w67,w5,w0,w1],[w97,w6,w5,w0,w11,w1],[w99,w6,w5,w0,w11,w1],[w6,w28,w5,w11,w1],[w6,w9,w5,w0,w11,w1],[w6,w5,w0,w11,w1,w53],[w27,w6,w5,w0,w11,w1],[w18,w6,w5,w0,w11,w1],[w6,w5,w8,w11,w1],[w6,w5,w0,w33,w1],[w2,w6,w5,w0,w23,w1],[w17,w14,w6,w5,w1],[w17,w6,w5,w0,w1,w35],[w17,w7,w6,w5,w0,w1],[w17,w24,w2,w6,w5,w1],[w6,w5,w0,w23,w1],[w17,w97,w6,w5,w0,w1],[w99,w17,w6,w5,w0,w1],[w17,w24,w6,w5,w1],[w17,w6,w9,w5,w0,w1],[w17,w6,w5,w0,w1,w53],[w27,w17,w6,w5,w0,w1],[w17,w18,w6,w5,w0,w1],[w40,w2,w6,w5,w0,w1],[w14,w7,w6,w5,w0,w1],[w14,w2,w46,w6,w5,w1],[w14,w2,w6,w28,w5,w1],[w14,w2,w6,w5,w8,w1],[w7,w22,w6,w5,w0,w1],[w7,w22,w6,w5,w0],[w22,w46,w6,w5,w0,w1],[w22,w6,w28,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 425 [12298409890420669000,13460033104255265579,4808922048335379116,17488776025375046210,5341061072791839890,12083925404745437682,7722450404086786859,13483529491180046891,3145679377382745788,3038701270331079439,3144276445658827165,17490338409618777786,13016604296239386448,17619454996813661255,16209063986429169648,2297946368999666674,8883616332577210926,4574282986126252923,1367902554343733179,13992436704740361204,2861978393512425399,2173525766390937538,17938656440153734191,17506611589856870882,11492065823011828434,17410682853001325504,5735370751913807636,12829668606462601714,10178114207895182583,2688416835616306255,3402178982991161592,18315881239951647187,11723699009032048420,2409190472947856378,13016164095564394020,1090545060370737991,5738244469106734783,18226897185103499176,12269003725022969613,3013499646881973663,4913165450355877231,15068879389647192060,4824656502763156544,17848374637600618863,1005589263540298406,5227675775891948257,2603824940977364843,14749172]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w24,w22,w6,w5,w0,w1],[w18,w22,w6,w5,w0,w1],[w22,w6,w5,w8,w0,w1],[w2,w6,w9,w5,w0,w35],[w2,w6,w5,w94,w0,w1],[w2,w340,w5,w0,w1],[w2,w6,w5,w175,w1],[w2,w6,w5,w160,w1],[w7,w2,w54,w5,w0,w1],[w7,w32,w2,w5,w0,w1],[w32,w2,w5,w0,w1],[w26,w2,w6,w5,w0,w1],[w7,w2,w6,w9,w5,w0],[w27,w7,w2,w6,w5,w0],[w341,w7,w6,w5,w0,w1],[w7,w54,w5,w0,w1],[w7,w32,w6,w5,w0,w1],[w7,w32,w5,w0,w1],[w32,w5,w0,w1],[w40,w7,w6,w5,w0,w1],[w7,w6,w5,w0,w39,w1],[w59,w7,w6,w5,w0,w1],[w7,w26,w6,w5,w0,w1],[w7,w46,w6,w5,w0,w1],[w100,w7,w6,w5,w0,w1],[w7,w6,w28,w5,w0,w1],[w7,w6,w5,w0,w44,w1],[w61,w7,w6,w5,w0,w1],[w24,w7,w6,w5,w0,w1],[w7,w6,w9,w5,w0,w1],[w7,w6,w9,w5,w0],[w27,w7,w6,w5,w0],[w7,w6,w5,w8,w0,w1],[w36,w7,w6,w5,w0,w1],[w2,w6,w5,w116,w0,w1],[w6,w5,w116,w0,w1],[w206,w6,w5,w0,w1],[w170,w2,w6,w5,w0,w1],[w2,w46,w6,w5,w44,w1],[w24,w2,w46,w6,w5,w1],[w2,w46,w6,w5,w8,w1],[w36,w2,w46,w6,w5,w1],[w2,w6,w487,w5,w0,w1],[w2,w6,w5,w0,w171,w1],[w100,w24,w2,w6,w5,w1],[w100,w2,w6,w5,w8,w1],[w2,w156,w6,w5,w0,w1],[w156,w6,w5,w0,w1],[w342,w6,w5,w0,w1],[w2,w6,w488,w5,w0,w1],[w2,w6,w5,w204,w0,w1],[w2,w28,w5,w57,w0,w1],[w243,w2,w28,w5,w0,w1],[w24,w2,w6,w28,w5,w1],[w2,w6,w135,w5,w0,w1],[w115,w2,w6,w5,w0,w1],[w2,w6,w28,w5,w44,w1],[w2,w6,w28,w0,w1,w53],[w27,w2,w6,w28,w0,w1],[w2,w6,w9,w0,w44,w1],[w18,w2,w6,w0,w44,w1],[w2,w6,w5,w8,w44,w1],[w2,w6,w5,w0,w47,w1],[w2,w6,w5,w0,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 392 [8028550516121872543,11863786251557587405,9530219804612904059,13426783307644187733,2234053602093871798,1138227386306753790,13263042923076945032,8010544383030963382,12907259131608110078,9294509116251425708,16203941554562245882,11433126087747379711,12916081828536384415,16860558617647054012,8021749105589615794,18180973581295291902,16078685135686465634,5731572285992271840,2160798245523681965,1728460560354025232,4553172174845375128,11471222990116745762,9817880140948735113,3120807255368829384,16096696457957985058,12083978566923580929,17593767415579900702,5260732082845347869,17848963444196395594,8908955369786880029,17594439902244347259,3094499949838970909,13238614637021371179,17649639867646364065,80486255244258004,2997932435752925739,5352715949396613186,4688774605175276586,13593166181190753583,1509994155594723260,16121856366900053156,2880535893408449297,17545878504690386095,1727056534345587546,13263628097462931323,11813122995]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w343,w2,w6,w5,w0],[w2,w6,w5,w0,w148,w1],[w61,w24,w2,w6,w5,w1],[w61,w2,w6,w9,w0,w1],[w61,w18,w2,w6,w0,w1],[w90,w2,w6,w5,w0,w1],[w2,w6,w5,w86,w0,w1],[w24,w2,w6,w0,w1,w53],[w27,w24,w2,w6,w0,w1],[w24,w2,w6,w5,w8,w1],[w36,w24,w2,w6,w5,w1],[w124,w2,w6,w5,w0,w1],[w18,w2,w6,w9,w5,w0],[w2,w6,w9,w5,w0,w53],[w2,w6,w9,w5,w8,w0],[w104,w2,w6,w9,w5,w0],[w2,w6,w5,w133,w0,w1],[w2,w6,w5,w344,w1],[w2,w6,w5,w65,w0,w1],[w2,w6,w5,w65,w1],[w27,w18,w2,w6,w5,w0],[w27,w2,w6,w5,w8,w0],[w18,w2,w54,w5,w0,w1],[w2,w6,w70,w5,w0,w1],[w2,w6,w5,w0,w21,w1],[w6,w5,w8,w0,w21,w1],[w6,w5,w0,w21,w1],[w41,w6,w5,w8,w0,w1],[w41,w6,w5,w0,w1],[w2,w5,w8,w0,w77,w1],[w58,w2,w5,w8,w0,w1],[w58,w2,w5,w0,w1],[w2,w6,w5,w0,w62,w1],[w66,w2,w6,w5,w0,w1],[w210,w6,w5,w0,w1],[w211,w6,w5,w0,w1],[w2,w345,w5,w0,w1],[w2,w6,w251,w5,w0,w1],[w252,w2,w6,w5,w0,w1],[w2,w68,w6,w5,w0,w1],[w68,w6,w5,w0,w1],[w212,w6,w5,w0,w1],[w2,w6,w5,w101,w0,w1],[w2,w6,w101,w0,w1],[w2,w6,w213,w5,w0,w1],[w2,w6,w213,w0,w1],[w2,w6,w5,w95,w0,w1],[w2,w6,w95,w0,w1],[w2,w6,w85,w5,w0,w1],[w2,w6,w85,w0,w1],[w155,w2,w3,w6,w8,w0],[w2,w3,w6,w0,w305,w1],[w489,w2,w3,w6,w0,w1],[w49,w117,w3,w6,w0,w1],[w49,w2,w102,w6,w0,w1],[w93,w2,w12,w0,w1],[w2,w6,w12,w0,w1,w128],[w48,w2,w6,w12,w0,w1],[w2,w6,w12,w0,w1,w35],[w7,w2,w6,w12,w0,w1],[w2,w97,w6,w12,w0,w1],[w99,w2,w6,w12,w0,w1],[w2,w6,w43,w12,w0,w1],[w2,w6,w12,w0,w1,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 316 [2473916747719647720,9187944749462631554,2157862123143370228,2245627016376087088,9187947920482248689,3887211169816059381,11283426127842870306,2792881658153411039,884385234096890335,9808326206073551348,9724203165888815701,6163270616641752011,12992717742481088991,17894196079109154300,11534245496218943299,13989348669726259610,4910326889734695712,11704691896184961828,4548252373427388203,15491098222070317564,18216235718784909791,11847561249871241757,2902608003226419748,9419886936333623786,17889469364641097209,13008722463495325818,13021236608475743730,8873597155685189116,17632918756107625743,1115544648956547589,2159396522059535004,17591682411126045280,8885866706629500305,4907602288825136308,40801263736789883]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w105,w2,w6,w12,w0,w1],[w52,w2,w6,w12,w0,w1],[w48,w2,w3,w57,w0,w1],[w93,w14,w2,w3,w1],[w93,w2,w3,w0,w1,w128],[w93,w48,w2,w3,w0,w1],[w93,w2,w3,w11,w1],[w93,w2,w3,w0,w1,w35],[w93,w7,w2,w3,w0,w1],[w14,w48,w2,w3,w6,w1],[w2,w6,w129,w0,w1],[w48,w2,w3,w6,w11,w1],[w176,w2,w3,w6,w1],[w177,w2,w3,w6,w0,w1],[w2,w3,w6,w0,w134,w1],[w32,w20,w2,w3,w0,w1],[w490,w2,w3,w6,w0,w1],[w2,w3,w67,w0,w1,w35],[w2,w3,w6,w94,w11,w1],[w2,w3,w6,w0,w33,w35],[w32,w2,w3,w0,w11,w1],[w26,w2,w3,w6,w11,w1],[w7,w2,w3,w67,w0,w1],[w7,w2,w3,w6,w0,w33],[w170,w2,w3,w6,w11,w1],[w2,w3,w46,w6,w33,w1],[w2,w3,w67,w8,w1],[w2,w3,w97,w6,w0,w33],[w156,w3,w6,w0,w11,w1],[w2,w3,w6,w204,w11,w1],[w2,w3,w6,w0,w306,w1],[w99,w2,w3,w6,w0,w33],[w2,w3,w8,w11,w77,w1],[w58,w2,w3,w8,w11,w1],[w58,w2,w3,w11,w1],[w74,w2,w3,w6,w8,w1],[w2,w87,w6,w0,w1,w35],[w7,w2,w87,w6,w0,w1],[w2,w87,w97,w6,w0,w1],[w99,w2,w87,w6,w0,w1],[w14,w2,w3,w6,w23,w1],[w2,w3,w0,w23,w240,w1],[w308,w2,w3,w0,w23,w1],[w17,w14,w3,w6,w1,w35],[w17,w32,w2,w3,w0,w1],[w309,w2,w3,w6,w0,w1],[w17,w156,w3,w6,w0,w1],[w100,w40,w2,w3,w6,w1],[w2,w6,w172,w0,w1],[w2,w214,w3,w46,w6,w1],[w14,w32,w2,w3,w0,w1],[w170,w14,w2,w3,w6,w1],[w14,w2,w3,w6,w171,w1],[w41,w14,w3,w6,w1],[w58,w14,w2,w3,w1],[w7,w2,w6,w50,w0,w1],[w2,w46,w6,w50,w0,w1],[w2,w6,w346,w50,w0,w1],[w347,w2,w6,w50,w0,w1],[w18,w2,w6,w50,w0,w1],[w2,w6,w50,w8,w0,w1],[w32,w22,w2,w3,w0,w1],[w7,w32,w22,w2,w3,w0],[w78,w2,w3,w6,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 182 [8881578134413505602,8870758961556612123,4950665014395169660,11941870491404626811,13452168458306300031,18384221078084702707,13470301282044194785,1004508530176106315,2158721960612212608,17347653813280840979,502851553947123725,2159408331598352139,4594217973101567251,8942771706547861452,6875667260538740604,18002124615080599431,12056038756456643204,5425467607863915935,11320723932332932271,15546905583007580596,9669755528241672633,7750150559864868271,11975598865365903348,4945829756875549807,85]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w2,w3,w6,w310,w0,w1],[w22,w3,w6,w116,w0,w1],[w22,w3,w6,w0,w21,w1],[w58,w22,w2,w3,w0,w1],[w7,w78,w2,w3,w6,w0],[w106,w7,w32,w2,w3,w0],[w40,w2,w3,w54,w0,w1],[w2,w3,w54,w0,w39,w1],[w59,w2,w3,w54,w0,w1],[w26,w2,w3,w54,w0,w1],[w40,w32,w2,w3,w0,w1],[w32,w2,w3,w0,w39,w1],[w59,w32,w2,w3,w0,w1],[w32,w26,w2,w3,w0,w1],[w32,w2,w3,w8,w0,w1],[w36,w32,w2,w3,w0,w1],[w7,w3,w6,w0,w21,w1],[w7,w312,w2,w3,w0,w1],[w40,w2,w3,w6,w39,w1],[w7,w117,w3,w6,w0,w1],[w7,w2,w42,w6,w0,w1],[w7,w2,w3,w313,w0,w1],[w59,w26,w2,w3,w6,w1],[w7,w2,w6,w88,w0,w1],[w2,w6,w88,w0,w1],[w36,w26,w2,w3,w6,w1],[w2,w3,w6,w314,w0,w1],[w315,w2,w3,w6,w0,w1],[w7,w3,w6,w116,w0,w1],[w206,w7,w3,w6,w0,w1],[w491,w2,w3,w6,w0,w1],[w492,w2,w3,w6,w0,w1],[w7,w2,w3,w6,w0,w171],[w41,w7,w3,w6,w0,w1],[w58,w7,w2,w3,w0,w1],[w7,w126,w3,w6,w0,w1],[w7,w2,w102,w6,w0,w1],[w2,w3,w6,w317,w0,w1],[w2,w3,w6,w116,w8,w1],[w36,w2,w3,w6,w116,w1],[w2,w3,w6,w318,w0,w1],[w2,w493,w3,w6,w0,w1],[w2,w3,w46,w6,w21,w1],[w2,w117,w3,w46,w6,w1],[w2,w102,w46,w6,w1],[w2,w348,w3,w6,w8,w1],[w494,w2,w3,w6,w0,w1],[w2,w3,w6,w0,w319,w1],[w100,w2,w3,w6,w21,w1],[w2,w3,w6,w0,w320,w1],[w2,w3,w0,w21,w77,w1],[w58,w2,w3,w0,w21,w1],[w2,w119,w6,w8,w0,w1],[w41,w58,w2,w3,w0,w1],[w2,w119,w6,w0,w1],[w2,w6,w349,w0,w1],[w2,w68,w6,w101,w0,w1],[w244,w2,w68,w3,w0,w1],[w2,w6,w350,w0,w1],[w2,w6,w81,w0,w1],[w2,w73,w140,w5,w0,w1],[w4,w2,w73,w9,w5,w0],[w27,w4,w2,w73,w5,w0],[w34,w7,w13,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 185 [2282057995685703631,9217459616480686524,4603556172344059644,16115284856789522417,18085031419377614304,13690395288538148794,16083513086981420282,18419617699121308737,3403318470114619383,13127721281794294262,9212096063941136288,17478216105246111886,18017656159241023256,5377545043368850695,5773045637312281935,2159793639406125535,17798752818414172996,11579228787302068980,2332589693380767637,16114457744948493179,12687167847666858272,1979319112858410480,17417612760625146748,5425593032476531610,14682893637386977945,11073298011541277529,12938635199871470411,57139885465946948]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w34,w7,w4,w9,w5,w0],[w27,w34,w7,w4,w5,w0],[w34,w4,w2,w5,w65,w1],[w7,w45,w3,w5,w0,w1],[w10,w2,w45,w5,w0,w1],[w2,w45,w3,w9,w0,w1],[w18,w2,w45,w3,w0,w1],[w2,w12,w5,w57,w0,w1],[w7,w4,w12,w5,w0,w1],[w4,w2,w43,w5,w0,w1],[w52,w4,w2,w5,w0,w1],[w4,w2,w12,w9,w0,w1],[w18,w4,w2,w12,w0,w1],[w48,w4,w2,w3,w9,w0],[w4,w3,w5,w0,w134,w1],[w4,w2,w495,w3,w0,w1],[w7,w83,w3,w5,w0,w1],[w10,w83,w2,w5,w0,w1],[w83,w2,w3,w9,w0,w1],[w18,w83,w2,w3,w0,w1],[w107,w4,w5,w0,w11,w1],[w4,w3,w9,w0,w11,w35],[w4,w3,w5,w94,w11,w1],[w13,w3,w5,w0,w11,w1],[w4,w15,w5,w0,w11,w1],[w63,w7,w4,w5,w0,w1],[w7,w4,w3,w5,w0,w33],[w149,w4,w2,w5,w0,w1],[w63,w4,w2,w28,w5,w1],[w63,w4,w2,w5,w8,w1],[w60,w4,w2,w3,w5,w1],[w60,w4,w2,w3,w1],[w115,w4,w2,w3,w11,w1],[w496,w4,w2,w3,w0,w1],[w4,w2,w3,w9,w8,w11],[w4,w2,w3,w9,w0,w33],[w66,w4,w2,w3,w11,w1],[w10,w4,w28,w5,w11,w1],[w10,w4,w9,w5,w0,w11],[w27,w10,w4,w5,w0,w11],[w10,w4,w5,w8,w11,w1],[w10,w4,w5,w0,w33,w1],[w4,w6,w28,w5,w11,w1],[w3,w28,w5,w84,w11,w1],[w157,w3,w28,w5,w11,w1],[w4,w3,w28,w169,w11,w1],[w199,w4,w3,w28,w11,w1],[w4,w28,w12,w5,w11,w1],[w60,w4,w3,w28,w5,w1],[w60,w4,w3,w5,w1],[w4,w3,w135,w5,w11,w1],[w115,w4,w3,w5,w11,w1],[w4,w3,w9,w0,w11,w53],[w4,w3,w9,w5,w8,w11],[w4,w3,w9,w5,w0,w33],[w4,w3,w5,w133,w11,w1],[w96,w3,w5,w0,w11,w1],[w4,w3,w5,w65,w11,w1],[w4,w3,w5,w0,w307,w1],[w27,w4,w3,w5,w8,w11],[w27,w4,w3,w5,w0,w33],[w37,w3,w5,w0,w11,w1],[w4,w3,w70,w5,w11,w1],[w4,w6,w5,w8,w11,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 108 [3155654120578003638,13351777748298450608,4598731637041876146,8007155138452255422,16076462068128366353,7467242742563417921,716564630575248703,17605098417652126175,16079291011947032841,1680369653248685137,17442760326614087103,11897943758382124811,5704788841801052751,16425031440254553907,7914999595]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w3,w5,w8,w29,w11,w1],[w79,w3,w5,w8,w11,w1],[w4,w5,w8,w11,w31,w1],[w66,w4,w3,w5,w11,w1],[w74,w4,w3,w5,w8,w1],[w4,w6,w5,w0,w33,w1],[w149,w4,w5,w0,w33,w1],[w14,w4,w3,w5,w23,w1],[w4,w2,w5,w0,w89,w1],[w10,w4,w2,w5,w0,w23],[w24,w4,w2,w3,w23,w1],[w4,w2,w3,w9,w0,w23],[w17,w10,w14,w4,w5,w1],[w17,w107,w4,w5,w0,w1],[w17,w24,w4,w3,w1,w35],[w17,w4,w3,w9,w0,w35],[w17,w13,w3,w5,w0,w1],[w17,w4,w15,w5,w0,w1],[w205,w4,w2,w3,w0,w1],[w4,w6,w5,w0,w23,w1],[w3,w5,w0,w23,w75,w1],[w159,w3,w5,w0,w23,w1],[w4,w3,w5,w0,w23,w178],[w179,w4,w3,w5,w0,w23],[w4,w5,w23,w25,w1],[w4,w5,w0,w23,w89,w1],[w10,w4,w5,w0,w23,w1],[w10,w4,w5,w0,w23],[w24,w4,w3,w5,w23,w1],[w4,w3,w9,w5,w0,w23],[w27,w4,w3,w5,w0,w23],[w17,w4,w9,w5,w25,w1],[w17,w4,w5,w25,w1,w53],[w27,w17,w4,w5,w25,w1],[w17,w18,w4,w5,w25,w1],[w17,w24,w10,w4,w5,w1],[w17,w10,w4,w9,w5,w0],[w27,w17,w10,w4,w5,w0],[w24,w60,w4,w3,w5,w1],[w17,w24,w4,w6,w5,w1],[w17,w24,w4,w3,w1,w53],[w27,w17,w24,w4,w3,w1],[w17,w124,w4,w3,w5,w1],[w17,w4,w3,w9,w0,w53],[w4,w3,w5,w0,w241,w1],[w17,w96,w3,w5,w0,w1],[w17,w4,w3,w5,w65,w1],[w205,w4,w3,w5,w0,w1],[w17,w37,w3,w5,w0,w1],[w4,w2,w103,w5,w0,w1],[w40,w4,w2,w3,w9,w0],[w14,w4,w2,w3,w9,w8],[w66,w14,w4,w2,w3,w1],[w13,w22,w3,w5,w0,w1],[w4,w22,w15,w5,w0,w1],[w10,w7,w4,w22,w5,w0],[w7,w13,w22,w3,w5,w0],[w7,w4,w22,w15,w5,w0],[w22,w3,w5,w84,w0,w1],[w4,w311,w3,w5,w0,w1],[w37,w22,w3,w5,w0,w1],[w22,w3,w5,w0,w29,w1],[w4,w22,w5,w0,w31,w1],[w4,w22,w3,w0,w62,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 164 [2157909752869155439,18022369828240502725,13199933917967340829,6866701050521911298,8932531482035710729,13811345308368238671,14318826911260460729,18068175606263872507,1154811223728185765,14285182445706346641,287033437472100575,1900318867295546352,5258623126538469372,6901236403083669773,1603013168500562938,17435155927795720671,4823843320173281126,17622434646195134943,8055800991412510569,12879942454299160344,12688718201768141300,5095459452450332918,6201293252125440159,11923819]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w66,w4,w22,w3,w0,w1],[w107,w4,w2,w9,w5,w0],[w497,w4,w2,w3,w0,w1],[w4,w2,w3,w86,w0,w35],[w351,w4,w2,w3,w9,w0],[w4,w2,w3,w9,w94,w0],[w4,w2,w5,w0,w207,w1],[w13,w2,w15,w5,w0,w1],[w7,w13,w2,w3,w9,w0],[w10,w13,w2,w5,w0,w1],[w13,w2,w3,w28,w0,w1],[w24,w13,w2,w3,w0,w1],[w13,w2,w3,w9,w5,w0],[w13,w2,w3,w9,w0,w1],[w13,w2,w3,w9,w0],[w27,w13,w2,w3,w5,w0],[w71,w2,w15,w5,w0,w1],[w7,w4,w2,w15,w9,w0],[w2,w15,w54,w5,w0,w1],[w215,w2,w15,w5,w0,w1],[w4,w2,w15,w28,w0,w1],[w24,w4,w2,w15,w0,w1],[w4,w2,w15,w9,w5,w0],[w4,w2,w15,w9,w0,w1],[w27,w4,w2,w15,w5,w0],[w4,w2,w88,w5,w0,w1],[w4,w26,w2,w3,w9,w0],[w7,w4,w2,w3,w86,w0],[w7,w71,w2,w3,w9,w0],[w7,w13,w15,w5,w0,w1],[w13,w3,w5,w0,w39,w1],[w59,w13,w3,w5,w0,w1],[w7,w13,w5,w0,w25,w1],[w10,w7,w13,w5,w0,w1],[w7,w13,w3,w9,w5,w0],[w27,w7,w13,w3,w5,w0],[w7,w71,w15,w5,w0,w1],[w4,w15,w5,w0,w39,w1],[w59,w4,w15,w5,w0,w1],[w7,w15,w54,w5,w0,w1],[w215,w7,w15,w5,w0,w1],[w7,w4,w15,w9,w5,w0],[w27,w7,w4,w15,w5,w0],[w7,w120,w3,w5,w0,w1],[w7,w4,w103,w5,w0,w1],[w7,w4,w3,w0,w62,w1],[w40,w4,w3,w5,w39,w1],[w7,w216,w3,w5,w0,w1],[w7,w4,w42,w5,w0,w1],[w7,w4,w3,w95,w0,w1],[w7,w4,w88,w5,w0,w1],[w7,w4,w26,w5,w25,w1],[w7,w71,w5,w0,w25,w1],[w7,w4,w136,w5,w0,w1],[w7,w4,w28,w5,w25,w1],[w7,w4,w9,w5,w0,w25],[w27,w7,w4,w5,w0,w25],[w7,w4,w5,w8,w25,w1],[w7,w4,w5,w0,w64,w1],[w10,w7,w4,w9,w5,w0],[w10,w7,w4,w5,w8,w0],[w4,w3,w5,w0,w242,w1],[w7,w3,w5,w84,w0,w1],[w7,w180,w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 104 [14262948149186227308,8205289487372061483,6986988943786197683,4805551585242106732,18428462179389765707,13528373455760411507,13056487340447044594,13262841384012872620,18208823720927866815,3220835898484181848,2160533602846219441,12759127782092562295,3136508643573635212,13315019]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w7,w4,w3,w5,w0,w47],[w7,w4,w3,w5,w86,w0],[w7,w71,w3,w9,w5,w0],[w7,w4,w6,w9,w5,w0],[w111,w7,w4,w9,w5,w0],[w7,w316,w4,w3,w5,w0],[w7,w3,w5,w0,w29,w1],[w7,w4,w5,w0,w31,w1],[w66,w7,w4,w3,w0,w1],[w7,w4,w3,w85,w0,w1],[w2,w28,w5,w84,w25,w1],[w157,w2,w28,w5,w25,w1],[w328,w4,w2,w28,w5,w1],[w4,w2,w135,w5,w25,w1],[w115,w4,w2,w5,w25,w1],[w4,w2,w9,w0,w25,w53],[w4,w2,w9,w5,w8,w25],[w4,w2,w9,w5,w0,w64],[w4,w2,w5,w133,w25,w1],[w96,w2,w5,w0,w25,w1],[w4,w2,w5,w65,w25,w1],[w4,w2,w5,w0,w326,w1],[w27,w4,w2,w5,w8,w25],[w27,w4,w2,w5,w0,w64],[w37,w2,w5,w0,w25,w1],[w4,w2,w70,w5,w25,w1],[w2,w5,w8,w29,w25,w1],[w79,w2,w5,w8,w25,w1],[w4,w5,w8,w21,w25,w1],[w66,w4,w2,w5,w25,w1],[w2,w5,w0,w64,w127,w1],[w253,w2,w5,w0,w64,w1],[w4,w2,w5,w0,w64,w178],[w179,w4,w2,w5,w0,w64],[w82,w4,w5,w0,w64,w1],[w498,w4,w2,w5,w0,w1],[w10,w37,w2,w5,w0,w1],[w10,w181,w2,w5,w0,w1],[w10,w4,w137,w5,w0,w1],[w10,w4,w254,w5,w0,w1],[w10,w4,w2,w0,w62,w1],[w10,w4,w2,w119,w0,w1],[w10,w4,w255,w5,w0,w1],[w10,w4,w256,w5,w0,w1],[w10,w4,w2,w95,w0,w1],[w10,w4,w2,w81,w0,w1],[w10,w2,w5,w84,w0,w1],[w27,w10,w4,w2,w28,w0],[w10,w180,w2,w5,w0,w1],[w10,w4,w2,w5,w0,w47],[w10,w4,w2,w5,w86,w0],[w27,w24,w10,w4,w2,w0],[w10,w2,w5,w0,w29,w1],[w10,w4,w5,w0,w21,w1],[w41,w10,w4,w5,w0,w1],[w66,w10,w4,w2,w0,w1],[w10,w4,w2,w85,w0,w1],[w2,w12,w5,w84,w0,w1],[w2,w3,w28,w84,w44,w1],[w2,w3,w9,w84,w0,w1],[w18,w2,w3,w84,w0,w1],[w4,w2,w3,w135,w44,w1],[w115,w4,w2,w3,w44,w1],[w115,w4,w2,w3,w9,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 69 [7536525430973470706,6925969646811349471,1905550026210002864,13600608558557466385,2160709532470681078,16121504299620176311,17594362833128198928,6583074211758162701,6873019790724018662,8205306783759987858,1214]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w27,w115,w4,w2,w3,w0],[w125,w4,w2,w3,w5,w1],[w157,w2,w3,w28,w44,w1],[w125,w4,w2,w3,w28,w1],[w125,w4,w2,w3,w1],[w321,w4,w2,w3,w0,w1],[w96,w2,w3,w28,w0,w1],[w37,w2,w3,w28,w0,w1],[w4,w2,w3,w0,w499,w1],[w180,w2,w3,w9,w0,w1],[w18,w180,w2,w3,w0,w1],[w203,w4,w2,w3,w0,w1],[w4,w2,w3,w9,w8,w44],[w4,w2,w3,w9,w0,w47],[w4,w2,w3,w133,w44,w1],[w4,w2,w3,w0,w47,w53],[w96,w2,w3,w0,w44,w1],[w4,w2,w3,w65,w44,w1],[w4,w2,w3,w0,w329,w1],[w27,w4,w2,w3,w8,w44],[w27,w4,w2,w3,w0,w47],[w37,w2,w3,w0,w44,w1],[w4,w2,w3,w70,w44,w1],[w18,w4,w2,w3,w0,w47],[w66,w4,w2,w3,w44,w1],[w4,w2,w6,w5,w0,w47],[w4,w2,w3,w169,w0,w47],[w199,w4,w2,w3,w0,w47],[w82,w4,w3,w5,w0,w47],[w149,w4,w2,w5,w0,w47],[w4,w2,w3,w0,w47,w62],[w90,w4,w2,w3,w0,w47],[w2,w3,w8,w29,w44,w1],[w500,w4,w2,w3,w8,w1],[w24,w4,w2,w3,w148,w1],[w4,w2,w3,w9,w0,w148],[w27,w4,w2,w3,w0,w148],[w24,w125,w4,w2,w3,w1],[w61,w124,w4,w2,w3,w1],[w61,w96,w2,w3,w0,w1],[w61,w4,w2,w3,w65,w1],[w61,w37,w2,w3,w0,w1],[w2,w3,w0,w148,w501,w1],[w90,w4,w2,w3,w9,w0],[w27,w90,w4,w2,w3,w0],[w4,w2,w3,w86,w0,w53],[w18,w4,w2,w3,w86,w0],[w24,w4,w2,w3,w9,w8],[w24,w96,w2,w3,w0,w1],[w27,w24,w4,w2,w3,w8],[w24,w37,w2,w3,w0,w1],[w41,w24,w4,w3,w5,w1],[w66,w24,w4,w2,w3,w1],[w24,w4,w2,w3,w85,w1],[w37,w2,w3,w9,w5,w0],[w145,w4,w2,w3,w5,w0],[w145,w4,w2,w3,w9,w0],[w145,w4,w2,w3,w0],[w4,w2,w3,w9,w133,w0],[w37,w2,w3,w9,w0,w1],[w18,w37,w2,w3,w9,w0],[w37,w2,w3,w9,w0],[w18,w182,w2,w3,w9,w0],[w18,w4,w2,w15,w9,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 132 [10364786012218007027,17447369226323882278,12878518908171389717,2157927247717380278,13070897602721263400,7242315259170004464,6349503007494114123,2159214591901302741,933853166658329416,2158995590371246559,10961182304125665160,4298718767415685415,17705703388170506447,13267031402005653277,11609705604412569119,17633633063441039839,16094499416829810717,8205373742585347457,2158832546629463870,17782614584283065346,7809513061514978589,75]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w4,w2,w3,w70,w9,w0],[w2,w3,w9,w5,w0,w29],[w4,w3,w9,w5,w0,w21],[w4,w2,w9,w5,w0,w31],[w4,w2,w3,w9,w0,w62],[w4,w68,w3,w9,w5,w0],[w4,w2,w217,w9,w5,w0],[w4,w2,w3,w9,w101,w0],[w2,w3,w9,w502,w0,w1],[w41,w4,w3,w9,w0,w1],[w4,w2,w129,w9,w0,w1],[w4,w2,w3,w135,w257,w1],[w503,w2,w3,w9,w0,w1],[w4,w2,w3,w9,w8,w257],[w352,w124,w4,w2,w3,w1],[w124,w4,w2,w3,w9,w8],[w2,w3,w9,w0,w29,w1],[w4,w3,w9,w0,w21,w1],[w4,w2,w9,w0,w31,w1],[w2,w3,w9,w8,w0,w29],[w2,w3,w9,w0,w29],[w79,w2,w3,w9,w8,w0],[w4,w2,w3,w9,w0,w21],[w4,w3,w9,w8,w0,w21],[w4,w3,w9,w0,w21],[w41,w4,w3,w9,w8,w0],[w4,w2,w9,w8,w0,w31],[w4,w2,w9,w0,w31],[w4,w2,w68,w3,w9,w0],[w4,w2,w3,w9,w504,w0],[w4,w3,w5,w65,w322,w1],[w41,w4,w3,w5,w65,w1],[w4,w2,w5,w65,w505,w1],[w66,w4,w2,w3,w65,w1],[w27,w37,w2,w3,w5,w0],[w18,w145,w4,w2,w3,w0],[w27,w18,w37,w2,w3,w0],[w27,w18,w4,w2,w15,w0],[w27,w4,w2,w3,w70,w0],[w27,w2,w3,w5,w0,w29],[w27,w4,w3,w5,w0,w21],[w27,w4,w2,w5,w0,w31],[w27,w4,w2,w3,w0,w62],[w37,w2,w15,w5,w0,w1],[w182,w2,w15,w5,w0,w1],[w18,w37,w2,w15,w0,w1],[w90,w37,w2,w3,w0,w1],[w37,w2,w3,w0,w258,w1],[w259,w37,w2,w3,w0,w1],[w37,w2,w3,w70,w0,w1],[w18,w182,w2,w15,w0,w1],[w90,w4,w2,w15,w0,w1],[w4,w2,w15,w70,w0,w1],[w18,w2,w15,w54,w0,w1],[w18,w215,w2,w15,w0,w1],[w18,w247,w2,w3,w0,w1],[w18,w4,w137,w3,w0,w1],[w18,w4,w2,w103,w0,w1],[w90,w4,w2,w3,w258,w1],[w18,w506,w2,w3,w0,w1],[w18,w4,w255,w3,w0,w1],[w18,w4,w2,w42,w0,w1],[w259,w4,w2,w3,w70,w1],[w18,w2,w3,w0,w29,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 104 [17447472086663427436,16084162166964340765,17406939265014280337,7798933778962786589,10511151901577758223,16081494241215116213,11599462704533600145,17551055140284436959,10511306001398847773,6861426912515399163,10347997595607175957,8988857749928195783,9358263470390971179,8410052152849723837,14173026762766726975,2158947481442710710,16797854087651199993,17339385274898533179,1901814485088541]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_11 : List (List Nat) := [[w18,w4,w3,w0,w21,w1],[w41,w18,w4,w3,w0,w1],[w18,w4,w2,w0,w31,w1],[w3,w5,w0,w29,w21,w1],[w41,w3,w5,w0,w29,w1],[w2,w5,w0,w29,w31,w1],[w2,w3,w0,w29,w62,w1],[w66,w2,w3,w0,w29,w1],[w112,w4,w2,w5,w0,w1],[w79,w3,w5,w0,w21,w1],[w4,w5,w0,w21,w31,w1],[w4,w6,w5,w0,w21,w1],[w112,w4,w5,w0,w21,w1],[w41,w4,w5,w0,w31,w1],[w79,w2,w5,w0,w31,w1],[w2,w5,w0,w31,w77,w1],[w208,w2,w5,w0,w31,w1],[w4,w260,w5,w0,w31,w1],[w72,w4,w5,w0,w31,w1],[w79,w2,w3,w0,w62,w1],[w72,w4,w3,w0,w62,w1],[w112,w4,w2,w0,w62,w1],[w79,w66,w2,w3,w0,w1],[w139,w4,w2,w5,w0,w1],[w183,w68,w3,w5,w0,w1],[w139,w4,w68,w5,w0,w1],[w507,w2,w3,w101,w0,w1],[w139,w4,w2,w101,w0,w1],[w4,w2,w6,w95,w0,w1],[w4,w2,w6,w85,w0,w1],[w2,w3,w85,w508,w0,w1],[w509,w2,w3,w85,w0,w1],[w2,w3,w8,w261,w29,w1],[w510,w4,w2,w3,w8,w1],[w2,w3,w0,w353,w511,w1],[w2,w3,w354,w140,w0,w1],[w355,w2,w3,w140,w0,w1],[w2,w3,w73,w512,w140,w1],[w513,w2,w3,w73,w140,w1],[w2,w3,w73,w514,w0,w1],[w4,w3,w73,w0,w21,w1],[w2,w3,w73,w0,w29,w1],[w34,w3,w8,w29,w11,w1],[w79,w34,w3,w8,w11,w1],[w74,w34,w4,w3,w8,w1],[w34,w3,w0,w23,w75,w1],[w7,w515,w4,w3,w0,w1],[w34,w7,w120,w3,w0,w1],[w7,w4,w3,w0,w184,w1],[w34,w7,w3,w0,w29,w1],[w2,w3,w0,w184,w29,w1],[w79,w2,w3,w0,w184,w1],[w34,w3,w0,w29,w21,w1],[w79,w34,w3,w0,w21,w1],[w4,w3,w516,w0,w21,w1],[w517,w356,w2,w3,w0,w1],[w34,w183,w68,w3,w0,w1],[w2,w45,w12,w0,w1,w69],[w10,w2,w45,w12,w0,w1],[w2,w45,w3,w43,w0,w1],[w52,w2,w45,w3,w0,w1],[w2,w45,w43,w12,w0,w1],[w2,w45,w12,w0,w1,w121],[w105,w2,w45,w12,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 108 [1809870098636251385,4115712992408202171,17517346637462453035,246467819052744476,16093927673622598111,16088031842945577633,12943872176023555217,13020668802616308915,5461559493803101020,8893249792203075915,5428321110187531083,3765207959503745972,12719278513107697739,12614]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_12 : List (List Nat) := [[w52,w2,w45,w12,w0,w1],[w2,w45,w3,w141,w0,w1],[w138,w2,w45,w3,w0,w1],[w2,w218,w45,w3,w0,w1],[w2,w45,w3,w15,w0,w1],[w2,w130,w45,w3,w0,w1],[w17,w12,w57,w0,w1],[w17,w4,w43,w12,w0,w1],[w17,w4,w12,w0,w1,w121],[w105,w17,w4,w12,w0,w1],[w17,w52,w4,w12,w0,w1],[w357,w4,w2,w12,w0,w1],[w4,w2,w3,w43,w0,w128],[w4,w2,w141,w12,w0,w1],[w52,w4,w2,w12,w0,w1],[w48,w4,w2,w3,w43,w0],[w138,w4,w2,w12,w0,w1],[w4,w2,w218,w12,w0,w1],[w10,w131,w2,w12,w0,w1],[w131,w2,w3,w43,w0,w1],[w4,w2,w43,w12,w0,w1],[w52,w131,w2,w3,w0,w1],[w2,w12,w57,w0,w1,w128],[w48,w2,w12,w57,w0,w1],[w4,w2,w43,w12,w0,w128],[w48,w4,w2,w43,w12,w0],[w105,w48,w4,w2,w12,w0],[w131,w2,w43,w12,w0,w1],[w52,w131,w2,w12,w0,w1],[w2,w12,w57,w0,w1,w69],[w10,w2,w12,w57,w0,w1],[w2,w3,w43,w57,w0,w1],[w52,w2,w3,w57,w0,w1],[w107,w4,w2,w12,w0,w1],[w358,w4,w2,w3,w0,w1],[w13,w2,w3,w12,w0,w1],[w4,w2,w15,w12,w0,w1],[w4,w2,w3,w0,w359,w1],[w91,w4,w2,w12,w0,w1],[w4,w2,w43,w12,w0,w69],[w4,w2,w130,w12,w0,w1],[w185,w10,w2,w12,w0,w1],[w10,w4,w2,w43,w12,w0],[w105,w10,w4,w2,w12,w0],[w51,w2,w43,w12,w0,w1],[w2,w3,w12,w173,w0,w1],[w185,w2,w3,w43,w0,w1],[w4,w2,w3,w43,w0,w121],[w52,w4,w2,w3,w43,w0],[w2,w3,w43,w173,w0,w1],[w360,w2,w3,w43,w0,w1],[w4,w2,w3,w43,w0,w178],[w179,w4,w2,w3,w43,w0],[w4,w2,w43,w129,w0,w1],[w248,w2,w3,w12,w0,w1],[w105,w52,w4,w2,w3,w0],[w52,w51,w2,w12,w0,w1],[w185,w52,w2,w3,w0,w1],[w52,w4,w2,w141,w0,w1],[w12,w57,w0,w11,w1],[w2,w12,w57,w0,w1,w35],[w7,w2,w12,w57,w0,w1],[w2,w43,w12,w57,w0,w1],[w2,w12,w57,w0,w1,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 89 [12805902259701680896,12904056504258081094,19897086071378148,7646538998338176691,5094891368630426379,5407490852037546069,12973546075766715483,17568343183157802164,12990553635048460176,9963445034486]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_13 : List (List Nat) := [[w105,w2,w12,w57,w0,w1],[w52,w2,w12,w57,w0,w1],[w2,w12,w518,w57,w0,w1],[w519,w2,w12,w57,w0,w1],[w4,w43,w12,w0,w11,w1],[w4,w12,w0,w11,w1,w121],[w105,w4,w12,w0,w11,w1],[w52,w4,w12,w0,w11,w1],[w358,w4,w2,w12,w0,w1],[w7,w13,w2,w12,w0,w1],[w13,w2,w12,w0,w1],[w4,w2,w12,w0,w359,w1],[w2,w43,w12,w173,w0,w1],[w2,w12,w173,w0,w1],[w360,w2,w43,w12,w0,w1],[w185,w2,w43,w12,w0,w1],[w4,w2,w43,w12,w0,w178],[w179,w4,w2,w43,w12,w0],[w52,w4,w2,w43,w12,w0],[w4,w2,w43,w12,w0,w121],[w248,w2,w12,w0,w1],[w105,w52,w4,w2,w12,w0],[w185,w52,w2,w12,w0,w1],[w14,w138,w4,w2,w3,w1],[w2,w3,w129,w361,w0,w1],[w10,w4,w2,w129,w0,w1],[w2,w129,w361,w0,w1],[w52,w4,w2,w129,w0,w1],[w131,w2,w3,w141,w0,w1],[w48,w13,w2,w3,w0,w1],[w10,w4,w2,w141,w0,w1],[w63,w48,w4,w2,w3,w1],[w48,w4,w2,w80,w3,w1],[w176,w4,w2,w3,w1,w69],[w10,w176,w4,w2,w3,w1],[w63,w4,w20,w2,w1,w69],[w138,w4,w2,w3,w11,w1],[w4,w2,w3,w520,w0,w1],[w19,w177,w4,w2,w3,w1],[w13,w2,w3,w0,w134,w1],[w55,w20,w2,w3,w0,w1],[w19,w13,w20,w2,w3,w1],[w2,w3,w0,w134,w521,w1],[w19,w4,w2,w3,w134,w1],[w522,w4,w2,w3,w0,w1],[w19,w4,w20,w2,w15,w1],[w52,w138,w4,w2,w0,w1],[w131,w2,w218,w3,w0,w1],[w219,w2,w3,w8,w11,w1],[w74,w83,w2,w3,w8,w1],[w7,w2,w3,w362,w0,w1],[w83,w2,w3,w15,w0,w1],[w83,w2,w130,w3,w0,w1],[w2,w3,w23,w75,w11,w1],[w63,w4,w2,w3,w94,w1],[w13,w26,w2,w3,w11,w1],[w7,w13,w2,w3,w0,w33],[w55,w2,w3,w0,w11,w1],[w63,w13,w2,w3,w0,w1],[w13,w2,w3,w8,w11,w1],[w13,w2,w3,w0,w33,w1],[w63,w4,w2,w15,w0,w1],[w7,w4,w26,w2,w3,w33],[w63,w4,w26,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 78 [2157707708694743103,11664062539924108474,4930117499218783053,17776911400826776363,16088258775366281757,10446398377581526177,17343889153703851188,11664212170157787933,6127574662494991030,12805267619208058171,125003709460912]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_14 : List (List Nat) := [[w4,w26,w2,w3,w33,w1],[w7,w71,w2,w3,w0,w33],[w51,w7,w2,w3,w0,w33],[w7,w4,w3,w0,w33,w21],[w149,w4,w2,w0,w220,w1],[w63,w91,w4,w2,w0,w1],[w523,w4,w2,w3,w8,w1],[w63,w2,w3,w8,w29,w1],[w79,w63,w2,w3,w8,w1],[w63,w4,w2,w8,w31,w1],[w10,w4,w2,w0,w220,w1],[w2,w3,w0,w29,w33,w1],[w219,w74,w2,w3,w0,w1],[w74,w2,w3,w29,w11,w1],[w74,w4,w2,w3,w21,w1],[w74,w4,w2,w3,w31,w1],[w219,w74,w2,w3,w8,w1],[w4,w2,w3,w323,w8,w1],[w219,w74,w2,w3,w11,w1],[w74,w4,w2,w3,w33,w1],[w120,w2,w3,w0,w33,w1],[w107,w4,w2,w87,w0,w1],[w13,w2,w3,w87,w0,w1],[w4,w2,w87,w15,w0,w1],[w142,w363,w2,w3,w0,w1],[w142,w524,w2,w3,w0,w1],[w142,w4,w2,w0,w89,w1],[w14,w2,w3,w23,w75,w1],[w2,w3,w23,w75,w25,w1],[w19,w2,w3,w23,w75,w1],[w2,w3,w0,w75,w89,w1],[w142,w2,w3,w0,w75,w1],[w332,w2,w3,w0,w23,w1],[w2,w3,w0,w23,w75,w69],[w10,w2,w3,w0,w23,w75],[w2,w3,w364,w23,w75,w1],[w262,w2,w3,w23,w75,w1],[w14,w4,w2,w3,w23,w69],[w10,w14,w4,w2,w3,w23],[w13,w2,w3,w0,w23,w1],[w159,w19,w2,w3,w23,w1],[w19,w4,w2,w3,w23,w178],[w19,w179,w4,w2,w3,w23],[w19,w4,w2,w23,w89,w1],[w159,w2,w3,w0,w89,w1],[w10,w4,w2,w0,w23,w89],[w2,w3,w0,w89,w240,w1],[w525,w2,w3,w0,w89,w1],[w10,w4,w2,w0,w89,w1],[w363,w2,w3,w0,w23,w1],[w159,w142,w2,w3,w0,w1],[w159,w10,w2,w3,w0,w23],[w2,w3,w0,w23,w29,w1],[w17,w107,w14,w4,w3,w1],[w14,w4,w2,w3,w263,w1],[w17,w14,w4,w130,w3,w1],[w177,w13,w2,w3,w0,w1],[w17,w55,w2,w3,w0,w1],[w17,w19,w13,w2,w3,w1],[w17,w19,w4,w2,w15,w1],[w2,w3,w0,w263,w526,w1],[w2,w3,w264,w527,w0,w1],[w528,w2,w3,w264,w0,w1],[w2,w3,w103,w529,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_14 : LevelN true s15_T 5 s15_d_5_14 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 70 [5887740407280951115,2157702626295905404,1953266064896013765,17603175986523499339,5545255660632199035,5407580651543852075,5425980690840805162,4806660992416330207,1948734049341192639,75]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_15 : List (List Nat) := [[w10,w4,w2,w103,w0,w1],[w4,w2,w6,w172,w0,w1],[w10,w4,w2,w172,w0,w1],[w14,w13,w26,w2,w3,w1],[w55,w14,w2,w3,w0,w1],[w14,w13,w2,w3,w8,w1],[w41,w10,w14,w4,w3,w1],[w41,w14,w4,w246,w3,w1],[w13,w2,w3,w50,w0,w1],[w4,w2,w15,w50,w0,w1],[w2,w3,w50,w530,w0,w1],[w37,w2,w3,w50,w0,w1],[w2,w3,w50,w0,w29,w1],[w4,w3,w50,w0,w21,w1],[w4,w2,w50,w0,w31,w1],[w2,w3,w8,w29,w265,w1],[w55,w22,w2,w3,w0,w1],[w55,w7,w22,w2,w3,w0],[w78,w365,w2,w3,w0],[w78,w4,w2,w3,w531,w0],[w532,w78,w4,w2,w3,w0],[w4,w22,w137,w3,w0,w1],[w4,w22,w3,w266,w0,w1],[w22,w3,w0,w29,w21,w1],[w209,w22,w2,w3,w0,w1],[w533,w4,w3,w0,w21,w1],[w112,w4,w22,w3,w0,w1],[w4,w22,w246,w3,w0,w21],[w2,w3,w0,w366,w534,w1],[w4,w2,w267,w3,w0,w35],[w2,w3,w0,w207,w535,w1],[w7,w78,w13,w2,w3,w0],[w78,w13,w2,w3,w0],[w78,w4,w2,w3,w15,w0],[w18,w78,w4,w2,w3,w0],[w7,w78,w365,w2,w3,w0],[w106,w55,w7,w2,w3,w0],[w351,w7,w4,w2,w3,w0],[w18,w13,w2,w15,w0,w1],[w55,w7,w2,w15,w0,w1],[w55,w13,w2,w15,w0,w1],[w55,w2,w15,w0,w1],[w19,w13,w2,w15,w0,w1],[w10,w13,w2,w15,w0,w1],[w13,w2,w3,w150,w0,w1],[w186,w13,w2,w3,w0,w1],[w90,w13,w2,w3,w0,w1],[w13,w2,w3,w70,w0,w1],[w18,w13,w2,w3,w9,w0],[w7,w13,w3,w0,w21,w1],[w40,w13,w2,w3,w39,w1],[w40,w13,w26,w2,w3,w1],[w40,w333,w2,w3,w0,w1],[w40,w13,w3,w0,w21,w1],[w13,w2,w3,w0,w21,w1],[w13,w2,w3,w103,w0,w1],[w55,w40,w2,w3,w0,w1],[w55,w2,w3,w0,w39,w1],[w268,w13,w2,w3,w39,w1],[w19,w13,w2,w3,w39,w1],[w269,w13,w2,w3,w0,w1],[w13,w2,w3,w8,w39,w1],[w7,w13,w117,w3,w0,w1],[w7,w13,w2,w42,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_15 : LevelN true s15_T 5 s15_d_5_15 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 90 [5094437940347604555,14318850542932814955,816819520584787958,13068121335794062863,6146036128466734933,17678235316288091573,12875993710958304029,12817037490678116832,17848292242927385590,17345809536338594589,12817028121379969821,2160518064959107769,171]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_16 : List (List Nat) := [[w59,w13,w26,w2,w3,w1],[w13,w2,w3,w42,w0,w1],[w13,w2,w42,w0,w1],[w59,w55,w2,w3,w0,w1],[w55,w26,w2,w3,w0,w1],[w268,w13,w26,w2,w3,w1],[w262,w13,w26,w2,w3,w1],[w13,w2,w3,w88,w0,w1],[w13,w26,w2,w3,w25,w1],[w19,w13,w26,w2,w3,w1],[w13,w26,w2,w3,w8,w1],[w36,w13,w26,w2,w3,w1],[w7,w13,w3,w0,w536,w1],[w7,w13,w2,w3,w0,w537],[w82,w13,w2,w3,w0,w1],[w13,w136,w2,w3,w0,w1],[w270,w13,w2,w3,w0,w1],[w187,w13,w2,w3,w0,w1],[w41,w7,w13,w3,w0,w1],[w7,w13,w126,w3,w0,w1],[w55,w2,w3,w8,w0,w1],[w36,w55,w2,w3,w0,w1],[w13,w2,w3,w8,w25,w1],[w13,w2,w3,w0,w64,w1],[w13,w2,w80,w3,w0,w1],[w108,w13,w2,w3,w0,w1],[w13,w2,w3,w188,w0,w1],[w19,w13,w2,w3,w8,w1],[w36,w19,w13,w2,w3,w1],[w13,w2,w3,w0,w31,w1],[w13,w2,w3,w102,w0,w1],[w18,w71,w2,w15,w0,w1],[w120,w2,w3,w15,w0,w1],[w4,w3,w15,w0,w21,w1],[w19,w4,w2,w15,w39,w1],[w269,w4,w2,w15,w0,w1],[w4,w2,w3,w150,w39,w1],[w216,w2,w3,w15,w0,w1],[w4,w2,w42,w15,w0,w1],[w4,w2,w15,w88,w0,w1],[w19,w4,w26,w2,w15,w1],[w187,w4,w2,w15,w0,w1],[w19,w71,w2,w15,w0,w1],[w55,w2,w15,w54,w0,w1],[w19,w2,w15,w54,w0,w1],[w10,w2,w15,w54,w0,w1],[w2,w3,w150,w54,w0,w1],[w2,w3,w54,w0,w271,w1],[w221,w2,w3,w54,w0,w1],[w186,w2,w3,w54,w0,w1],[w2,w3,w15,w335,w54,w1],[w336,w2,w3,w15,w54,w1],[w4,w2,w80,w15,w0,w1],[w108,w4,w2,w15,w0,w1],[w4,w2,w188,w15,w0,w1],[w215,w19,w2,w15,w0,w1],[w19,w4,w2,w150,w15,w1],[w221,w19,w4,w2,w15,w1],[w19,w4,w2,w15,w8,w1],[w36,w19,w4,w2,w15,w1],[w2,w3,w15,w538,w0,w1],[w4,w3,w15,w0,w245,w1],[w4,w2,w3,w150,w271,w1],[w539,w2,w3,w15,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_16 : LevelN true s15_T 5 s15_d_5_16 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 85 [17590966814730477339,14636122778458897181,15560133231777880875,12876835117966941995,16085498782903614385,12875986719974014897,16085463667251200496,5407429100388202784,13654697749674767543,17420450072982503812,4752338503811935261,13969914376702754587,2158281812172309426,337968716820712204]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_17 : List (List Nat) := [[w221,w186,w4,w2,w3,w1],[w2,w3,w15,w0,w29,w1],[w41,w4,w3,w15,w0,w1],[w4,w2,w102,w15,w0,w1],[w7,w37,w2,w3,w9,w0],[w40,w37,w2,w3,w0,w1],[w37,w2,w3,w0,w39,w1],[w59,w37,w2,w3,w0,w1],[w37,w26,w2,w3,w0,w1],[w7,w4,w137,w3,w0,w1],[w90,w4,w2,w3,w39,w1],[w59,w4,w2,w3,w70,w1],[w7,w182,w2,w3,w9,w0],[w18,w71,w2,w3,w9,w0],[w18,w120,w2,w3,w0,w1],[w18,w216,w2,w3,w0,w1],[w7,w120,w3,w0,w21,w1],[w40,w120,w2,w3,w39,w1],[w334,w7,w2,w3,w0,w1],[w7,w4,w26,w3,w21,w1],[w40,w4,w3,w39,w21,w1],[w7,w4,w3,w39,w21,w1],[w112,w7,w4,w3,w0,w1],[w4,w2,w3,w103,w39,w1],[w7,w4,w118,w2,w3,w1],[w40,w71,w2,w3,w39,w1],[w40,w337,w2,w3,w39,w1],[w40,w4,w118,w2,w3,w1],[w4,w118,w2,w3,w1],[w51,w40,w2,w3,w39,w1],[w2,w3,w8,w39,w29,w1],[w540,w7,w2,w3,w0,w1],[w7,w4,w26,w117,w3,w1],[w4,w26,w2,w3,w42,w1],[w51,w7,w2,w42,w0,w1],[w4,w13,w2,w42,w0,w1],[w541,w4,w2,w42,w0,w1],[w7,w71,w2,w42,w0,w1],[w90,w4,w2,w42,w0,w1],[w7,w4,w26,w2,w42,w1],[w4,w26,w2,w42,w1],[w7,w2,w42,w249,w0,w1],[w338,w7,w2,w42,w0,w1],[w7,w4,w42,w95,w0,w1],[w59,w71,w26,w2,w3,w1],[w4,w26,w118,w2,w3,w1],[w59,w51,w26,w2,w3,w1],[w82,w4,w26,w2,w3,w1],[w187,w4,w26,w2,w3,w1],[w36,w4,w2,w3,w88,w1],[w4,w26,w2,w3,w64,w1],[w4,w26,w2,w3,w102,w1],[w7,w4,w3,w0,w161,w1],[w82,w71,w2,w3,w0,w1],[w82,w367,w2,w3,w0,w1],[w82,w542,w2,w3,w0,w1],[w82,w4,w3,w0,w161,w1],[w71,w136,w2,w3,w0,w1],[w4,w136,w2,w3,w8,w1],[w270,w71,w2,w3,w0,w1],[w7,w4,w3,w266,w0,w1],[w7,w4,w2,w267,w3,w0],[w187,w71,w2,w3,w0,w1],[w41,w19,w7,w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_17 : LevelN true s15_T 5 s15_d_5_17 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 108 [2158362611684786655,12733381954999738172,5416679291661366192,14321973524560265695,11580665641687905462,12736706735868337931,13514209531510348018,17852796259484090847,13970073813967150109,2160533609926576986,16103671333941623756,13970144182513941953,2160234542783132607,4751809837780563948,17497011274741170095,17375399594073771037,16108282921170709789,16112685258257596097,13455430950922950337,2158299403417334452,18031123309511461751,15389]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_18 : List (List Nat) := [[w19,w7,w4,w126,w3,w1],[w7,w3,w0,w29,w21,w1],[w41,w7,w3,w0,w29,w1],[w209,w7,w2,w3,w0,w1],[w7,w4,w3,w119,w0,w1],[w7,w4,w3,w81,w0,w1],[w7,w4,w81,w0,w1],[w146,w2,w3,w8,w29,w1],[w79,w146,w2,w3,w8,w1],[w146,w4,w3,w8,w21,w1],[w2,w3,w0,w127,w161,w1],[w82,w2,w3,w0,w127,w1],[w2,w3,w364,w64,w127,w1],[w543,w2,w3,w64,w127,w1],[w253,w2,w3,w0,w161,w1],[w367,w2,w3,w0,w64,w1],[w253,w82,w2,w3,w0,w1],[w368,w544,w2,w3,w0,w1],[w272,w147,w2,w3,w0,w1],[w147,w2,w3,w0,w273,w1],[w274,w147,w2,w3,w0,w1],[w147,w174,w2,w3,w0,w1],[w272,w4,w2,w3,w273,w1],[w91,w4,w2,w42,w0,w1],[w274,w4,w174,w2,w3,w1],[w91,w4,w2,w88,w0,w1],[w10,w4,w2,w73,w50,w0],[w111,w4,w137,w3,w0,w1],[w10,w37,w2,w15,w0,w1],[w10,w37,w2,w3,w9,w0],[w108,w37,w2,w3,w0,w1],[w162,w37,w2,w3,w0,w1],[w10,w4,w2,w15,w9,w0],[w162,w4,w2,w3,w70,w1],[w10,w182,w2,w3,w9,w0],[w18,w181,w2,w3,w0,w1],[w18,w4,w254,w3,w0,w1],[w18,w4,w256,w3,w0,w1],[w10,w181,w2,w0,w31,w1],[w10,w2,w0,w31,w77,w1],[w10,w72,w4,w2,w0,w1],[w545,w2,w3,w369,w0,w1],[w10,w2,w0,w29,w31,w1],[w112,w2,w3,w0,w29,w1],[w2,w3,w119,w0,w29,w1],[w72,w2,w3,w0,w29,w1],[w72,w4,w3,w0,w21,w1],[w112,w4,w2,w0,w31,w1],[w79,w112,w2,w3,w0,w1],[w4,w2,w119,w0,w31,w1],[w41,w72,w4,w3,w0,w1],[w79,w72,w2,w3,w0,w1],[w2,w3,w0,w77,w62,w1],[w72,w2,w3,w0,w77,w1],[w2,w3,w546,w31,w77,w1],[w100,w2,w3,w31,w77,w1],[w2,w547,w3,w0,w31,w1],[w4,w260,w3,w0,w62,w1],[w208,w2,w3,w0,w62,w1],[w370,w72,w4,w3,w0,w1],[w371,w2,w3,w0,w31,w1],[w208,w72,w2,w3,w0,w1],[w72,w371,w2,w3,w0,w1],[w72,w548,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_18 : LevelN true s15_T 5 s15_d_5_18 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 103 [16081048178178394907,77945607456094529,6709795803454316016,4806380051579998431,7731285534338478559,15122926049109980346,8338082518198514359,18001414982762877407,5420938720440974621,7713341297608016907,13021793608066446005,12877405257417487542,5407445815291666242,15122871194530599391,13451440607456178619,14095539548852]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_19 : List (List Nat) := [[w72,w4,w174,w2,w3,w1],[w549,w372,w2,w3,w0],[w2,w68,w3,w339,w0,w1],[w183,w2,w3,w101,w0,w1],[w139,w183,w2,w3,w0,w1],[w550,w139,w2,w3,w0,w1],[w2,w3,w81,w250,w0,w1],[w2,w81,w250,w0,w1],[w4,w2,w43,w81,w0,w1],[w52,w4,w2,w81,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_19 : LevelN true s15_T 5 s15_d_5_19 := levelStep_fast (nl := 319) (nx := s15_x_4) (decHints s15_P 33 [13104663418986288473,15933160096501902516,12989590018217598795,318423296665470902]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := ((((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ (s15_d_5_3 ++ s15_d_5_4))) ++ ((s15_d_5_5 ++ s15_d_5_6) ++ (s15_d_5_7 ++ (s15_d_5_8 ++ s15_d_5_9)))) ++ (((s15_d_5_10 ++ s15_d_5_11) ++ (s15_d_5_12 ++ (s15_d_5_13 ++ s15_d_5_14))) ++ ((s15_d_5_15 ++ s15_d_5_16) ++ (s15_d_5_17 ++ (s15_d_5_18 ++ s15_d_5_19)))))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 s15_l_5_1) (LevelN_append s15_l_5_2 (LevelN_append s15_l_5_3 s15_l_5_4))) (LevelN_append (LevelN_append s15_l_5_5 s15_l_5_6) (LevelN_append s15_l_5_7 (LevelN_append s15_l_5_8 s15_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_10 s15_l_5_11) (LevelN_append s15_l_5_12 (LevelN_append s15_l_5_13 s15_l_5_14))) (LevelN_append (LevelN_append s15_l_5_15 s15_l_5_16) (LevelN_append s15_l_5_17 (LevelN_append s15_l_5_18 s15_l_5_19)))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1226 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w110,w2,w6,w5,w0,w1],[w110,w6,w5,w0,w1],[w49,w2,w6,w5,w0,w1],[w49,w6,w5,w0,w1],[w20,w2,w6,w5,w0,w1],[w2,w6,w5,w0,w11,w1],[w6,w5,w0,w11,w1],[w17,w2,w6,w5,w0,w1],[w17,w6,w5,w0,w1],[w14,w2,w6,w5,w0,w1],[w22,w2,w6,w5,w0,w1],[w22,w6,w5,w0,w1],[w2,w6,w5,w0,w1,w35],[w106,w2,w6,w5,w0,w1],[w7,w2,w6,w5,w0,w1],[w7,w6,w5,w0,w1],[w2,w46,w6,w5,w0,w1],[w100,w2,w6,w5,w0,w1],[w2,w97,w6,w5,w0,w1],[w99,w2,w6,w5,w0,w1],[w2,w6,w28,w5,w0,w1],[w2,w6,w5,w0,w44,w1],[w61,w2,w6,w5,w0,w1],[w24,w2,w6,w5,w0,w1],[w2,w6,w9,w5,w0,w1],[w2,w6,w5,w0,w1,w53],[w27,w2,w6,w5,w0,w1],[w18,w2,w6,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1089 [9546296689375355972,13016716033327928052,13411237139135626055,11865369441128588982,3360886317999782474,8897975945748326988,5835275110158826015,3141722821571103611,11847748678769593156,17779102384044942506,4947958521876147152,12293325676541094507,5524311656312561314,2292889933325845994,14628535051680940542,4921356064475131851,11742155454084858874,12991529520296249012,4768203129881346807,17848380479133327938,3168549119362087891,4812422959724241594,12748796101083190004,11682512436910378791,17502098245918904098,2665232855077151252,17501794033355846303,13453558492598231604,5094815064692113994,17588513971701425218,2495630416312157268,1005269342818017963,3416880756755295155,17820573251528435390,3000156815027163012,1115621160826194220,12700005010260509229,13145861463655882561,8881741149655221319,13005067817474279604,13422226825589049415,8873260822165089094,5097284089925529887,7748666821383517940,8036914851936188063,3425211591426610936,11914475723571861234,8037685741376158251,4954720785850968107,2446093258683346852,8900356721911757636,5488632280003215844,3429694106860613419,14632469102008201775,4563550772460555791,3599880544536567616,14697212313489766991,13301568393229361375,17499284776448661688,1220774408389467939,14685030007403695003,14192302551493233544,15346209792054720047,4719667963921059720,10352267846229171706,11763251544728817454,2160190891379453098,16090423184213535296,17651579323403859201,17648668663972608586,5521887756952440861,5524596759665189610,2160322504253252330,16882902796245549760,17053632865451883762,11910986076721949876,11556002423338738890,2158610339242041162,12295594515355019777,6510109594314517068,4616178589092857029,5705848670615018169,12622374380336684833,12976011763989324995,17907014895701991857,17875313681360072522,3179022033153391431,134891642627273410,12631509212093753893,2476875470066164261,2480072798020720626,3144806841790379512,12691670588371677860,4274751364697084407,17447471764805198395,1581372784058180218,16283362084446822315,8787770966591418146,134932195569679439,9175505975462991355,15798662342037685238,13136944005894457819,3143705379425199869,2880200150049300298,18019429373890375458,17978200355602637341,9832750309868030890,2157985271014537355,16107326963826646913,13009097793135456033,9457805131279153325,17379918189574654171,17482842687349990173,14665216270313425028,3593739872045102207,12478150943532392068,17740205745484893898,17554900445394099045,12620768111670882196,36338951671]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w2,w6,w5,w8,w0,w1],[w2,w6,w5,w0,w1,w189],[w104,w2,w6,w5,w0,w1],[w36,w2,w6,w5,w0,w1],[w551,w2,w3,w6,w0,w1],[w155,w2,w3,w6,w0,w1],[w7,w110,w2,w3,w6,w0,w1],[w110,w2,w3,w6,w8,w0,w1],[w2,w552,w3,w6,w0,w1],[w2,w239,w3,w6,w0,w1],[w49,w2,w3,w6,w0,w11,w1],[w49,w14,w2,w3,w6,w0,w1],[w49,w7,w2,w3,w6,w0,w1],[w49,w2,w3,w6,w8,w0,w1],[w36,w49,w2,w3,w6,w0,w1],[w20,w2,w6,w12,w0,w1],[w2,w6,w12,w0,w1],[w20,w2,w3,w57,w0,w1],[w93,w20,w2,w3,w0,w1],[w93,w2,w3,w0,w1],[w14,w20,w2,w3,w6,w1],[w275,w2,w3,w6,w0,w1],[w20,w2,w3,w6,w0,w1,w128],[w48,w20,w2,w3,w6,w0,w1],[w48,w2,w3,w6,w0,w1],[w20,w2,w3,w6,w11,w1],[w20,w2,w3,w6,w0,w1,w35],[w7,w20,w2,w3,w6,w0,w1],[w20,w2,w3,w97,w6,w0,w1],[w99,w20,w2,w3,w6,w0,w1],[w2,w3,w6,w0,w11,w1,w35],[w7,w2,w3,w6,w0,w11,w1],[w2,w3,w46,w6,w11,w1],[w2,w3,w67,w0,w1],[w2,w3,w97,w6,w0,w11,w1],[w99,w2,w3,w6,w0,w11,w1],[w2,w3,w6,w8,w11,w1],[w2,w3,w6,w0,w33,w1],[w2,w87,w6,w0,w1],[w2,w3,w6,w0,w23,w1],[w17,w14,w2,w3,w6,w1],[w17,w2,w3,w6,w0,w1,w35],[w17,w7,w2,w3,w6,w0,w1],[w17,w2,w3,w97,w6,w0,w1],[w99,w17,w2,w3,w6,w0,w1],[w40,w2,w3,w6,w0,w1],[w2,w214,w3,w6,w0,w1],[w14,w2,w3,w6,w0,w1,w35],[w14,w7,w2,w3,w6,w0,w1],[w14,w2,w3,w46,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1057 [18050386573601731855,3455103894455973047,6723758753858834221,2158384914083294117,9205390585070824419,17689934759534254066,9377207195985870659,18082595176538929960,4746559080723807042,2469131432772739763,17334218798611836799,9845628248006101016,2159581060000203231,9808326227414399172,2860421840127045461,4584930683589993506,16943140756927672869,6795786131978923899,12733965499422143733,5335371006889472435,13448281371297796532,6604904408521160625,4734325209218812683,2182657758757294836,13093566928404587962,2674562194705712544,11580178629603828148,7740467761293341725,12805028596945107227,3360458644220977328,12011299266501454363,11913546684316692239,1962227052496073881,17346189725378291178,2603285143724129216,815356573503851291,11900126564726519128,2134899939848862315,4320839156245968570,1365639762371808170,17776908218564494459,17615018451796567115,12978155035076871259,2603723956136733510,5421671074497295387,17416019767125622123,2429336108839712029,13797896073372365234,4917153568325837240,17607739412281830187,1980209728705533469,5473915200195310699,3899541802984974916,4735451727493639156,6819658492445107370,13017082653307584420,13252611511814495217,12978049496825051057,4980780799382929847,12991077622321269054,4486164953692782816,7052456178237774715,7052386722765665603,2059364681320999921,4734780442741025052,16452206212023100148,6875675300172251585,12989689872834622026,17744001691153212481,5899693481856583197,12344894013420034954,5041249773688604084,13123246296513925599,13065803833341097461,5890637098672584147,17679150504641557819,1980311993718207208,2159408312158462494,16095157030526956151,6818625412217317489,8356347879935423410,8205327530407381930,13419456665640182713,17701149780161092515,4277418949684737821,16072124145253948917,12988994643129491057,9358335340974318049,2492493844480269808,2337180444512125407,18185283863898628943,8205314606273084248,2160164174064302632,2635241178203928039,2158389958425209673,5423500199393621048,2157852297095525298,12842901327681907544,6056481827671174387,838270493556597844,840345602955444703,12989522873213610859,4877626298998246391,4947237125621752866,2157628687040126452,17778038822670557096,6578167091420968989,5028301922918599588,17346359991498277343,1993154875542674402,3421343853898829323,13053094310296272079,17878719390867908531,13066245099813960571,13050054560484029153,1955048780212818359,12833321567777012565,16190917547025695729,10511149858269371200,8897735457817577968,10204357539277180443]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w100,w14,w2,w3,w6,w1],[w14,w2,w3,w97,w6,w0,w1],[w99,w14,w2,w3,w6,w0,w1],[w14,w2,w3,w6,w8,w1],[w36,w14,w2,w3,w6,w1],[w22,w2,w6,w50,w0,w1],[w2,w6,w50,w0,w1],[w276,w2,w3,w6,w0,w1],[w7,w22,w2,w3,w6,w0,w1],[w7,w22,w2,w3,w6,w0],[w22,w2,w3,w6,w0,w35],[w22,w2,w3,w46,w6,w0,w1],[w22,w2,w3,w6,w8,w0,w1],[w2,w3,w6,w94,w0,w1],[w2,w151,w6,w0,w1],[w2,w3,w340,w0,w1],[w2,w3,w6,w175,w1],[w2,w3,w6,w160,w0,w1],[w2,w3,w6,w160,w1],[w106,w7,w2,w3,w6,w0],[w341,w7,w2,w3,w6,w0,w1],[w7,w2,w3,w54,w0,w1],[w7,w32,w2,w3,w6,w0,w1],[w7,w32,w2,w3,w0,w1],[w32,w2,w3,w0,w1],[w40,w7,w2,w3,w6,w0,w1],[w7,w2,w3,w6,w0,w39,w1],[w59,w7,w2,w3,w6,w0,w1],[w7,w26,w2,w3,w6,w0,w1],[w26,w2,w3,w6,w0,w1],[w7,w2,w3,w46,w6,w0,w1],[w100,w7,w2,w3,w6,w0,w1],[w7,w2,w3,w6,w8,w0,w1],[w36,w7,w2,w3,w6,w0,w1],[w2,w3,w6,w116,w0,w1],[w206,w2,w3,w6,w0,w1],[w170,w2,w3,w6,w0,w1],[w2,w3,w46,w6,w8,w1],[w36,w2,w3,w46,w6,w1],[w2,w348,w3,w6,w0,w1],[w553,w2,w3,w6,w0,w1],[w2,w3,w6,w0,w171,w1],[w100,w2,w3,w6,w8,w1],[w2,w156,w3,w6,w0,w1],[w342,w2,w3,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1026 [12939368540220442290,2157419593964069811,15110060224406060008,15139707397567392216,13392028653097155417,6147890480525049633,1964553942582251956,16076616047458578868,11322652303512679825,13411965028424948507,5094771961673266519,4814145367170450539,5094790831228115931,5166890228188558443,13000568192193711944,10139493606462971716,10511255825817663160,10057065360340323769,12185469097118226360,4676906100569279243,2158831136740678430,6102910835404633545,4826104273475008181,4965533003402044740,17950772690312713556,729010771272448676,17416012680396348916,17483500811465121686,5889405508410886326,800246147994851477,10972428246616613306,6319811716416489860,12818685469665872718,11865380210643718629,13066267316617458852,2620622099149089364,4878624651282104863,13092497533244165714,12987053645153809331,1953322630483573569,6582885017087253384,6577653477806695707,9807518726356682164,7949334609260569883,13106959158063899103,12733177754188127733,16000720321677364725,4674503299484572507,16098712758809241023,18426653090376382369,6627907062422305782,6628751050502966030,12110039735785425755,18132019496510661087,8022539441775036957,8716734125393805565,13423891995728928603,13771632313348624036,1809879160487091710,16930172248159719903,13736505921932762613,17847960896148217331,1953187821395073565,2160216952207702943,16090501361113447195,16093882313202172849,17704177057788721057,16076665524822424537,4995657436516709809,11032441927772262841,2374896853912170682,2007776522231730495,2159953070466916123,12817020179458341547,2160279893085724155,16725799520488519147,12834091385333960507,2161624328883515971,12979642070869170956,13275518730053307633,16499132807212834293,12284446087562985951,12371914885908509114,13236283864112208538,13969896954481990311,2158844762786755924,813344273839244396,6055946511609543179,4918777278067645941,12269154614373991498,1006918119514185204,837863846179067141,8205457374046718805,2157701082773003767,17704162188742040944,1953747617554603037,6132507758857771803,1971269365162248987,3153046551975288667,12803931312124966322,13411965345761260785,13065984519703975351,12194406020180256181,12803928030450858644,3225104733356029271,12732882947809102148,6143389339121658432,11665514124586893791,16080766169474577066,13741009467437171601,12296398811550129653,11941870189478459995,16116759341277689258,6150609888085355713,18429256467353436639,818259998409484317,12634069455779597085,13194977752528215970,840670418256626143,815630591893048155,17051914504645203211,1964612464716060996,4922154977785327797,31803322]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w2,w3,w6,w204,w0,w1],[w2,w3,w6,w8,w0,w21,w1],[w2,w3,w6,w0,w21,w1],[w41,w2,w3,w6,w8,w0,w1],[w41,w2,w3,w6,w0,w1],[w2,w3,w8,w0,w77,w1],[w58,w2,w3,w6,w8,w0,w1],[w58,w2,w3,w8,w0,w1],[w58,w2,w3,w0,w1],[w210,w2,w3,w6,w0,w1],[w211,w2,w3,w6,w0,w1],[w2,w3,w345,w0,w1],[w2,w68,w3,w6,w0,w1],[w212,w2,w3,w6,w0,w1],[w2,w217,w6,w0,w1],[w2,w117,w3,w6,w0,w1],[w126,w2,w3,w6,w0,w1],[w2,w102,w6,w0,w1],[w4,w2,w73,w5,w0,w1],[w34,w7,w4,w5,w0,w1],[w34,w4,w2,w9,w5,w0,w1],[w34,w4,w2,w5,w0,w1,w53],[w27,w34,w4,w2,w5,w0,w1],[w18,w34,w4,w2,w5,w0,w1],[w2,w45,w3,w5,w0,w1],[w4,w2,w12,w5,w0,w1],[w48,w4,w2,w3,w5,w0,w1],[w7,w4,w20,w3,w5,w0,w1],[w10,w4,w20,w2,w5,w0,w1],[w24,w4,w20,w2,w3,w5,w1],[w4,w20,w2,w3,w9,w0,w1],[w18,w4,w20,w2,w3,w0,w1],[w83,w2,w3,w5,w0,w1],[w4,w3,w5,w0,w11,w1,w35],[w7,w4,w3,w5,w0,w11,w1],[w63,w4,w2,w5,w0,w1],[w10,w4,w2,w5,w0,w11,w1],[w4,w2,w3,w28,w5,w11,w1],[w4,w2,w3,w28,w11,w1],[w4,w2,w3,w9,w0,w11,w1],[w18,w4,w2,w3,w0,w11,w1],[w4,w2,w3,w5,w8,w11,w1],[w4,w2,w3,w5,w0,w33,w1],[w10,w4,w5,w0,w11,w1],[w4,w3,w28,w5,w11,w1],[w4,w3,w9,w5,w0,w11,w1],[w4,w3,w5,w0,w11,w1,w53],[w27,w4,w3,w5,w0,w11,w1],[w18,w4,w3,w5,w0,w11,w1],[w4,w3,w5,w8,w11,w1],[w4,w3,w5,w0,w33,w1],[w4,w2,w3,w5,w0,w23,w1],[w17,w14,w4,w3,w5,w1],[w17,w4,w3,w5,w0,w1,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1055 [4670759779136770527,16904988329575046939,6530705493934059697,1016590813037792046,15777556645756916191,2157753845752233740,14487114293954338586,13406001963013512688,4403943970733112144,1953236441455800562,2157457954785320811,4270996502435415133,16495261379147879748,8882237687870583218,7718358260375125773,15110340715822354203,6564941056124903862,6603883487912745755,1948681342851816219,15122835919695257373,11650955031243202034,16263150123559833823,12964204281646006769,13450812954965068708,16076656537839321585,13969985016233325969,10762511411861749409,795810660353171236,5741847762559056714,795915725136282548,9162487565150040506,4746699716940771886,6103473861518577315,18006832365793354933,1953255312078731272,11063155124537784661,11578954412620042719,2159556828209625883,4878700977153721501,4925605560214218011,16553130208669066523,13066432556196569521,6582885097365709236,16103508545361143067,2862403664926192721,6145736786217936191,13969949694174264091,11044142530349843498,12994384979404131140,4878642237259339073,2683897044023762756,12843131136869628706,5414384342841107379,17573673821157962674,9881142920566520861,2158415145923120632,16147666054754356413,16126578757331425458,16107968595304648145,18433759941192404689,16109601395712200221,1194697489900072913,1017248168693326303,84163972982916792,811849435870797296,3738514542193279156,16094558084406655803,17527069539780065,11024950554848731168,16082657314145362399,2159898890713942753,2158087381879120542,12889828996667116750,16275869998950363897,17803452984758230793,12546458692202996418,5094552913045512712,9912312133398225375,12982482630326631979,4971443959874071362,1979080312993526449,3399969184840544735,16079242511913180962,16126668015072450033,2159965576746903537,2927091236204312830,13364318724329484843,1305500813440708612,16129386700059767263,10012028637744668159,16069159301430763419,2427918615322786801,1360934815781303067,11240736128466022706,10918754035018363359,9368295435467227871,3395144243301545053,16085997909159034159,1184266451581891330,3094500271261158401,18320463102446108872,206934857787445475,2477030325392218404,206928100681253599,207060227078573865,3310758166437834235,17371512820048400864,17371191908880281645,5777537972231676205,16082686290043146975,4548057621192373266,17369282133170925048,17402240948813787437,3312503276391338285,16126758243913621409,17886600198832986097,18379998370081202477,2171054836829782573,3612695115983160031,3615821034810322419,16222587022838984978,206917252730032785,1160542079327008904,7074576672602640158,9380427867674968192,2512883002876505591,2512733091395603914,4922192990171173142,17811581474221006852,16123500133637676573,12384599330]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w17,w7,w4,w3,w5,w0,w1],[w17,w10,w4,w2,w5,w0,w1],[w17,w24,w4,w2,w3,w5,w1],[w17,w24,w4,w2,w3,w1],[w17,w4,w2,w3,w9,w0,w1],[w17,w18,w4,w2,w3,w0,w1],[w4,w3,w5,w0,w23,w1],[w17,w4,w5,w25,w1],[w17,w10,w4,w5,w0,w1],[w17,w24,w4,w3,w5,w1],[w17,w4,w3,w9,w5,w0,w1],[w17,w4,w3,w5,w0,w1,w53],[w27,w17,w4,w3,w5,w0,w1],[w17,w18,w4,w3,w5,w0,w1],[w40,w4,w2,w3,w5,w0,w1],[w14,w7,w4,w3,w5,w0,w1],[w10,w14,w4,w2,w5,w0,w1],[w14,w4,w2,w3,w28,w5,w1],[w14,w4,w2,w3,w9,w0,w1],[w18,w14,w4,w2,w3,w0,w1],[w14,w4,w2,w3,w5,w8,w1],[w7,w4,w22,w3,w5,w0,w1],[w7,w4,w22,w3,w5,w0],[w10,w4,w22,w2,w5,w0,w1],[w18,w4,w22,w2,w3,w0,w1],[w10,w4,w22,w5,w0,w1],[w4,w22,w3,w28,w5,w0,w1],[w24,w4,w22,w3,w5,w0,w1],[w18,w4,w22,w3,w5,w0,w1],[w4,w22,w3,w5,w8,w0,w1],[w107,w4,w2,w5,w0,w1],[w4,w2,w3,w28,w0,w1,w35],[w24,w4,w2,w3,w0,w1,w35],[w4,w2,w3,w9,w5,w0,w35],[w4,w2,w3,w9,w0,w35],[w4,w2,w3,w5,w94,w0,w1],[w277,w2,w3,w5,w0,w1],[w4,w2,w151,w5,w0,w1],[w4,w2,w3,w5,w175,w1],[w4,w2,w3,w5,w160,w1],[w7,w13,w2,w3,w5,w0,w1],[w13,w2,w3,w5,w0,w1],[w7,w4,w2,w15,w5,w0,w1],[w4,w2,w15,w5,w0,w1],[w4,w26,w2,w3,w5,w0,w1],[w10,w7,w4,w2,w5,w0,w1],[w7,w4,w2,w3,w28,w0,w1],[w24,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w9,w5,w0],[w7,w4,w2,w3,w9,w0,w1],[w7,w4,w2,w3,w9,w0],[w27,w7,w4,w2,w3,w5,w0],[w7,w13,w3,w5,w0,w1],[w7,w4,w15,w5,w0,w1],[w40,w7,w4,w3,w5,w0,w1],[w7,w4,w3,w5,w0,w39,w1],[w59,w7,w4,w3,w5,w0,w1],[w7,w4,w26,w3,w5,w0,w1],[w7,w4,w5,w0,w25,w1],[w10,w7,w4,w5,w0,w1],[w7,w4,w3,w28,w5,w0,w1],[w7,w4,w3,w5,w0,w44,w1],[w61,w7,w4,w3,w5,w0,w1],[w24,w7,w4,w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 945 [17447000891120082688,2290143313527124,1321522755961761266,1386811676179900151,16073939849412420319,3036234907404737826,17612191855842042591,17524314438095741741,27916553838084909,10967073861148008210,16080721355308134882,3665863223785016114,1232045332938890781,2166772136526425625,3314142310003973820,135411651334823923,16110270813242597896,16078449972381923890,16079050096040079938,17462410760023831874,5112258675530117933,17817048422313759010,2760639698933154861,4818591304254696944,16101770832394857977,3312189579757223730,16073915260669529508,301169771832802626,18321451992896258783,3312765875982234669,907762494762920724,2585536868053364627,10460492901209146353,1526141044037885745,8398429847800379192,3831986066920010019,3311347689807041247,3312898903534626901,5971500733342639717,1200871182854600,7290756463134314504,459377677875844443,15818421859489054998,144758758313686662,5971535195211489041,9928333771087411531,5971526973215603055,8021720061712454029,1246255102172932907,9854489460398327961,10822296532210967263,17466703605038932703,445286586021827117,5700983637248875654,9467375144206738143,17297273641620497119,3544909263800327965,816353035501724383,576481300148388021,9549434538349505296,108227129707414604,5217000024290951296,2314850505983271410,7500588507853783041,1218620999828614,1240883603194255368,5959025792733701763,3314317135719298555,3119901813359435637,1020983081578466062,17605380124590928351,17898113245634053136,3313069188951283245,3311788593997078454,17739105411807270374,17763654814192864137,3311484325138728749,9159750483253472039,5447256947263812319,8277395310569920907,8587791037699141108,7510182484995293067,6917697018624160018,17754647655221846751,10216736205943051821,12046555223016625587,17515140163451904735,3601129921262368301,11224709656118157212,3312545438322029279,13199477444880329846,14175186384221036424,2205804141082763113,3314195088326289862,13380442843132167799,6137047277600895673,3314212681504650539,18155980133734997877,8277595353106145275,5873502090269015999,4048169210379141855,17690947787366643848,7506934009606145325,10020800315863727983,9430284194623794672,1785727798517561786,14804140915035398060,11465464121219624443,17883224291992867100,8277509591194480120,13968460849076894670,17479278851386188792,16077315841374287661,18208582472855261842,7578978172393314605,3310578031505412831,1623090936848880025,2996698716639721601,17764071795115503090,18347428251455502637,10583203908230568237,16802360386200060197,2310796279803343327,17447124037261202735,196]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w7,w4,w3,w9,w5,w0,w1],[w7,w4,w3,w9,w5,w0],[w27,w7,w4,w3,w5,w0],[w7,w4,w3,w5,w8,w0,w1],[w36,w7,w4,w3,w5,w0,w1],[w4,w2,w28,w5,w25,w1],[w4,w2,w9,w5,w0,w25,w1],[w4,w2,w5,w0,w25,w1,w53],[w27,w4,w2,w5,w0,w25,w1],[w18,w4,w2,w5,w0,w25,w1],[w4,w2,w5,w8,w25,w1],[w4,w2,w5,w0,w64,w1],[w111,w10,w4,w2,w5,w0,w1],[w18,w10,w4,w2,w5,w0,w1],[w108,w10,w4,w2,w5,w0,w1],[w162,w10,w4,w2,w5,w0,w1],[w10,w4,w2,w28,w5,w0,w1],[w10,w4,w2,w5,w0,w44,w1],[w61,w10,w4,w2,w5,w0,w1],[w24,w10,w4,w2,w5,w0,w1],[w10,w4,w2,w9,w5,w0,w1],[w10,w4,w2,w9,w5,w0],[w27,w10,w4,w2,w5,w0],[w10,w4,w2,w5,w8,w0,w1],[w36,w10,w4,w2,w5,w0,w1],[w2,w3,w28,w5,w84,w0,w1],[w2,w3,w5,w84,w0,w1],[w4,w2,w28,w12,w5,w0,w1],[w24,w4,w2,w3,w28,w5,w1],[w4,w2,w3,w135,w5,w0,w1],[w115,w4,w2,w3,w5,w0,w1],[w4,w2,w3,w28,w5,w44,w1],[w4,w2,w3,w28,w44,w1],[w4,w2,w3,w28,w9,w0,w1],[w4,w2,w3,w28,w0,w1,w53],[w27,w4,w2,w3,w28,w0,w1],[w18,w4,w2,w3,w28,w0,w1],[w115,w4,w2,w3,w0,w1],[w180,w2,w3,w5,w0,w1],[w4,w2,w3,w9,w0,w44,w1],[w4,w2,w3,w0,w44,w1,w53],[w27,w4,w2,w3,w0,w44,w1],[w18,w4,w2,w3,w0,w44,w1],[w4,w2,w3,w5,w8,w44,w1],[w4,w2,w3,w5,w0,w47,w1],[w4,w2,w3,w5,w0,w47],[w343,w4,w2,w3,w5,w0],[w4,w2,w3,w8,w44,w1],[w4,w2,w3,w0,w47,w1],[w4,w2,w3,w0,w47],[w4,w2,w3,w5,w0,w148,w1],[w61,w24,w4,w2,w3,w5,w1],[w61,w24,w4,w2,w3,w1],[w61,w4,w2,w3,w9,w0,w1],[w61,w4,w2,w3,w0,w1,w53],[w27,w61,w4,w2,w3,w0,w1],[w61,w18,w4,w2,w3,w0,w1],[w4,w2,w3,w0,w148,w1],[w90,w4,w2,w3,w5,w0,w1],[w4,w2,w3,w5,w86,w0,w1],[w24,w4,w2,w3,w9,w0,w1],[w24,w4,w2,w3,w0,w1,w53],[w27,w24,w4,w2,w3,w0,w1],[w24,w18,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 878 [7679446175868712969,9430284929364844424,17997126142212999624,2159972600595258378,11736249279274213373,17992587357879807620,6377237301804177453,1326443328482434949,7651045900489315570,14424461789771673080,16071427258628678367,16112241133822765218,3310446038311705250,18204357953574605145,3314142311586454061,16071343618646007657,3314546933358263009,16874411422353907467,14029521073973867231,17632400766807249307,6570175469891552301,16075806107137127135,10309915992060270770,16073939375596711417,14568573679307725746,12889295733818962655,16090476559079641477,1207773919989382834,16077307248421962002,3310922941488560530,10045312064101211915,10211500610270724104,3311767366639824369,16105589346488475500,14712686929496635842,3310601052647135467,17018526860074130396,14050155488057695729,2382994782492110322,15194903447508692472,9829830626849097986,17908805297976667244,9861597319099535405,6930468653157091768,7121000166302434015,17641408548203000089,16120966880077765933,7850382276757944258,17965104289917948639,16085435894732922925,3110643545481394594,10740514812083448683,3128642577918153439,3310905178142231595,4014874590274333660,16122092774395400927,11385908045003311314,2878118329192689937,11736257557410386987,16275894720434925788,3310729426315085433,3314318232048033754,17852020387887820797,16347957993039662637,3327580831810220305,15937672638952779249,4242918106597613329,9303859718929745761,6786349468762277211,6175700838369333787,16140107178113364936,17862084500191819490,795812879539092781,3919136362229956683,3682888903344987187,16334752320489382579,3164110726600993552,17399410607197465361,2160006945239174701,17855978644575329185,6399102680406404653,7990194420678917467,17803358239827912204,16140157047090908973,4273685107043070706,17992548496390958583,1852527039309913645,3313755284532228991,16105702260212626303,2160031472026389777,3311096563378287279,17500776143767396302,16085488336815205878,2387208721570970098,17500743930443854097,18298934312586802972,7521716778622205741,13068129055619528728,4260817899663528213,8147422218817630943,12855092059476057970,7017140042505172147,13035501320852902625,1289069524292412387,16653785748588324638,3310436152527429105,16105107773483612530,2531272438797169155,3311275882624180081,2454763132861625150,8224099724126860935,17825483162557678559,17757761462093963325,4287494967244304445,13331744561546602415,8142791184842208432,883465183859741330,4465265454859965151,16075891537326157744,279153074296160722,278963175936699901,16093034264874180462,13764090825362454338,16098106629873144097,7003119269817743426,16076462252764684167,201842]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w24,w4,w2,w3,w5,w8,w1],[w36,w24,w4,w2,w3,w5,w1],[w4,w2,w3,w86,w0,w1],[w36,w24,w4,w2,w3,w1],[w111,w4,w2,w9,w5,w0,w1],[w124,w4,w2,w3,w5,w0,w1],[w18,w4,w2,w3,w9,w5,w0],[w4,w2,w3,w9,w5,w0,w53],[w4,w2,w3,w9,w0,w53],[w18,w4,w2,w3,w9,w0,w1],[w18,w4,w2,w3,w9,w0],[w4,w2,w3,w9,w5,w8,w0],[w104,w4,w2,w3,w9,w5,w0],[w4,w2,w3,w135,w9,w0,w1],[w4,w2,w3,w9,w0,w257,w1],[w352,w4,w2,w3,w9,w0,w1],[w124,w4,w2,w3,w9,w0,w1],[w4,w2,w3,w9,w8,w0,w1],[w4,w2,w3,w9,w8,w0],[w104,w4,w2,w3,w9,w0],[w36,w4,w2,w3,w9,w0,w1],[w4,w2,w3,w5,w133,w0,w1],[w96,w2,w3,w5,w0,w1],[w4,w2,w3,w5,w344,w1],[w4,w2,w3,w5,w65,w0,w1],[w4,w2,w3,w5,w65,w1],[w27,w18,w4,w2,w3,w5,w0],[w27,w18,w4,w2,w3,w0],[w27,w4,w2,w3,w5,w8,w0],[w18,w37,w2,w3,w5,w0,w1],[w37,w2,w3,w5,w0,w1],[w18,w4,w2,w15,w5,w0,w1],[w4,w2,w3,w70,w5,w0,w1],[w18,w37,w2,w3,w0,w1],[w18,w4,w2,w15,w0,w1],[w90,w18,w4,w2,w3,w0,w1],[w18,w4,w2,w3,w0,w258,w1],[w259,w18,w4,w2,w3,w0,w1],[w18,w4,w2,w3,w70,w0,w1],[w18,w4,w2,w3,w8,w0,w1],[w36,w18,w4,w2,w3,w0,w1],[w2,w3,w5,w8,w0,w29,w1],[w2,w3,w5,w0,w29,w1],[w4,w2,w3,w5,w0,w21,w1],[w4,w3,w5,w8,w0,w21,w1],[w4,w3,w5,w0,w21,w1],[w41,w4,w3,w5,w8,w0,w1],[w41,w4,w3,w5,w0,w1],[w4,w2,w5,w8,w0,w31,w1],[w4,w2,w5,w0,w31,w1],[w4,w2,w3,w5,w0,w62,w1],[w4,w2,w3,w8,w0,w62,w1],[w4,w2,w3,w0,w62,w1],[w66,w4,w2,w3,w5,w0,w1],[w66,w4,w2,w3,w8,w0,w1],[w66,w4,w2,w3,w0,w1],[w373,w2,w3,w5,w0,w1],[w4,w210,w3,w5,w0,w1],[w211,w4,w3,w5,w0,w1],[w374,w4,w2,w5,w0,w1],[w4,w2,w3,w251,w5,w0,w1],[w4,w2,w3,w251,w0,w1],[w252,w4,w2,w3,w5,w0,w1],[w252,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1003 [4463948205628819218,16073911385805020977,5412069973792203795,16079581417432632075,17910561841045434978,6139269619962504072,14780242856746816275,17885879963163484032,4464478862880989082,9189137133173864529,11268355869532617160,14574456746442078344,9733368997279358857,11618715916379362271,17783329403832236187,4465474147030188349,17383322606417517793,2584787176336104604,18027331119317331441,18150315176004673302,16091992537331392573,9923439746408744483,15194996237271573471,16119014158982331902,10151922535402535459,9004897143531519475,2585033467001823032,4465358471276919231,7849190874410334227,14137889066421728223,17740768905757571510,16074804989014274877,17956942348880310530,8610006035550020413,10242275683023583183,3737739798960376248,4029937952934653324,7002516931081085407,16084338001770943951,5488528301186039266,13164781132778787508,13298077327162208482,3312444990339020466,279047521322590046,6580370036860937871,2168501989889086901,3593610296634601858,17950577217481076769,1093797675615664941,9809717366936241119,9836391411335517621,2159626530903110623,1093798052364541726,14272997412433839071,8500112386027699705,16095451737198181880,4917359638420501315,2222672942669512184,17817330172436951519,16094508237652468013,4463897223226063171,1431963967499523073,3113181390999374581,3101620094857071659,3313544175062575915,3312031112528846836,7939269736417405819,17371473929586406111,6611633872241119549,11834891191582802911,10137417141206074335,9669755359131997151,12889188277706370544,17383317726838614072,17858976741510693855,16446579882189374525,18092049341685384159,4466127979371536701,17928631235976093636,16097885962337465661,11197424181022946387,18231661479889163231,17552003261582267453,4005175560694390652,4466255675322088947,17815101297967423429,3836488197213246781,3844931955436281655,16112724146279117687,3999587753615294291,7196512777080757047,3310907017122622963,7367314374743850907,3117937066017500659,5971700250600762155,1021115809492774396,4268062052642073420,16069474532967101107,6153111114230923043,17947366725963895775,6652729190871823933,4465428840608299647,3737739457493666966,13892337167859839494,17351071801232924176,1314474505677262125,17817330236861199327,11753816736162510141,3679683217067303903,76491445820931571,2166236156756050432,2395335790304365837,7196477592787214131,16111132871650328052,10609902254719630435,17743607274185632537,8349392731830870571,217077280211807729,3737727372517170992,17373076895696174586,17520092404393168087,15164709931786015805,13020105193969579632,3314177494449257664,8948072761203297480,4890741510990952054,16070002322169202537,4465304598561550882,4464865891748088881,651210273113983831,6936633555408516752,16082404781659219574,16201597267263484754,13045604438070078960,13263400943403871056,7501720564356264210,1299579881594496134,1267314110799808512,16713591626082641561,3107912996817592610,1252112846897332914,16075711533351510425,5407498388610024513,8291418323520230923,5474114429555992631,7509597420822137611,6473982598]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w4,w2,w68,w3,w5,w0,w1],[w4,w68,w3,w5,w0,w1],[w4,w212,w3,w5,w0,w1],[w4,w2,w217,w5,w0,w1],[w4,w2,w3,w5,w101,w0,w1],[w4,w2,w3,w101,w0,w1],[w4,w2,w3,w213,w5,w0,w1],[w4,w2,w3,w213,w0,w1],[w4,w2,w3,w5,w95,w0,w1],[w4,w2,w3,w95,w0,w1],[w4,w2,w3,w85,w5,w0,w1],[w4,w2,w3,w85,w0,w1],[w4,w2,w3,w554,w0,w1],[w4,w2,w3,w8,w261,w1],[w4,w2,w3,w0,w555,w1],[w4,w2,w3,w0,w353,w1],[w34,w2,w3,w73,w140,w0,w1],[w34,w2,w3,w140,w0,w1],[w2,w3,w73,w140,w0,w1],[w4,w2,w3,w354,w73,w0,w1],[w355,w4,w2,w3,w73,w0,w1],[w4,w2,w3,w73,w8,w0,w1],[w34,w4,w3,w8,w11,w1],[w34,w4,w3,w0,w33,w1],[w34,w4,w3,w0,w23,w1],[w34,w7,w13,w2,w3,w0,w1],[w34,w13,w2,w3,w0,w1],[w34,w7,w13,w3,w0,w1],[w34,w40,w7,w4,w3,w0,w1],[w34,w7,w4,w26,w3,w0,w1],[w34,w7,w4,w3,w8,w0,w1],[w4,w2,w3,w8,w0,w184,w1],[w4,w2,w3,w0,w184,w1],[w34,w2,w3,w8,w0,w29,w1],[w34,w2,w3,w0,w29,w1],[w34,w4,w3,w8,w0,w21,w1],[w34,w4,w3,w0,w21,w1],[w356,w4,w2,w3,w0,w1],[w34,w4,w68,w3,w0,w1],[w2,w45,w3,w12,w0,w1],[w2,w45,w12,w0,w1],[w166,w2,w45,w0,w1],[w48,w2,w45,w3,w0,w1],[w20,w2,w45,w3,w0,w1,w69],[w10,w20,w2,w45,w3,w0,w1],[w7,w2,w45,w3,w0,w1],[w556,w2,w3,w0,w1],[w10,w2,w45,w3,w0,w1],[w17,w4,w12,w0,w1],[w20,w2,w3,w12,w57,w0,w1],[w4,w2,w3,w12,w0,w1,w128],[w48,w4,w2,w3,w12,w0,w1],[w4,w20,w2,w12,w0,w1,w69],[w10,w4,w20,w2,w12,w0,w1],[w4,w20,w2,w3,w43,w0,w1],[w52,w4,w20,w2,w3,w0,w1],[w20,w2,w12,w57,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1031 [9900950445739274932,13219155189874024342,4465747521045630857,9358902244962560391,17890697430924391224,576487179388314664,13092723563137892624,10405011170777368581,16107238850893394718,4464869596438677825,11190187477402589282,9275572309350615883,7079081882703617928,6960603905483237480,5407498828366346395,7509597386316355083,17489515809270796166,2382698094795629139,3949412648632578321,10676895751086682982,16087207449627562016,4463265907870739571,1203796405291518935,9956881401800894721,15194901124451205385,3919033360699515191,432544235266513937,244936976038137862,4878796141811671856,17470064593607284085,13203211768697391165,8147859453953487028,4764369015070167698,5423654127729052491,2965902243527672843,13533843548322297378,811987906435171397,16088463960372947723,12991674036970080848,5022916274094727871,4913140409823872091,4052672023275757387,9502410761893568324,8104295637744607046,6174771211183026961,505255846163809247,4465745499887051063,2166827474244014504,4468135846186490146,2493060445951483714,13064610325961114081,5455190943819124912,13486948554563189589,17086085067732737860,5457151854087852303,16734797701434032052,4463366364523860244,7422657722270479369,5407498358281407500,13976989549800788235,3992001678953483408,16086703796523209695,12876552850573276051,12731872629439017654,3128642230293976754,16334718436262001451,1173537294273950513,9502337463621988545,13020699339491688647,7587170140873945268,9801627398353488278,7364372208264353809,1737837056925884205,805655960424035808,17429775031361342269,4148905439642509187,13348095031464156958,16376288723993638880,10655456511270264385,16149415218146524669,12912712055789892673,135985682091737570,17339948367168451614,2162572254174230845,4464530892299264479,16069305123703106441,13372277256391357091,3117688175912551858,12948741036849734623,409828677981765683,12695616623548974512,2158530299621914082,4265671581957308510,2173899543483167547,17600595349329357659,1383137378956499517,4465217735516615475,5282967683814645642,1980254805107114996,14003297031484979124,10819539930165010211,2047217395054801436,17515365460998380530,10561214440178248253,810067457961034688,2428530473344961887,16088743204448976377,16121265957427463091,12961281928404078243,4559230377098270196,4464223112714207928,2180221900574028891,7035]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w4,w2,w12,w0,w1,w128],[w48,w4,w2,w12,w0,w1],[w4,w20,w2,w43,w12,w0,w1],[w4,w20,w2,w12,w0,w1,w121],[w105,w4,w20,w2,w12,w0,w1],[w52,w4,w20,w2,w12,w0,w1],[w2,w3,w12,w57,w0,w1],[w4,w2,w3,w12,w0,w1,w35],[w7,w4,w2,w3,w12,w0,w1],[w4,w2,w12,w0,w1,w69],[w10,w4,w2,w12,w0,w1],[w4,w2,w3,w43,w12,w0,w1],[w4,w2,w3,w43,w0,w1],[w4,w2,w3,w12,w0,w1,w121],[w105,w4,w2,w3,w12,w0,w1],[w52,w4,w2,w3,w12,w0,w1],[w52,w4,w2,w3,w0,w1],[w2,w12,w57,w0,w1],[w4,w12,w0,w11,w1],[w4,w2,w12,w0,w1,w35],[w7,w4,w2,w12,w0,w1],[w4,w2,w43,w12,w0,w1],[w4,w2,w12,w0,w1,w121],[w105,w4,w2,w12,w0,w1],[w52,w4,w2,w12,w0,w1],[w166,w48,w4,w2,w0,w1],[w14,w48,w4,w2,w3,w1],[w14,w4,w20,w2,w3,w1,w69],[w10,w14,w4,w20,w2,w3,w1],[w4,w2,w3,w129,w0,w1],[w4,w2,w129,w0,w1],[w10,w4,w275,w2,w3,w0,w1],[w357,w4,w20,w2,w3,w0,w1],[w4,w20,w2,w3,w141,w0,w1],[w7,w48,w4,w2,w3,w0,w1],[w48,w4,w2,w3,w141,w0,w1],[w4,w2,w3,w141,w0,w1],[w52,w48,w4,w2,w3,w0,w1],[w48,w4,w2,w3,w11,w1],[w48,w4,w2,w3,w25,w1],[w19,w48,w4,w2,w3,w1],[w10,w48,w4,w2,w3,w0,w1],[w176,w4,w2,w3,w1],[w63,w4,w20,w2,w3,w1],[w4,w20,w2,w3,w11,w1,w69],[w10,w4,w20,w2,w3,w11,w1],[w176,w4,w3,w0,w1],[w177,w4,w2,w3,w0,w1],[w19,w4,w20,w2,w3,w1,w35],[w107,w4,w20,w2,w3,w0,w1],[w7,w13,w20,w2,w3,w0,w1],[w13,w20,w2,w3,w0,w1],[w7,w4,w2,w3,w0,w134,w1],[w4,w2,w3,w0,w134,w1],[w4,w20,w2,w3,w15,w0,w1],[w19,w7,w4,w20,w2,w3,w1],[w4,w20,w2,w80,w3,w1],[w138,w4,w20,w2,w3,w0,w1],[w138,w4,w2,w3,w0,w1],[w91,w4,w20,w2,w3,w0,w1],[w557,w10,w4,w2,w3,w0,w1],[w4,w20,w2,w218,w3,w0,w1],[w52,w10,w4,w2,w3,w0,w1],[w4,w20,w2,w130,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1051 [12961164028163765215,17518927387734983,16405441310537679332,3539269674673762305,10655291985234539487,12712041018194345468,1780011998155620874,17904691408486874611,1201056659161217597,14450430494294752755,17959775544364711411,2158381570207757279,5827424008337093742,13238245011576131065,12961223373968344049,4463545186256204877,13000765897346604011,16111100742598902357,17565128318129140163,11897932442618532504,14645134276016690612,17310713432964286735,4323706085104901181,4765143979293344704,43056617092311915,17447808305104024518,4463675916775578429,16128830585786201756,16135058211592862659,14114118770479869379,18229722734886379369,4464387404146346827,4412950201687034653,4463235494922740191,4598109041631989837,10446485388758217625,2048790245901464923,3601788994989708255,12411344177073289151,17924164493041810934,16108599610617855293,5407428196171644867,17543545616357853312,14547153583221832765,4558987396221354945,15267056805414126264,5463956246243827530,1980311818199684063,18434323909797860319,16419872983307980349,1980206608310728369,3580841834897847419,12978038336520303646,16419911202188107313,16357081422384479732,2162060199326588433,4027307836616982588,16419922909956407601,11023373585400733257,16090468523422323627,16099031677816342497,13032922493298277347,18320079113879895542,14475096008746398687,3730043323520269823,3404155478349837073,1147641589437250620,11808242776027720521,14047817249967848455,4340365114224275683,4916922812548428740,16085732227475485632,14106175362165388211,16109643911986494963,17572830501737985507,17853358557901833156,2251222643963576472,17722754210894951391,11114310913981455901,14500552027727328223,2180236738224200849,3679491695899980256,17572774167787281923,813777437492790422,16144080047634379743,18429802531774304402,16148951672420536125,16437633159282947137,18175487124607049217,5960826987109610463,16092972375546065887,16122673294760446627,14933356423626738851,2025663067670185476,16076830735428422475,10391603000672111059,128867023017867529,216529737348022544,3538025494382632720,16083217606052528579,1953493070982103027,2182520951701838865,14696443915923480641,5616552020063159524,8584443043377127952,2451329365317644561,2327783784667153631,3594225506460959967,3580841235585044483,16365555355209544734,16109488037434537137,7350831412271772676,5786546207472360944,6598270293772357112,6176129296018193909,6075553858266391519,2181631966684605195,3110655414064301023,4952636825531664596,12683368338571976635,10398231773587437141,16203421428986694411,4465776762130817121,459497414127909196,9494677934168056799,16108255325174119929,3171905917171120132,16078716101899197235,8152430067125010161,4466533849592885345,12731874844444925178,15009918981131757060,17420416597065349404,14466056538329919565,14437482629460412088,3043854768559575729,17296086729594111199,1005608796006702909,2388405295177685]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w83,w2,w3,w8,w11,w1],[w83,w2,w3,w0,w33,w1],[w2,w3,w362,w0,w1],[w7,w83,w2,w3,w0,w1],[w10,w83,w2,w3,w0,w1],[w83,w2,w3,w8,w0,w1],[w4,w2,w3,w23,w11,w1],[w63,w4,w2,w3,w0,w1,w35],[w107,w4,w2,w3,w0,w11,w1],[w4,w2,w3,w94,w11,w1],[w4,w2,w3,w0,w33,w35],[w7,w13,w2,w3,w0,w11,w1],[w13,w2,w3,w0,w11,w1],[w4,w2,w3,w15,w0,w11,w1],[w7,w4,w26,w2,w3,w11,w1],[w4,w26,w2,w3,w11,w1],[w63,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w8,w11,w1],[w7,w4,w2,w3,w0,w33,w1],[w7,w4,w2,w3,w0,w33],[w149,w4,w2,w3,w0,w1],[w63,w4,w2,w0,w1,w69],[w63,w4,w2,w3,w8,w1],[w91,w4,w2,w3,w0,w11,w1],[w4,w2,w3,w375,w11,w1],[w4,w2,w3,w0,w558,w1],[w4,w2,w130,w3,w0,w11,w1],[w149,w10,w4,w2,w3,w0,w1],[w10,w4,w2,w3,w8,w11,w1],[w10,w4,w2,w3,w0,w33,w1],[w2,w3,w0,w29,w11,w1],[w74,w4,w2,w3,w0,w1],[w4,w2,w3,w8,w0,w33,w1],[w2,w3,w8,w29,w11,w1],[w4,w2,w3,w8,w21,w11,w1],[w4,w2,w3,w8,w11,w31,w1],[w74,w4,w2,w3,w8,w11,w1],[w74,w4,w2,w3,w8,w1],[w74,w4,w2,w3,w11,w1],[w4,w2,w3,w8,w33,w11,w1],[w4,w2,w3,w0,w559,w1],[w4,w2,w3,w0,w33,w21,w1],[w40,w4,w2,w3,w0,w33,w1],[w4,w2,w3,w0,w33,w220,w1],[w4,w2,w3,w0,w220,w1],[w149,w4,w2,w3,w0,w33,w1],[w4,w2,w42,w0,w1],[w4,w2,w3,w87,w0,w1,w35],[w7,w4,w2,w3,w87,w0,w1],[w10,w4,w2,w87,w0,w1],[w142,w4,w2,w3,w0,w1],[w17,w2,w3,w0,w23,w75,w1],[w17,w2,w3,w0,w75,w1],[w2,w3,w0,w23,w75,w1],[w14,w4,w2,w3,w23,w1],[w7,w4,w2,w3,w0,w23,w1],[w4,w2,w3,w23,w25,w1],[w19,w4,w2,w3,w23,w1],[w4,w2,w3,w0,w23,w89,w1],[w4,w2,w3,w0,w89,w1],[w142,w4,w2,w3,w0,w23,w1],[w4,w2,w3,w0,w23,w69],[w10,w4,w2,w3,w0,w23,w1],[w10,w4,w2,w3,w0,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 1086 [1321555734570447419,12819216298625407812,2572597772486910901,2459724244538048833,16216883793542428135,16334802899636804443,816195223845725117,2157810120201558795,1503995685318109999,13093190355667252657,2158091595536315056,16335039022406939695,3110680208593591793,1948716251908627259,3106201386247484427,8192864775750922930,2162366050125274946,6581852556633468935,13868013576369890828,13501579605788952432,98830639177618225,17755214159984661296,1258512399781674949,15366551641281919924,15570315403712585556,17344999019196297653,13514663990637850397,5617194989230209835,6719640415577815969,17872519586881860308,1972943841305346381,1275011000093765943,16132261038555927296,1503927076185644820,18308504069130286009,6223976583751765789,17387825572097160720,16100735841858864755,15081982792408875044,16073995737106959222,813768494263179761,226064946548460299,16356267557196522032,351125155631738833,8646119447819451682,2656885680938242530,17808604439837288037,3445959936160485149,17895992609956191607,2473913614439957069,12837061253153370114,10561894824220602548,15352198943163310626,2656969261036279007,10531389411914087721,15175200961748398743,3106178842494188475,6031229410634181435,2656854653392696603,5616187423499466074,10531956214228257714,3540306522546569334,4297082718224069431,12941161694991705968,5620477900033159990,13059097673551950690,16069717951305872721,1309968833021963556,5930668835659588831,1962375702896762651,17459881061699818719,7166674922281760357,17519810911016590838,4477949383217756221,2306740215883971443,2543955941126207291,12804410091896869879,10620441408923021492,17516581920599728786,16085506904034779725,2851396824436141844,14726988533307493154,8543977145426398706,5921655817875452534,1025452801010115807,2166767012077089255,17453733280676192743,3809957658721665869,2900403892509794117,7349881973709767135,16090062269326718816,5425574546874873652,16300623997108684928,3119820144621211121,2253405560408589236,13649211157768981464,16125206580539898731,4925607259595994132,3809811927605654751,5618383333735920317,4277034596094500851,4266120449959607131,16073475074141406267,5347144127041378594,17429056933144485700,23729609566519410,4260516689013523679,8299555842667787487,16655000373711803153,3809832149035704099,10686470465510460924,2461679326132777762,9358396797752762231,5616732340067950408,813781552277544851,5468581560867177695,17447613872476446475,10409638380365321037,18317510952688606985,4962722874761614669,5616589530043977200,2461073996127535172,17604000515351558409,10913026741432430025,2688069830713708688,16078460017646772959,734769576027460]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w4,w2,w3,w8,w0,w23,w1],[w17,w14,w4,w3,w1,w35],[w17,w14,w4,w2,w3,w1,w69],[w17,w10,w14,w4,w2,w3,w1],[w17,w19,w4,w2,w3,w1,w35],[w17,w107,w4,w2,w3,w0,w1],[w7,w177,w4,w2,w3,w0,w1],[w17,w7,w13,w2,w3,w0,w1],[w17,w13,w2,w3,w0,w1],[w17,w4,w2,w3,w15,w0,w1],[w17,w19,w7,w4,w2,w3,w1],[w4,w2,w3,w0,w263,w1],[w17,w91,w4,w2,w3,w0,w1],[w142,w10,w4,w2,w3,w0,w1],[w17,w4,w2,w130,w3,w0,w1],[w17,w2,w3,w0,w29,w1],[w4,w2,w3,w264,w0,w1],[w4,w2,w3,w201,w8,w1],[w4,w2,w3,w103,w0,w1],[w10,w40,w4,w2,w3,w0,w1],[w4,w2,w3,w172,w0,w1],[w10,w4,w2,w214,w3,w0,w1],[w107,w14,w4,w2,w3,w0,w1],[w14,w7,w13,w2,w3,w0,w1],[w14,w13,w2,w3,w0,w1],[w14,w4,w2,w3,w15,w0,w1],[w14,w7,w4,w26,w2,w3,w1],[w14,w7,w4,w2,w3,w8,w1],[w14,w91,w4,w2,w3,w0,w1],[w90,w10,w4,w2,w3,w0,w1],[w560,w10,w4,w2,w3,w0,w1],[w14,w4,w2,w130,w3,w0,w1],[w10,w14,w4,w2,w3,w8,w1],[w36,w10,w14,w4,w2,w3,w1],[w41,w14,w4,w3,w1],[w7,w4,w2,w3,w50,w0,w1],[w10,w4,w22,w2,w50,w0,w1],[w10,w4,w2,w50,w0,w1],[w4,w2,w3,w346,w50,w0,w1],[w347,w4,w2,w3,w50,w0,w1],[w18,w4,w2,w3,w50,w0,w1],[w4,w2,w3,w50,w8,w0,w1],[w4,w2,w3,w8,w265,w1],[w10,w276,w4,w2,w3,w0,w1],[w7,w13,w22,w2,w3,w0,w1],[w13,w22,w2,w3,w0,w1],[w4,w22,w2,w3,w15,w0,w1],[w10,w7,w4,w22,w2,w3,w0],[w7,w13,w22,w2,w3,w0],[w7,w4,w22,w2,w3,w15,w0],[w18,w7,w4,w22,w2,w3,w0],[w78,w4,w2,w3,w0],[w108,w4,w22,w2,w3,w0,w1],[w4,w22,w2,w3,w188,w0,w1],[w19,w4,w22,w2,w3,w8,w1],[w22,w2,w3,w8,w0,w29,w1],[w22,w2,w3,w0,w29,w1],[w4,w22,w3,w8,w0,w21,w1],[w4,w22,w3,w0,w21,w1],[w4,w22,w2,w3,w0,w31,w1],[w4,w2,w3,w94,w25,w1],[w4,w2,w3,w0,w366,w1],[w4,w2,w80,w3,w0,w1,w35],[w4,w2,w3,w0,w207,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 781 [73877789824210143,8150709242172475183,312119959019331063,6115611512838049264,17673496098828743413,18015770365756728653,3809957658723668525,16070062690377003140,12733161951310399316,6720131863873340496,13282486853359760724,18139287521038562998,4633633946442110285,11911440485911391104,6115637147064403167,12734865688264122922,5616589117190245876,7908929152263151701,5958340066330347367,7299770817102955743,816061014356077363,7763419941601260811,13957529817394131891,5407632716129942732,1265952471205631199,17371396674110591889,3545202694313810743,813774720983244337,17344683454528115935,13971235391266358573,10599662874474663420,454293969404504977,5442873446903969935,10317208080383429387,10464557070971981304,6115660779105869715,16121562532953806036,13104270747222200932,6146644020692908978,18137327497457405371,1590693356164040269,7429574126481781901,8530662126491328286,10373283032102827149,5618019794250161976,3579330696695608165,17601442918233408256,8284142156012381212,9677659963240309983,2751528602864024,5407011193823660182,9880327528010844177,8156424713817122015,16106181021073510879,13339092319767337060,7268541950981792991,16085501979788456333,3674957591119904356,4490952178780331047,6148810205962482955,5455190943822401012,13069714765952396789,5971597843451141973,16529668554945986661,5617877762358726833,16093252934927602951,5617493452807759954,16079906722606830871,6814473169942971252,17307902206843150414,9247946061656377165,17526780830516983346,13066467985318995533,3725518315837607410,14208282239787797275,1114445150525150571,230690692658058582,3682929506704794079,16133351773661777393,17679837310302943604,18253898306986104397,1536626564724221229,9684763619762444081,16089966975625770168,10453137314190504544,9321139951408604051,12806006596025742559,5412001891444715700,9359548754208083723,31784003944]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w19,w277,w2,w3,w0,w1],[w19,w4,w2,w151,w0,w1],[w2,w151,w561,w0,w1],[w562,w4,w2,w151,w0,w1],[w7,w78,w4,w2,w3,w0],[w106,w7,w13,w2,w3,w0],[w106,w7,w4,w2,w3,w15,w0],[w106,w18,w7,w4,w2,w3,w0],[w7,w13,w2,w3,w15,w0,w1],[w13,w2,w3,w15,w0,w1],[w18,w7,w13,w2,w3,w0,w1],[w18,w13,w2,w3,w0,w1],[w40,w7,w13,w2,w3,w0,w1],[w40,w13,w2,w3,w0,w1],[w7,w13,w2,w3,w0,w39,w1],[w13,w2,w3,w0,w39,w1],[w59,w7,w13,w2,w3,w0,w1],[w59,w13,w2,w3,w0,w1],[w7,w13,w26,w2,w3,w0,w1],[w13,w26,w2,w3,w0,w1],[w55,w7,w13,w2,w3,w0,w1],[w55,w7,w2,w3,w0,w1],[w7,w268,w13,w2,w3,w0,w1],[w262,w7,w13,w2,w3,w0,w1],[w7,w13,w2,w3,w0,w25,w1],[w19,w7,w13,w2,w3,w0,w1],[w10,w7,w13,w2,w3,w0,w1],[w7,w13,w2,w3,w8,w0,w1],[w36,w7,w13,w2,w3,w0,w1],[w55,w2,w3,w0,w1],[w13,w2,w3,w0,w25,w1],[w19,w13,w2,w3,w0,w1],[w10,w13,w2,w3,w0,w1],[w13,w2,w3,w8,w0,w1],[w36,w13,w2,w3,w0,w1],[w18,w7,w4,w2,w15,w0,w1],[w40,w4,w2,w3,w15,w0,w1],[w4,w2,w3,w15,w0,w39,w1],[w59,w4,w2,w3,w15,w0,w1],[w4,w26,w2,w3,w15,w0,w1],[w7,w2,w3,w15,w54,w0,w1],[w19,w7,w4,w2,w15,w0,w1],[w10,w7,w4,w2,w15,w0,w1],[w7,w4,w2,w3,w150,w0,w1],[w186,w7,w4,w2,w3,w0,w1],[w2,w3,w15,w54,w0,w1],[w19,w4,w2,w15,w0,w1],[w10,w4,w2,w15,w0,w1],[w4,w2,w3,w150,w15,w0,w1],[w4,w2,w3,w15,w0,w271,w1],[w221,w4,w2,w3,w15,w0,w1],[w186,w4,w2,w3,w15,w0,w1],[w111,w4,w2,w3,w15,w0,w1],[w4,w2,w3,w15,w8,w0,w1],[w36,w4,w2,w3,w15,w0,w1],[w18,w7,w37,w2,w3,w0,w1],[w7,w37,w2,w3,w0,w1],[w90,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w70,w0,w1],[w18,w7,w4,w2,w3,w9,w0],[w18,w40,w4,w2,w3,w0,w1],[w18,w4,w2,w3,w0,w39,w1],[w59,w18,w4,w2,w3,w0,w1],[w18,w4,w26,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 915 [9287179999718191285,3110600519361673318,1258194315565708568,9804644837876663911,6576021011471370007,5902088634638222772,1177046674759899934,9300364816350187777,17719216975287685400,17331223034289583949,16596473670631168077,5620057887561358833,17705857773704926711,9574465549444790349,16139543740394524148,3311653604543346052,9574648390500611527,5818563537308352439,4994411047542278957,13368055864553766837,18139298103527230975,9043494908110555213,1151611221648564959,6363014354995383800,16739312173763059707,13646715863154263263,13477389070506195679,10727338252162096923,6435068362819846387,16081184723817520939,17699674007942263444,11311830142029625677,13372558974381367775,1061678729487780699,13525077779518542932,14505526725606723058,16090602003860086715,13192415481519013268,13482455379200572339,1895435609111735227,13069692113605344187,3048364797414428155,16093065650343146207,14919106933096837780,6507126025577188851,14433463568771532116,17572858025102073643,8812966560892276220,13449120241061242079,6569476757747053919,16551490272628124589,15601841279997964977,10727426213111054266,526344620916493816,6559297143117407455,1969215794104730847,6603648463860765919,12951407907518632975,16103269161175240187,8277592260787027364,14433473464387522047,5616755665623102687,9019376069943549865,5801444648606889341,14505518534677028685,17335726335749367007,17641953505311660877,11880420305922939213,5618771259433280186,7268674893520363376,6785793633367248371,3119672884594980063,13527453988083665678,13487079178628713396,7732112893107186475,5617161961669901141,16072832203538751355,16080994840484337844,3110785763492362244,795777842628179167,13309508356289319979,7124460600594783163,12949220411963519672,12732718164441673909,1504005761810777525,17491053923396898298,6173113431938272077,5021707879102670267,13528167726287425467,13093288888076318034,9607791793205734325,13033232938403290984,17873746726657253262,13160044894722323084,5618271656230792691,14186120540741492524,8799467184424088276,5616467912308219707,18091940802278692972,13151319606795981791,14186212336885170101,5618693868834053912,9574486269220937500,10917600400072151770,5616558030481245407,13092737835576794056,14186333626051835314,18427538766593281530,18285985901004573773,18090201039132159053,3264531201497180971,17832230629194061023,15339063853124639821,13857003022636043765,10182066450105783519,9851776831762288119,17908648915452336523,5618673241929141325,14793746148336020925,15946673973139918728,5616768148346523123,6651239263564150749,17837999408374144824,12742054946940124493,7753057669871886129,14186106890701069060,15339063853117754864,2051440542598832697,5959241786639891648,14140733006765416317,6578452083630234619,17646474618639952731,7745714131920969293,12830292903796104027,9574555148704079701,16085139193991066045,4069526959048212100,13712884604743863795,16492173374177881592,5618646498085518844,16018724787860872014,5618387036467879835,4145525497618447198,5618457405118407903,13250961943356193646,40581927713]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w40,w7,w120,w2,w3,w0,w1],[w7,w120,w2,w3,w0,w1],[w40,w7,w4,w3,w0,w21,w1],[w7,w4,w2,w3,w0,w21,w1],[w7,w4,w3,w0,w21,w1],[w7,w4,w2,w3,w103,w0,w1],[w40,w7,w4,w26,w2,w3,w1],[w40,w7,w4,w2,w3,w39,w1],[w40,w4,w2,w3,w39,w1],[w19,w7,w4,w2,w3,w39,w1],[w269,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w8,w39,w1],[w4,w2,w3,w8,w39,w1],[w7,w216,w2,w3,w0,w1],[w7,w4,w117,w3,w0,w1],[w7,w4,w2,w3,w42,w0,w1],[w7,w4,w2,w42,w0,w1],[w59,w7,w4,w26,w2,w3,w1],[w59,w4,w26,w2,w3,w1],[w7,w4,w2,w3,w88,w0,w1],[w7,w4,w26,w2,w3,w25,w1],[w19,w7,w4,w26,w2,w3,w1],[w7,w4,w26,w2,w3,w8,w1],[w36,w7,w4,w26,w2,w3,w1],[w4,w2,w3,w88,w0,w1],[w4,w26,w2,w3,w25,w1],[w10,w4,w26,w2,w3,w0,w1],[w36,w4,w26,w2,w3,w1],[w82,w7,w4,w2,w3,w0,w1],[w82,w4,w2,w3,w0,w1],[w7,w4,w136,w2,w3,w0,w1],[w4,w136,w2,w3,w0,w1],[w7,w4,w2,w3,w8,w25,w1],[w7,w4,w2,w3,w0,w64,w1],[w7,w270,w4,w2,w3,w0,w1],[w187,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w80,w3,w0,w1],[w108,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w188,w0,w1],[w19,w7,w4,w2,w3,w8,w1],[w36,w19,w7,w4,w2,w3,w1],[w10,w7,w4,w2,w3,w8,w0],[w7,w2,w3,w8,w0,w29,w1],[w7,w2,w3,w0,w29,w1],[w7,w4,w3,w8,w0,w21,w1],[w41,w7,w4,w3,w8,w0,w1],[w41,w7,w4,w3,w0,w1],[w7,w4,w2,w3,w0,w31,w1],[w7,w4,w126,w3,w0,w1],[w7,w4,w2,w3,w102,w0,w1],[w563,w4,w2,w3,w0,w1],[w146,w4,w2,w3,w8,w1],[w2,w3,w0,w29,w25,w1],[w2,w3,w8,w29,w25,w1],[w4,w2,w3,w8,w21,w25,w1],[w2,w3,w0,w64,w25,w127,w1],[w2,w3,w0,w25,w127,w1],[w2,w3,w0,w64,w127,w1],[w4,w2,w3,w0,w64,w161,w1],[w4,w2,w3,w0,w161,w1],[w82,w4,w2,w3,w0,w64,w1],[w4,w2,w267,w3,w0,w1],[w4,w2,w80,w3,w8,w1],[w368,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 979 [16076528764649862587,5412008303257137396,16018740601930079067,16094558209460384555,13168107357100438004,3408654546234110181,3692755919979208470,6994501657995613407,4463283695262930143,7148044798535791605,16110501362731666230,7017211711191907458,9332933958586242271,13271533449043566487,16074179260281815775,17644909061337100948,3976554560919756567,1438020056338461919,1942423210309383391,17644851680474035423,11407038907185376764,9449049956257713650,2505372740329797938,2662998707330127071,6994412737882545979,13059144207753703974,16081047342118818016,12760792502673208516,12762782292318746037,7383195153660244197,14920987750784505015,7016907917419220468,4464691068263245023,2157230678880035525,2270622721283317563,6773014576100315871,423110070040321824,16094824870626702260,17393005078340773125,10402743418396700765,17644875877782783455,15081981232226979319,16073654591320724703,26442231360388101,2161469294458111455,16076560178019163995,16098994216165562052,16167349934718054802,5618504821446880753,11880457867980381066,16082687756204208569,18289600891177533428,813756574875745053,4331961498820178655,6769785893511861213,3320018900084317441,1239365246508195635,2158723066872328467,13215303027065756555,16130290713183510357,1576060986922570773,16090036975271207093,6771611824081671957,11880233106415883232,13021193909504663038,3715581902322709680,17573570283477113145,17813736930050937181,13165392907347136861,17679742835682041715,18036339277266131245,9345354010149393887,18236727505752692191,8885038040555359309,13056256191911584539,17679759961243377541,15339009140969213517,6723295598639788580,7142904026078654498,17519738458518238431,5616884931250872669,16078432495323782075,17644878710376971154,1323477910964362045,13714550542803580245,4674936188031417138,665958399801209883,3698900455904335211,3473894429207945059,14177071794300383,16077373430584702560,16074486292712468579,1602703243602689557,17772012638940111154,8578728555480926253,17592712728405733856,18380842741406913117,3585466619733465933,3310493300407263090,10405009146011496457,13853565049886022684,9300271293118094849,16096531318568384097,1231776138082645797,12948894236541696887,3653319983228957499,13066860844859765547,18387629601680207347,12912694712291698143,3310679243588951857,4263621899229454267,12951141672677522011,12876830247440593846,12731872631512621747,15975076274263272690,13413372718303016630,13092780859404237755,13557488210442106290,16085640656775852515,103967559604107557,17369058899760253975,10432924291326636381,6770987661687944716,2728917565986782178,8168951118403100154,2549989706631787697,4117024627132681714,3580965686574195456,3703702938839097886,5422580998776769299,15608195309789259,578]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w4,w2,w137,w3,w0,w1],[w4,w2,w3,w266,w0,w1],[w41,w19,w4,w2,w3,w1],[w19,w4,w126,w2,w3,w1],[w91,w147,w2,w3,w0,w1],[w272,w91,w4,w2,w3,w0,w1],[w91,w4,w2,w3,w0,w273,w1],[w274,w91,w4,w2,w3,w0,w1],[w91,w4,w174,w2,w3,w0,w1],[w4,w2,w3,w0,w245,w1],[w18,w111,w4,w2,w3,w0,w1],[w111,w10,w4,w2,w50,w0,w1],[w10,w4,w2,w3,w564,w0,w1],[w111,w10,w4,w2,w3,w73,w0],[w111,w108,w4,w2,w3,w0,w1],[w18,w10,w37,w2,w3,w0,w1],[w10,w37,w2,w3,w0,w1],[w18,w10,w4,w2,w15,w0,w1],[w10,w4,w2,w3,w70,w0,w1],[w18,w10,w4,w2,w3,w9,w0],[w18,w108,w4,w2,w3,w0,w1],[w162,w18,w4,w2,w3,w0,w1],[w108,w10,w181,w2,w3,w0,w1],[w10,w181,w2,w3,w0,w1],[w10,w4,w2,w137,w3,w0,w1],[w10,w4,w254,w2,w3,w0,w1],[w108,w10,w4,w2,w0,w31,w1],[w10,w4,w2,w0,w31,w1],[w10,w4,w2,w255,w3,w0,w1],[w10,w4,w256,w2,w3,w0,w1],[w10,w4,w2,w102,w0,w1],[w4,w2,w3,w369,w0,w1],[w10,w2,w3,w8,w0,w29,w1],[w10,w2,w3,w0,w29,w1],[w10,w4,w2,w3,w0,w21,w1],[w41,w10,w4,w2,w3,w0,w1],[w10,w4,w2,w8,w0,w31,w1],[w10,w4,w2,w117,w3,w0,w1],[w10,w4,w126,w2,w3,w0,w1],[w2,w3,w0,w29,w21,w1],[w41,w2,w3,w0,w29,w1],[w2,w3,w0,w29,w31,w1],[w36,w2,w3,w0,w29,w1],[w209,w2,w3,w0,w1],[w4,w2,w3,w0,w21,w31,w1],[w112,w4,w2,w3,w8,w0,w1],[w4,w2,w3,w0,w21,w62,w1],[w112,w4,w2,w3,w0,w21,w1],[w112,w4,w2,w3,w0,w1],[w4,w2,w3,w119,w8,w0,w1],[w41,w4,w2,w3,w0,w31,w1],[w4,w2,w3,w119,w0,w1],[w2,w3,w8,w0,w31,w77,w1],[w72,w4,w2,w3,w8,w0,w1],[w2,w3,w0,w31,w77,w1],[w4,w260,w2,w3,w0,w31,w1],[w4,w2,w3,w0,w31,w62,w1],[w370,w4,w2,w3,w0,w31,w1],[w72,w4,w2,w3,w0,w31,w1],[w72,w4,w2,w3,w0,w1],[w372,w4,w2,w3,w0],[w4,w2,w3,w349,w0,w1],[w183,w2,w68,w3,w0,w1],[w4,w2,w68,w3,w101,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 954 [879076090810403659,14523631560644571916,5413931905206948032,16093417494706604811,1397861248356424469,12740998017456902883,2382987911985434833,4112234451203223825,12877291847496883987,17453101205217787839,18112103673430487901,1395541687546275086,17560157129857687323,3882010887895602013,17813389589154750342,6770939797593342813,13885917841211836547,905444923621126336,10991112652967052806,17875685715963622879,7724289224899924829,18101619840709254644,3101585049791611741,3881869075465207147,16077335539444742109,6769669683348157378,8108888590627909043,16123834377462297372,8230478536404599109,15214519495874010608,6770972784620494334,6043602123674083124,16101422231367998971,1007633437724233797,1006188038712374134,13633158818283511670,3110663727844864957,8448183585301277531,683471777013106562,17981797935056093224,10963465689970469933,10608373053823398786,2742118528095243065,1813239210018587359,14959882571974661087,5959465030999900310,2368764498600051423,17449327755829801241,5412061977531458156,13278264315968441115,3459760162537879680,6980354790056494696,1006190933664194359,4268063718540304246,15194954595193369267,1366066168050344627,579130563916652423,17321933793250782706,6770655394216762669,7850117295079743380,7623518800243181577,1953211184340689887,15122808676323483443,5034790557830001073,16072028434413722426,12996810951141710372,12733177199909481323,3908547597477165904,16098991096603259755,4463545636045435173,6770798530352868678,7868648484903793604,15038985032879916511,4275443316530303158,3115291561437150011,3725386545787614549,16335993276640598875,5616518398796161201,13106233741332405111,1829551181188166113,10379704526628013535,17608505296093155347,16072454670115554783,18114567949032461427,4128405626546833213,7359726425507880851,8421463530190979266,17569068868232498681,905519316780495965,14497656051578663693,6768976639583236608,5423562234436784917,6769069188088285963,8590830552461934642,2670056999910270499,16084334641543453549,6772646239342033989,3845500922119839509,6770833155656376171,17678281288545147748,3110700136974214493,14709678537021185981,3845494112441627615,17542610737438479839,878770778443670621,1996605339572569195,18182684559600005682,5450866224204289853,5468880611655374303,14715849954257264459,17060085174456154521,1515001618174860786,1505649117389513246,5423579826647065374,447045966711563,12818799696545022481,17830840907383332340,7340633562164197693,1975775232802577906,6328084307310654437,7724763640332519515]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w139,w4,w2,w68,w3,w0,w1],[w139,w4,w2,w3,w0,w1],[w4,w2,w3,w350,w0,w1],[w4,w2,w3,w81,w0,w1],[w4,w2,w81,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 1226) (nx := s15_x_5) (decHints s15_P 127 [4464023664871216565,813826816638967687,17971214849668310495,17906424281499739965,4944140918128666429,42386173440232267,17457225837759924241,6223394918965226781,1804023706305186571,2576654990947245824,127912524736414431,1432301114511803422,8529239219361412576,33090137177148]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (((s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2)) ++ ((s15_d_6_3 ++ s15_d_6_4) ++ (s15_d_6_5 ++ s15_d_6_6))) ++ (((s15_d_6_7 ++ s15_d_6_8) ++ (s15_d_6_9 ++ s15_d_6_10)) ++ ((s15_d_6_11 ++ s15_d_6_12) ++ (s15_d_6_13 ++ s15_d_6_14))))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 (LevelN_append s15_l_6_1 s15_l_6_2)) (LevelN_append (LevelN_append s15_l_6_3 s15_l_6_4) (LevelN_append s15_l_6_5 s15_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_7 s15_l_6_8) (LevelN_append s15_l_6_9 s15_l_6_10)) (LevelN_append (LevelN_append s15_l_6_11 s15_l_6_12) (LevelN_append s15_l_6_13 s15_l_6_14))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 815 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w2,w6,w5,w0,w1],[w110,w2,w3,w6,w0,w1],[w49,w2,w3,w6,w0,w1],[w20,w2,w3,w6,w0,w1],[w2,w3,w6,w0,w11,w1],[w17,w2,w3,w6,w0,w1],[w14,w2,w3,w6,w0,w1],[w22,w2,w3,w6,w0,w1],[w2,w3,w6,w0,w1,w35],[w106,w2,w3,w6,w0,w1],[w7,w2,w3,w6,w0,w1],[w2,w3,w46,w6,w0,w1],[w100,w2,w3,w6,w0,w1],[w2,w3,w97,w6,w0,w1],[w99,w2,w3,w6,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1012 [17725481268949416239,17658527256556992921,4539908868053733312,13749143036189725179,213022815719388356,12896673001600266060,18415193575724874799,4674930266676735987,835886446105901737,12267980938568941754,10518881483388593477,5166890231299549860,819268877368816731,13093566444705538234,5452253490701197495,12295577539967687243,18060085028576734415,3317922236500146904,6582973177028321131,11664523051711643087,6582913493794163467,18065151603633180367,5722848731413001238,8044114389978099893,5115578224016028083,5341176005847741765,2605419412088113842,4922204909648162587,12333866977472459291,7730981472191586843,3102746080998175259,2904578353042127646,8888407686303048251,13340290171365733999,2572594560172112675,12872326445823633954,4277691725674122016,9723873793855320610,2975629364189013307,804536375428345634,2685590420258955444,2460303443423808111,3129757903455209140,12842898637423167220,11487553391844609571,14491213762704123576,827432773076759234,13515077020559280923,3346028639026927345,8902907467873980204,12877746413210022815,12835788572426179575,16078594977659235361,16132139666067537376,6150403208207004088,10211008346767481748,12011298167072266715,4600980839327326964,18284068971635225586,13000561392414995696,4549749797031344967,11494691323931809107,18011501664463730110,2187492127616301909,13039350271041993039,10584900042453218277,13088275385639343445,2514507170134578512,14193188327419409125,5815566636200595941,17430349967814700965,9821013250011909895,17502531074744075700,5901318484356359652,11601799959523596430,2157423991993761627,2158633656434941744,17506884214849367904,1005216565444972573,13312112233937418438,3448901575376866184,3743123724046395135,9851777574896989525,13547354738996934741,11556048811855271349,2160302982714491386,2243269668159334913,16094558753823595297,11580085713733528321,6533067244744206859,16193288443044690522,2429045138691853216,9199342621114438111,837873647842208162,2281718600334748190,2572183389529156271,13843490990427332831,12024815563611093515,18060062718732988939,3317932861087279618,6178780346049299450,5815472671666316725,11580174843140827659,838198076793052074,6149020245885498718,5429463731641258463,6135403574449493173,11614688941313170933,17771003957833501610,11580174241938595721,5814351757142320414,31796747]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w2,w3,w6,w8,w0,w1],[w2,w3,w6,w0,w1,w189],[w104,w2,w3,w6,w0,w1],[w36,w2,w3,w6,w0,w1],[w34,w4,w2,w5,w0,w1],[w4,w20,w2,w3,w5,w0,w1],[w4,w2,w3,w5,w0,w11,w1],[w4,w3,w5,w0,w11,w1],[w17,w4,w2,w3,w5,w0,w1],[w17,w4,w3,w5,w0,w1],[w14,w4,w2,w3,w5,w0,w1],[w4,w22,w2,w3,w5,w0,w1],[w4,w22,w3,w5,w0,w1],[w4,w2,w3,w5,w0,w1,w35],[w106,w4,w2,w3,w5,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1024 [6563150601401925298,6337233053986017115,2431221537399706079,12634279180169324447,12806318412088956242,13282574016744989118,152542615584856993,12732153480099274234,6150539793531615985,2172236013251155291,2572595655606414639,2690133261958181605,12851396853196012347,6390425551314858933,2586514291523147019,6166949568150107365,13045614588796945400,502192408825780816,5643487665860229160,13093566869260673563,2573665497066401361,2573348837414116082,2356421324604938530,2451350370390267226,4261446403226974130,12850265482157861362,3539251124288764707,5919336664973589307,338870583259320917,11069357366732775440,12317874498616430601,2166567732726669791,12340122481508347968,8501301387731028511,3593599828088625408,913949253708152836,8157762611755818512,9190875592524672881,4767938907860749595,17378056974192989277,72640408232960797,1225198940487541025,16365502985967048985,1817045701622709631,6699934795121129241,2157562999673356124,2173847930314785092,14781395765264785101,10453578359288959262,3612189305284850914,17478216111493321362,2415603003325125661,4629736845844804129,773124418571964416,5832795128368924673,17366460713907651556,16212971788049444947,2674565844521710113,4322837460416408563,12331579259079376960,1004941254525583905,12902236934969029299,12902236943289617908,2157542117821582836,2387244648014942581,16119823402195171007,12876937106653314129,10635552615444910402,10804146025288397177,14036892299096355201,72640339643764034,13775404053996590065,11237350883628293624,4900386931363261612,6076567627239539712,612647882681024516,1157566408130494721,15785398598312591488,4901358296085961663,13038199910248209216,15208080704009460621,15208080368013800468,148768911843506432,16248988054230556434,7052435773770665393,7052470341058949402,6377114156419636220,9802087561815242075,9851633046495685368,17908996617001828491,10042853382301016043,7594909045365435487,16147677843739609273,710162380928040769,1156789245482923000,17890557705384363407,108227129707414707,9685024089253611550]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w7,w4,w2,w3,w5,w0,w1],[w7,w4,w3,w5,w0,w1],[w4,w2,w5,w0,w25,w1],[w10,w4,w2,w5,w0,w1],[w4,w2,w3,w28,w5,w0,w1],[w4,w2,w3,w28,w0,w1],[w4,w2,w3,w5,w0,w44,w1],[w4,w2,w3,w0,w44,w1],[w61,w4,w2,w3,w5,w0,w1],[w61,w4,w2,w3,w0,w1],[w24,w4,w2,w3,w5,w0,w1],[w24,w4,w2,w3,w0,w1],[w4,w2,w3,w9,w5,w0,w1],[w4,w2,w3,w9,w0,w1],[w4,w2,w3,w5,w0,w1,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1003 [17490135831191952884,17922762872225448976,7523712437737731869,8205296381927493259,1220774132673261580,411335377588920203,18207921942613919928,9673632976905224135,2161008601132499072,9358207475482825191,10044777720231501297,17992178788736241563,10054485737510508560,9358367225753799049,10961183734521531638,10020782643737786975,12758587292960472607,11173705214372548857,16108119673115745160,16107274393487116929,2161026194342804353,10511130079751430120,10511273310776428161,17730104118151542915,16121844801936089020,5627698491451756384,17645385987558691295,1377559809497344029,16081495619767441247,11068037948503881617,16265064458230504945,16106209758398941617,10511129433627692177,2159040574044203020,11212160008674285801,16112479848453140703,8133389906655948912,11068590708612790704,13832804270646435321,17907596055826881521,16071691186277963549,2158246626296983969,7395437831979654986,1005375326905038735,16081029060339149591,17012081461892610465,1661249581974756139,17449515656152097057,7052379859356021463,6897858741967265274,1554268652152328599,11664165876162079659,18348192135752053452,14564061800035383837,17560061943659749171,12902280404758383389,807467368727120692,10593347767128666595,16358232676990387091,4124859511836106514,16405262156564779947,16084102760100965154,3039686141673354673,4787571849046127538,1255129842802933441,2157554148581646625,1881926584343060952,13940629527687307743,2159671594725536530,1277647840661856155,2159495654122762719,12891288105539318251,824360266450291572,16244816395678850619,12816996538998992497,7429846405136465535,10520763539813525111,4229319859744344465,2553786369292992785,16085511027146500911,17370701599240950640,1236833973487921181,2158563285270650743,13970021037262364508,8103302889309948792,4501752939499518329,4261500059383723638,1362090474486228750,3110652428796749614,18067493786180723236,5120025161487658013,5120014101464756012,15776709905679965979,2160812391575920114,11664105460214129144,17636622891709567804,16135304540678245405,5418342582631399361,3545216040919838899,14114759321618626110,1351394465007329714,10310462564227558962,2158036950165110326,13032250890058669885,1040887553803889474,9874665391776266459,13113842550770825353,10489410237372596703,18280195678483102171,16089705543646760874,2157538277562287521,16076476248885419869,2160815086298331057,16099557196276037757,2160551204866619857,17129566500036778957,17634320116496440193,11201008313151720305,10213522329606582776,18084907546226570971,17926007513916133855,10213523500121921565,9861626285614697913,16104540074268549083,18001414586617528273,3323078052489702685,17913997833348964232,3117252196466788563,2157944988143574920,18384220932207773877,2158578733716896029,15123048094985478027,10054488918626262919,584519639519]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w27,w4,w2,w3,w5,w0,w1],[w18,w4,w2,w3,w5,w0,w1],[w18,w4,w2,w3,w0,w1],[w4,w2,w3,w5,w8,w0,w1],[w4,w2,w3,w5,w0,w1,w189],[w104,w4,w2,w3,w5,w0,w1],[w36,w4,w2,w3,w5,w0,w1],[w279,w4,w2,w3,w0,w1],[w4,w2,w3,w0,w261,w1],[w565,w4,w2,w3,w0,w1],[w4,w2,w3,w167,w0,w1],[w111,w4,w2,w3,w0,w1],[w34,w4,w2,w3,w0,w1,w566],[w34,w4,w2,w3,w73,w0,w1],[w4,w2,w3,w73,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1008 [1064119133951437700,9256014930145483160,1720901829182470297,9923833382122167800,9843608424516456079,14203782861114870703,12646831092779835272,16098712747109850619,2159407712471741361,17982744539833993452,2157995949275270685,16275877725106678766,12402340015896393919,12527726763825028881,15689091639295315851,17550396361355004090,2159679140559574301,16102893939934224147,2159689187716887729,15122978825753976828,15328486832893714314,11172213563565481466,3395143165551528877,16101760508707856267,18001414612655764977,13307463643896196381,9843652294692536808,13828297706037622939,10054489049998433779,2159625494224341176,16999949493731385231,16113630920000099765,13380967198082681585,2160586386370073113,2161430811498373071,17475640234736181247,18354720693339144107,13743274745948733485,11664300954908483358,3310711833741630967,206972266179911472,16083263298621943286,3517838523491122097,3323078052492942835,1767647320570994166,6580371686127929361,3310474766762198453,16073488980655542656,2441408592189856002,8591463871251845528,15000911741548258947,206917105569109601,9242145871886161951,3310295333483844319,9698933017325111585,9693524505771827078,12762841190256480991,1303147071125090185,16084451622634685154,1767214681990073553,148920059303212161,1359831002474686865,18019710349335408120,17466945067323339053,2441403289593782788,2467429226887909665,16082866502028571599,1797463356787782609,49551737778538513,216240587534546096,4908373919071077888,233626309940757675,4620194806778422094,3347427638701700100,13189764263204665163,8070749672487271232,8142793419613865728,811961276789294,7485314576961056247,5404513114214397799,16070538917505409760,4748839383486828306,4620255483716689950,3797408714701517828,1964486305865052939,10633059438191247796,10596987734435495987,13991596844583719699,1360952829982998530,12889384599859954864,2164173147883372557,2198286299442764612,72347865191829985,814225807664670,9851634119291887640,18084767758588056,282602414536880,16069456947556581384,651062066494193954,10058993775155448715,10055201253836841230,16072121174560377012,17634496210893058594,9558061126123234573,10052183870476193268,9223654639454414992,10055298318144670464,3312600423282028824,917190116578098,404038367]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w34,w4,w3,w0,w11,w1],[w17,w34,w4,w3,w0,w1],[w34,w4,w22,w3,w0,w1],[w34,w4,w2,w3,w0,w1,w35],[w34,w7,w4,w2,w3,w0,w1],[w34,w7,w4,w3,w0,w1],[w34,w4,w2,w3,w8,w0,w1],[w104,w34,w4,w2,w3,w0,w1],[w20,w2,w45,w3,w0,w1],[w2,w45,w3,w0,w1],[w17,w4,w20,w3,w0,w1],[w4,w20,w2,w3,w12,w0,w1],[w4,w20,w2,w12,w0,w1],[w4,w2,w3,w12,w0,w1],[w4,w2,w12,w0,w1],[w166,w4,w20,w2,w0,w1],[w14,w4,w20,w2,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 896 [1230344797027385408,1446803517663875088,8578781657383047489,17365882233735451361,135515005471777325,41342276627110144,5621123489577512449,3324467476066213379,12684676462955856353,16490849493726940685,1779731162242877704,9223460294642231326,3335068908194369552,10995740835227729920,1412153034677784,2512807065228939403,13310679099856052041,20460004427555224,576461856244858763,628673859050047616,9587588061196714241,9587588034044043999,2169647464218069912,10036474852829635295,5827455918272364872,9359093492641108360,1166690762094238545,3679458501404336863,17753527383457920787,1382027519538713133,16081026544075682527,16083249207416068208,1252614159758066738,10282258491219521009,7292136042455466721,16075603453354705249,5841601411300791858,7355353699114638171,76992275540940936,3312171984817009710,216334607668338819,4026397484564634368,16437633158036604384,18100775610169365297,17302279042890915715,17319440094858322717,16194437243934069549,3665696292269633846,233629405569833791,8516693659894910,3683385110062882592,3310216224547418935,16448547391142691955,144148471104155123,2607003850716656206,3544860908011662832,3313158675197795889,10116261179901023060,3665653019871207308,9524537359320548360,4818570134431872068,4818570139204759552,6774326478287863817,14136231070016942387,4900448438719431391,12341014144917091392,4818582484193817149,12901472950893101247,8501300777107407681,1194017515585057280,1526139753784685058,18066948787767816192,3689906024597300525,6137830503945048465,5971605236549571295,15277406286624665080,3754651699242151411,17368888933495948244,5971494947402069293,16514122664006311692,3558651873210618591,4398521793438302513,770866653902877152,8133223889609098240,14320169394585097,6774258428474818688,16362474855142196707,18149592548765892100,17609883057557354029,380758]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w4,w275,w2,w3,w0,w1],[w4,w20,w2,w3,w0,w1,w128],[w48,w4,w20,w2,w3,w0,w1],[w48,w4,w2,w3,w0,w1],[w4,w20,w2,w3,w11,w1],[w4,w20,w3,w0,w11,w1],[w4,w20,w2,w3,w0,w1,w35],[w7,w4,w20,w2,w3,w0,w1],[w4,w20,w2,w3,w25,w1],[w19,w4,w20,w2,w3,w1],[w4,w20,w2,w3,w0,w1,w69],[w10,w4,w20,w2,w3,w0,w1],[w83,w2,w3,w0,w11,w1],[w83,w2,w3,w0,w1],[w17,w4,w2,w3,w11,w1],[w14,w4,w3,w0,w11,w1],[w4,w2,w3,w0,w11,w1,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 865 [337852438378382512,2176440261478047755,16097604427050779108,2373400304728016738,17926806754030730208,361795419185055277,16079027086491010159,10116806611310741826,10097938842119108800,10096577800058580466,8371622584908898400,334161307244699186,3759927209478783503,3469511079267812063,16154940230254944991,2373592782381200145,7737992750767059979,18258401881581231104,7004102139356112429,5701825427373306721,10106994226357210951,17366373032614961396,630507671018075693,17514625253277838832,3635213643980478253,3335002679658230547,3976099638257390711,1288086534723859168,2698464474387388183,12970898021395362527,1964667979332432929,6787123847388922292,2442972107378208247,6558457010444042270,3310673690497058053,7350165412900953861,14042241810919112844,16080316424093010952,5436653166281570930,16072628947766768351,3134495642379406962,419729700248631155,16074804961842507525,3311940200153746770,1155384410922332086,1275382571839029983,1957572403600142619,1004789185822538615,1268063672655640487,1679297796610658609,1664839460366532119,16083261586436341303,12339330257847726466,3330744222607429147,10893628200585360095,17489072927827045873,12877415373277475629,4818730821243062970,16112097893446187700,13874474200275797090,3312611393280542312,13854811821685530424,14027352445756301064,7740353120763955896,17899607262164954612,618451063835424813,4231343746295455488,3313579359923741559,3078969788791125491,12336817309057474450,7387642759471929771,8277523082322801375,12333321622124294694,13021941918260682299,8160084305274540515,16658290447947297249,8622192007891660273,844475455602390455,1689178726746499982,12859795399744271793,9116094715328116146,9430306742533490523,2180840924933004815,3324473591108338176,2176566135107760615,12963363247703071515,3977556026858549729,6580138659191908142,2211088496559068597,1755301869415108624,113398293899849201,1672851063964898752,13913415179101494295,1996052603810037]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w7,w4,w2,w3,w0,w11,w1],[w63,w4,w2,w3,w0,w1],[w4,w2,w3,w0,w11,w1,w69],[w10,w4,w2,w3,w0,w11,w1],[w4,w2,w3,w8,w0,w11,w1],[w4,w2,w3,w8,w11,w1],[w104,w4,w2,w3,w0,w11,w1],[w36,w4,w2,w3,w11,w1],[w4,w2,w3,w0,w33,w11,w1],[w4,w2,w3,w0,w33,w1],[w567,w4,w2,w3,w0,w11,w1],[w59,w4,w2,w3,w0,w1],[w4,w2,w3,w87,w0,w1],[w568,w4,w2,w3,w0,w1],[w17,w4,w2,w3,w0,w1,w569],[w17,w4,w2,w3,w0,w23,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1001 [17714226197372153332,7578979923226052365,17544104364276395647,1618787287985654061,8133332640667136006,18195350728860193116,1733987016187642311,17373359999020510705,4257697616673880365,4254506513825313970,8730077868176085323,2748934731388756087,12836298233505248178,15496309846054253091,1306397875045982011,1194262115975983839,10583215178351481567,5918418752568761902,6721011506809744210,6629910126611586850,3310753932829666800,3628813178919592681,7375896129879334748,8530493286737992738,4192271010882658930,5345196026030198399,2893693771899809266,15577372954029532446,7434864845669675487,2172355877315723810,12837060637580698335,3691602018921814833,16730299887552779127,3684575851945398290,9956886150448096119,7611892023266866035,17883542408230017910,12262723112175344505,6302087242810142491,10660501636608352059,2748004018418884081,1567567337272565507,17808126429594555103,17463885762891610909,16134759182390745645,7333672956775071650,3684827416183905079,5886894223499147311,3707360956311623511,8531444091906586403,7455269577911332926,1025452801111586663,2382936054944978775,8278230131708883217,4270455037834524279,12118614007110563643,16289925778424426770,8660152900437288818,6637866814346299139,13717748374256674663,3341454899511507731,12735721572971280187,4556336856687834291,3310642834025078553,1093017869445698162,10583278887010956819,2842555514155622163,16110039069994704786,16078514924408403634,533051443120043682,12949025911989707487,6631400032455299139,6031014680583766771,1690839038786492247,2194879686431416599,795860923678353244,8617382202012299447,6858552950092672498,16407148965795193790,2193782014368358673,9286180557335458274,4661871311697047328,580388463241638475,10520443922500029940,17332998099956699648,16086332195572063021,7089266774406408882,793953439921679858,10376329352366981296,4910121926249154304,3349235700978687604,2314850553225442018,2891271437516136560,8422421660956632292,144119603302709047,13835178730847074050,3313720097830469645,16317632654589813979,125253428]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w4,w2,w3,w0,w23,w1],[w17,w14,w4,w2,w3,w1],[w17,w14,w4,w3,w0,w1],[w17,w4,w2,w3,w0,w1,w35],[w17,w7,w4,w2,w3,w0,w1],[w17,w4,w2,w3,w25,w1],[w17,w19,w4,w2,w3,w1],[w17,w4,w2,w3,w0,w1,w69],[w17,w10,w4,w2,w3,w0,w1],[w17,w4,w2,w3,w8,w0,w1],[w104,w17,w4,w2,w3,w0,w1],[w4,w2,w3,w201,w0,w1],[w40,w4,w2,w3,w0,w1],[w4,w2,w214,w3,w0,w1],[w14,w4,w2,w3,w0,w1,w35],[w14,w7,w4,w2,w3,w0,w1],[w14,w4,w2,w3,w0,w1,w69]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1009 [2891111328577225792,3310348170663540596,13267406048785075179,17330405654336101440,16100412798085152672,494271137911476098,3310160844503657968,3183467082035458572,16110022577304559506,7795165542854030786,11253924559725538802,14373733950766827382,18293682356838336381,17514833684543568685,5435638170919186731,775427474610651214,17542589471251034624,248666032660576045,2175238839889442567,4734442307056837044,3707361765847675675,578909222964888659,8063464225715807745,3310460251972513356,15865602989721911468,2031067533880770,22594445031490271,3311940199970975216,16437344741188563980,8296685139311857089,2161938111846940727,1434182273866980353,3348869321304762263,16649309897765274335,16245924156314608561,8206247304461631089,10895106586585473566,12910744751084900978,8580130466432228145,12761820417253061175,1956829369819312673,14041962096679354591,5959024398019256093,15863479017184336562,14007890708993065695,16315211814563294717,16311243937912351985,2314888087728827842,13487707844591493256,12889058706369721013,14041984383199056426,3310223476644392439,2171710505646014333,3225385603725992383,8246994105132047390,7383703502799631218,15194918313095971551,3977524000362545992,8301105471158428211,2522878096663159519,8246994105137312547,3976996998030455666,13956966483098482483,12732040201472422594,16076497934111937713,8184414053707395968,1360964580390670737,4114340843306623793,16082660028495093520,795786157199923922,10606244530153009331,1950871809972579827,2169360840803577662,5555965425927427569,16414826772002816483,1948674017180979633,13722265814347854155,1953212591501741553,1252361396113031603,1823415863703859553,3897320364822090463,15195053524803326270,9301441053166080830,1231283813208908273,1436948886804970179,17366171347113631967,3081214325966285869,1672870396234289887,8175831463599353857,6349783020451253,15051838375183409485,1965118510050717176,3618112279664337324,3598379623653536113,12394188755386597599,2473235636189060880,7695161250066645705,12400207914079107782,5056971548393652929,14005682402870062322,3979707688520821794,2235079]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w10,w14,w4,w2,w3,w0,w1],[w14,w4,w2,w3,w8,w1],[w36,w14,w4,w2,w3,w1],[w4,w22,w2,w3,w50,w0,w1],[w4,w2,w3,w50,w0,w1],[w4,w2,w3,w0,w265,w1],[w276,w4,w2,w3,w0,w1],[w7,w4,w22,w2,w3,w0,w1],[w7,w4,w22,w2,w3,w0],[w4,w22,w2,w3,w0,w35],[w19,w4,w22,w2,w3,w0,w1],[w10,w4,w22,w2,w3,w0,w1],[w4,w22,w2,w3,w8,w0,w1],[w4,w2,w3,w0,w25,w1,w35],[w19,w4,w2,w3,w0,w1,w35],[w107,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 948 [1721183273917801183,10245108923003843457,2465565956710293983,14957231481570898613,14903219749544393397,14041983734900323010,3312928449054294572,17525809847397995438,3688507702048435501,1016575413644899894,3710714025917658083,1927887961084408624,18071471405512581855,8194083407319506477,3581802276348499728,1428167958726145307,16076462747190441491,1956392783869245056,3081128545282366380,5449315143207543519,1157592265938719828,15782302002967358960,18280412018391779035,4634756442537188909,5521373440713274372,4665237591787682011,4674526684559499083,13116734855324584014,3310286532603568285,9861631604189823182,8174385042306248184,16111795736960627423,4900339909190529522,8409037695837420352,12973587084117849931,8072420930133965635,10585447110992230240,17500829823061694327,5419930927862066803,231713299644494003,7148057073080678710,13031712752240956259,1157455073242919345,1004833850010895104,5849671183740218488,7358414442298995423,16509660024318123910,3310258311811900401,14115981485447086286,16088289852120757865,11269805852103887346,5900169331756167903,6072316796991459408,1504312191814624340,16162967050425722142,1587059328402022501,1297095359173355038,17402208100336873778,13415008273206533933,8300575960439045554,9302218143335264881,10378578678797693201,17908573854835538072,9804863252262291537,17932821315423051350,17449305468740103725,10343571426658701101,6225814111597783172,4463071488469081886,149448777623921936,3532808236466827523,17731570531953504563,217262536615068123,9512692584798032129,7381083073525183199,3145119318719667809,9806621242937971386,17884217537903821073,17875181126406328381,5843164768766484541,1180496173346413403,7365182234214959233,10893629955089400450,1736287980611289823,1236365037678397833,9842699795625104565,4069134446960937144,2190127673463989910,3313086780278751112,9504562437601550105,517662]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w4,w2,w3,w94,w0,w1],[w570,w4,w2,w3,w0,w1],[w277,w2,w3,w0,w1],[w4,w2,w3,w151,w0,w1],[w4,w2,w151,w0,w1],[w4,w2,w3,w0,w175,w1],[w4,w2,w3,w175,w1],[w4,w2,w3,w160,w0,w1],[w4,w2,w3,w160,w1],[w106,w7,w4,w2,w3,w0],[w106,w19,w4,w2,w3,w0,w1],[w7,w13,w2,w3,w0,w1],[w13,w2,w3,w0,w1],[w7,w4,w2,w3,w15,w0,w1],[w4,w2,w3,w15,w0,w1],[w18,w7,w4,w2,w3,w0,w1],[w40,w7,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 814 [12901498680566281189,2189845680660761424,229950777374219761,10601019644262085091,5782043456348110323,13045613882041590579,2852757097031355216,16604299303894554487,7074717297619181073,1134633193305934718,16080967449734811691,5646475469313173763,13063628280677053771,9225412180711972432,7953639557227446280,8158374524937691528,4490623822073313393,522138170466960351,13852493115289567496,5815637637175596518,8574871351928599883,8207307846065329920,18330346987396935282,17302377753298068741,7095177009947484248,816473029699954014,1157458527217472693,3674958187510919936,3544665204891136486,7270451317444050531,16586775571545845790,3313809159247565105,16158340804535248591,1432127355478238549,16162959807120269696,3681154081079303701,1277354030156163866,8246435688024605073,1157712469143589681,1263310378379936129,17491898855671026049,16082703854241517885,1431952533034611731,10465793873315708406,18164107674457347039,6156189767183589165,1431889550777890575,17707894109884202493,16139594111775343165,3312717343290685553,16089441701745130418,3311820140830388434,4467489330091611551,4464579824318413586,815782606395399986,2157988247708622686,16124907511351533463,3310676648989160850,3130632803638531439,16110006940921766879,1431913450094025251,15726468683911898097,13996616688436028402,15149539086251974539,17308424024430093279,6582213955595251501,17705237783140971487,628451717424064285,17919591979256841862,16108182063642374205,1455752515746837043,11813733911388962289,17632393116810624813,17632384972081793955,3288739131202423715,8205430440186796607,7546215931988117691,17497293145124074207,17359327657734385197,3737859635071692573,3737850517926742919,16103521927514283833,3737873996684409907,9868299346245836557,6562938682419175257,13556925080761106655,4463986280998649336,16112516200919064388,1005450467860149011,16107276735015346072,17922227751603452963,16101562695666324541,17431381505693579331,17685943605274394413,6112996869898212413,15293657278066212341,4890770948378344952,5571302322301148415,14610154056389628895,18214038896553884874,17599487992369579325,7502421754260689203,11826932490975]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w7,w4,w2,w3,w0,w39,w1],[w4,w2,w3,w0,w39,w1],[w59,w7,w4,w2,w3,w0,w1],[w7,w4,w26,w2,w3,w0,w1],[w4,w26,w2,w3,w0,w1],[w7,w4,w2,w3,w0,w25,w1],[w19,w7,w4,w2,w3,w0,w1],[w10,w7,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w8,w0,w1],[w36,w7,w4,w2,w3,w0,w1],[w4,w571,w2,w3,w0,w1],[w146,w4,w2,w3,w0,w1],[w19,w4,w2,w0,w25,w1],[w4,w2,w3,w8,w0,w25,w1],[w4,w2,w3,w8,w25,w1],[w104,w4,w2,w3,w0,w25,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 1011 [1431957824506945339,14101814285895601656,16079614148425413149,11308951055609303123,13066646723401552177,13934242873497049941,1392701976190325021,12710860389760712177,825481337161589731,1230064469762864311,8205953277536703207,2194064979806220846,8536142219046114271,6585738155550526736,6043568420202550609,16073655723910053368,17947934387872856978,12948991600344948544,2829351222433158595,1969162766260336401,6634233388323566833,1432035808711219985,10119889292702489852,15961951081179635084,16076254037418132447,10384726475056159571,4466537149841672655,3311940463904028755,10583408744245354422,6043703262903676407,449796273510628861,4475182975692780723,224646847898169775,3681197861774779235,17375154970583753619,3713549890481145629,3630991137360153619,3329114361343827251,4463824948311647199,13337475899950312306,17570017654319847608,1613378374491645501,9673153064809754999,17920204815960083217,9302203726357964829,16075990154591383825,16078734943132740195,7196509569989946211,10364539694879192364,4464877455815479558,13268694303514688246,3737873898691628530,17553214453703375026,10020847705556199308,9331807170406309662,13265139330388531224,136683108091599032,2189839475168295048,10537848299253491841,3737850474558546405,7196508994196314248,17930833381760642547,7522815619910645789,17672756011883290470,18317229465390129725,16072271692764970781,4463914986158291394,3743966797724776261,4464039058700676961,2512789917929825607,4890723644084576014,16090648151676149517,4465431598647343762,4465710318806235271,8151059466960107015,15204277753809334641,78623736030422324,1614569551378871263,2187381486131601238,1380619229949981286,7009357984039827319,1614010578300653663,49622086755382239,4908361401053261835,41060360994809003,3499455242588667307,12682338027329052672,3076547270855310858,797332070722531755,1806806674971249467,7367309552472658291,3187162813215891809,17560581079586061100,1351392703014488077,3179953920459372334,4481487883544236738,2169360857214563121,8318679705173520867,12839325909539479838,3691609015691979569,8300436552414614391,6788951283879866679,7416152274259637127,13740958671231119799,2010643866946810302,1962258223129788639,12186176206521889208,8156334982669003553,17402409503994917343,2891842655905617469,3114072462891381224,8352826641031041955,8291438450812548075,9742191021847156593,1894]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w36,w4,w2,w3,w25,w1],[w4,w2,w3,w0,w64,w25,w1],[w4,w2,w3,w0,w64,w1],[w572,w4,w2,w3,w0,w25,w1],[w162,w4,w2,w3,w0,w1],[w4,w2,w80,w3,w0,w1],[w4,w224,w2,w3,w0,w1],[w108,w4,w2,w3,w0,w1],[w4,w2,w3,w188,w0,w1],[w19,w4,w2,w3,w8,w1],[w36,w19,w4,w2,w3,w1],[w4,w573,w2,w3,w0,w1],[w91,w4,w2,w3,w0,w1],[w4,w2,w3,w375,w0,w1],[w574,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 925 [8604012270321080039,1025452801221163414,3347266468029232983,7455277564172595937,9502322800933354279,1025544436168997793,8606960630267736337,10637149046482024745,9432621752190203799,13741521757900355447,5420991959750587326,5420938843936307919,12463776890080246479,13339097710406061883,17547113768946887457,7367314512178923581,10531512311958542353,13271747616323070955,8680665842307264190,4121517007280716334,12860006165554698647,1689255653307799379,2195635808176140817,8121973048814823032,3346868347036174155,4259966420789378027,16293585713565524254,1950549574336323185,2356028134591345227,3580840137801734923,3740254822465593115,1238915267633947155,2117781539736458034,150617228354660121,1378772610724000403,2391825084577620766,4746806122009789616,10511434804538655780,40532880108027936,6773977374673363040,3544669229272997379,13020804493200798539,12911876453789806644,3522306063375412798,17429826379420932894,9376000072904924973,16076716033602347906,2644090314035412864,12905939053123934987,16077901451273116545,17234698677212162691,3974745706415251336,16398558843702747938,4463970149706380066,10620497905426031480,2011769945098249011,3669284852176511758,17910801283665878814,9404135679221499709,1662516244243407411,13050931610528809951,8159711029953370929,12722914255019844471,17417701392153451281,1674760173360580877,5815637303829942754,986446984768772926,7594866673375512832,2167329068606817897,795967519780984294,10058902350446547125,9188433124359378974,10837404064492327903,9360255018418398870,17339667016431705739,9851692792191868205,6102911768589756043,16504378397058708235,4463915154957016675,7148085818201146153,3741117146675254046,816476849560976995,10882797965354422453,16530065044283029287,7002659682299340067,33925818142]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_12 : List (List Nat) := [[w111,w10,w4,w2,w3,w0,w1],[w4,w2,w130,w3,w0,w1],[w18,w10,w4,w2,w3,w0,w1],[w4,w575,w2,w3,w0,w1],[w108,w10,w4,w2,w3,w0,w1],[w4,w2,w3,w0,w576,w1],[w162,w10,w4,w2,w3,w0,w1],[w4,w2,w577,w3,w0,w1],[w10,w4,w2,w3,w8,w0,w1],[w36,w10,w4,w2,w3,w0,w1],[w2,w3,w8,w0,w29,w1],[w2,w3,w0,w29,w1],[w4,w2,w3,w8,w0,w21,w1],[w4,w2,w3,w0,w21,w1],[w41,w4,w2,w3,w8,w0,w1],[w41,w4,w2,w3,w0,w1],[w4,w2,w3,w8,w0,w31,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 977 [9823110230047953887,6354014899655709663,5240053881279602466,9225686774993929912,14492006254487617016,1004743482906899176,5440550984299372501,1805377549430063288,9850190529319227615,15194927636888608590,10982142680109034999,10982142694334691384,9889329772444383720,6136451303415734059,3312454561126670216,13315241924024541806,9481167392414337469,3354781360799866718,49551710664689551,16466358568086712395,40539021097115144,40638364498526320,2441266016195108992,12728262351837328754,4464618501326835186,11808203193612164890,17877920703196684163,10655384312554928397,16107161671918821005,16407244817777725073,8410203425056960112,209204154251392779,7464473283695937399,8732048799672985495,17461215196669900406,11808194587689900605,13011145080406811175,9759901283824564243,12837549191164191362,12732603244045087201,3594349566370742705,3641198988744711984,2177831501326051358,2892212024395576889,1725405877912481336,9481088158986877030,11808250586081757063,17904656201932226041,16125769566748902957,16098647791931096274,10994592772081095283,2821260963899385992,11808194016363255705,2856371928483225390,17428791050241468818,5936451876670367256,7071405877284294485,3312944942823137894,4463924016355437843,16263399485373276955,3689419922787548657,16662740154325316575,7858248318310265651,16083281425434140501,12913321179341861811,3665841164863518033,12938047846118011570,3779610068731687392,12961128878226371551,5998244579515912884,3581029236355055093,3688715392294712091,3313789366376183067,16409478709197878067,12961137024376520178,3471697242113388741,17537351282982600178,3700889495834442285,1275379730101150431,3527179543275310875,12732537386759729587,4547329519982277809,3310672520968003353,278962468375694403,1428835135463036355,14124097101800999985,6632847041677746064,3465017531937578844,7018242502468432177,12339283756781254001,7149516297612505377,2004416267710064246,1959984212305981875,3679972029204722143,3520605304992816915,49622072983363121,915320379537666059,1796466440276224,5093364599355278854,18383113144910496580,8349442862753986528,14826091332735406391,12906167624329215485,3859830285201039153,13057621643614704051,12961147178278918993,16074413793726905845,2175857914372100866,4117191478540952555,12914128433637667682,30318]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_13 : List (List Nat) := [[w4,w2,w3,w0,w31,w1],[w36,w4,w2,w3,w8,w0,w1],[w36,w4,w2,w3,w8,w0],[w4,w2,w3,w8,w0,w189],[w373,w2,w3,w0,w1],[w4,w210,w2,w3,w0,w1],[w211,w4,w2,w3,w0,w1],[w374,w4,w2,w3,w0,w1],[w4,w2,w68,w3,w0,w1],[w4,w212,w2,w3,w0,w1],[w4,w2,w3,w217,w0,w1],[w104,w36,w4,w2,w3,w0],[w4,w2,w117,w3,w0,w1],[w4,w126,w2,w3,w0,w1],[w4,w2,w3,w102,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 815) (nx := s15_x_6) (decHints s15_P 794 [1970621643735752475,12905939062667078635,13813629721907164337,10439145307126411696,16944108460964950197,16082956712301101791,16086908385363951811,16090303685860459203,16366700651771102211,10548356382248725282,10563452321136874083,7377584971146454386,6225352627538056530,3977279999948828947,7376462395098932834,2428877611785938102,6139905154948903349,7148187752841027091,4495970334778058086,3883895297064972769,816243030684876278,1689178717368036238,13063629591110922726,5645173340109097808,648525784671651046,206884513270204160,7023104022471454217,7371073953631352158,8293694285972314390,5644240954335822110,2193782571587932646,13021410543359049313,2311671567784151892,16686512132384284450,5643641835800324385,8579957280663015910,13034998840748547681,4463266565805394772,1505977253980605308,7146633239794291423,14114167150921978680,12411350767763533304,1240150379152356248,816476492731350627,17334441161001530853,3458887661538819133,16588411235598337510,6070716943384645939,2184445154355923758,9261696825377169894,5648395983722451679,4118862040019444275,6646740609932355939,4491890234172455910,1418980633348230738,4254517034977676091,2778966416596308191,6980363558361724731,4464159176546940790,112890780899709301,8156407469672851303,510910771902464535,12703252328073965643,16462660264698060288,14114224323594624514,3460460381130530317,16173798593870716928,14428954250704272886,17561530696615274690,2851023908515838221,12732321813877732959,13275269709882401971,17438255593641545203,17402216209805578541,16086332195697305405,2963976749936355235,120005417]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (((s15_d_7_0 ++ (s15_d_7_1 ++ s15_d_7_2)) ++ ((s15_d_7_3 ++ s15_d_7_4) ++ (s15_d_7_5 ++ s15_d_7_6))) ++ ((s15_d_7_7 ++ (s15_d_7_8 ++ s15_d_7_9)) ++ ((s15_d_7_10 ++ s15_d_7_11) ++ (s15_d_7_12 ++ s15_d_7_13))))
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 (LevelN_append s15_l_7_1 s15_l_7_2)) (LevelN_append (LevelN_append s15_l_7_3 s15_l_7_4) (LevelN_append s15_l_7_5 s15_l_7_6))) (LevelN_append (LevelN_append s15_l_7_7 (LevelN_append s15_l_7_8 s15_l_7_9)) (LevelN_append (LevelN_append s15_l_7_10 s15_l_7_11) (LevelN_append s15_l_7_12 s15_l_7_13))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 223 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := [[w2,w3,w6,w0,w1],[w4,w2,w3,w5,w0,w1],[w34,w4,w2,w3,w0,w1],[w4,w20,w2,w3,w0,w1],[w4,w2,w3,w0,w11,w1],[w17,w4,w2,w3,w0,w1],[w14,w4,w2,w3,w0,w1],[w4,w22,w2,w3,w0,w1],[w4,w2,w3,w0,w1,w35],[w106,w4,w2,w3,w0,w1],[w7,w4,w2,w3,w0,w1],[w4,w2,w3,w0,w25,w1],[w19,w4,w2,w3,w0,w1],[w4,w2,w3,w0,w1,w69],[w10,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 223) (nx := s15_x_7) (decHints s15_P 1000 [17343565710375858073,1130679619750420440,16793443490201583861,843282194205765877,3454806408895184159,2204845851607690944,859145106105322476,14119604049337212652,18248342681655900719,5694517161255473128,14942539628804241808,3022566041559439867,17604549998175646623,3671400334369289750,50747986279857711,8426394534372750347,283993895924172017,306357979788108959,10439142248326185961,11065678096162152264,11490635468761014032,17408371792987791110,5507822014230626726,17583249261229477707,4734331023877169080,1004899801366236995,16644582436324216985,17518784371495761136,8025535348566454440,11464670157033311743,13398263811743459833,12331967513219025392,16085471469445493567,11671800672727317136,4268136167864590139,13021889443539246923,12181660571454271667,17416257789211238203,17389233420640391697,12616323204767084996,9162980602522269472,17983119045677633312,3467198970344890194,6925961190354984439,4949725333902450535,832921772025229323,3420810811394875177,7710689343834754549,17583249398522044256,8370380671157246221,689296250043843511,8223293931121736751,2157488232887948591,17470500283948593153,8407982950027768093,1948704803566876079,16075944738779623755,13327030052316985361,1990905432866113523,1995370127466543759,10311890411088050831,2248072280047940026,17433467075776237331,1287796607740801317,2157559804274078413,4975075388985488642,6980391473683232005,7333564389502881276,2440689442999395926,8859043295359155970,1105062715265719024,1214695301848141575,13069317434537145872,11166533880830488861,12891077140694323558,11525828599189212004,2733704624949927814,9682605543556278262,7601910584596916351,2193008785992888110,5433042557595248203,2159028985573369419,17430787763559587603,2160794466295865205,16595303996958598755,12623133462624022273,1102068982970652781,824433823911229431,12653063703563563253,2159910564441081854,18082024933549178851,6884582444644171599,17685905602192477685,8139536107959095152,355907014802895093,16071935982395914143,17754973107536785681,13798900907963365082,4262927946178164328,13219107144902349023,12732719269770736563,17986128825288297971,1241576766206220553,10311360174219674079,6863085892795784979,1136065943731304856,13766377344375013242,5418603815829894769,2832540628417710875,6887058413553209823,2157896445296058008,14487501368507439989,14487501327876961257,2460077134275731227,18050295314626318815,2719950877534820855,16581783138726231843,17431476359893050546,3345349748050448179,9122975489167348191,16081910418280180118,10439075125878431057,8932894230469890237,17971920105972889791,13811400283949154203,17715205957733736322,16095179932151961869,17985614367020178832,7383641346247905204,17754948509839036559,187]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := [[w4,w2,w3,w8,w0,w1],[w4,w2,w3,w0,w1,w189],[w104,w4,w2,w3,w0,w1],[w36,w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 223) (nx := s15_x_7) (decHints s15_P 272 [6782360521807350005,5904414501184797839,6128049702430266511,8012746742104806683,18212458065793334969,134884234945873437,7393489328513423345,11438969192908927375,4519942511010204659,7058942045472077247,17755096245217393503,16595289772027240289,6968840352149759154,7023102064755700191,7095182890261004078,7809071945506777390,6968840136197988158,7378991718779368971,7379554668783366623,6854265698693740137,16084789637926741582,4058855001032422145,809323393586165478,13194967581385773239,2157954052920571127,6873045426743539671,1005734182492948731,6292987254076878825,17803316805866247093,10332964132710989853,7360780819303888674,8205389657440123839,106]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append s15_l_8_0 s15_l_8_1)
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 19 = s15_d_8.length := rfl
def s15_d_9 : List (List Nat) := [[w4,w2,w3,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 19) (nx := s15_x_8) (decHints s15_P 29 [17951234747848932939,18090873916006726104,11461553367449079632,2297395597126111247,3142128]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def s16_T : Nat := 2521845276830854890
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,0,16),(5,9,41)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18446744069414584320,10,[2,0,4,1,3],false) := mkSlice (w := 32) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(18446744069414584320,10,[2,0,4,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,6,9,10,16,18,20,27,28,33,45,52,57],[0,2,4,41,44,56,59,60])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,64,512,1024,65536,262144,1048576,134217728,268435456,8589934592,35184372088832,4503599627370496,144115188075855872]
def s16_QM : List Nat := [1,4,16,2199023255552,17592186044416,72057594037927936,576460752303423488,1152921504606846976]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 14 8 256 (ofL [72340172838076673,17661175009296]) (ofL [1152921504606846975,4503599627370495]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_10 : List (List Nat) := [[w4,w2,w3,w0,w1,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10 : LevelN true s16_T 10 s16_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [192480]) s16_cfg (LevelN_nil true s16_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 11 := lowSearch s16_B s16_l_10 (by decide +kernel)

def T_raw : Nat := 2521845276830854890
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s16_T) (V := 13) (p0 := 1) (p1 := 41) (p2 := 45) (p3 := 47) (by decide +kernel) (by decide +kernel) s16_B (by change LowN true s16_R s16_T 11; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_130069__k13

theorem PEqualNP.Outside.V_meta_130069__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2521845276830854890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2521845276830854890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130069__k13.upper, PEqualNP.Outside.V_meta_130069__k13.lower⟩
