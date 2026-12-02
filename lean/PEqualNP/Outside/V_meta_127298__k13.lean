import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127298__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 8574984534393648896
def w4 : Nat := 17940362863843014904
def w5 : Nat := 9838263505978427528
def w6 : Nat := 9847833801217706154
def w7 : Nat := 18374966859414961920
def w8 : Nat := 8102099357864587376
def w9 : Nat := 723401728380766730
def w10 : Nat := 17654379923751630080
def w11 : Nat := 3038287259199220266
def w12 : Nat := 4539697694678990592
def w13 : Nat := 11719107999768421026
def w14 : Nat := 2459565876494606882
def w15 : Nat := 11574427654092267680
def w16 : Nat := 13889313184910721216
def w17 : Nat := 868082074056920076
def w18 : Nat := 17294086455919964160
def w19 : Nat := 1080880403494997760
def w20 : Nat := 17216961135462248174
def w21 : Nat := 17506321826814554866
def w22 : Nat := 15046755950319947984
def w23 : Nat := 17651002172490708212
def w24 : Nat := 12731870419501494448
def w25 : Nat := 17072280789786094828
def w26 : Nat := 5497853135693827148
def w27 : Nat := 14468034567615334600
def w28 : Nat := 3617008641903833650
def w29 : Nat := 5787213827046133840
def w30 : Nat := 16927600444109941482
def w31 : Nat := 12153149036796881064
def w32 : Nat := 6076574518398440532
def w33 : Nat := 3472328296227680304
def w34 : Nat := 4919131752989213764
def w35 : Nat := 18085043209519168250
def w36 : Nat := 18229723555195321596
def w37 : Nat := 47851476196393130
def w38 : Nat := 18203827462194920608
def w39 : Nat := 18446465824253215470
def w40 : Nat := 6629399808102652928
def w41 : Nat := 11529390970613309440
def w42 : Nat := 18446462603027742720
def w43 : Nat := 18158790778715962368
def w44 : Nat := 18446463290222510240
def w45 : Nat := 211109453807616750
def w46 : Nat := 18446563758097521664
def w47 : Nat := 18446465532195439274
def w48 : Nat := 18216212550151634124
def w49 : Nat := 18446474328288463530
def w50 : Nat := 17339123139398922400
def w51 : Nat := 17560558192804733602
def w52 : Nat := 18446476123584793676
def w53 : Nat := 6845575888801652480
def w54 : Nat := 18446463625229959406
def w55 : Nat := 18420003542893920160
def w56 : Nat := 6700332584582012156
def w57 : Nat := 18184686871716363356
def w58 : Nat := 45036683478958240
def w59 : Nat := 11745567051312308992
def w60 : Nat := 18446479018392751854
def w61 : Nat := 17361377529628197088
def w62 : Nat := 18446463616640024812
def w63 : Nat := 18446547179523755244
def w64 : Nat := 280375465148160
def w65 : Nat := 18446650250148948650
def w66 : Nat := 1125917086973956000
def w67 : Nat := 17005851681654631424
def w68 : Nat := 18180183203368467532
def w69 : Nat := 18369900232523579118
def w70 : Nat := 187647121205930
def w71 : Nat := 18401651233533185100
def w72 : Nat := 1085086078421893130
def w73 : Nat := 18446463333172183210
def w74 : Nat := 1081057012550250400
def w75 : Nat := 6124988953138320640
def w76 : Nat := 1152651755159227050
def w77 : Nat := 1085366453887041290
def w78 : Nat := 1085272995398658570
def w79 : Nat := 1152654100211371212
def w80 : Nat := 191968863329059498
def w81 : Nat := 6872295447291972684
def w82 : Nat := 17361377598347673840
def w83 : Nat := 768438411859724970
def w84 : Nat := 6650792232755158092
def w85 : Nat := 18446564084515036236
def w86 : Nat := 6172840429334713770
def w87 : Nat := 18446473641093696010
def w88 : Nat := 18422554452820627370
def w89 : Nat := 18446479095702163200
def w90 : Nat := 18422818335611355050
def w91 : Nat := 18374702976624234240
def w92 : Nat := 886096747448503372
def w93 : Nat := 178816668443298
def w94 : Nat := 18446475848706886668
def w95 : Nat := 723577650241251850
def w96 : Nat := 18446641419696186018
def w97 : Nat := 18446654940253236974
def w98 : Nat := 14719114078010526788
def w99 : Nat := 18374910784321932288
def w100 : Nat := 17578394470434668706
def w101 : Nat := 18446687779573189836
def w102 : Nat := 18446687925602077934
def w103 : Nat := 913752359701466350
def w104 : Nat := 17361553176610775200
def w105 : Nat := 913681716079365294
def w106 : Nat := 6893427364998045610
def w107 : Nat := 17578572591318409890
def w108 : Nat := 18446546492328987724
def w109 : Nat := 936551832820337902
def w110 : Nat := 12587260717447442158
def w111 : Nat := 17510192167874769664
def w112 : Nat := 18420566501437407138
def w113 : Nat := 6149089440570930244
def w114 : Nat := 6148895926524396612
def w115 : Nat := 18442521884633399280
def w116 : Nat := 1085097073538173450
def w117 : Nat := 1148435428713435120
def w118 : Nat := 14771750628812115182
def w119 : Nat := 18446474285338790560
def w120 : Nat := 66992066674950382
def w121 : Nat := 17316604797659443280
def w122 : Nat := 17149969068787297792
def w123 : Nat := 6655295901103053916
def w124 : Nat := 1075813776603614958
def w125 : Nat := 18446538392020665582
def w126 : Nat := 6701458501668986112
def w127 : Nat := 931696389470948590
def w128 : Nat := 3746751821465461486
def w129 : Nat := 14699973487531969536
def w130 : Nat := 17216699451694776558
def w131 : Nat := 12297642465496268970
def w132 : Nat := 15924971278159633664
def w133 : Nat := 15986934840072929416
def w134 : Nat := 66429108131463404
def w135 : Nat := 5542889819172785388
def w136 : Nat := 18446742978492890880
def w137 : Nat := 18446743665687658400
def w138 : Nat := 281062659915680
def w139 : Nat := 17027244106307136588
def w140 : Nat := 18446567056632405760
def w141 : Nat := 104453604663040
def w142 : Nat := 18446639212082995360
def w143 : Nat := 17072104180730842188
def w144 : Nat := 18374967546609729440
def w145 : Nat := 18374790937554476800
def w146 : Nat := 12655308057587265440
def w147 : Nat := 6872316011595390720
def w148 : Nat := 11574532107696930720
def w149 : Nat := 17024992272133188676
def w150 : Nat := 931133430927461612
def w151 : Nat := 12610271374108307200
def w152 : Nat := 18446649520004508160
def w153 : Nat := 5543452777716272366
def w154 : Nat := 18397485201154441040
def w155 : Nat := 17063273453090303180
def w156 : Nat := 6890612572280610720
def w157 : Nat := 6917259279535639210
def w158 : Nat := 6917331993331977420
def w159 : Nat := 71776995251257548
def w160 : Nat := 14757430580778691820
def w161 : Nat := 176609055252640
def w162 : Nat := 18225219886847425772
def w163 : Nat := 264913582878960
def w164 : Nat := 17361588498421825728
def w165 : Nat := 18419947330361937024
def w166 : Nat := 14766402595663432940
def w167 : Nat := 15910334356028972236
def w168 : Nat := 6510615555426900570
def w169 : Nat := 17072843748329581806
def w170 : Nat := 14766965554206919918
def w171 : Nat := 71776849222369450
def w172 : Nat := 11601132781492469964
def w173 : Nat := 6913130914020089840
def w174 : Nat := 11889684438444975360
def w175 : Nat := 6848390681519087370
def w176 : Nat := 1128731879691390890
def w177 : Nat := 6872211600940400650
def w178 : Nat := 17699416607230588320
def w179 : Nat := 17365775344212091050
def w180 : Nat := 17294091953478104320
def w181 : Nat := 18374873400926579200
def w182 : Nat := 11574251732231782560
def w183 : Nat := 17361657973812822000
def w184 : Nat := 18419982652172987552
def w185 : Nat := 11601168103303520492
def w186 : Nat := 922126094231669964
def w187 : Nat := 792363784885701290
def w188 : Nat := 17361640450346250240
def w189 : Nat := 12249977906276641280
def w190 : Nat := 17723072599907696800
def w191 : Nat := 1080968364425240320
def w192 : Nat := 723671108729634570
def w193 : Nat := 18446743021442563850
def w194 : Nat := 5787406241581039440
def w195 : Nat := 7407408515201656524
def w196 : Nat := 6552837446188423920
def w197 : Nat := 5832250510525092080
def w198 : Nat := 15852912584593300480
def w199 : Nat := 12614455067392576524
def w200 : Nat := 17361465559277916400
def w201 : Nat := 18422631418634589610
def w202 : Nat := 18442334967656633840
def w203 : Nat := 17724749741687502330
def w204 : Nat := 11551909312352788560
def w205 : Nat := 18446556791660565930
def w206 : Nat := 18446727516610621680
def w207 : Nat := 6196747256691901644
def w208 : Nat := 47944934684775850
def w209 : Nat := 263882790727680
def w210 : Nat := 17341937932116357290
def w211 : Nat := 264569985495200
def w212 : Nat := 18446726485818470400
def w213 : Nat := 18446727173013237920
def w214 : Nat := 281105609588650
def w215 : Nat := 12605204747216924398
def w216 : Nat := 17560379376136290304
def w217 : Nat := 14757183602979245132
def w218 : Nat := 17339139632073342880
def w219 : Nat := 868082348934827084
def w220 : Nat := 17361641137541017760
def w221 : Nat := 18446726829415854160
def w222 : Nat := 18446727559560294650
def w223 : Nat := 18398876083363901520
def w224 : Nat := 3689292666634436642
def w225 : Nat := 18446687195457637444
def w226 : Nat := 3727573847591551146
def w227 : Nat := 1130133757017131690
def w228 : Nat := 1130135827191368844
def w229 : Nat := 18398798773952555520
def w230 : Nat := 18398836449405684804
def w231 : Nat := 186916976765440
def w232 : Nat := 18182435037542415444
def w233 : Nat := 1085099289741298702
def w234 : Nat := 17361377254750290080
def w235 : Nat := 18374950366740541440
def w236 : Nat := 868293455167409228
def w237 : Nat := 11574438649208548000
def w238 : Nat := 4557361529371951146
def w239 : Nat := 18229446117487804584
def w240 : Nat := 12587190073825341102
def w241 : Nat := 18446476544491588782
def w242 : Nat := 17361588635860779232
def w243 : Nat := 264226388111440
def w244 : Nat := 18229670709917699308
def w245 : Nat := 17721934948970067440
def w246 : Nat := 11596945995831746800
def w247 : Nat := 18446556061516125440
def w248 : Nat := 868152717679021132
def w249 : Nat := 18446686903399861248
def w250 : Nat := 18446654665375329966
def w251 : Nat := 11577242446809702570
def w252 : Nat := 17721759027109582320
def w253 : Nat := 624321024727058602
def w254 : Nat := 17510262536618963712
def w255 : Nat := 868349255382531852
def w256 : Nat := 2497847057451721386
def w257 : Nat := 3746751529407685290
def w258 : Nat := 18226327868150967456
def w259 : Nat := 17293998494989721600
def w260 : Nat := 67554681621053600
def w261 : Nat := 3689330050029789730
def w262 : Nat := 18446463479201071308
def w263 : Nat := 17364931202749604076
def w264 : Nat := 57421771435671756
def w265 : Nat := 14757170958595522764
def w266 : Nat := 18062524867779689130
def w267 : Nat := 18446738211079191210
def w268 : Nat := 1080968708022624080
def w269 : Nat := 6125164874998805760
def w270 : Nat := 48027398056878250
def w271 : Nat := 71952771082854570
def w272 : Nat := 18229705894289796332
def w273 : Nat := 18442521541036015520
def w274 : Nat := 922196462975864012
def w275 : Nat := 14699973779589745732
def w276 : Nat := 4539768063423184640
def w277 : Nat := 18378344885553790796
def w278 : Nat := 14703351513670798412
def w279 : Nat := 17294086799517347920
def w280 : Nat := 12297922840961417130
def w281 : Nat := 11574515615022510240
def w282 : Nat := 5787389748906618960
def w283 : Nat := 3689479583611202082
def w284 : Nat := 277076930264064
def w285 : Nat := 287949777415373004
def w286 : Nat := 18229446478265057532
def w287 : Nat := 18446463350352052398
def w288 : Nat := 11719210254349828002
def w289 : Nat := 18446640723911483904
def w290 : Nat := 281071249850274
def w291 : Nat := 18446463298812444834
def w292 : Nat := 45599642022445218
def w293 : Nat := 18446564857609149696
def w294 : Nat := 6727635674509171968
def w295 : Nat := 18446472129265207466
def w296 : Nat := 12297828652328593920
def w297 : Nat := 12297828686688332296
def w298 : Nat := 12297651261589293226
def w299 : Nat := 12587011952941599918
def w300 : Nat := 18229459672404593916
def w301 : Nat := 18432388630850633676
def w302 : Nat := 3674993371882992384
def w303 : Nat := 12297642319467380872
def w304 : Nat := 17361553451488682208
def w305 : Nat := 187063005653538
def w306 : Nat := 12727366751153598624
def w307 : Nat := 17678304489323754564
def w308 : Nat := 6149101535198838596
def w309 : Nat := 17678251712765609028
def w310 : Nat := 67555025218437360
def w311 : Nat := 12297653460612549290
def w312 : Nat := 12252792698994076170
def w313 : Nat := 12297642422546596000
def w314 : Nat := 6149045460105808964
def w315 : Nat := 18446500716567536298
def w316 : Nat := 6533133897166379690
def w317 : Nat := 6686821579538324684
def w318 : Nat := 18446550563957985280
def w319 : Nat := 14911082941339586286
def w320 : Nat := 3689294865657692706
def w321 : Nat := 18374697479066094080
def w322 : Nat := 14757184152735059148
def w323 : Nat := 765623619142290080
def w324 : Nat := 11532205763330744330
def w325 : Nat := 18446480126494314480
def w326 : Nat := 17523466571760
def w327 : Nat := 12657946928444215210
def w328 : Nat := 18442258001842671600
def w329 : Nat := 12297735923984651690
def w330 : Nat := 17361471056836056560
def w331 : Nat := 12297658958170689450
def w332 : Nat := 17361553520208158960
def w333 : Nat := 14757227033688552396
def w334 : Nat := 17361394091022094320
def w335 : Nat := 18446612720724707464
def w336 : Nat := 18374836017531226112
def w337 : Nat := 7378697629483820646
def w338 : Nat := 4966983229185606894
def w339 : Nat := 17169109659265855044
def w340 : Nat := 2516987647930278638
def w341 : Nat := 18446725308997431022
def w342 : Nat := 262705969688302
def w343 : Nat := 16141147358858633216
def w344 : Nat := 16204198715729174752
def w345 : Nat := 17222027762353630976
def w346 : Nat := 1220494122279768304
def w347 : Nat := 18446724286795214336
def w348 : Nat := 261683767471616
def w349 : Nat := 17357137812790505696
def w350 : Nat := 17298590124267859984
def w351 : Nat := 17361623820232876256
def w352 : Nat := 18374948167717285376
def w353 : Nat := 71777141280145646
def w354 : Nat := 17153909778591706638
def w355 : Nat := 17216960113260031488
def w356 : Nat := 16069088665292300032
def w357 : Nat := 14988208261797302272
def w358 : Nat := 18384537154654240546
def w359 : Nat := 17303093792615755808
def w360 : Nat := 280521494036258
def w361 : Nat := 18446462749056630818
def w362 : Nat := 2373433219341099248
def w363 : Nat := 18446705595097537792
def w364 : Nat := 242992069795072
def w365 : Nat := 18446500132451983906
def w366 : Nat := 18374929476019608832
def w367 : Nat := 17447774138291909154
def w368 : Nat := 2518113565017252594
def w369 : Nat := 15987177248027172096
def w370 : Nat := 2459808868564401954
def w371 : Nat := 280667522924356
def w372 : Nat := 18446668211702184704
def w373 : Nat := 205608674441984
def w374 : Nat := 18446537661876225092
def w375 : Nat := 18446743270550667076
def w376 : Nat := 13527611517561453312
def w377 : Nat := 4919337361663655748
def w378 : Nat := 18383974196110753568
def w379 : Nat := 2314885530818453536
def w380 : Nat := 5533882482476993740
def w381 : Nat := 18446638524888227840
def w382 : Nat := 175921860485120
def w383 : Nat := 5764695485306654720
def w384 : Nat := 18374862405810298880
def w385 : Nat := 14757253971723439180
def w386 : Nat := 18014673391583296000
def w387 : Nat := 11565420317396476032
def w388 : Nat := 6866968313454157644
def w389 : Nat := 17348130476094714048
def w390 : Nat := 12943542831852598176
def w391 : Nat := 9268549459969605792
def w392 : Nat := 11574392332281217152
def w393 : Nat := 12320347724212513530
def w394 : Nat := 11574426966897500160
def w395 : Nat := 1085102528146640640
def w396 : Nat := 5835065303242526970
def w397 : Nat := 18037191733322775120
def w398 : Nat := 18446737480934750720
def w399 : Nat := 274877907008000
def w400 : Nat := 18446463676769566970
def w401 : Nat := 18085042135777344000
def w402 : Nat := 18084768331612160250
def w403 : Nat := 18377781652132396810
def w404 : Nat := 280418414821130
def w405 : Nat := 18446731983376610560
def w406 : Nat := 269380348867840
def w407 : Nat := 18017488184300730890
def w408 : Nat := 17723341293061797120
def w409 : Nat := 280719062531920
def w410 : Nat := 18446655017562648320
def w411 : Nat := 192414534905600
def w412 : Nat := 18446550907555369040
def w413 : Nat := 18374878898484719360
def w414 : Nat := 12659529495044140800
def w415 : Nat := 9799982325021313024
def w416 : Nat := 17207390840222969548
def w417 : Nat := 2449995581255328256
def w418 : Nat := 4957412933946328268
def w419 : Nat := 18446538245991777484
def w420 : Nat := 18082228416801733360
def w421 : Nat := 18446473598144023040
def w422 : Nat := 720586935663331840
def w423 : Nat := 18446551594750136560
def w424 : Nat := 15923845361072659708
def w425 : Nat := 88991722393840
def w426 : Nat := 17361552489416007680
def w427 : Nat := 1083695196212432650
def w428 : Nat := 18446674533894045888
def w429 : Nat := 12105860519143974912
def w430 : Nat := 6123863036051346684
def w431 : Nat := 70932776479359228
def w432 : Nat := 12541590431802895884
def w433 : Nat := 11673508357745975808
def w434 : Nat := 17197820544983690922
def w435 : Nat := 6182410724573992396
def w436 : Nat := 13522827173100698538
def w437 : Nat := 12249940522881288192
def w438 : Nat := 6192543978356758000
def w439 : Nat := 281406257299440
def w440 : Nat := 12317532931495078640
def w441 : Nat := 18446463633819894000
def w442 : Nat := 12658122850304700330
def w443 : Nat := 12249966911160360960
def w444 : Nat := 6196760605450260720
def w445 : Nat := 17555862178641408930
def w446 : Nat := 3722844848079385514
def w447 : Nat := 13871298511519137920
def w448 : Nat := 18422801799987261600
def w449 : Nat := 18398611856975790080
def w450 : Nat := 17364456273855836410
def w451 : Nat := 18220716218499529948
def w452 : Nat := 225176545447116
def w453 : Nat := 14757170666537746568
def w454 : Nat := 224592429894724
def w455 : Nat := 14757395404996529390
def w456 : Nat := 17361640793943634000
def w457 : Nat := 93458488382720
def w458 : Nat := 18374779942438196480
def w459 : Nat := 15982393049595305420
def w460 : Nat := 18446639555680379120
def w461 : Nat := 176952652636400
def w462 : Nat := 14757413950665317836
def w463 : Nat := 6704836252929907980
def w464 : Nat := 12321744061030441200
def w465 : Nat := 18389228770771053090
def w466 : Nat := 14699992179229646080
def w467 : Nat := 12295014589755599520
def w468 : Nat := 18442428082547632800
def w469 : Nat := 18379095568527895050
def w470 : Nat := 12297652773417781770
def w471 : Nat := 13889242541288620160
def w472 : Nat := 67642986148679920
def w473 : Nat := 14757432788391882478
def w474 : Nat := 14700010870927322624
def w475 : Nat := 18374966902364634890
def w476 : Nat := 18374955864298681600
def w477 : Nat := 1081056325355482880
def w478 : Nat := 17294087143114731680
def w479 : Nat := 14757394674852088900
def w480 : Nat := 67730947078922480
def w481 : Nat := 18378344610675883788
def w482 : Nat := 38113539793578
def w483 : Nat := 11725260720810
def w484 : Nat := 187604171532960
def w485 : Nat := 186959926438410
def w486 : Nat := 176652004925610
def w487 : Nat := 16861734294521965056
def w488 : Nat := 15348501729628968192
def w489 : Nat := 12286007253059807872
def w490 : Nat := 9271364252687040682
def w491 : Nat := 12297783022596030592
def w492 : Nat := 18374897590182395904
def w493 : Nat := 12322036599842974464
def w494 : Nat := 18446739679958006784
def w495 : Nat := 12250540864820128258
def w496 : Nat := 18446463685359501564
def w497 : Nat := 18229722472863562752
def w498 : Nat := 12538212680541974016
def w499 : Nat := 48977393283367086
def w500 : Nat := 12252229740450589192
def w501 : Nat := 280427004755724
def w502 : Nat := 18446729784353354496
def w503 : Nat := 267181325611776
def w504 : Nat := 18446743030032498444
def w505 : Nat := 6144129543616877892
def w506 : Nat := 17578660955975578368
def w507 : Nat := 18374914082856816384
def w508 : Nat := 12297791268933240832
def w509 : Nat := 3732415143318664140
def w510 : Nat := 281251638476748
def w511 : Nat := 14757451334060670924
def w512 : Nat := 11578931322440163504
def w513 : Nat := 18446649666033396258
def w514 : Nat := 12259548201515919906
def w515 : Nat := 18446650542206724846
def w516 : Nat := 6148821159733690436
def w517 : Nat := 13902824189954408688
def w518 : Nat := 18446518678120772352
def w519 : Nat := 17361588704580255984
def w520 : Nat := 11574445314997792944
def w521 : Nat := 12249996597974317824
def w522 : Nat := 17294033679361818624
def w523 : Nat := 18379132960513182732
def w524 : Nat := 47888859591746218
def w525 : Nat := 67607801776582896
def w526 : Nat := 12249978052305529378
def w527 : Nat := 17294086662078394416
def w528 : Nat := 12250052673067347456
def w529 : Nat := 6125138486719732992
def w530 : Nat := 17678035916428738560
def w531 : Nat := 12297817657212313600
def w532 : Nat := 14757448035525786828
def w533 : Nat := 18446650207199275680
def w534 : Nat := 14770906264011328764
def w535 : Nat := 18446649562954181130
def w536 : Nat := 12297828695278266890
def w537 : Nat := 18446639255032668330
def w538 : Nat := 12297818344407081120
def w539 : Nat := 18422818292661682080
def w540 : Nat := 6124999948254600960
def w541 : Nat := 12249983403834781440
def w542 : Nat := 18422812838053214890
def w543 : Nat := 47862471312673450
def w544 : Nat := 12249977949226314250
def w545 : Nat := 12250065867206883840
def w546 : Nat := 18374967203012345680
def w547 : Nat := 14700026264090115072
def w548 : Nat := 12249978593471408800
def w549 : Nat := 5787214514240901360
def w550 : Nat := 11574427997689651440
def w551 : Nat := 6148914326164296960
def w552 : Nat := 2459566460610159274
def w553 : Nat := 3689348595698578176
def w554 : Nat := 723402415575534250
def w555 : Nat := 18229723349036891340
def w556 : Nat := 868082898690641100
def w557 : Nat := 11574427697041940650
def w558 : Nat := 16492674420480
def w559 : Nat := 14757320492176935116
def w560 : Nat := 17361646978696541680
def w561 : Nat := 224300372118528
def w562 : Nat := 4919281286570626116
def w563 : Nat := 12297679848891622058
def w564 : Nat := 17361644779673285616
def w565 : Nat := 56075093029632
def w566 : Nat := 2459715410076019234
def w567 : Nat := 12297818387356754090
def w568 : Nat := 18413248040372076424
def w569 : Nat := 1157442765409226768
def w570 : Nat := 18441958926089912302
def w571 : Nat := 1224997790627664128
def w572 : Nat := 9570295239278626
def w573 : Nat := 37529424241186
def w574 : Nat := 18394107449893519172
def w575 : Nat := 13474975696904305408
def w576 : Nat := 70369817935872250
def w577 : Nat := 275951648832250
def w578 : Nat := 15914838024376868060
def w579 : Nat := 22518341739479120
def w580 : Nat := 88304527626320
def w581 : Nat := 3684563667122271010
def w582 : Nat := 18446743708637331370
def w583 : Nat := 730144440490
def w584 : Nat := 11038065953290
def w585 : Nat := 17361464872083148880
def w586 : Nat := 18374967589559402410
def w587 : Nat := 18429010879589711808
def w588 : Nat := 278159262022908
def w589 : Nat := 3458817291183992832
def w590 : Nat := 13511005043687472
def w591 : Nat := 52982716575792
def w592 : Nat := 12288259087233755784
def w593 : Nat := 18446743854666219468
def w594 : Nat := 12316969972951591662
def w595 : Nat := 12297791853048793224
def w596 : Nat := 12297904441321516782
def w597 : Nat := 12297679264776069666
def w598 : Nat := 18374967735588290508
def w599 : Nat := 18374742559042843392
def w600 : Nat := 6147507294877799760
def w601 : Nat := 1030792151280
def w602 : Nat := 6148909172203540560
def w603 : Nat := 71777149870080240
def w604 : Nat := 12297917687000660730
def w605 : Nat := 14757448241684217084
def w606 : Nat := 18374967890207113200
def w607 : Nat := 14757394382794312704
def w608 : Nat := 18446744069414584320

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
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 10995706271387654296
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (240,3,[0,1],true) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(240,3,[0,1],true)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [1,2,4,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (170,3,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(170,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (204,3,[0,2],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(204,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [736]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 9773523273477425058
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (52224,3,[0,2],true) := mkSlice (w := 10) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (43520,3,[1,2],true) := mkSlice (w := 9) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(52428,4,[0,2,3],false),(43690,4,[3,1,2],true),(65280,4,[2,0,1],true),(13107,3,[0,3,2],false),(3855,3,[3,0,1],false),(52224,3,[0,2],true),(43520,3,[1,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_6
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(6,[]),(5,[]),(0,[]),(1,[]),(3,[]),(4,[]),(2,[]),(5,[]),(6,[]),(1,[]),(1,[(2,0,1)]),(0,[(3,0,2)]),(3,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(0,[(3,1,2)]),(0,[(1,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,32,128,256,512,1024,32768]
def s5_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 19 19 511 7 9 512 18049651735527937 9223372036854775807 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[6,4,9,5,10,7,14,12,0,1,19,2,13,20,15,21],[22,23,24,25,26,27,18,11,16,17,8,28,3]]
def s5_d_3 : List (List Nat) := [[w3,w0,w2,w4],[w3,w5,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [187]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w4,w7],[w3,w0,w1,w2],[w5,w0,w2,w4,w7],[w8,w5,w0,w2,w7],[w3,w5,w0,w2],[w9,w0,w1,w2,w10],[w0,w1,w2,w10],[w11,w0,w1,w2,w7],[w12,w0,w1,w2],[w13,w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 29 [13161236709887817675,15842321442565961571,444239623783]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 10 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w5,w0,w1,w2,w7],[w5,w0,w2,w7],[w14,w0,w2,w7],[w15,w0,w1,w2,w7],[w9,w0,w1,w2,w7],[w0,w16,w1,w2,w7],[w17,w0,w1,w2,w7],[w0,w1,w18,w2,w7],[w19,w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 10) (nx := s5_x_4) (decHints s5_P 184 [70926197925614353,72341474465813170,4630269621621088513,16226773069780607851,4841388305379647029,76619760730518562,3833560847848981555,63332984760058894,3468352331100193312,16213242341138432195,298437431466795264,302661595738022145,5972351733590007825,226]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 9 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 9) (nx := s5_x_5) (decHints s5_P 26 [835058583912088250,9275194806105772217,2869627803]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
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
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s6_d_2 : List (List Nat) := [[w5,w20,w2],[w0,w1,w21],[w0,w1,w22],[w0,w1,w23],[w0,w24,w1],[w0,w25,w2],[w26,w0,w2],[w0,w27,w2],[w28,w0,w2],[w9,w29,w1],[w1,w30,w2],[w11,w1,w2],[w31,w1,w2],[w32,w1,w2],[w17,w33,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 15 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w5,w0,w1,w2],[w0,w1,w20,w2],[w14,w0,w1,w2],[w34,w0,w1,w2],[w15,w0,w1,w2],[w0,w1,w2,w35],[w9,w0,w1,w2],[w29,w0,w1,w2],[w0,w16,w1,w2],[w0,w1,w2,w36],[w17,w0,w1,w2],[w33,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decHints s6_P 18 [12734510242861429248,28423090]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 12 [204618808509216]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 1799778463527868666
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,11,12],[0,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,2048,4096]
def s7_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 12 12 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11]]
def s7_d_5 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 16 [840345606539194896,2016]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 270783059417236418
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,64,128,256,512]
def s8_QM : List Nat := [1,4,8,16,32,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [53216]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 12461650318627745008
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1504]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 13604456161906310348
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,6,7,10,11,12,13,15],[0,1,4,5,8,9,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,32768]
def s10_QM : List Nat := [1,2,16,32,256,512,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2272]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 12442509728149187756
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 255020220199601034
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,128,256,512]
def s12_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_3 : List (List Nat) := [[w37,w1,w2,w7],[w0,w1,w36,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 211109453807616750
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512]
def s13_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16918030148870662856
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 1080317444951510782
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(21845,3,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s15_QM : List Nat := [1,256,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 13599952493558414524
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (85,3,[1,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(85,3,[1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,16,32,128]
def s16_QM : List Nat := [1,2,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [480]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 243091360849044046
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (65535,7,[0,2,3,1],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (858993459,6,[0,3,4,2],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (4042322160,6,[1,0,3,4],false) := mkSlice (w := 4) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (2863311530,5,[4,1,2,3],true) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (3435973836,5,[4,3,0,2],true) := mkSlice (w := 2) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (4278255360,5,[0,2,1,4],false) := mkSlice (w := 8) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (1431655765,4,[4,1,2,3],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (4294901760,4,[2,3,1,0],true) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (16711935,4,[1,4,0,2],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (252645135,4,[0,4,1,3],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (808464432,5,[0,3,4],false) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (3233857728,4,[4,0,3],true) := mkSlice (w := 6) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (61680,4,[0,3,1],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (52428,4,[3,0,2],true) := mkSlice (w := 2) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (2290649224,4,[4,2,3],true) := mkSlice (w := 3) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (84215045,3,[4,1,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (255,3,[1,0,2],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (3342387,3,[4,0,2],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_20 : SliceProp true s17_R s17_T (855651072,3,[0,4,2],false) := mkSlice (w := 8) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_21 : SliceProp true s17_R s17_T (2852170240,3,[4,1,2],true) := mkSlice (w := 9) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_22 : SliceProp true s17_R s17_T (49344,3,[0,3],true) := mkSlice (w := 6) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_23 : SliceProp true s17_R s17_T (34952,3,[2,3],true) := mkSlice (w := 3) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(65535,7,[0,2,3,1],false),(858993459,6,[0,3,4,2],false),(4042322160,6,[1,0,3,4],false),(2863311530,5,[4,1,2,3],true),(3435973836,5,[4,3,0,2],true),(4278255360,5,[0,2,1,4],false),(1431655765,4,[4,1,2,3],false),(4294901760,4,[2,3,1,0],true),(16711935,4,[1,4,0,2],false),(252645135,4,[0,4,1,3],false),(808464432,5,[0,3,4],false),(3233857728,4,[4,0,3],true),(61680,4,[0,3,1],false),(52428,4,[3,0,2],true),(43690,4,[1,2,3],true),(2290649224,4,[4,2,3],true),(84215045,3,[4,1,3],false),(255,3,[1,0,2],false),(3855,3,[0,1,3],false),(3342387,3,[4,0,2],false),(855651072,3,[0,4,2],false),(2852170240,3,[4,1,2],true),(49344,3,[0,3],true),(34952,3,[2,3],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_23
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(10,[]),(0,[]),(15,[]),(0,[(0,0,3)]),(23,[]),(11,[]),(22,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(5,[]),(0,[(2,0,2)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[]),(3,[]),(4,[]),(2,[]),(10,[]),(5,[]),(0,[(2,0,3)]),(6,[]),(15,[]),(23,[]),(10,[(0,0,1)]),(10,[(2,0,1)]),(1,[(1,1,2)]),(10,[(1,1,2)]),(19,[]),(10,[(2,1,2)]),(11,[]),(21,[]),(22,[]),(16,[]),(0,[(0,0,2)]),(17,[]),(0,[(2,0,2)]),(18,[]),(0,[(0,0,1),(2,3,4)]),(2,[(1,1,2)]),(10,[(1,0,1)]),(0,[(0,0,1),(1,2,4)]),(0,[(0,0,1)]),(2,[(3,1,2)]),(0,[(0,0,1),(2,2,4)]),(10,[(3,0,1)]),(10,[(1,0,2)]),(7,[]),(10,[(2,0,2)]),(0,[(2,0,1)]),(5,[(2,0,3)]),(20,[]),(0,[(2,0,2),(2,3,4)]),(0,[(0,2,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,2,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(2,3,4)]),(0,[(2,1,2),(2,0,4)]),(3,[(0,1,3)]),(1,[]),(6,[]),(1,[(3,0,1)]),(8,[]),(2,[]),(9,[]),(0,[(2,0,3),(2,2,4)]),(10,[(3,0,1)]),(7,[]),(10,[(2,1,2)]),(0,[(0,0,3)]),(5,[]),(10,[]),(15,[]),(0,[(0,0,3),(1,0,3),(3,4,5)]),(14,[]),(2,[(2,1,2),(1,3,4)]),(10,[(2,0,1),(1,2,3)]),(15,[(3,0,2)]),(11,[]),(13,[]),(10,[(2,0,1)]),(1,[(0,0,1)]),(21,[]),(10,[(0,0,1)]),(10,[(1,0,1)]),(0,[(0,0,1),(1,0,3),(1,1,3)]),(13,[(0,1,2)]),(22,[]),(16,[]),(0,[(2,0,2)]),(5,[(1,1,2)]),(20,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(14,[(0,0,2)]),(17,[]),(23,[]),(10,[(1,1,2)]),(18,[]),(0,[(0,0,1),(2,3,4),(1,2,4)]),(0,[(0,0,1),(2,3,4)]),(19,[]),(10,[(1,0,2)]),(10,[(2,0,2)]),(0,[(0,0,1),(1,2,4)]),(5,[(2,0,3)]),(0,[(0,0,1),(2,2,4)]),(0,[(0,0,1)]),(10,[(3,0,2)]),(2,[(0,1,2),(1,1,2)]),(0,[(2,0,2),(2,3,4)]),(10,[(2,0,1),(2,2,3)]),(0,[(0,0,2)]),(0,[(0,1,2),(2,3,4)]),(2,[(3,1,2),(1,3,4)]),(0,[(3,2,3)]),(10,[(1,0,2),(0,1,3)]),(10,[(1,0,2),(3,1,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(2,1,2),(2,0,4)]),(10,[(0,0,2)]),(10,[(3,1,2)]),(4,[(0,2,3)]),(1,[(2,0,1),(1,2,4)]),(15,[(3,0,2)]),(5,[]),(10,[(2,0,1)]),(10,[(2,0,1),(1,2,3)]),(10,[(0,0,1)]),(0,[(0,0,1),(1,0,3),(1,1,3)]),(13,[(0,1,2)]),(11,[]),(7,[]),(6,[]),(5,[(1,1,2)]),(13,[]),(15,[]),(20,[]),(21,[]),(11,[(3,0,2)]),(18,[]),(10,[]),(10,[(0,0,2)]),(0,[(0,0,1),(2,3,4),(1,2,4)]),(16,[]),(1,[(2,1,2),(2,3,4)]),(2,[(3,1,2),(1,3,4)]),(19,[]),(0,[(0,0,1)]),(15,[(3,0,1)]),(14,[]),(10,[(1,0,2),(3,1,3)]),(0,[(2,0,1),(3,1,2),(2,0,5)]),(0,[(2,0,1),(2,1,2)]),(0,[(0,0,1),(2,3,4)]),(10,[(2,0,2),(3,0,2)]),(10,[(2,0,2)]),(10,[(1,0,1)]),(23,[]),(12,[]),(5,[(2,0,3)]),(1,[(1,0,2),(0,3,4)]),(11,[(0,0,2),(2,1,3)]),(22,[]),(10,[(1,0,2),(0,1,3)]),(10,[(3,1,2)]),(0,[(0,1,2),(2,0,4)]),(10,[(2,0,1)]),(10,[(0,0,1)]),(0,[(0,0,1),(1,0,3),(1,1,3),(0,2,6)]),(3,[(1,1,2),(0,3,4)]),(13,[(0,1,2)]),(11,[(3,0,2)]),(10,[(2,0,1),(1,2,3)]),(15,[(3,0,2)]),(9,[(1,0,1)]),(14,[]),(14,[(2,0,1)]),(16,[]),(0,[(1,0,3),(1,1,3),(0,2,5),(2,4,6),(0,0,1)]),(4,[(0,2,3),(3,0,1)]),(13,[(0,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,9,13,15,16,17,18,19,20,22,24,25],[0,4,5,7,8,10,11,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,64,512,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s17_QM : List Nat := [1,16,32,128,256,1024,2048,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 189 189 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[27,28,79,23,94,67,89,38,24,37,71,74,73,85,33,81],[95,26,103,36,98,86,105,69,3,147,131,5,42,40,35,47],[151,77,30,102,7,108,109,133,41,87,39,6,90,134,144,78],[91,137,44,29,4,59,1,52,13,82,48,75,56,9,51,60],[83,112,435,34,154,125,53,145,143,111,110,65,45,189,156,96],[142,168,190,198,117,107,195,197,138,25,32,194,139,97,192,199],[200,214,84,93,316,193,196,215,219,237,166,261,66,72,403,449],[507,21,50,58,201,216,218,157,227,228,242,244,249,257,275,323],[113,400,401,115,191,130,202,204,205,206,207,209,213,217,221,247],[248,260,262,265,292,317,351,389,395,418,446,450,451,569,688,694],[696,203,224,226,233,252,253,269,279,283,287,337,338,114,381,384],[388,394,405,406,407,430,431,444,448,470,508,530,543,589,621,120],[692,698,12,180,208,210,146,211,212,220,222,225,229,232,234,235],[165,239,241,258,266,270,276,278,310,327,350,356,380,383,391,396],[399,404,423,428,433,436,453,467,492,495,513,523,524,525,538,540],[544,558,562,576,577,579,595,596,622,635,637,659,690,695,734,46],[61,10,17,178,181,129,223,231,236,240,245]]
def s17_d_2 : List (List Nat) := [[w15,w38,w39],[w40,w15,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [831711]) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w41,w20,w38,w42],[w15,w20,w43,w44],[w15,w43,w7,w39],[w45,w15,w38,w42],[w15,w20,w43,w46],[w45,w40,w15,w42],[w45,w15,w43,w39],[w15,w43,w39],[w15,w1,w38,w47],[w40,w15,w1,w47],[w15,w43,w48,w49],[w50,w51,w7,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 7 [2243349726977192479,12854294679031]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 12 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w53,w0,w1,w2,w54],[w41,w20,w36,w55,w42],[w56,w15,w20,w7,w42],[w41,w15,w20,w43,w42],[w15,w20,w43,w55,w42],[w15,w20,w38,w7,w42],[w15,w20,w36,w7,w44],[w15,w20,w57,w7,w42],[w58,w15,w20,w43,w42],[w40,w15,w20,w7,w42],[w53,w15,w20,w43,w42],[w15,w59,w20,w7,w42],[w45,w15,w43,w7,w42],[w15,w20,w43,w38,w42],[w40,w15,w20,w43,w42],[w45,w15,w43,w42],[w15,w1,w18,w7,w60],[w0,w2,w43,w54],[w0,w2,w43,w7,w39],[w45,w0,w2,w43,w39],[w0,w2,w43,w39],[w17,w0,w61,w7,w54],[w53,w0,w1,w2,w62],[w0,w25,w2,w7,w63],[w64,w25,w2,w55,w65],[w0,w25,w2,w55,w62],[w66,w0,w25,w7,w42],[w66,w0,w25,w55,w42],[w53,w0,w25,w2,w62],[w0,w67,w2,w7,w62],[w64,w26,w2,w55,w65],[w15,w68,w69,w7,w42],[w41,w0,w1,w38,w42],[w15,w0,w1,w43,w44],[w70,w1,w2,w7,w71],[w72,w53,w0,w1,w73],[w74,w15,w1,w7,w65],[w19,w75,w15,w1,w73],[w76,w15,w1,w7,w49],[w64,w76,w15,w1,w7],[w77,w15,w1,w7,w65],[w78,w15,w1,w7,w65],[w70,w79,w15,w1,w7],[w15,w1,w43,w7,w47],[w80,w15,w1,w38,w42],[w15,w0,w1,w43,w46],[w80,w40,w15,w1,w42],[w80,w15,w1,w43,w47],[w15,w1,w43,w47],[w81,w0,w1,w82,w7],[w15,w1,w48,w7,w49],[w15,w48,w7,w49],[w83,w15,w43,w48,w42],[w0,w18,w38,w48,w42],[w84,w15,w0,w7,w85],[w86,w1,w2,w7,w87],[w1,w2,w7,w88,w65],[w1,w50,w7,w89,w65],[w64,w19,w1,w50,w65],[w19,w1,w82,w90,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 12) (nx := s17_x_3) (decHints s17_P 74 [16078398363574071839,18018337651076234912,3396269711897261855,1949494180612607475,211863657045205215,17415665955391840479,10158765667019332365,17928703604797143247,17559780812395592461,12894844632549760916,1006782369261400287,8210659760944504635,3441304885985259743,9870148245572780538,18000756842132798495,10323079268998778504,117707675503864]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w1,w50,w91,w7,w65],[w92,w50,w7,w52,w65],[w92,w50,w51,w7,w42],[w64,w92,w50,w7,w65],[w70,w92,w50,w7,w52],[w93,w1,w50,w7,w94],[w95,w19,w1,w90,w42],[w93,w1,w50,w7,w52],[w92,w50,w7,w42,w96],[w92,w50,w7,w52,w97],[w93,w92,w50,w7,w52],[w0,w98,w2,w99,w73],[w0,w2,w100,w7,w101],[w0,w2,w100,w7,w102],[w103,w2,w7,w42,w65],[w103,w104,w7,w42,w65],[w70,w105,w2,w7,w101],[w106,w1,w2,w7,w49],[w0,w1,w82,w107,w7],[w0,w104,w107,w7,w108],[w109,w0,w104,w7,w42],[w110,w104,w111,w7,w42],[w0,w104,w111,w7,w108],[w64,w1,w2,w112,w96],[w113,w0,w1,w2,w7],[w95,w114,w1,w2,w7],[w0,w48,w7,w115,w49],[w116,w0,w48,w7,w49],[w0,w2,w43,w48,w49],[w117,w0,w1,w7,w49],[w0,w118,w2,w7,w49],[w117,w0,w1,w7,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 12) (nx := s17_x_3) (decHints s17_P 11 [16098976639681885487,10019938184513910960,1178036749316319]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := (s17_d_4_0 ++ s17_d_4_1)
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 s17_l_4_1)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 92 = s17_d_4.length := rfl
def s17_d_5_0 : List (List Nat) := [[w120,w53,w0,w1,w2,w42],[w15,w1,w20,w121,w7,w42],[w15,w1,w20,w2,w7,w73],[w15,w0,w1,w122,w18,w42],[w15,w0,w1,w2,w7,w54],[w120,w15,w0,w1,w18,w42],[w41,w1,w20,w2,w55,w42],[w41,w15,w20,w36,w7,w42],[w15,w20,w36,w7,w55,w42],[w15,w1,w20,w18,w55,w42],[w15,w1,w20,w2,w7,w44],[w58,w15,w20,w36,w7,w42],[w53,w15,w20,w36,w7,w42],[w53,w15,w1,w20,w18,w42],[w123,w15,w20,w7,w42],[w15,w20,w43,w7,w42],[w15,w20,w43,w42],[w124,w15,w1,w18,w7,w42],[w0,w1,w2,w7,w125],[w17,w0,w20,w2,w7,w73],[w105,w0,w20,w2,w7,w42],[w0,w2,w36,w7,w54],[w120,w0,w2,w43,w42],[w45,w0,w2,w43,w7,w42],[w45,w0,w2,w43,w42],[w126,w0,w20,w2,w7,w42],[w13,w20,w2,w7,w112,w42],[w126,w13,w20,w2,w7,w42],[w127,w0,w2,w7,w42],[w17,w0,w2,w7,w54],[w128,w0,w2,w7,w42],[w0,w129,w130,w2,w7,w42],[w0,w1,w130,w2,w7,w54],[w131,w0,w1,w2,w7,w54],[w0,w1,w61,w2,w7,w54],[w0,w1,w20,w2,w7,w49],[w0,w1,w18,w2,w7,w60],[w124,w0,w1,w2,w7,w60],[w0,w1,w2,w7,w60],[w0,w1,w132,w2,w7,w73],[w0,w1,w132,w2,w73],[w0,w1,w133,w2,w7,w73],[w0,w1,w23,w7,w73],[w0,w24,w1,w7,w73],[w0,w1,w67,w2,w55,w42],[w0,w1,w25,w18,w55,w42],[w0,w1,w25,w2,w7,w44],[w134,w53,w0,w1,w2,w42],[w15,w0,w1,w67,w18,w42],[w15,w0,w1,w2,w7,w62],[w134,w15,w0,w1,w18,w42],[w135,w0,w25,w2,w7,w42],[w135,w0,w2,w7,w42],[w53,w0,w25,w2,w7,w42],[w25,w2,w7,w55,w42,w65],[w70,w25,w2,w7,w55,w42],[w0,w67,w25,w2,w55,w42],[w134,w0,w25,w2,w55,w42],[w0,w25,w18,w7,w55,w42],[w0,w25,w18,w55,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 219 [12465893100506378783,17271901915251888123,17523349990721483248,2246677167586553713,9286336649052556795,18143950664842068472,15767045998384783355,3401053480695942342,12464063455788253690,18157226912466522107,2284718294420954733,5723351627040909052,16636210054172172220,5738993011537204465,13816059456344227770,16500486309249000703,18266845481494510587,18266846207655432017,2232540765056978128,17662926356403583375,16122812778796797136,5709787852464506582,11886083878625715450,18425304830389582415,2292601727347400529,13904054411197403645,10364184137341844047,3294650183502062299,18091787838022676783,14756322135668051758,5192072988236521467,7915357544075213967,15059669229780024637,18114321845908987899,16086250998657367087,704353453200]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w19,w0,w25,w7,w55,w42],[w0,w25,w50,w7,w55,w42],[w0,w25,w2,w55,w42,w136],[w64,w0,w25,w2,w55,w42],[w0,w25,w2,w7,w42,w137],[w138,w0,w25,w2,w7,w42],[w0,w139,w25,w2,w7,w42],[w0,w139,w2,w7,w42],[w0,w25,w2,w7,w55,w42],[w0,w25,w2,w7,w44],[w58,w19,w0,w25,w7,w42],[w0,w25,w2,w7,w42,w140],[w141,w0,w25,w2,w7,w42],[w53,w0,w67,w25,w2,w42],[w134,w53,w0,w25,w2,w42],[w53,w0,w25,w2,w42,w136],[w64,w53,w0,w25,w2,w42],[w64,w0,w25,w2,w7,w142],[w0,w143,w2,w7,w42],[w0,w25,w2,w7,w144,w42],[w0,w25,w2,w145,w7,w42],[w64,w15,w25,w2,w7,w65],[w15,w0,w67,w25,w18,w42],[w15,w0,w25,w2,w7,w62],[w134,w15,w0,w25,w18,w42],[w15,w0,w146,w25,w7,w42],[w147,w0,w25,w2,w7,w42],[w148,w0,w25,w2,w7,w42],[w0,w149,w2,w7,w42],[w0,w25,w2,w7,w73],[w134,w0,w67,w2,w7,w42],[w134,w0,w25,w2,w7,w62],[w0,w25,w2,w7,w62],[w150,w0,w2,w7,w42],[w64,w0,w25,w2,w7,w136],[w26,w15,w0,w151,w7,w42],[w26,w2,w7,w55,w42,w65],[w70,w26,w2,w7,w55,w42],[w26,w0,w50,w7,w42],[w64,w26,w0,w2,w55,w42],[w138,w26,w0,w2,w7,w42],[w26,w0,w2,w7,w44],[w26,w0,w2,w7,w42,w140],[w26,w53,w0,w2,w42,w136],[w64,w26,w0,w2,w7,w142],[w64,w26,w15,w2,w7,w65],[w15,w0,w68,w7,w42],[w26,w147,w0,w2,w7,w42],[w26,w148,w0,w2,w7,w42],[w26,w0,w2,w7,w42,w152],[w153,w0,w2,w7,w42],[w26,w0,w2,w7,w42,w73],[w26,w0,w2,w7,w73],[w37,w26,w2,w7,w42,w65],[w64,w26,w0,w2,w7,w65],[w26,w0,w82,w7,w42],[w53,w0,w1,w2,w154,w42],[w53,w15,w0,w151,w1,w42],[w15,w1,w2,w7,w49],[w0,w155,w2,w7,w55,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 110 [13812926457836207083,13173697395877412798,13083203121277959870,15132011807299206846,14757446219448921595,3313362570642927355,13816678480246455103,12957945457000648190,15200192673655734207,3404416950788304332,6694865754295946941,15266301981495389163,13898917359153630899,6667876059919069909,6695595964217463007,3308788842519940843,251]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w156,w0,w1,w2,w7,w42],[w19,w41,w0,w1,w55,w42],[w156,w0,w1,w2,w55,w42],[w156,w0,w1,w2,w42],[w41,w0,w1,w36,w55,w42],[w56,w15,w0,w1,w7,w42],[w41,w15,w0,w1,w43,w42],[w0,w1,w2,w7,w49],[w83,w1,w2,w7,w42,w65],[w106,w0,w1,w2,w7,w42],[w157,w0,w1,w2,w7,w42],[w158,w0,w1,w2,w7,w42],[w159,w41,w0,w1,w2,w42],[w53,w0,w1,w18,w55,w42],[w53,w0,w1,w50,w7,w42],[w70,w1,w2,w7,w55,w142],[w64,w0,w1,w2,w55,w142],[w0,w160,w2,w7,w55,w42],[w161,w1,w2,w7,w55,w65],[w64,w15,w1,w2,w55,w65],[w138,w15,w1,w2,w7,w65],[w15,w0,w1,w43,w55,w42],[w15,w0,w1,w38,w7,w42],[w15,w0,w48,w7,w55,w42],[w66,w15,w0,w1,w7,w42],[w66,w15,w0,w1,w55,w42],[w15,w0,w162,w7,w55,w42],[w163,w1,w2,w7,w55,w65],[w64,w1,w2,w55,w65],[w70,w1,w2,w7,w55,w101],[w0,w1,w164,w7,w55,w42],[w64,w0,w1,w2,w55,w101],[w0,w1,w2,w7,w165,w42],[w92,w0,w50,w7,w42],[w53,w0,w166,w2,w7,w42],[w53,w0,w1,w2,w7,w44],[w53,w0,w1,w2,w44],[w15,w0,w1,w36,w7,w44],[w19,w15,w0,w1,w7,w44],[w53,w156,w0,w1,w2,w42],[w15,w0,w1,w57,w7,w42],[w58,w15,w0,w1,w43,w42],[w70,w58,w1,w2,w7,w101],[w0,w1,w2,w7,w71,w42],[w58,w0,w1,w2,w99,w42],[w53,w15,w0,w167,w7,w42],[w15,w1,w2,w7,w140,w65],[w64,w53,w0,w1,w2,w142],[w53,w0,w160,w2,w7,w42],[w168,w53,w0,w1,w7,w42],[w64,w53,w15,w1,w2,w65],[w40,w15,w0,w1,w7,w42],[w53,w15,w0,w1,w43,w42],[w53,w15,w0,w48,w7,w42],[w53,w0,w169,w2,w7,w42],[w53,w0,w170,w2,w7,w42],[w53,w0,w1,w2,w7,w73],[w53,w106,w0,w1,w2,w42],[w53,w0,w1,w2,w42,w73],[w53,w0,w1,w2,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 86 [14969060603517673451,3247938376291005948,18144135581502532587,1581307451445079019,17536803423121227055,16979692974025472770,4466250046244970318,2246503377019861821,8650851638665148667,7908880351723769083,12767700459309562831,13815934519780904446,8571984739060974078]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w64,w53,w0,w1,w2,w65],[w171,w53,w0,w1,w2,w42],[w172,w0,w1,w2,w7,w42],[w53,w173,w0,w1,w2,w42],[w53,w0,w1,w82,w42],[w0,w1,w2,w145,w7,w142],[w70,w19,w15,w1,w7,w142],[w15,w1,w2,w145,w7,w65],[w161,w19,w15,w1,w7,w65],[w161,w116,w15,w1,w7,w65],[w161,w81,w0,w1,w2,w7],[w74,w15,w0,w1,w7,w42],[w0,w160,w2,w7,w144,w42],[w0,w160,w2,w145,w7,w42],[w0,w1,w2,w145,w7,w65],[w15,w174,w0,w1,w7,w42],[w168,w174,w0,w1,w7,w42],[w86,w15,w1,w2,w7,w42],[w175,w0,w1,w18,w7,w42],[w176,w15,w0,w1,w7,w42],[w15,w1,w2,w7,w73,w65],[w177,w0,w1,w2,w7,w73],[w75,w15,w1,w2,w7,w73],[w19,w15,w0,w1,w7,w73],[w72,w15,w0,w1,w7,w73],[w37,w19,w75,w15,w1,w42],[w0,w1,w18,w178,w7,w42],[w70,w19,w15,w1,w7,w65],[w76,w15,w0,w1,w7,w42],[w15,w0,w1,w179,w7,w42],[w76,w15,w1,w7,w42,w65],[w76,w15,w1,w7,w42],[w64,w15,w1,w18,w7,w65],[w15,w1,w179,w7,w42,w65],[w64,w19,w15,w1,w7,w65],[w15,w1,w180,w7,w42,w65],[w64,w116,w15,w1,w7,w65],[w116,w15,w1,w181,w7,w42],[w171,w116,w15,w1,w7,w42],[w64,w148,w1,w2,w7,w65],[w64,w182,w1,w2,w7,w65],[w64,w15,w1,w183,w7,w65],[w64,w15,w1,w82,w7,w65],[w15,w1,w82,w7,w65],[w64,w15,w1,w2,w181,w65],[w64,w171,w15,w1,w2,w65],[w70,w81,w15,w1,w2,w7],[w70,w81,w1,w2,w7],[w70,w15,w1,w18,w7,w101],[w70,w15,w146,w1,w7,w42],[w15,w59,w0,w1,w7,w42],[w80,w15,w1,w43,w7,w42],[w15,w0,w1,w43,w38,w42],[w40,w15,w0,w1,w43,w42],[w80,w15,w1,w43,w42],[w64,w81,w0,w1,w2,w7],[w79,w15,w0,w1,w7,w42],[w15,w0,w1,w18,w99,w42],[w159,w15,w0,w1,w18,w42],[w182,w0,w1,w2,w7,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 165 [6699964662299882783,16126275304698744811,14249564257944128400,1085080800691552181,8015711293561560764,14123209745333673912,6695722328030706683,17649252072219732987,16997709513054218509,17004458656562936827,16999958277133144287,14780790950652465567,1005409633319318236,13515548685252661002,1111756871853542910,1006227811693366781,1005042550000918314,11592213751188417322,18428656073051078578,14024047967851198989,8049326024607792325,14969067671318745017,14757251401766484476,18428655800535727375,1106185250552520668,1138514554885962957,13605370058758814925,449743]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w15,w0,w1,w82,w7,w101],[w0,w1,w2,w7,w184,w42],[w185,w0,w1,w2,w7,w42],[w84,w0,w2,w7,w42],[w186,w0,w50,w7,w42],[w15,w1,w18,w7,w49],[w83,w15,w1,w48,w7,w42],[w83,w15,w48,w7,w42],[w15,w0,w18,w43,w48,w42],[w84,w15,w0,w7,w42],[w148,w0,w1,w18,w7,w42],[w19,w148,w0,w1,w7,w42],[w19,w182,w0,w1,w7,w42],[w0,w1,w50,w10,w7,w42],[w0,w1,w2,w10,w7,w49],[w0,w1,w2,w10,w7,w73],[w0,w1,w104,w10,w7,w42],[w187,w0,w1,w2,w7,w42],[w171,w0,w1,w2,w10,w42],[w37,w1,w2,w7,w87,w65],[w0,w1,w104,w7,w87],[w0,w1,w2,w181,w7,w87],[w171,w0,w1,w2,w7,w87],[w0,w1,w188,w7,w87],[w0,w1,w82,w7,w87],[w189,w1,w2,w7,w90,w87],[w161,w1,w2,w7,w90,w87],[w0,w1,w50,w7,w87],[w37,w75,w1,w2,w7,w87],[w0,w1,w2,w7,w144,w87],[w0,w1,w2,w145,w7,w87],[w9,w86,w1,w2,w7,w42],[w0,w1,w2,w190,w7,w73],[w0,w1,w2,w190,w7],[w9,w76,w0,w1,w7,w42],[w9,w191,w0,w1,w7,w42],[w192,w0,w1,w2,w7,w65],[w192,w0,w1,w18,w7,w42],[w192,w0,w1,w2,w7,w136],[w192,w0,w1,w2,w7,w193],[w163,w1,w2,w7,w154,w65],[w64,w194,w1,w2,w7,w65],[w29,w1,w2,w7,w49],[w195,w0,w2,w7,w42],[w196,w0,w1,w7,w42],[w197,w0,w1,w198,w2,w42],[w0,w199,w1,w2,w7,w42],[w197,w0,w1,w2,w99,w42],[w163,w1,w2,w7,w90,w152],[w13,w1,w2,w7,w42,w152],[w0,w1,w200,w2,w7,w101],[w1,w2,w7,w201,w42],[w0,w1,w2,w7,w202,w42],[w19,w86,w0,w1,w2,w42],[w86,w0,w1,w2,w203,w42],[w86,w1,w2,w203,w7,w42],[w86,w204,w1,w2,w7,w42],[w86,w1,w2,w7,w42,w205],[w86,w1,w2,w7,w42,w206],[w163,w86,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 116 [13330339197877784799,10447999004543098619,16050745319501065195,13744651722783387315,18146127367799755486,13816690424917958651,14384284917859005903,14758849720368758716,13741591730156596219,14929375783652413950,6695546822061899445,14780587422333586524,6630690550628860636,6695500191289315051,14118872088445132558,13776246191856233963,70926819289710270]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w17,w207,w0,w2,w7,w42],[w159,w17,w189,w0,w2,w42],[w163,w207,w0,w1,w2,w7],[w208,w1,w2,w7,w42],[w186,w2,w7,w90,w42,w65],[w176,w1,w2,w7,w42,w65],[w209,w1,w2,w7,w90,w65],[w1,w210,w2,w7,w42,w65],[w1,w2,w7,w90,w89,w65],[w19,w1,w50,w7,w42,w65],[w64,w19,w1,w2,w90,w65],[w163,w1,w50,w7,w65],[w64,w1,w50,w2,w7,w65],[w92,w50,w7,w42,w65],[w211,w1,w50,w7,w65],[w64,w1,w50,w7,w65],[w1,w2,w91,w7,w90,w65],[w1,w82,w2,w7,w90,w65],[w70,w186,w2,w7,w90,w42],[w70,w176,w1,w2,w7,w42],[w70,w1,w2,w7,w90,w212],[w70,w19,w1,w50,w7,w42],[w70,w92,w50,w7,w42],[w70,w1,w50,w7,w213],[w13,w1,w50,w7,w42],[w93,w1,w2,w7,w90,w94],[w0,w1,w50,w7,w94],[w0,w1,w50,w38,w7,w42],[w0,w1,w2,w7,w90,w49],[w176,w0,w2,w48,w7,w42],[w214,w186,w0,w2,w7,w42],[w0,w1,w2,w7,w88,w42],[w0,w1,w50,w7,w42,w89],[w19,w0,w50,w162,w7,w42],[w64,w19,w0,w1,w50,w42],[w19,w0,w1,w82,w90,w42],[w0,w1,w50,w91,w7,w42],[w0,w1,w50,w7,w52],[w92,w215,w50,w7,w42],[w92,w13,w50,w7,w42],[w92,w0,w50,w7,w42,w52],[w92,w0,w50,w7,w52],[w92,w0,w50,w216,w7],[w64,w92,w0,w50,w7,w42],[w64,w0,w1,w50,w7,w213],[w0,w217,w50,w7,w42],[w0,w1,w50,w218,w7,w42],[w95,w1,w2,w7,w90,w42],[w219,w0,w220,w7,w42],[w170,w121,w2,w7,w42,w65],[w0,w170,w2,w7,w42,w221],[w0,w170,w2,w7,w73,w206],[w0,w170,w2,w7,w73,w222],[w72,w0,w170,w2,w7,w73],[w0,w170,w2,w7,w223,w42],[w0,w98,w2,w7,w73,w101],[w0,w98,w2,w7,w73,w102],[w224,w0,w98,w2,w7,w73],[w70,w37,w1,w2,w7,w225],[w70,w37,w98,w2,w7,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 191 [17004731201022070732,13182281923024707563,17200477699743630846,3598638555371082994,16135266367985094379,17202608045746469616,17200881651948441840,3598638555371082994,18428653186378833643,4565547151588089792,14250971482310442684,13902255189111406261,13902259866379992757,6660081658606777797,18370428285867843579,14966764345243811121,13182282382687843029,17388211244046960126,16942046132903730993,15928983658602126428,15403390187616588019,17356850269898658774,3598626609676924666,3467200653886700861,11592035553765953085,2227941776820731572,17005326062296492861,4421667585355627837,15405903750815898875,159399376938482]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w37,w0,w98,w2,w99,w42],[w98,w121,w2,w7,w42,w65],[w0,w98,w2,w7,w42,w221],[w0,w98,w2,w7,w73,w225],[w75,w0,w98,w2,w73],[w226,w0,w98,w2,w7,w73],[w86,w0,w98,w2,w42],[w70,w37,w98,w2,w7,w225],[w0,w98,w104,w7,w42],[w1,w121,w2,w7,w73,w65],[w72,w0,w1,w121,w7,w73],[w227,w1,w2,w7,w42,w65],[w116,w1,w121,w7,w42,w65],[w64,w1,w121,w2,w7,w65],[w70,w1,w121,w2,w7,w101],[w228,w0,w1,w2,w7,w42],[w0,w1,w121,w2,w99,w42],[w1,w2,w7,w229,w73],[w0,w1,w2,w7,w230,w73],[w37,w0,w1,w2,w99,w73],[w0,w1,w2,w7,w223,w73],[w86,w0,w1,w2,w73],[w231,w37,w1,w2,w7,w102],[w231,w37,w224,w1,w2,w7],[w0,w1,w2,w232,w7,w73],[w37,w0,w1,w2,w43,w73],[w37,w233,w0,w1,w7,w73],[w0,w1,w104,w7,w73],[w116,w0,w1,w7,w73],[w13,w1,w2,w7,w42,w73],[w0,w1,w2,w100,w7,w42],[w17,w0,w2,w7,w73,w101],[w17,w0,w1,w234,w7,w42],[w0,w129,w2,w7,w73,w101],[w0,w1,w234,w2,w7,w101],[w0,w1,w2,w99,w7,w73],[w0,w1,w2,w99,w73],[w186,w0,w2,w7,w42,w73],[w19,w0,w1,w234,w7,w42],[w0,w1,w2,w235,w7,w73],[w0,w1,w2,w91,w7,w73],[w236,w0,w2,w7,w42,w73],[w237,w1,w2,w7,w42,w73],[w75,w131,w1,w2,w7,w73],[w19,w75,w0,w1,w2,w73],[w238,w0,w1,w2,w7,w73],[w0,w1,w2,w43,w7,w73],[w0,w1,w2,w43,w73],[w0,w1,w2,w239,w7,w73],[w240,w1,w2,w7,w73],[w13,w1,w2,w7,w73],[w0,w1,w2,w7,w241],[w0,w1,w2,w100,w7,w73],[w0,w1,w2,w100,w7],[w17,w0,w2,w7,w73,w102],[w17,w0,w1,w234,w7,w73],[w0,w129,w2,w7,w73,w102],[w0,w1,w234,w2,w7,w102],[w0,w1,w242,w7,w73],[w233,w0,w1,w7,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 101 [14717031263586221051,16937577232469064699,13744630095508364523,16962244766285946063,18117187436256521581,6642015583061372205,284816050022501468,12888391599145311293,16120757309148101838,15406729524105375666,1365388725297988563,14366268913205853485,4412804135015269333,15590653492013]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w224,w0,w1,w234,w2,w7],[w243,w224,w0,w1,w2,w7],[w0,w2,w48,w7,w73],[w186,w0,w2,w7,w73],[w72,w0,w1,w18,w7,w73],[w19,w0,w1,w234,w7,w73],[w0,w2,w244,w7,w73],[w236,w0,w2,w7,w73],[w237,w1,w2,w7,w73],[w86,w1,w2,w245,w7,w42],[w86,w246,w1,w2,w7,w42],[w37,w1,w2,w7,w247,w206],[w105,w1,w2,w7,w42,w65],[w37,w1,w2,w7,w94,w65],[w37,w1,w2,w107,w7,w42],[w37,w186,w2,w7,w42,w65],[w37,w1,w2,w7,w89,w65],[w37,w1,w2,w91,w7,w65],[w163,w37,w116,w1,w7,w65],[w37,w248,w2,w7,w42,w65],[w37,w116,w1,w104,w7,w42],[w37,w248,w104,w7,w42,w65],[w116,w227,w1,w7,w42,w65],[w37,w116,w1,w7,w87,w65],[w70,w105,w1,w2,w7,w42],[w70,w37,w1,w2,w7,w94],[w70,w37,w17,w2,w7,w101],[w70,w37,w1,w2,w7,w249],[w70,w37,w129,w2,w7,w101],[w70,w37,w1,w2,w7,w230],[w105,w0,w2,w7,w42,w101],[w37,w1,w2,w7,w42,w96],[w37,w1,w2,w7,w94,w250],[w93,w37,w1,w2,w7,w94],[w17,w0,w2,w7,w230,w42],[w0,w129,w2,w7,w230,w42],[w163,w0,w1,w2,w7,w230],[w64,w0,w1,w2,w7,w230],[w75,w0,w1,w2,w7,w49],[w83,w106,w1,w2,w7,w42],[w83,w75,w1,w2,w7,w49],[w75,w251,w169,w2,w7,w42],[w131,w1,w2,w7,w201,w42],[w0,w1,w2,w252,w7,w42],[w13,w1,w104,w7,w42],[w64,w13,w1,w2,w7,w65],[w253,w1,w2,w7,w42,w65],[w0,w1,w104,w254,w7,w42],[w0,w1,w104,w7,w94],[w93,w0,w1,w2,w107,w7],[w64,w0,w1,w2,w107,w7],[w255,w0,w1,w2,w7,w65],[w17,w0,w1,w82,w7,w65],[w256,w1,w104,w7,w42],[w64,w256,w1,w2,w7,w65],[w64,w257,w0,w1,w2,w7],[w0,w1,w104,w258,w7,w42],[w0,w129,w1,w259,w104,w42],[w260,w0,w129,w1,w104,w42],[w261,w0,w2,w7,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 87 [6642066443529550653,3246633799471004461,18433218975654424555,2158843727899123698,1107026773644405632,9654661322412885497,16992351461533938975,4420838356136941663,14251536428058648381,17570177900887789493,16135097786825436096,6678871188780079873,13816129892795162398,67571269887]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w0,w1,w104,w7,w262],[w0,w1,w2,w181,w262],[w0,w1,w104,w263,w7,w42],[w264,w0,w1,w259,w104,w42],[w64,w261,w0,w265,w2,w7],[w186,w2,w266,w7,w42,w65],[w83,w2,w48,w7,w42,w65],[w83,w186,w2,w7,w42,w65],[w83,w1,w2,w7,w49,w65],[w83,w1,w104,w7,w42,w65],[w83,w1,w104,w7,w42],[w83,w116,w1,w7,w42,w65],[w64,w83,w1,w2,w7,w65],[w76,w0,w2,w48,w7,w42],[w186,w0,w2,w7,w42,w267],[w186,w76,w0,w2,w7,w42],[w186,w0,w104,w7,w42,w65],[w186,w0,w104,w7,w42],[w64,w186,w0,w2,w7,w65],[w116,w0,w1,w259,w7,w42],[w76,w0,w1,w104,w7,w42],[w116,w76,w0,w1,w7,w42],[w76,w0,w1,w2,w7,w49],[w64,w76,w0,w1,w2,w7],[w268,w0,w1,w104,w7,w42],[w251,w1,w104,w7,w42,w65],[w64,w251,w1,w2,w7,w65],[w0,w1,w104,w179,w7,w42],[w64,w0,w1,w2,w179,w7],[w19,w0,w1,w82,w7,w65],[w269,w0,w1,w2,w7,w65],[w270,w1,w2,w7,w65],[w0,w1,w104,w91,w7,w65],[w271,w0,w1,w2,w7,w65],[w163,w171,w116,w0,w1,w7],[w64,w248,w0,w2,w7,w65],[w191,w116,w0,w1,w7,w42],[w171,w191,w0,w1,w2,w42],[w0,w1,w180,w104,w7,w42],[w64,w116,w0,w1,w104,w7],[w0,w2,w272,w7,w273,w42],[w191,w0,w2,w272,w7,w42],[w248,w13,w104,w7,w42,w65],[w248,w0,w104,w7,w108,w65],[w248,w0,w104,w107,w7,w42],[w64,w248,w0,w104,w7,w65],[w248,w0,w104,w181,w7,w42],[w171,w248,w0,w104,w7,w42],[w274,w0,w104,w7,w42,w65],[w191,w0,w1,w104,w181,w42],[w171,w191,w0,w1,w104,w42],[w0,w1,w104,w145,w7,w65],[w0,w275,w104,w7,w42],[w276,w0,w1,w104,w7,w42],[w0,w104,w272,w7,w273,w42],[w191,w0,w104,w272,w7,w42],[w0,w1,w104,w111,w7,w42],[w0,w1,w104,w7,w108],[w248,w110,w104,w7,w42],[w248,w13,w104,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 136 [13551326862473830395,18152710474046607615,1075055101994789883,16999783454834867263,2300191300057353420,13744088585123253942,6688956859069412815,18114040332551077724,17712304072411144028,3412772002453315570,13098100628380829135,13123484829340597455,18216988744207021519,135102960971333661,14339098124776093132,13904236916297287199,3602516999056258591,6695466106429240863,15429237722958265180,2261359885941065430,6]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w248,w0,w104,w7,w277,w42],[w248,w0,w104,w111,w7,w42],[w248,w0,w104,w7,w108],[w248,w0,w104,w7,w273,w42],[w248,w191,w0,w104,w7,w42],[w274,w0,w104,w7,w42],[w0,w278,w104,w7,w42],[w0,w1,w104,w7,w44],[w171,w0,w1,w180,w2,w42],[w77,w0,w1,w2,w7,w65],[w116,w0,w1,w82,w7,w65],[w116,w0,w1,w279,w7,w42],[w116,w0,w1,w180,w181,w42],[w171,w116,w0,w1,w180,w42],[w116,w0,w1,w181,w7,w87],[w171,w116,w0,w1,w7,w87],[w116,w77,w0,w1,w7,w65],[w280,w1,w82,w2,w7,w65],[w64,w281,w1,w2,w7,w65],[w64,w282,w1,w2,w7,w65],[w64,w283,w0,w1,w2,w7],[w64,w237,w1,w2,w7,w65],[w78,w0,w1,w2,w7,w65],[w70,w0,w2,w254,w7,w101],[w70,w83,w1,w2,w7,w101],[w70,w79,w0,w1,w2,w7],[w70,w117,w0,w1,w7,w42],[w64,w0,w2,w43,w101],[w159,w0,w2,w43,w42],[w284,w0,w2,w43,w101],[w285,w0,w2,w43,w42],[w64,w0,w2,w286,w7,w101],[w0,w1,w2,w43,w7,w47],[w0,w1,w2,w7,w47],[w80,w0,w1,w2,w43,w47],[w0,w1,w2,w43,w47],[w240,w1,w2,w7,w287],[w288,w0,w1,w2,w7,w42],[w13,w1,w2,w7,w42,w289],[w1,w2,w7,w112,w42,w96],[w93,w1,w2,w7,w112,w42],[w64,w13,w1,w2,w112,w42],[w290,w13,w1,w2,w7,w42],[w13,w1,w2,w7,w42,w291],[w13,w1,w2,w7,w291],[w292,w1,w2,w7,w42,w96],[w13,w1,w2,w7,w42,w293],[w126,w13,w1,w2,w42,w136],[w13,w1,w104,w7,w42,w96],[w64,w13,w1,w2,w7,w96],[w294,w13,w1,w2,w7,w42],[w13,w288,w1,w2,w7,w42],[w13,w1,w82,w7,w42],[w0,w1,w2,w7,w295],[w114,w0,w2,w254,w7,w42],[w296,w0,w1,w2,w7,w94],[w131,w0,w1,w2,w7,w94],[w0,w1,w82,w7,w94],[w297,w0,w1,w2,w7,w94],[w298,w0,w1,w2,w7,w94]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 154 [2261359104949615263,2228138452138799603,14708452216646055455,13406652822073745213,14703744802833288443,16987857889488117549,14487900154024955740,10448280478183323356,18428649268039367567,17273854608943152016,15056975077609836018,15482125996945030415,4538446430347444150,1066449373039147279,2292883199854966047,12871264997351576053,15922145391050867423,12885062134021295867,14325970065650205407,14725869650136921541,7885008397303357020,14755710004306402508,15404861115837952997,1074427155700930]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w64,w17,w114,w0,w2,w7],[w255,w0,w2,w7,w101],[w17,w131,w0,w2,w7,w101],[w0,w299,w1,w2,w7,w42],[w0,w1,w82,w300,w7,w42],[w131,w0,w1,w2,w7,w249],[w131,w0,w129,w2,w7,w101],[w64,w159,w0,w129,w2,w101],[w0,w1,w2,w7,w301,w49],[w131,w0,w1,w2,w7,w262],[w302,w303,w0,w2,w7,w262],[w0,w1,w304,w7,w262],[w305,w302,w0,w2,w7,w262],[w26,w0,w306,w7,w42],[w302,w0,w1,w2,w7,w49],[w0,w1,w2,w307,w7,w42],[w209,w114,w0,w1,w2,w7],[w64,w308,w0,w1,w2,w7],[w114,w0,w1,w82,w2,w7],[w0,w1,w2,w309,w7,w42],[w83,w0,w1,w2,w99,w42],[w159,w83,w0,w1,w2,w42],[w310,w79,w0,w1,w7,w42],[w311,w0,w1,w2,w7,w101],[w312,w0,w1,w2,w99,w42],[w313,w0,w1,w2,w7,w101],[w64,w314,w0,w1,w2,w7],[w282,w0,w1,w2,w7,w101],[w314,w131,w0,w1,w2,w7],[w95,w0,w1,w2,w7,w101],[w0,w1,w2,w99,w7,w315],[w316,w1,w2,w7,w42],[w317,w0,w2,w7,w42],[w0,w2,w48,w7,w42,w49],[w186,w0,w2,w7,w42,w49],[w0,w1,w2,w48,w7,w49],[w0,w2,w48,w7,w49],[w186,w0,w2,w7,w49],[w0,w1,w18,w7,w115,w49],[w116,w0,w1,w18,w7,w49],[w83,w1,w2,w7,w318],[w83,w0,w48,w7,w115,w42],[w83,w0,w2,w43,w48,w42],[w83,w117,w0,w1,w7,w42],[w0,w1,w319,w2,w7,w49],[w83,w116,w0,w1,w7,w49],[w320,w0,w1,w2,w7,w49],[w0,w1,w234,w7,w49],[w116,w0,w1,w7,w49],[w0,w1,w2,w321,w7,w49],[w171,w0,w1,w2,w7,w49],[w186,w0,w2,w7,w318],[w117,w0,w48,w7,w42],[w186,w0,w82,w7,w42],[w186,w0,w280,w2,w7,w42],[w0,w322,w82,w7,w42],[w323,w117,w0,w1,w7,w42],[w117,w324,w0,w1,w7,w42],[w117,w0,w1,w7,w42,w325],[w326,w117,w0,w1,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 107 [13515180430525905167,7061573532898997215,12961007565015071759,18352751081250746862,1287973186640621330,16959689693752899010,13097262485592665083,17709775857722911998,14897539105671995321,13402356933075518165,13814162177657625645,10445993152570326223,16343815713136508063,15956074096403793344,14895954131874975986,1288007026432396981,54981030648]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w0,w280,w1,w2,w7,w89],[w19,w281,w0,w1,w7,w42],[w0,w327,w1,w2,w7,w42],[w0,w1,w82,w7,w328,w42],[w95,w19,w0,w1,w7,w42],[w0,w1,w2,w235,w7,w49],[w329,w1,w2,w7,w42],[w0,w1,w330,w2,w7,w42],[w331,w0,w1,w2,w7,w42],[w0,w280,w322,w2,w7,w42],[w237,w280,w1,w2,w7,w42],[w281,w0,w1,w183,w7,w42],[w95,w280,w1,w2,w7,w42],[w0,w1,w332,w183,w7,w42],[w131,w329,w1,w2,w7,w42],[w282,w0,w1,w183,w7,w42],[w131,w0,w1,w2,w7,w225],[w0,w333,w2,w7,w42],[w311,w0,w1,w183,w7,w42],[w0,w1,w334,w7,w42],[w0,w1,w82,w334,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 92) (nx := s17_x_4) (decHints s17_P 5 [5344518789455867]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (((((((((((s17_d_5_0 ++ s17_d_5_1) ++ s17_d_5_2) ++ s17_d_5_3) ++ s17_d_5_4) ++ s17_d_5_5) ++ s17_d_5_6) ++ s17_d_5_7) ++ s17_d_5_8) ++ s17_d_5_9) ++ s17_d_5_10) ++ s17_d_5_11)
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) s17_l_5_2) s17_l_5_3) s17_l_5_4) s17_l_5_5) s17_l_5_6) s17_l_5_7) s17_l_5_8) s17_l_5_9) s17_l_5_10) s17_l_5_11)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 681 = s17_d_5.length := rfl
def s17_d_6_0 : List (List Nat) := [[w0,w1,w132,w2,w7,w42],[w64,w0,w1,w2,w7,w335],[w0,w1,w2,w336,w7,w42],[w337,w0,w2,w7,w42],[w5,w0,w1,w2,w7,w73],[w0,w132,w20,w2,w7,w42],[w41,w0,w1,w20,w2,w7,w42],[w53,w0,w1,w20,w2,w7,w42],[w15,w189,w1,w20,w2,w7,w42],[w37,w15,w1,w20,w2,w7,w42],[w15,w0,w1,w122,w2,w7,w42],[w120,w15,w0,w1,w2,w7,w42],[w15,w0,w1,w20,w18,w7,w42],[w41,w15,w1,w20,w2,w7,w42],[w15,w1,w20,w2,w7,w55,w42],[w58,w15,w1,w20,w2,w7,w42],[w53,w15,w1,w20,w2,w7,w42],[w15,w20,w36,w7,w42],[w15,w1,w20,w18,w7,w42],[w338,w0,w1,w2,w7,w42],[w17,w189,w0,w20,w2,w7,w42],[w0,w1,w339,w2,w7,w42],[w0,w1,w20,w121,w2,w7,w42],[w0,w1,w20,w2,w7,w73],[w37,w17,w0,w20,w2,w7,w42],[w0,w25,w2,w7,w42],[w120,w0,w2,w36,w7,w42],[w0,w20,w2,w43,w7,w42],[w0,w20,w2,w43,w42],[w13,w0,w20,w2,w7,w42],[w13,w20,w2,w7,w42],[w0,w20,w2,w254,w7,w42],[w120,w17,w0,w2,w7,w42],[w256,w0,w20,w2,w7,w42],[w340,w0,w20,w2,w7,w42],[w0,w129,w2,w7,w42,w341],[w342,w0,w129,w2,w7,w42],[w64,w0,w129,w20,w2,w7,w42],[w0,w170,w2,w7,w42],[w0,w1,w343,w2,w7,w42],[w0,w1,w344,w18,w7,w42],[w0,w1,w345,w2,w7,w42],[w346,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w347],[w348,w0,w1,w2,w7,w42],[w0,w1,w122,w18,w2,w42],[w310,w0,w1,w122,w2,w42],[w0,w1,w349,w7,w42],[w0,w1,w122,w2,w7,w42],[w0,w1,w20,w2,w7,w54],[w0,w1,w350,w2,w7,w42],[w0,w1,w2,w7,w42,w54],[w0,w1,w2,w7,w54],[w120,w0,w1,w18,w2,w42],[w0,w1,w351,w7,w42],[w64,w0,w1,w2,w7,w341],[w0,w1,w2,w352,w7,w42],[w0,w1,w2,w352,w42],[w353,w0,w1,w2,w42],[w83,w0,w1,w20,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1083 [17383615222329241631,17383687913346127105,16126057717453348609,18208686385960629824,1438157576647461667,16071940728967596811,798246812045237312,823044974377480767,17302771847498760693,4674679011307306771,4542737615824866214,1953239654974140594,2256337842296185421,13028948150966034256,1004783004655138001,17720913227506666245,8283539558702171472,17487511446293410549,6132525012732564737,17486258180089573407,17302771637033888787,9587584929081531137,8210538974190902102,13079876026585364815,5994187413800754001,5450193494313605915,2241388478522117826,17302633093735248560,2120845444835913473,2000155821663779615,17806983454012899826,12690899337030159170,8007648332074971569,16110489877501128486,7935819396709284944,16292850257066076207,2457588039910589173,5558200789185656863,5704691499633267122,2644934257961478958,2590100444814124398,2590202327247155382,16351537922313208546,13413554835125574502,4542736898143199665,17051450804766449442,6146169878827332341,17098860959563839279,795802278455195211,13371052113622228811,15110933224260362842,3435027719689392564,17357474337198879272,3106967774414482210,3396498011489219250,18078228400847356664,13452864030187315928,9435641220663783857,3264875732109601707,12876542499222390270,9435519170594845361,2428032980744121259,2676582603307757394,3409824929382343973,1955327701650390876,12876401712623723186,9435519170594845361,13065701945215823684,3142120743504556258,3109157997136425508,12967159798161941035,3142120743440689988,12834040314774364715,2675791640249899809,12836017472634823090,12876602835087307361,2174063182867198498,16333267387311106850,4909606026657790640,5383033966081813282,13106232135066226468,12804344114293395946,840795627667005884,12838402588236688139,12871898108693466402,16333336606497546930,12820255151343383227,12835739572138324658,12734686725832621233,2669415408727730864,12806561320014060325,12874430898304102832,2457648340713515818,12734696204824939291,1957714478571892922,12833888612260164123,3078969818950513074,1993875464622119710,6785638358827655710,2499974649348234923,13022926549160159922,7209888393330995434,18065849841149981867,13413167810122328885,3110617050832904626,12731881418936922810,2676733617470415546,12833888615448102059,12329460618312593594,12333866374295915278,3408006295892048562,10325465641872213178,4560615538420658367,17783227060391955131,14935841185226009424,7812631611211559099,1976001800652466971,12838358401766136619,13453015984247073826,13106238948102045226,801266078116262378,13135516548468075691,3106124601201444074,12673796390478818075,3128996950246023856,13682514747330374430,8570862579783249442,171]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w124,w0,w1,w18,w2,w7,w42],[w124,w0,w1,w2,w7,w42],[w0,w1,w354,w2,w7,w42],[w0,w1,w355,w2,w7,w42],[w64,w0,w1,w130,w2,w7,w42],[w0,w1,w130,w2,w7,w42],[w0,w1,w356,w2,w7,w42],[w15,w0,w1,w22,w7,w42],[w0,w1,w357,w2,w7,w42],[w0,w1,w132,w2,w7,w358,w42],[w15,w0,w1,w2,w7,w358,w42],[w189,w0,w1,w2,w358,w42],[w0,w1,w18,w2,w358,w42],[w0,w1,w359,w2,w7,w42],[w64,w0,w1,w2,w358,w42],[w360,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w361],[w34,w0,w132,w2,w7,w42],[w256,w0,w1,w132,w2,w7,w42],[w15,w0,w1,w132,w2,w7,w42],[w189,w0,w1,w132,w2,w42],[w37,w0,w1,w132,w2,w7,w42],[w37,w0,w1,w132,w2,w42],[w362,w0,w1,w132,w2,w7,w42],[w362,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w363],[w364,w0,w1,w2,w7,w42],[w0,w1,w132,w18,w2,w42],[w310,w0,w1,w132,w2,w7,w42],[w310,w0,w1,w132,w2,w42],[w0,w1,w132,w2,w42,w136],[w64,w0,w1,w132,w2,w42],[w64,w0,w1,w2,w7,w365],[w0,w1,w2,w366,w7,w42],[w14,w0,w1,w2,w7,w55,w42],[w14,w53,w0,w1,w2,w7,w42],[w14,w15,w1,w2,w7,w55,w42],[w14,w53,w15,w1,w2,w7,w42],[w14,w15,w1,w18,w7,w42],[w14,w0,w1,w2,w7,w73],[w0,w1,w2,w367,w7,w42],[w368,w0,w1,w2,w7,w42],[w0,w1,w369,w2,w7,w42],[w64,w14,w0,w1,w2,w7,w136],[w64,w370,w0,w1,w2,w7,w42],[w370,w0,w1,w2,w7,w42],[w64,w14,w0,w265,w2,w7,w42],[w189,w0,w1,w23,w7,w42],[w37,w0,w1,w23,w7,w42],[w0,w1,w23,w7,w42,w136],[w64,w0,w1,w23,w7,w42],[w189,w0,w24,w1,w7,w42],[w37,w0,w24,w1,w7,w42],[w0,w24,w1,w7,w42,w136],[w64,w0,w24,w1,w7,w42],[w371,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w372],[w373,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w374,w136],[w64,w0,w1,w2,w7,w374]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1015 [16497822265165398555,1957918300590369835,2462109047041237682,12973696182410783531,5932013403437451962,2500098891767145138,3128507164255202091,4806101847836927269,12370027782844627634,12849432419114203826,13731275920112270004,3076568448754204906,12370027782922220383,12876330860422543842,3129479602430982834,1955040200151409954,1953202291413298082,3076152861372103858,6561211858254388510,5919245201953673914,3110621552226514357,12833899027947727724,1991349883586656801,12876392435571405490,4766311174997323962,7790852880219159220,840803874647681963,13452457361339067179,3101570752704473776,12836018407981624158,12745779742764917169,6132525404295734561,16308064583383915307,2428043960515320658,13052085802118069823,12838388308381760341,2462091454597245858,12734686794820532779,3076709671473228464,12874419946002625204,3078968673888680634,13453425450741861134,13093461319563784378,2500108168628740322,14639869968591293995,3117664993649828437,16911620604897930011,13596977183418135617,16117164580994223658,12370204134089094496,3078971254785616725,801265848594639627,16911619007417854891,12852466481034849315,3107961696968626865,12978858846476520795,15144239634271490738,17101488183769443108,11521322024794674613,8282371975577668433,1949543360069595893,2429044054599344562,840813181187306027,3108094088375413515,840803906323423787,13162661800059841291,3110653270552615713,14605925293025372964,13455263151285824552,5382411447347296944,12370027746212195115,3325358341914421938,2615266756098992925,13122123987647844962,5462009511725154994,2645561638499271755,4806514265234190923,2457640632326415460,16450319090963362843,4891580660749583457,7090269065148910411,7215359403798178587,2747841481110888267,12847402718838541086,12833888610270554551,11867588333436552772,5432539283841489691,13199770063894956868,1955155227858744900,16193451306745801483,12733583524624397488,11680967108284690612,12333866291083021099,800270859526015755,13020153589391829803,13236654507073516720,2355975386580498025,16191761932757786847,1011938490338425520,1953167074559478562,12331451763004190735,12734696194452754251,46256]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w189,w0,w1,w2,w7,w374],[w37,w0,w1,w2,w7,w374],[w302,w0,w2,w7,w374],[w0,w1,w2,w7,w374,w375],[w373,w0,w1,w2,w7,w374],[w34,w0,w1,w2,w7,w73],[w0,w376,w1,w2,w7,w42],[w377,w0,w1,w2,w7,w42],[w41,w0,w1,w25,w2,w7,w42],[w0,w1,w25,w2,w7,w55,w42],[w58,w0,w1,w25,w2,w7,w42],[w53,w0,w1,w25,w2,w7,w42],[w15,w0,w1,w67,w2,w7,w42],[w134,w15,w0,w1,w2,w7,w42],[w15,w0,w1,w25,w18,w7,w42],[w41,w0,w25,w2,w7,w42],[w15,w0,w25,w2,w7,w55,w42],[w0,w25,w2,w7,w55,w42],[w58,w0,w25,w2,w7,w42],[w53,w15,w0,w25,w2,w7,w42],[w53,w0,w25,w2,w7,w42],[w0,w25,w2,w7,w42,w142],[w161,w0,w25,w2,w7,w42],[w15,w25,w2,w7,w42,w65],[w70,w15,w25,w2,w7,w42],[w15,w0,w67,w25,w2,w7,w42],[w134,w15,w0,w25,w2,w7,w42],[w15,w0,w25,w18,w7,w42],[w19,w15,w0,w25,w7,w42],[w15,w0,w25,w2,w7,w42,w136],[w64,w15,w0,w25,w2,w7,w42],[w0,w1,w67,w2,w7,w42],[w15,w0,w25,w2,w7,w42],[w189,w0,w25,w2,w7,w42],[w37,w0,w25,w2,w7,w42],[w0,w67,w25,w2,w7,w42],[w134,w0,w25,w2,w7,w42],[w0,w25,w18,w2,w7,w42],[w310,w0,w25,w2,w7,w42],[w0,w25,w2,w7,w42,w136],[w64,w0,w25,w2,w7,w42],[w15,w0,w1,w2,w7,w378,w42],[w15,w0,w1,w356,w2,w7,w42],[w379,w0,w1,w2,w7,w55,w42],[w379,w53,w0,w1,w2,w7,w42],[w26,w29,w15,w0,w7,w42],[w26,w41,w0,w2,w7,w42],[w26,w15,w0,w2,w7,w55,w42],[w26,w0,w2,w7,w55,w42],[w58,w26,w0,w2,w7,w42],[w26,w53,w15,w0,w2,w7,w42],[w26,w53,w0,w2,w7,w42],[w26,w0,w2,w7,w42,w142],[w161,w26,w0,w2,w7,w42],[w26,w15,w0,w2,w7,w90,w42],[w26,w75,w15,w0,w2,w7,w42],[w26,w15,w0,w2,w7,w42,w65],[w26,w15,w2,w7,w42,w65],[w70,w26,w15,w2,w7,w42],[w26,w15,w0,w18,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1147 [13452856934769962534,5415047635472265392,13957136947919857227,16478881382763508270,5415275244306981408,15988371512066564683,8870768670689419700,7393638593619257270,1004877906206984987,5408272619722709894,800270859408383499,12745385616419527451,795812271842263284,17098843239949732683,13135638873431653583,17631802887368297316,13199895430702571329,13410349815333803625,802286330518332082,2457648322111545526,7109814557298833947,16145156497193241355,12835739108018026416,2429295015594409665,17424904291066966555,1955154991582522185,8006082600901660619,13106308530768624825,13754239151858930097,17459727822195452964,3396362062670998329,6509847626390006270,4563656787969621823,1004913094928020143,2654573875193466687,17443842503791845915,17676997059090231053,17356792676895145741,8444184324102846,6163734322712212901,2662473864775969707,1957696033875145394,6893697262135954722,8078885295403762678,12838449196629614506,2860381982605501474,18117906095837196843,6078454180478302979,2181242350512898527,6536336313689367227,2614252605153354923,3146650176524591794,4981635065321794318,12817995873884589858,18432983803075300933,15415854484792496757,14123602866716430772,1287790907448299006,6891249197801190065,13486770340414248436,1288012029866713691,16294337855046726321,17487955308653028017,17993079746526830356,5718286575656222477,18026590168113556387,12248306231386205952,3146647020159941346,12370028265701319198,17664513165286814251,5918488447413431283,12877249446710262306,5931850618152624802,11723632139998221282,12370075127435864866,2173881201480506917,13452864992246147874,3111265092939461298,2160241358184063518,16345518739109620625,3144166039490835120,12871602170304311851,3146684266116260322,11723470941359094315,13414863929644617259,3117242091962519778,8007026196048687796,3110662096710607454,16913039340974291636,7040627955775301361,1973053490559851291,15177608274317563163,12848010326042342389,1980224916427776433,2112698406673700130,6608218101837320666,4493778420602578164,3107964576920089115,15752375513451142642,16095068071532665765,12970962835106814560,1033470476876389881,4995092181511658842,6610948673970817567,6132536958375472842,1955172871414276538,14060765000443802290,13567878237720892746,6607257960512797563,13521981446367682997,2440875660737165855,6535864746360028085,8886933963245574670,13410360394728075514,11940540444705971489,3153289104363414043,13478786900572577266,12876050519281089468,6076871153122655170,13065701960801431989,18137609717994206539,17364677431669416221,2440846427833613243,11651292537128336039,12874149393253201658,805871664059]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w26,w15,w0,w2,w7,w42,w136],[w64,w26,w15,w0,w2,w7,w42],[w26,w189,w0,w2,w7,w42],[w26,w0,w2,w7,w90,w42],[w37,w26,w0,w2,w7,w42],[w26,w75,w0,w2,w7,w42],[w26,w0,w2,w7,w42,w65],[w70,w26,w0,w2,w7,w42],[w26,w0,w2,w7,w42,w136],[w64,w26,w0,w2,w7,w42],[w15,w0,w1,w2,w7,w154,w42],[w15,w0,w151,w1,w2,w7,w42],[w29,w53,w0,w1,w2,w7,w42],[w15,w0,w151,w1,w7,w42],[w29,w53,w15,w0,w1,w7,w42],[w0,w151,w1,w2,w7,w42],[w83,w15,w1,w2,w7,w42],[w15,w0,w155,w2,w7,w42],[w197,w15,w0,w1,w7,w42],[w53,w15,w0,w1,w2,w7,w42],[w41,w0,w1,w2,w7,w55,w42],[w41,w0,w1,w2,w55,w42],[w53,w41,w0,w1,w2,w42],[w41,w15,w0,w1,w36,w7,w42],[w19,w41,w15,w0,w1,w7,w42],[w83,w41,w1,w2,w7,w42],[w83,w0,w1,w2,w7,w42],[w41,w0,w155,w2,w7,w42],[w0,w155,w2,w7,w42],[w380,w41,w0,w2,w7,w42],[w197,w41,w0,w1,w7,w42],[w197,w0,w1,w2,w7,w42],[w53,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w381],[w382,w0,w1,w2,w7,w42],[w41,w0,w1,w2,w7,w90,w42],[w41,w0,w1,w2,w7,w42,w65],[w41,w0,w1,w2,w7,w42,w101],[w53,w0,w1,w2,w7,w55,w42],[w0,w1,w2,w7,w55,w42,w142],[w161,w0,w1,w2,w7,w55,w42],[w15,w1,w2,w7,w55,w42,w65],[w70,w15,w1,w2,w7,w55,w42],[w15,w0,w1,w36,w7,w55,w42],[w33,w15,w0,w1,w7,w55,w42],[w15,w0,w1,w18,w7,w55,w42],[w15,w0,w1,w18,w55,w42],[w19,w15,w0,w1,w7,w55,w42],[w15,w0,w1,w50,w7,w55,w42],[w15,w0,w1,w50,w7,w42],[w15,w0,w1,w2,w55,w42,w136],[w64,w15,w0,w1,w2,w55,w42],[w15,w0,w1,w2,w7,w42,w137],[w138,w15,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w55,w42],[w189,w0,w1,w2,w55,w42],[w1,w2,w7,w55,w42,w65],[w70,w0,w1,w2,w7,w55,w42],[w70,w1,w2,w7,w55,w42],[w0,w1,w2,w7,w55,w42,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 882 [9375920046823414699,13410412135328993722,11670271253947751930,2674383577914155487,2495753616344554843,6711025016942763509,3326385574551624482,2673768952469858939,6566775937775598372,5920592124055761333,2253309588638146037,16112509822846525130,12835736270767545889,8873535689913672113,8916039553835393602,3324183340247687707,12838107954554805796,12838301432163277602,3110595711725646425,16103505858657614682,4909580533699687520,11176697440761510811,5311040472292664613,12686359713528418062,14029190783482274385,1101615767691059114,11673086001063983024,5850703035986721204,15144289110032823595,3108243115301784417,17450149058620502495,2644987521627767069,16294900800678937630,12731881420950809433,5958915576555526826,12746773425630870453,2502799543577107388,13061316282980967742,2675748537177033404,5920633594454485922,12854792201474163170,11187818860325368818,16094227186100548063,11939594272843364145,2006910713563405237,16076494721620567333,2160372755163372081,6186241313177232051,12835793007715954258,17344860464927613521,11960634433543558546,6608411617014174181,15126102283708785323,13050123362950566481,13052089427023280987,13452862501218791969,12876392452459245744,13453749807199924769,6681303016200122544,13405986953211564558,12734697264081186994,13088897696157285978,2159954012719614812,2158732487959894755,17448365160839371507,16079364980151616541,7257062745013809729,795800902806356447,16859442194161983403,11487483158996127226,5206688238516054974,6778444126566826463,11188273799269457397,11825873946605597151,11188623843783295455,4746728165169291174,16081973147799805357,12302633147446719041,12776477827117226779,5740571851192982009,17484067366931537396,5450686254446945014,3144252383641641442,16547730029307551556,4746735742225117088,10131892964073398517,1007165092456780466,4746759856640352239,16513338755572770041,6207475784355308960,18306958926184627046,1035968518453331229,13118518288748033707,7256624265037763762,1133606365555529718,1104895877352322230,17447421593309143294,17346375178503664925,102913309]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w0,w1,w18,w2,w55,w42],[w0,w1,w50,w2,w7,w42],[w0,w1,w50,w7,w42],[w163,w0,w1,w2,w7,w55,w42],[w64,w0,w1,w2,w55,w42],[w138,w0,w1,w2,w7,w42],[w41,w0,w1,w2,w7,w42],[w15,w312,w1,w2,w7,w42],[w15,w0,w166,w2,w7,w42],[w15,w0,w1,w121,w7,w42],[w15,w0,w1,w2,w7,w44],[w58,w53,w0,w1,w2,w7,w42],[w58,w53,w0,w1,w2,w42],[w58,w15,w0,w1,w36,w7,w42],[w58,w19,w15,w0,w1,w7,w42],[w312,w0,w1,w2,w7,w42],[w0,w166,w2,w7,w42],[w0,w1,w121,w2,w7,w42],[w0,w1,w2,w7,w42,w44],[w0,w1,w2,w7,w44],[w58,w1,w2,w7,w42,w65],[w70,w58,w1,w2,w7,w42],[w58,w0,w1,w2,w7,w42,w101],[w383,w53,w15,w0,w1,w7,w42],[w19,w53,w15,w0,w1,w7,w42],[w15,w0,w1,w2,w7,w42,w140],[w141,w15,w0,w1,w2,w7,w42],[w53,w0,w1,w2,w7,w42,w142],[w161,w53,w0,w1,w2,w7,w42],[w53,w15,w0,w1,w35,w7,w42],[w53,w15,w1,w2,w7,w42,w65],[w70,w53,w15,w1,w2,w7,w42],[w53,w15,w0,w1,w36,w7,w42],[w33,w53,w15,w0,w1,w7,w42],[w53,w15,w0,w1,w18,w7,w42],[w53,w15,w0,w1,w18,w42],[w53,w15,w0,w1,w2,w42,w136],[w64,w53,w15,w0,w1,w2,w42],[w53,w0,w1,w2,w7,w90,w42],[w53,w251,w0,w1,w2,w7,w42],[w53,w246,w0,w1,w2,w7,w42],[w246,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w140],[w141,w0,w1,w2,w7,w42],[w53,w189,w0,w1,w2,w42],[w37,w53,w0,w1,w2,w7,w42],[w37,w53,w0,w1,w2,w42],[w53,w0,w1,w2,w7,w42,w65],[w70,w53,w0,w1,w2,w7,w42],[w53,w0,w1,w2,w7,w42,w101],[w53,w0,w1,w18,w2,w42],[w310,w53,w0,w1,w2,w7,w42],[w310,w53,w0,w1,w2,w42],[w163,w53,w0,w1,w2,w7,w42],[w53,w0,w1,w2,w42,w136],[w64,w53,w0,w1,w2,w42],[w161,w0,w1,w2,w7,w142],[w70,w15,w1,w2,w7,w142],[w19,w15,w0,w1,w7,w42,w142],[w64,w15,w0,w1,w2,w7,w142]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 829 [1992238841304832597,14029481035880786459,13034010657958882854,14585659050008163682,17501634519386180518,11869919230908589341,16087492194377026379,17358768228437172305,1100318630134972384,13052094409594029774,13072465562974663201,16528419604274405562,13050123652156427809,6252784287646657360,2137553252862022181,6220071085147315130,2473006895885406687,5954354997996790309,6607442720178132562,9940745230131313186,7810748437546113877,5815718449771568981,2158837572914393019,3593797372152359589,7550374793966853621,11737932168621580122,2439748499888012213,17993187959474609947,1957691259896176466,16530940727862710751,13052886554967650848,12731643600767920976,13525807569392285154,12876392446767604155,5933018300222775482,11680967148522486706,12734968883986545163,6221175700658563936,13752415511496776278,13477879210230324137,12734978779054000746,12370093687852179040,6535256453110542822,12746841666351945230,800275207804401146,17053828893845366187,2746619968633266655,17753025226682282463,16108338707866268189,17450288514289955681,5710758643436858371,6205395205113973493,2763915075128087835,16076536734866087412,17416188604911302497,2981910254804174365,2602504780553526043,1953333267204021754,11942225829883392698,10806389364954479546,12658639947630008917,12992827005016602816,1031811818673885777,12877337428847866411,1991121737038344626,13312836565253271994,12878654088206752545,2669240034736779452,12876548563611556690,1018289263872094752,3593688653317156021,2940113742614371838,7052454696683954005,12325016146062810623,14634198438129910308,13052928934097875423,14083282850303118113,12876272006499197370,12806578871816529314,11913272119748402603,1991350461511940891,6177737659862633026,6536319325447113642,10145298371855502245,14465968683564649387,816965586518956234,2184842101299131730,2502729555631005515,12877115952888668091,11093955031730691572,18064130881197777375,39]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w189,w0,w1,w2,w7,w42,w142],[w37,w0,w1,w2,w7,w42,w142],[w70,w0,w1,w2,w7,w142],[w163,w0,w1,w2,w7,w142],[w64,w0,w1,w2,w7,w142],[w0,w1,w2,w384,w7,w42],[w15,w0,w160,w2,w7,w42],[w15,w0,w1,w2,w7,w144,w42],[w15,w0,w1,w2,w145,w7,w42],[w161,w15,w1,w2,w7,w65],[w161,w15,w0,w1,w2,w7,w101],[w161,w19,w15,w0,w1,w7,w42],[w161,w0,w160,w2,w7,w42],[w0,w160,w2,w7,w42],[w161,w0,w385,w2,w7,w42],[w161,w0,w1,w2,w7,w144,w42],[w161,w0,w1,w2,w145,w7,w42],[w0,w1,w2,w145,w7,w42],[w161,w0,w1,w2,w7,w65],[w161,w0,w1,w2,w7,w101],[w168,w15,w0,w1,w7,w42],[w168,w0,w1,w7,w42],[w15,w0,w1,w386,w7,w42],[w15,w0,w1,w2,w7,w42,w152],[w15,w189,w1,w2,w7,w90,w42],[w15,w189,w1,w2,w7,w42,w65],[w19,w15,w189,w0,w1,w7,w42],[w175,w15,w0,w1,w2,w7,w42],[w175,w0,w1,w2,w7,w42],[w15,w0,w1,w18,w7,w90,w42],[w19,w15,w0,w1,w7,w90,w42],[w15,w0,w170,w2,w7,w42],[w15,w0,w1,w2,w7,w42,w73],[w15,w0,w1,w2,w7,w73],[w37,w75,w15,w1,w2,w7,w42],[w37,w15,w1,w2,w7,w42,w65],[w37,w19,w15,w0,w1,w7,w42],[w15,w0,w1,w2,w178,w7,w42],[w0,w1,w2,w178,w7,w42],[w75,w15,w0,w1,w18,w7,w42],[w19,w75,w15,w0,w1,w7,w42],[w70,w15,w1,w2,w7,w65],[w15,w0,w1,w18,w7,w42,w65],[w19,w15,w0,w1,w7,w42,w65],[w64,w15,w0,w1,w2,w7,w65],[w15,w0,w1,w2,w181,w7,w42],[w171,w15,w0,w1,w2,w7,w42],[w15,w1,w18,w7,w42,w65],[w19,w15,w1,w7,w42,w65],[w163,w15,w1,w2,w7,w65],[w116,w15,w1,w7,w42,w65],[w64,w15,w1,w2,w7,w65],[w15,w1,w2,w181,w7,w42,w65],[w171,w15,w1,w2,w7,w42,w65],[w70,w19,w15,w0,w1,w7,w42],[w70,w15,w1,w2,w7,w101],[w70,w15,w1,w18,w7,w42],[w70,w19,w15,w1,w7,w42],[w123,w15,w0,w1,w7,w42],[w15,w0,w1,w43,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 967 [13060645370505244901,2687340757649832784,2355986600807440562,3122136546364403890,3144272004756146987,6056110804830587691,2164840173675482635,12833899620244541622,795777737077607201,6044482369861520299,7052450382405050802,2473079956875578197,1034064305683407546,6222510613011766102,9736211500642555163,8205370181164573370,4998607781139493976,18138654179944872827,13767294830275962653,12876946885750234608,17700583875993345521,4662721731408819511,2209963581116391610,818183553347109093,6168585621678525269,8205370963310796747,12834005679254688342,6172794217179163681,12890721653160086443,6103702591472054100,12732155593964433589,795760184898138544,12992620235978382107,4920171266575573216,7358307181628046885,9358311093843547317,5432470341069523777,11395714935780680372,12746748707804773188,13158152705181635664,5428260749013687804,1949536535492747805,12731881434515619298,2428761483595693610,16308015516812018143,6656847286068425299,12836704049845939028,17783626272307102389,17604770278472545821,8871619276047066565,6153555492056947871,5796660306121152198,6175940661592585483,17705822451368439566,2890740872035141661,2622923924928393755,7935869367436948668,17416179205225235637,2675803548538931229,5425533349716446094,15418830547349493291,6103702292378539490,6570229958253356363,11867648827396596911,5657047983991914975,2440805131045128948,4991585042316779375,12804337665943678134,13527448915382314402,4904063094153948082,4806110236177542066,6552996619292986292,2478206555640280655,14134861840548514740,4806101979893810795,5423559581822305087,5457028715075294395,12876549880554003956,7706818003029703499,16088096727089066468,2918182974189226609,10511270817065900018,13526875917810383705,16116690227888427487,17728409505466050081,17820537547668092445,2161043785183821619,17674516698985030889,5503323203726399773,2500833226828281014,5414650886938604719,16078613668490834162,1091012543048003473,3151150029559762479,1061542518006172430,13502068427921800011,17365615368604463646,13023208417545789919,16569944447919015092,1108165948462576674,5570159032934014454,12989403731666530530,8867066975097794082,4746597341422494930,11825884388166868475,2174199730079137695,2652869199472665055,12746350560048663854,18359]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w15,w0,w1,w43,w42],[w387,w0,w1,w2,w7,w42],[w388,w15,w0,w1,w2,w7,w42],[w388,w0,w1,w2,w7,w42],[w15,w0,w1,w18,w7,w301,w42],[w15,w0,w1,w389,w7,w42],[w15,w0,w390,w1,w2,w7,w42],[w0,w390,w1,w2,w7,w42],[w391,w0,w1,w2,w7,w42],[w302,w15,w0,w1,w18,w7,w42],[w392,w0,w1,w2,w7,w42],[w81,w15,w0,w1,w2,w7,w42],[w81,w0,w1,w2,w7,w42],[w15,w0,w1,w18,w7,w42,w101],[w15,w0,w1,w164,w7,w42],[w64,w15,w0,w1,w2,w7,w101],[w15,w0,w1,w2,w99,w7,w42],[w159,w15,w0,w1,w2,w7,w42],[w15,w1,w2,w266,w7,w42],[w15,w0,w2,w48,w7,w42],[w0,w1,w18,w50,w7,w42],[w15,w1,w18,w266,w7,w42],[w83,w15,w1,w18,w7,w42],[w15,w0,w1,w18,w48,w7,w42],[w15,w0,w18,w48,w7,w42],[w15,w0,w48,w7,w42],[w186,w15,w0,w18,w7,w42],[w15,w0,w1,w18,w7,w42,w136],[w64,w15,w0,w1,w18,w7,w42],[w15,w393,w1,w2,w7,w42],[w15,w0,w1,w18,w7,w42],[w15,w0,w146,w1,w7,w42],[w19,w15,w0,w1,w7,w42,w136],[w64,w19,w15,w0,w1,w7,w42],[w394,w0,w1,w2,w7,w42],[w147,w15,w0,w1,w2,w7,w42],[w147,w0,w1,w2,w7,w42],[w15,w0,w1,w188,w7,w42,w136],[w15,w0,w1,w188,w7,w42],[w395,w15,w0,w1,w7,w42,w136],[w64,w15,w0,w1,w2,w7,w136],[w64,w148,w0,w1,w2,w7,w42],[w15,w148,w0,w1,w2,w7,w42],[w148,w0,w1,w2,w7,w42],[w64,w182,w0,w1,w2,w7,w42],[w182,w0,w1,w2,w7,w42],[w64,w15,w0,w1,w183,w7,w42],[w64,w15,w0,w1,w82,w7,w42],[w15,w0,w1,w82,w7,w42],[w396,w0,w1,w2,w7,w42],[w0,w1,w2,w397,w7,w42],[w0,w1,w2,w35,w7,w73],[w0,w1,w2,w7,w42,w398],[w399,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w400],[w0,w1,w2,w401,w7,w42],[w64,w0,w1,w2,w402,w7,w42],[w0,w1,w2,w402,w7,w42],[w189,w0,w1,w2,w403,w42],[w70,w0,w1,w2,w7,w403,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1031 [2160375281397670578,5167797465293758298,12890000279978963426,13237245692907171367,5887649587841082695,1949536568913249563,5828139375516562146,2457596173363135659,7125435553211423526,16297135224925134378,16308301375399537568,2428173702862348981,16333223975277960014,4478032970073254320,12345582318057036581,3070095136573772002,12849863004364939698,16333238314831598113,5341024732098716240,2172902128249172447,14654187288615105067,2684393559639706470,5702314563083301934,17476814238498104360,2160114640735640093,16297324314492002202,2171942512295600801,12982648656630129195,18064428083297579186,9952386431623225088,18211630726165309364,17701994213678388765,17992473846888945335,12838121662006563869,6747047424645970465,11579281490007209138,12745938206840300079,3144280128475767474,3144175726378042036,11716952924892085179,5452656747127162330,11719116490910329450,13103886833602966194,18137607974547073979,18046191896371079965,12879079745977625258,15153947209630687922,3072196715486490852,18040059053218132202,3120338939482911402,12848025496174967339,12412447955051560482,2863130798728045023,3030444993009923214,12657959508598659867,13524567360418811561,12817041914677277115,3047665315098545063,2471109563313693106,13449616156586027819,3038288983771194034,16077335317311068955,6873252459538862609,2157985868382740014,16515815583287205771,13453758768759508513,818453044039628122,13052091572575072946,13452729460409348641,6967606031510383450,3038287785207773707,13525059703784843882,822517859856558635,6395318963351777803,17345774354650868588,1968676818179448761,12346243593998048034,2161182330137391285,13839469162666254203,2442526726957349558,12345885392098145550,6608376411609322923,795900312223976181,840644667619606778,12362907693852896299,11718932607487905444,12253069119696080546,13587887546534896196,11870006313368038331,13452782417364771371,3144042829553774768,6582768078448353877,12819027377847471717,2428093655683215541,12829421330858525211,12835739571970157354,1027018675529788321,4763438088964953099,3076709789812272036,11680967108284670132,12836457589201066539,4909400899021251908,5927909954235507386,7306564946243558158,38950069]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w404,w0,w1,w2,w7,w42],[w0,w1,w2,w10,w7,w90,w42],[w83,w0,w1,w2,w10,w7,w42],[w189,w0,w1,w2,w10,w42],[w37,w0,w1,w2,w10,w7,w42],[w37,w0,w1,w2,w10,w42],[w0,w1,w2,w10,w7,w42,w65],[w70,w0,w1,w2,w10,w7,w42],[w0,w1,w2,w7,w42,w405],[w406,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w87],[w37,w0,w1,w2,w7,w42,w87],[w0,w1,w2,w7,w87,w65],[w70,w0,w1,w2,w7,w87],[w0,w1,w2,w7,w87,w136],[w64,w0,w1,w2,w7,w87],[w189,w0,w1,w2,w7,w87],[w0,w1,w2,w7,w90,w87],[w37,w0,w1,w2,w7,w87],[w75,w0,w1,w2,w7,w87],[w161,w0,w1,w2,w7,w87],[w0,w1,w2,w7,w87,w193],[w406,w0,w1,w2,w7,w87],[w9,w0,w151,w1,w7,w42],[w9,w197,w0,w1,w7,w42],[w9,w0,w1,w2,w7,w42,w152],[w9,w189,w1,w2,w7,w90,w42],[w9,w189,w1,w2,w90,w42],[w9,w0,w1,w18,w7,w90,w42],[w9,w0,w1,w50,w7,w42],[w9,w0,w1,w121,w7,w42],[w9,w0,w1,w2,w7,w42,w73],[w9,w0,w1,w2,w7,w73],[w37,w9,w75,w1,w2,w7,w42],[w37,w9,w1,w2,w7,w42,w65],[w9,w75,w0,w1,w18,w7,w42],[w9,w0,w1,w18,w7,w42,w65],[w9,w0,w1,w104,w7,w42],[w64,w9,w0,w1,w2,w7,w65],[w9,w0,w1,w2,w181,w7,w42],[w171,w9,w0,w1,w2,w7,w42],[w0,w1,w18,w407,w7,w42],[w9,w0,w18,w48,w7,w42],[w9,w0,w48,w7,w42],[w9,w0,w1,w18,w7,w42,w212],[w9,w0,w1,w18,w7,w42,w136],[w64,w9,w0,w1,w18,w7,w42],[w0,w1,w2,w408,w7,w42],[w9,w0,w1,w188,w7,w42,w136],[w9,w0,w1,w188,w7,w42],[w64,w9,w0,w1,w2,w7,w136],[w64,w192,w0,w1,w2,w7,w42],[w192,w0,w1,w2,w7,w42],[w64,w9,w0,w1,w82,w7,w42],[w9,w0,w1,w82,w7,w42],[w0,w1,w198,w2,w7,w42],[w0,w167,w2,w7,w42],[w0,w1,w2,w7,w318],[w1,w2,w7,w154,w42,w65],[w70,w1,w2,w7,w154,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 909 [11723637405697921573,12746325218003594155,5932696098072998464,5886738849412619765,12852343309174199595,12804830111680811442,18041154185786118833,6855247241602128669,5929926474942250175,3144280143742838053,2472674843480469684,2639586229055799733,12746325217895910158,12847438276966004032,15561151351949578674,4991633208006298405,12818558641031027470,17344535630401192944,13054578872153737990,5428162785778513233,2473966330616894501,3106159178010214948,3119901561458010907,3117248385578320564,12876271869741806676,5453648810015474098,12732875381722581844,5958514387417186538,4975160052723922203,15119909233214051765,5412002213207692469,12876269285990850379,5416505627249603765,16519397721766578987,13054617768556671665,6072357731167456085,5430637034172638555,1953202327536749548,1963763726101981995,5887534855206778139,5423771130444589854,4991602598871834101,13045614084347118047,16071955374813655476,4662424855822644417,16335711781822728990,4661474878152618160,12962497783322135471,5412514633210778688,4478080024067720674,6578557636018113348,2158551065216898603,5931844709230108620,12592862755061686830,6578539825881003234,12745927899136253771,4806099856506794533,3110613094265917012,5457044113072371012,7321542036491557707,17679213537949906277,8888714089688194077,13970108789436537691,5090745110371622764,1018800737025251318,13969984908886258267,1030675462252454479,2619720749472957503,3110594389956778782,2878503117856559583,12836578832113448293,6569374329046258357,11594036852863131493,12877513354999716699,2715919830230969250,3110613231659496027,4634171573105730226,2670144964348993374,4991161721258517541,795883988362472235,13969900264625548100,17429689612393915460,4664796109773867978,5959460930413941285,16080994234740629332,5525708736964739537,12995996861783519412,4766034508404945996,1949532783830051614,3110613237014639650,16293537341804372548,5425606900238950575,2158551037499542283,5413966960165773917,2670277367209178290,1090]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w0,w1,w18,w2,w154,w42],[w163,w0,w1,w2,w7,w154,w42],[w409,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w410],[w411,w0,w1,w2,w7,w42],[w0,w151,w1,w18,w2,w42],[w310,w0,w151,w1,w2,w42],[w163,w0,w151,w1,w2,w7,w42],[w163,w0,w1,w2,w7,w412],[w0,w1,w2,w7,w412,w136],[w0,w1,w2,w413,w7,w42],[w29,w0,w1,w2,w7,w73],[w163,w29,w1,w2,w7,w65],[w64,w29,w1,w2,w7,w65],[w83,w29,w1,w2,w7,w42],[w29,w312,w1,w2,w7,w42],[w0,w414,w1,w2,w7,w42],[w64,w194,w0,w1,w2,w7,w42],[w194,w0,w1,w2,w7,w42],[w189,w0,w170,w2,w7,w42],[w189,w0,w98,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w73],[w189,w0,w1,w2,w7,w73],[w37,w75,w189,w1,w2,w42],[w37,w1,w2,w7,w42,w152],[w231,w37,w1,w2,w7,w42],[w37,w189,w1,w2,w36,w7,w42],[w37,w189,w1,w2,w7,w42,w101],[w37,w189,w1,w2,w7,w42,w206],[w0,w1,w2,w7,w73],[w256,w189,w1,w2,w7,w42],[w415,w0,w416,w2,w7,w42],[w0,w129,w416,w2,w7,w42],[w6,w189,w1,w2,w7,w42],[w417,w418,w0,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w419],[w189,w0,w1,w2,w7,w419],[w83,w189,w1,w2,w7,w42],[w189,w0,w155,w2,w7,w42],[w380,w189,w0,w2,w7,w42],[w41,w0,w1,w420,w7,w42],[w251,w189,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w421],[w422,w197,w0,w1,w7,w42],[w189,w0,w1,w2,w7,w42,w423],[w197,w0,w1,w424,w2,w7,w42],[w0,w1,w2,w7,w42,w423],[w425,w0,w1,w2,w7,w42],[w302,w197,w0,w1,w2,w7,w42],[w197,w0,w1,w2,w7,w42,w101],[w197,w0,w1,w18,w7,w42],[w19,w197,w0,w1,w7,w42],[w64,w197,w0,w1,w2,w7,w42],[w231,w0,w1,w2,w7,w152],[w1,w2,w7,w90,w42,w152],[w70,w0,w1,w2,w7,w152],[w0,w16,w1,w2,w7,w42,w152],[w17,w0,w1,w2,w7,w42,w152],[w163,w0,w1,w2,w7,w152],[w0,w1,w426,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 866 [13900953005474954018,2692341087466599094,2639868843981413202,13020105193789721410,11725721628655822176,2472670483173127723,12734538361397715381,3037127415649329332,2500108166859438634,13449467170813817526,2603719007126335921,2173868813939510850,1012019784793109178,11725858443077136964,795800886841616939,12732492351883686118,12746976221682090480,12877115950050358341,12991579933314329410,17594203970613232306,9155365368925054695,2173649956249159266,11915323637313289051,13122972978938297291,1955155197410038363,2355578473921295029,11651412247810309986,12829360213316676395,6225302578508031156,2469491169083216610,5887649887413407269,815809201138192934,6221254623553201509,6982098283469166166,6584894209233591845,6220796279927137883,14009768858099206926,7306357456641944762,13094699382632133989,7329521191645460073,12733011850010408646,5887019597626925664,10168549969108935259,1018572946725020971,5972424988163785243,10168554174512517602,827367253222759202,13122194247070668299,13236561310527902135,6231686784626876592,6398688890410034466,5006685752482147877,16509384045723198754,13095157945100554672,2472957356820287068,12746641965141271269,13054617783417854145,6982210360299559765,13069645499841761759,6968947817523095122,16870961511278519589,12732437790494249648,3071932278685981346,12804326522102719044,2157746202273262144,12262076526381934285,6155495618196186533,1032462593394697898,8866196054487688539,2442882968624457926,6982069322257210978,12836985538050417189,12735847553614066353,12733173348757627572,16080959174495482036,12875987815250640337,12871880765357576370,804960451579485089,2696569525]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w64,w0,w1,w2,w7,w152],[w189,w131,w1,w2,w7,w42],[w231,w131,w1,w2,w7,w42],[w0,w1,w200,w2,w7,w42],[w231,w1,w2,w7,w90,w42],[w231,w0,w1,w2,w7,w65],[w231,w0,w1,w2,w7,w101],[w231,w0,w1,w2,w7,w115,w42],[w86,w0,w1,w2,w7,w42],[w19,w189,w0,w1,w2,w90,w42],[w189,w0,w1,w50,w7,w42],[w427,w189,w0,w1,w7,w42],[w86,w189,w0,w1,w2,w42],[w86,w0,w1,w2,w42],[w86,w189,w1,w2,w7,w42],[w86,w1,w2,w7,w42],[w19,w189,w1,w2,w90,w42],[w189,w1,w2,w7,w90,w42,w206],[w163,w189,w1,w2,w7,w90,w42],[w189,w0,w1,w104,w7,w42],[w116,w189,w0,w1,w7,w42],[w189,w0,w1,w2,w7,w42,w428],[w429,w0,w1,w2,w7,w42],[w430,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w43,w42],[w431,w189,w0,w1,w2,w42],[w0,w432,w1,w2,w7,w42],[w433,w0,w1,w2,w7,w42],[w189,w240,w1,w2,w7,w42],[w13,w189,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w94],[w189,w0,w1,w2,w7,w94],[w17,w189,w0,w2,w7,w42,w101],[w189,w1,w434,w2,w7,w42],[w435,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w262],[w189,w0,w1,w2,w7,w262],[w189,w436,w1,w2,w7,w42],[w437,w0,w1,w2,w7,w42],[w207,w0,w1,w2,w7,w42],[w163,w189,w0,w1,w2,w7,w101],[w189,w0,w1,w2,w99,w42],[w159,w189,w0,w1,w2,w42],[w189,w1,w2,w266,w7,w42],[w189,w0,w2,w48,w7,w42],[w186,w189,w0,w2,w7,w42],[w438,w0,w1,w2,w7,w42],[w439,w189,w0,w1,w2,w7,w42],[w0,w440,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w441],[w189,w442,w1,w2,w7,w42],[w443,w0,w1,w2,w7,w42],[w444,w0,w1,w2,w7,w42],[w189,w280,w1,w2,w7,w42],[w1,w18,w2,w7,w90,w42,w65],[w19,w1,w2,w7,w90,w42,w65],[w1,w50,w2,w7,w42,w65],[w1,w50,w7,w42,w65],[w163,w1,w2,w7,w90,w65],[w64,w1,w2,w7,w90,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 979 [7234294709910571877,16511645692538916450,14610210595611038896,12746676832379938136,2430736214271350976,11915328147260482075,14673495093060250411,1017238182178372107,6103710885120539494,7302135362059852590,12731871549078267830,13122164454137393329,14611848085759963568,1089341080269535160,3038570352174359142,2486513789837554782,5413996227478733279,12889829239220479154,1005114016129239908,12838174199371946823,12836985562340936548,2101882183682775844,2615294295432454610,6220282872374288994,4476004488886769238,5405161936428688822,13171729479335272990,2480558072805401196,2476449788810098331,11180666245548470502,7407057658859367602,5444321950021143499,7375589308971660875,16275846792867507403,2800427498072951655,7071789839584356910,2097870190307662626,4783425385566971467,3121649723297150219,12878779963229414053,3220603999011267154,2437206871865740094,12838834422257529934,12876304679375633196,7360661223261299810,2500257152621027867,5886685346092288868,6680338327886584354,13133101430214569510,2186003194011017796,5919336482907431602,6055946502635704799,15110336176176346198,795802016379220657,17486427009058453428,7832430638268390941,3110610058793498146,12804404743543841307,7361048182627460129,7213471670896116763,2767381027290801675,3121806346658559534,12878709594502013605,1019327413210964642,7403387787131085279,16342364708679046155,2355579292288416944,4746528071031336114,16315040487190869601,14638144420753591136,5528085246709017506,14635323484829168098,14673487049400196381,2670295222066922523,12876444625402993490,5068314427487466530,5958855090267104549,7040886218978700066,7071410837707314772,5959699515246174795,2428885319562894166,4767952069139849650,7074503170562151947,13754520882044359179,17428665704281533172,5527027108584223921,2471267056473746354,13524842613183571643,2158545706901511668,13466448010210855775,17428682391208982123,2158550555918476471,16930355577051031183,13524561143891882463,1030017125454913012,4753069672230727492,17578076451853713910,19956750727143197]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w1,w2,w181,w7,w90,w42],[w70,w1,w18,w2,w7,w90,w42],[w70,w19,w1,w2,w7,w90,w42],[w70,w1,w50,w2,w7,w42],[w70,w1,w50,w7,w42],[w0,w16,w1,w50,w7,w42],[w13,w1,w2,w7,w90,w42],[w0,w1,w2,w445,w7,w42],[w0,w1,w2,w7,w90,w94],[w17,w0,w1,w50,w7,w42],[w446,w0,w1,w2,w7,w42],[w0,w129,w1,w50,w7,w42],[w83,w0,w1,w2,w7,w90,w42],[w0,w18,w2,w48,w7,w90,w42],[w186,w0,w18,w2,w7,w90,w42],[w186,w0,w2,w7,w90,w42],[w176,w0,w1,w18,w2,w7,w42],[w176,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w90,w42,w212],[w209,w0,w1,w2,w7,w90,w42],[w214,w0,w1,w18,w2,w7,w42],[w251,w0,w1,w2,w7,w90,w42],[w0,w1,w210,w2,w7,w42],[w0,w1,w2,w7,w90,w42,w89],[w19,w0,w1,w50,w7,w42],[w64,w19,w0,w1,w2,w90,w42],[w214,w19,w0,w1,w2,w7,w42],[w92,w0,w50,w2,w7,w90,w42],[w92,w0,w2,w7,w90,w42],[w427,w0,w1,w50,w7,w42],[w0,w50,w2,w162,w7,w42],[w0,w2,w162,w7,w42],[w92,w0,w50,w2,w7,w42],[w0,w1,w2,w7,w42,w213],[w211,w0,w1,w2,w7,w42],[w0,w1,w50,w7,w42,w206],[w163,w0,w1,w50,w7,w42],[w64,w0,w1,w50,w2,w7,w42],[w92,w0,w50,w7,w90,w42],[w0,w447,w1,w50,w7,w42],[w0,w50,w162,w7,w42],[w92,w0,w1,w50,w7,w42],[w92,w0,w50,w7,w42],[w0,w1,w50,w7,w42,w213],[w211,w0,w1,w50,w7,w42],[w64,w0,w1,w50,w7,w42],[w64,w427,w0,w1,w7,w42],[w0,w1,w2,w235,w7,w90,w42],[w0,w1,w2,w7,w448,w42],[w0,w1,w2,w91,w7,w90,w42],[w0,w1,w82,w2,w7,w90,w42],[w0,w1,w220,w2,w7,w42],[w0,w1,w220,w7,w42],[w0,w98,w170,w2,w7,w42],[w0,w1,w170,w121,w2,w7,w42],[w0,w1,w170,w2,w7,w73],[w0,w170,w121,w2,w7,w42],[w0,w170,w2,w7,w42,w73],[w0,w170,w2,w7,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1205 [2759419795720776886,13686966998620120246,4488944365560708020,6777686712241797922,2160520624936893364,12745871164386986991,12860925876769618731,13118909995517365031,12682945015118241275,13144422000056214756,14671358290885786537,17463620320365779915,2860421636277609210,2860394557314145054,5631666238412004158,11203619625695401515,12827060410143964027,3471703248068522673,13005158960014785323,16334466967125770416,3312320236815280560,2860034576397073200,11195429371750030094,12732835212944974258,2860456994337923648,3070118137197656942,2747929304652821682,16080990564504688562,16112731970845586690,11212586134664881666,6614480596013624091,13426354060685679563,13092449769021479673,3110688024759868229,2457648342386475743,3108094668274030107,18211640748632223924,13537571949168815645,207054678400437060,3310779820933835512,12805170981396745072,18211630785164890805,6564882328715988765,2462102727113945627,17433961262792881195,6566444247676588077,5452283115371977506,13092723555934208735,11542161734805429749,18209373529569913437,813791488007855899,11179572692184140587,3004599809662393122,2428045282184428334,7406418605852744475,5408302820977691558,12982582686260777698,12804474999203316916,11664968152981840626,3151037228166128175,6709879532396677374,12834057574075785819,12804344775718939169,6749130831794150313,1956010343607806906,3107679505896579506,11973772545379840690,1953331758631297626,12732996319569077418,1061482484338461604,7338258574906501042,16305980789570543850,16072867282499840576,12269133297119180017,2160141628145884484,12829616293388809311,11180108807179711017,3148679261642535650,2478420098037310075,16330655583229818474,3432417045300883487,9091565587951443874,12621816117560310715,13381524585932972719,16306209869556362743,3148749692882560946,16094509382718829179,1360011352613986322,12872152912089516273,8006822598139861797,13429076281022078811,13525456332500220843,13485099219449410020,16077370890629132814,5413905809747457298,1055551913726108330,13254620430819573670,5425446276717782196,8155449907004263202,17428731608138299997,12747355263447295160,7256623992256853700,4950059290380645558,4927470572119581730,1966748285199461307,16479429884871057842,16126029118086800048,17875595224016484849,2639601147514171165,3110762672554097326,5449560524933216779,12008534569598857186,16312238284843563628,3110680184166951349,1956168055604240987,12851909609155600818,7306357689600911913,7393639120978531685,11203649084461915003,5407428540006570875,13093019013805843749,12836021284864432933,7306358420155850562,13797665529617130789,7472234510918596020,6221254554768524908,13382364612491892310,13238814587911301559,16094687688664729189,27588541970]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w0,w170,w2,w7,w449],[w37,w170,w2,w7,w42,w65],[w70,w37,w170,w2,w7,w42],[w37,w0,w170,w2,w7,w42,w206],[w0,w129,w170,w2,w7,w42],[w0,w170,w18,w2,w7,w42],[w64,w0,w170,w2,w7,w42],[w0,w98,w1,w2,w7,w42,w73],[w0,w98,w1,w2,w7,w73],[w0,w98,w1,w2,w7,w449],[w37,w98,w1,w2,w7,w42,w65],[w70,w37,w98,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w225],[w37,w0,w98,w2,w7,w42,w101],[w0,w98,w121,w2,w7,w42],[w0,w98,w2,w7,w42,w73],[w0,w98,w2,w7,w73],[w0,w98,w2,w7,w449],[w37,w75,w0,w98,w2,w42],[w37,w98,w2,w7,w42,w65],[w70,w37,w98,w2,w7,w42],[w37,w0,w98,w2,w7,w42,w225],[w75,w0,w98,w2,w7,w42],[w0,w98,w2,w7,w42,w65],[w70,w0,w98,w2,w7,w42],[w64,w0,w98,w2,w7,w42],[w0,w1,w2,w450,w7,w42,w73],[w0,w1,w2,w450,w7,w73],[w37,w1,w2,w450,w7,w42,w65],[w0,w1,w121,w2,w7,w42,w73],[w0,w1,w121,w2,w7,w73],[w0,w1,w121,w2,w7,w449],[w37,w1,w121,w2,w7,w42,w65],[w37,w0,w1,w2,w7,w42,w221],[w75,w0,w1,w121,w2,w7,w42],[w0,w1,w121,w2,w7,w42,w65],[w1,w121,w2,w7,w42,w65],[w70,w1,w121,w2,w7,w42],[w0,w1,w121,w2,w451,w7,w42],[w302,w0,w1,w121,w2,w7,w42],[w0,w1,w121,w2,w7,w42,w101],[w0,w1,w2,w7,w42,w221],[w243,w0,w1,w2,w7,w42],[w64,w0,w1,w121,w2,w7,w42],[w37,w1,w2,w7,w73,w65],[w70,w37,w1,w2,w7,w73],[w231,w37,w1,w2,w7,w42,w73],[w37,w0,w1,w2,w7,w73,w101],[w37,w0,w1,w2,w7,w73,w206],[w37,w75,w0,w1,w2,w73],[w231,w37,w1,w2,w7,w73],[w37,w0,w1,w2,w36,w7,w73],[w37,w0,w1,w2,w7,w73,w102],[w37,w224,w0,w1,w2,w7,w73],[w37,w0,w1,w2,w7,w73,w222],[w37,w72,w0,w1,w2,w7,w73],[w0,w1,w2,w7,w73,w65],[w70,w0,w1,w2,w7,w73],[w0,w16,w1,w2,w7,w42,w73],[w17,w0,w1,w2,w7,w42,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1014 [6072371158207251781,7368491245227773924,2675391213896148548,6581928540125418581,13061774942540981538,2458449890378878802,6071611734389563876,12876401712632803922,16433119789736666613,4766024625259983537,5052553098657182388,11178411758202172596,7287301503545095615,17103357998709171557,795812752535542683,7393603935895139359,2462899110431136667,13498831228025259333,6577427765700901700,12839335268305312635,17591868608519991527,16079299254993779601,17448487966155625250,5933019916430139281,1971277211440100690,12853754191369346028,8891930146977478577,2512897700939523451,6598320676343511480,1971199340918977807,6982099782787843692,2512838633328043365,11194712070781556313,3312873764246231910,17705074395412061090,7306357456668879952,6586830397645350245,13237884383927890143,8893595907251737079,17462263797895248159,16103559128708133421,2477593280098162978,16598961347697815782,13071042808576417363,2512862418627287895,2707217679688372732,2761320082471621109,2675615483233966862,1955231712466678395,2860456653575322470,17463652567054687006,2454006264550838829,13050114185131610710,8897799476148393559,2474644848422625877,12804214990391275957,69356883007748021,13020669273325416463,6982034775124258992,7373935872603741029,795830280292920667,13093863365452478027,11869847341910504635,13168362974985151980,14296031980540114357,16094570126735619254,11187200638424735522,13142836025554781524,13168356135414791099,13196355810222257339,17051450811645385648,11579981401304280250,12991673428217621538,17360169712916347723,12989995098090181421,4777006092262439861,12856910637661118708,12978005452605995561,7805633106011955872,5958519737454109989,3049541311414020907,13477879109414199730,18081005500994599691,7369209393984890491,17430406539368608479,6175250249774458177,17850230860824229195,16117383807674045531,5815630425820063794,8876131090136650351,17358391068759499487,1104983782884177217,8918022244037266518,3311503820369646863,8299558047231489763,3665916000424637151,2462896926748702056,5835841444403606884,16225894091818608372,14264418386082452751,8891929816044622054,17792990454130346843,13063628271444190363,7085486804691143508,802297465499945765,3144280321328630562,795812377922941626,4912858467498928971,47640548061851]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w0,w129,w1,w2,w7,w42,w73],[w0,w1,w2,w7,w73,w101],[w452,w0,w1,w2,w7,w73],[w0,w453,w1,w2,w7,w42,w73],[w0,w1,w18,w2,w7,w42,w73],[w19,w0,w1,w2,w7,w42,w73],[w0,w1,w2,w7,w73,w206],[w163,w0,w1,w2,w7,w73],[w0,w1,w234,w2,w7,w42,w73],[w0,w1,w234,w2,w7,w42],[w72,w0,w1,w2,w7,w42,w73],[w64,w0,w1,w2,w7,w73],[w75,w0,w1,w2,w7,w73],[w131,w0,w1,w2,w7,w73],[w231,w0,w1,w2,w7,w73],[w0,w16,w1,w2,w7,w73],[w0,w1,w2,w36,w7,w73],[w17,w0,w1,w2,w7,w73],[w33,w0,w1,w2,w7,w73],[w0,w129,w1,w2,w7,w73],[w302,w0,w1,w2,w7,w73],[w0,w453,w1,w2,w7,w73],[w0,w1,w2,w7,w73,w102],[w454,w0,w1,w2,w7,w73],[w224,w0,w1,w2,w7,w73],[w0,w1,w18,w2,w7,w73],[w19,w0,w1,w2,w7,w73],[w0,w1,w234,w2,w7,w73],[w0,w1,w2,w7,w73,w222],[w243,w0,w1,w2,w7,w73],[w72,w0,w1,w2,w7,w73],[w0,w455,w2,w7,w42],[w0,w1,w456,w2,w7,w42],[w37,w19,w75,w0,w1,w2,w42],[w37,w86,w0,w1,w2,w42],[w75,w86,w1,w2,w7,w42],[w37,w75,w1,w2,w245,w7,w42],[w37,w75,w246,w1,w2,w7,w42],[w37,w1,w2,w7,w42,w247],[w457,w37,w1,w2,w7,w42],[w37,w75,w1,w2,w7,w42,w206],[w163,w37,w75,w1,w2,w7,w42],[w70,w37,w1,w2,w7,w65],[w37,w0,w1,w104,w7,w42],[w37,w116,w0,w1,w7,w42],[w37,w1,w2,w7,w229,w42],[w37,w16,w1,w2,w7,w42,w65],[w37,w17,w1,w2,w7,w42,w65],[w37,w129,w1,w2,w7,w42,w65],[w37,w1,w18,w2,w7,w42,w65],[w37,w19,w1,w2,w7,w42,w65],[w163,w37,w1,w2,w7,w65],[w37,w1,w104,w2,w7,w42,w65],[w37,w1,w104,w7,w42,w65],[w37,w116,w1,w2,w7,w42,w65],[w37,w116,w1,w7,w42,w65],[w64,w37,w1,w2,w7,w65],[w37,w1,w2,w181,w7,w42],[w37,w1,w2,w458,w7,w42],[w70,w37,w17,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1110 [4818609864606157643,5816313687188384182,13133304947287766614,3310344397105705399,16088244400565193588,819855879723595842,5886403772277263212,13236281274415494502,12829383906773415520,13020102376319203767,3312311424196430672,5422532185754913700,12732437767501689530,11197467286907516082,813756942621805323,13168719606353511135,12733840764566113104,12877243748185321657,12876552483131011248,5468546389379297968,2676722440472933643,1991068922009728442,12302554547829792674,11725779965569615460,4818653320022016735,12875985648826234047,15040246733570664016,12746328670989562046,17106842349228570208,7183032455688181174,16097689571719865701,13086149559529550162,3311664434965207893,8867121162871682309,7299010452570986933,6318744555304842677,13143113087273252438,6591903358828721593,6220007325208116059,1115574336904083382,8893694178185689525,8866192751880287942,3311723964780210613,11197808478156184437,3312873306618530574,8888869370882875285,17995067856430783355,6561317318132876589,5832355820507981435,8897721317455507067,5439076608368270182,3312316607474109195,7375127873030429653,13382364618454185573,13149217570193191092,13751091310265522615,12731930931391411641,3312316532791949232,12745388945241726901,16072039801849508023,445276640515243858,13156190923362852676,816951480524999520,8891806999959636891,12731870664387922699,13751654260203212983,8906848211292173751,3310535911203867406,6591878265292801062,8882837848440660703,12733003006768235791,7124513583640822256,13144238987180074581,9358271052711769525,7329145590115651288,12746794802416607967,6600999618609657275,16124344574242480863,7370997357366607442,6586002038567842847,795900618955492107,4818583239080500091,12733196018208082796,2951652939258245303,12732347806643850763,6833722013380556208,12734411421089620703,9358298998205998256,13751005751144414937,6785529350150533301,5916369080665072740,7362154705230127797,17460828348797024779,6567056557709009511,6170826443465274715,3310957587962415947,5414648789039182502,17850970260718350818,2471175424685580896,16308867634927788767,2477625372362780512,16275945479074864998,2693404687693296984,7197423878671807826,13142113278967819762,2763818347130162160,2750413779990891294,7619821627820942910,5412805909685216326,13143248498241692262,5060062827769914805,13237257306445757887,5406340396262301180,5410844005164506971,3311751789213861300,5457161374546785575,3976104214259522379,6103629697713400758,2502706328961506123,2479000637938548966,5413579800614755147,9169666251373620722,17686444114724566205,2757344686567225133,1036486719139508959,7256906162334540978,13142315695154863717,6988117385145623148,5431610207507701579,5423658529121979259,13784294900333227509,14]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w70,w37,w129,w1,w2,w7,w42],[w70,w37,w1,w2,w7,w101],[w70,w37,w19,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w428],[w37,w0,w1,w2,w232,w7,w42],[w0,w1,w2,w232,w7,w42],[w37,w0,w1,w2,w43,w7,w42],[w37,w0,w1,w2,w43,w42],[w105,w0,w1,w2,w7,w42],[w37,w240,w1,w2,w7,w42],[w37,w13,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w94],[w37,w0,w1,w2,w7,w94],[w37,w17,w0,w2,w7,w42,w101],[w37,w0,w1,w2,w7,w42,w249],[w37,w0,w129,w2,w7,w42,w101],[w37,w0,w1,w2,w7,w230,w42],[w0,w1,w2,w7,w230,w42],[w163,w37,w0,w1,w2,w7,w101],[w64,w37,w0,w1,w2,w7,w101],[w37,w0,w1,w2,w99,w7,w42],[w37,w0,w1,w2,w99,w42],[w37,w0,w2,w48,w7,w42],[w37,w186,w0,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w212],[w37,w0,w1,w2,w7,w42,w89],[w37,w0,w1,w2,w7,w223,w42],[w0,w1,w2,w7,w223,w42],[w37,w0,w1,w2,w235,w7,w42],[w37,w0,w1,w2,w91,w7,w42],[w0,w129,w459,w2,w7,w42],[w0,w1,w2,w7,w42,w460],[w461,w0,w1,w2,w7,w42],[w246,w0,w1,w18,w7,w42],[w19,w246,w0,w1,w7,w42],[w246,w0,w1,w2,w7,w42,w136],[w64,w246,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w115,w42,w247],[w310,w0,w1,w2,w7,w42,w247],[w0,w1,w2,w7,w247,w206],[w64,w0,w1,w2,w7,w247],[w0,w462,w2,w7,w42],[w0,w1,w332,w2,w7,w42],[w0,w1,w332,w7,w42],[w463,w0,w1,w2,w7,w42],[w75,w13,w1,w2,w7,w42],[w75,w0,w1,w2,w7,w94],[w256,w75,w1,w2,w7,w42],[w75,w0,w1,w2,w7,w262],[w83,w75,w0,w1,w2,w7,w42],[w83,w75,w1,w2,w7,w42],[w186,w75,w0,w2,w7,w42],[w64,w75,w0,w1,w2,w115,w42],[w439,w75,w0,w1,w2,w7,w42],[w75,w0,w1,w2,w7,w42,w441],[w75,w251,w0,w1,w2,w7,w42],[w75,w251,w1,w2,w7,w42],[w0,w464,w1,w2,w7,w42],[w75,w131,w1,w2,w7,w42],[w75,w0,w1,w82,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 878 [5167031701053038372,12860955949271819436,2536335512741011236,3440728065728241438,4661703584326874158,3310760088368272053,17015262928919952339,3121762529949442587,13772600452070458594,12892748195154807627,3665721390305296065,13034055568712267710,6462914622095813671,3144116883425499931,830120218250717986,16084870955630806171,17811166677333031282,14029476016934495899,4928738090257113646,3108298665925849638,16092806619103304530,12890784642246767170,811125886098615801,12046563576224896011,11172915670727629650,8897965158959880987,4943557682598558132,3310571097991904155,2613264204399042344,12805031078246187743,3310757547952383296,2773087023162926180,16658242962917894431,17546832459820323365,8876068994568833069,2702968446481775138,12804938489726466846,17487955338659647929,3311461045562464301,14684910462020797032,3310534812878369506,10677454965483446867,12878647555296230155,13093127731413181090,6566886503798418935,2736418023407071714,12878706531274283819,16115055899958795170,13094695918999286882,6559261932726368697,6576675286442970612,8277410555087231787,2691941392832010481,5961114105631456037,4952590363850922795,4818672497582562059,16087578599610827852,4909534008110359154,13412196994943107682,12732434994831690656,2496439341118698171,5407428614010808859,2500108712306952971,3038279012865718822,11664998459864914715,13126771089587089850,5461636767772122017,13135605017655069451,13411205543520586592,2355958521763924896,13362425431716924322,7407096622718693552,16334749233861495620,12876558798032356933,841247797526180540,841247796978656442,12833884711871100090,795805810870148642,3111470232252386852,2765687644785811890,12804211696146560946,12973475528990372530,1958539937040675047,13134215479824644946,12819117067761028705,8659844715777515953,9430294402295526731,16263268706159339721,5023125653980559794,4776548689025223564,6719945843425718795,14218394769305182642,2676583055722675384,12877236860423447067,16089984103353098674,2453066881970338690,14424451587543945951,3410732098]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w70,w19,w0,w1,w2,w7,w65],[w0,w16,w1,w104,w7,w42],[w64,w0,w16,w1,w2,w7,w65],[w13,w1,w2,w7,w42,w65],[w0,w1,w2,w254,w7,w42,w65],[w0,w1,w2,w7,w94,w65],[w0,w1,w2,w107,w7,w42],[w17,w0,w1,w104,w7,w42],[w64,w17,w0,w1,w2,w7,w65],[w256,w1,w2,w7,w42,w65],[w257,w0,w1,w2,w7,w42],[w0,w129,w1,w104,w7,w42],[w64,w0,w129,w1,w2,w7,w65],[w0,w129,w1,w2,w181,w42],[w171,w0,w129,w1,w2,w42],[w0,w1,w2,w7,w262,w65],[w0,w1,w2,w7,w465,w42],[w264,w261,w0,w2,w7,w42],[w264,w0,w1,w104,w7,w42],[w264,w0,w1,w2,w181,w42],[w0,w466,w1,w2,w7,w42],[w64,w261,w0,w1,w2,w7],[w1,w18,w2,w266,w7,w42,w65],[w83,w0,w1,w2,w7,w42,w65],[w83,w1,w18,w2,w7,w42,w65],[w83,w1,w2,w7,w42,w65],[w0,w18,w2,w48,w7,w42,w65],[w186,w0,w18,w2,w7,w42,w65],[w186,w0,w2,w7,w42,w65],[w209,w0,w1,w2,w7,w65],[w0,w1,w259,w2,w7,w42,w65],[w0,w1,w259,w2,w7,w42],[w0,w1,w18,w2,w7,w42,w267],[w76,w0,w1,w18,w2,w7,w42],[w76,w0,w1,w2,w7,w42,w65],[w76,w0,w1,w2,w7,w42],[w0,w1,w18,w104,w7,w42,w65],[w0,w1,w18,w104,w7,w42],[w116,w0,w1,w18,w7,w42,w65],[w64,w0,w1,w18,w2,w7,w65],[w467,w1,w2,w7,w42,w65],[w0,w1,w104,w7,w115,w42],[w439,w0,w1,w2,w7,w65],[w0,w1,w2,w7,w468,w42],[w0,w1,w2,w7,w441,w65],[w0,w1,w2,w7,w469,w42],[w310,w0,w1,w104,w7,w42],[w251,w0,w1,w2,w7,w42,w65],[w251,w1,w2,w7,w42,w65],[w0,w1,w2,w7,w89,w65],[w0,w1,w2,w179,w7,w42,w65],[w0,w1,w2,w179,w7,w42],[w19,w0,w1,w104,w7,w42,w65],[w19,w0,w1,w104,w7,w42],[w64,w19,w0,w1,w2,w7,w65],[w470,w0,w1,w2,w7,w65],[w0,w1,w2,w91,w7,w65],[w163,w0,w1,w104,w7,w65],[w163,w116,w0,w1,w7,w65],[w163,w0,w1,w2,w181,w7,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1159 [16303560937626056011,7328960378055190181,5630701598488575012,3108242601377997028,17448522904548945396,12723477205065988141,13797697316473998146,12746360410817713245,12982543692410203632,12982543716126341824,16081829476450837826,13556428324185845602,3120069219858047554,2364181675240191019,7368137812914152494,1027263676731658975,3311319738981999179,9430372373311195977,4768111045594107758,3310809124535412932,2678717719821099625,2173597236556119150,8873813289069727924,13559820139338906747,11037753303108063967,2502915122763279036,13516111349405954598,7535330763098742633,12732769527975299874,3130247806059700768,2862526231144536894,1039143706542417438,7040933572850897077,13886212365065938459,2189231307481079659,13141985346515276511,12877597274550746192,7374191669767187399,7406501589825016562,3126255576785478187,8039733898451772971,12999316165786755626,2477158873952599076,7090611046862687782,12855774084459555522,3117095820072198626,4729588057810180907,17483782059389740574,12973545319300811685,16085219546762074971,4768104804527748258,6610082781528957663,16116028872011414107,6682420056298682530,3052116510737882917,17483782043659283954,13415654135294544429,13959975502887923194,16131363882311336379,11940644481873064050,14031575873820140255,13383782898889978299,16191860178591005116,13094549128922547632,1090065387910589173,6012211010385750970,11651554018637533858,5815496934458962459,17344694373113902692,3313441730025667232,3030741522466398122,2085644774823051442,17466678038104253787,12889093991411884572,13655441035656097971,17705263942342763771,17705258086943409933,16081147705101225888,1958487675368058274,13413869096588159531,12262917916919505570,796651566024801468,2928148082374109770,4661734835162756284,17849823171720928091,7297351068931258925,7112920379712482078,7089312069260301598,5068315675208658422,4495766030988502085,7080312080182240811,13125220130783372898,2190169235881944418,6227458714826225076,8133261587333047995,2748927118613289835,7072451746653690715,12819115969061044774,2783478267700266592,16338006896392033724,5112784812211721297,6682412550358051627,6075763674924840005,4806098040617349348,3110653294476833835,5003265823862234613,2604528978620263252,2500156341092074532,17594248916321346022,17448153368147172141,7368491914166973526,5433236995120948388,12889129301479689995,16092503122204636153,12746405558665042866,2160798593240600132,5598782882709692319,13021103610423886004,4903253609681302592,8882324743931576075,12732814202326213723,3311465899812930226,6895819218519540791,20228343540]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w163,w171,w0,w1,w2,w7,w65],[w248,w0,w104,w2,w7,w42,w65],[w248,w0,w2,w7,w42,w65],[w191,w0,w1,w2,w7,w42,w65],[w116,w0,w1,w104,w7,w42],[w64,w0,w1,w104,w2,w7,w65],[w0,w1,w104,w2,w181,w7,w42],[w171,w0,w1,w104,w2,w7,w42],[w0,w104,w2,w272,w7,w42],[w0,w2,w272,w7,w42],[w248,w0,w104,w2,w7,w42],[w0,w1,w104,w2,w7,w273,w42],[w191,w0,w1,w104,w2,w7,w42],[w191,w0,w1,w2,w7,w42],[w248,w0,w104,w7,w42,w65],[w0,w1,w259,w104,w7,w42,w65],[w191,w0,w1,w104,w7,w42,w65],[w161,w0,w1,w104,w7,w65],[w64,w0,w1,w104,w7,w65],[w0,w1,w104,w181,w7,w42],[w171,w0,w1,w104,w7,w42],[w0,w471,w1,w104,w7,w42],[w0,w104,w272,w7,w42],[w248,w0,w1,w104,w7,w42],[w248,w0,w104,w7,w42],[w0,w1,w259,w104,w7,w42],[w0,w1,w104,w7,w273,w42],[w260,w0,w1,w104,w7,w42],[w191,w0,w1,w104,w7,w42],[w0,w1,w180,w2,w7,w42,w65],[w64,w116,w0,w1,w2,w7,w65],[w116,w0,w1,w2,w181,w7,w42],[w171,w116,w0,w1,w2,w7,w42],[w116,w0,w1,w180,w7,w42,w65],[w116,w0,w1,w7,w87,w65],[w64,w116,w0,w1,w7,w65],[w116,w0,w1,w181,w7,w42],[w171,w116,w0,w1,w7,w42],[w64,w280,w1,w2,w7,w65],[w64,w131,w0,w1,w2,w7,w65],[w64,w131,w1,w2,w7,w65],[w131,w0,w1,w2,w7,w65],[w64,w0,w265,w1,w2,w7,w65],[w64,w0,w1,w2,w183,w7,w65],[w64,w0,w1,w82,w2,w7,w65],[w0,w1,w82,w2,w7,w65],[w64,w0,w1,w2,w181,w65],[w64,w171,w0,w1,w2,w65],[w472,w0,w1,w2,w7,w42],[w0,w275,w2,w7,w42,w65],[w0,w1,w279,w2,w7,w42,w65],[w0,w118,w2,w7,w42],[w0,w1,w279,w2,w7,w42],[w0,w129,w473,w2,w7,w42],[w0,w474,w1,w2,w7,w42],[w70,w0,w385,w2,w7,w42],[w70,w0,w1,w2,w7,w144,w42],[w70,w0,w1,w2,w145,w7,w42],[w70,w0,w1,w2,w7,w475,w42],[w70,w0,w1,w2,w476,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1081 [16090161095483257012,12996116577320120242,8916039553870079415,4775836447988761124,2603821598108004834,13380804450262678299,17676419785924166183,16297451714884329300,1027879404719891010,8277385373392192575,7365340441548301349,3310396806118097631,17737415818124571980,2648924774251083303,13998993913523120834,17769838237199262827,14042119951857364013,11863011513134669733,16464638949046756068,4804139906935694770,13018967239387624098,17850786419551544491,4783503176120359981,5902719842249754150,3221311928385254690,15122899480867457698,3310752393991726752,3150763677938645900,6591895635432517106,14042131476593619644,11736137069052686891,3310344453228538806,2469292784711069467,17018524386175808879,13020153589392196319,13093159333335477744,12733285491033879732,818260267302434231,12891034932710781158,16594689268898344439,13559760298342493730,4768963320149877730,15194905922208424118,10083760098416881505,16096477233653097574,11669567576690552770,2639307487776762402,15195042484174447266,5179784414725595043,15577373576186329979,13566481309466627626,16306205700132101899,8874258112014639777,15194963894371034546,3313463858395090472,8916209367454284717,8873694745347664415,15937670415480661938,8908676551038184378,6602974341570964010,3313138858672794154,812142883814694825,17569350451275917898,6120645478712134957,16289064819216498918,801194812230319200,10583364889623978719,13991494036262358635,16092755696772884075,12010487637781377233,11579928655894810406,3313721596400242466,4480501846009634590,2648925166455224045,17449336424233346660,1955804752532235830,16347893943736596038,12680779704899147505,5459077628268654070,17717969199443439371,16090028794783755821,16347797671818578034,3310344248866418871,6967321812055493534,4892681805494184383,16096831978245923302,16312849614156723682,14943144090106520161,821381482045908065,7939272850589247935,12731929301154849503,16072890475918330720,12733480193456237538,3312839388061544629,6174687075049957070,13143022574014166614,1886442969790789223,17793209731999853915,7607106827731054125,2157476788595036639,12989994248217254857,13021044565654187509,3311753827840830965,7895336861778884158,819855658599217982,7287478298745893862,17609274818998704930,2747966238841288461,14683911552528147067,16580883502049976107,813948731836293664,14979621269973037610,2676658547233941056,7407419590762997178,4747469425404551750,2748394396100988402,2613849347069976804,11908954837482660878,16535946043393267637,5932566036925320001,6209991280648566117,383462700339242315]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w477,w0,w1,w2,w7,w42],[w0,w1,w478,w2,w7,w42],[w70,w0,w479,w2,w7,w42],[w480,w0,w1,w2,w7,w42],[w0,w1,w2,w458,w7,w115,w42],[w310,w0,w1,w2,w458,w7,w42],[w70,w0,w1,w2,w7,w428],[w93,w0,w1,w2,w7,w42],[w70,w13,w1,w2,w7,w42],[w70,w0,w1,w2,w7,w481,w42],[w70,w0,w1,w2,w254,w7,w42],[w70,w0,w1,w2,w7,w94],[w70,w17,w0,w2,w7,w101],[w482,w0,w1,w2,w7,w42],[w70,w256,w1,w2,w7,w42],[w70,w0,w1,w2,w7,w249],[w70,w0,w129,w2,w7,w101],[w305,w0,w1,w2,w7,w42],[w70,w0,w1,w2,w7,w262],[w70,w0,w1,w18,w2,w7,w101],[w70,w310,w0,w1,w2,w7,w101],[w483,w0,w1,w2,w7,w42],[w70,w83,w1,w2,w7,w42],[w70,w186,w0,w2,w7,w42],[w70,w0,w1,w2,w7,w212],[w70,w0,w1,w18,w7,w115,w42],[w484,w0,w1,w2,w7,w42],[w70,w467,w1,w2,w7,w42],[w485,w0,w1,w2,w7,w42],[w70,w310,w19,w0,w1,w7,w42],[w486,w0,w1,w2,w7,w42],[w70,w251,w1,w2,w7,w42],[w0,w1,w487,w2,w7,w42],[w0,w1,w488,w2,w7,w42],[w489,w0,w1,w2,w7,w42],[w490,w0,w1,w2,w7,w42],[w491,w0,w1,w2,w7,w42],[w64,w0,w1,w2,w7,w428],[w0,w1,w2,w492,w7,w42],[w0,w16,w1,w82,w7,w42],[w0,w493,w1,w2,w7,w42],[w0,w2,w43,w7,w301,w42],[w0,w2,w48,w7,w42],[w0,w2,w43,w7,w42,w101],[w0,w2,w43,w42,w101],[w64,w0,w2,w36,w7,w101],[w159,w0,w2,w36,w7,w42],[w80,w0,w1,w2,w43,w7,w42],[w80,w0,w1,w2,w7,w42],[w0,w2,w43,w48,w7,w42],[w0,w1,w2,w7,w42,w494],[w284,w0,w1,w2,w7,w42],[w0,w1,w2,w43,w42,w136],[w64,w0,w1,w2,w43,w42],[w429,w0,w1,w2,w43,w42],[w80,w0,w1,w2,w43,w42],[w0,w2,w43,w48,w42],[w0,w1,w2,w43,w42,w494]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1142 [1055079379922276901,6531547342858095460,2430284816831980114,5451155040360555622,7312528258255794405,12732209940066097077,7325697579484862384,13437416699926899894,16275827929090073783,2603722358831500097,16510774861134265156,14651990944072880673,4676159464279852357,6320033815899415269,2602612257643111035,6103814853753136414,814659994474205771,2612729558149935844,2603725391809692708,8911572670719149234,17500779399936637730,2442391559042384448,13052947556971780946,6319987537881693008,2468506020820099707,8866315579037715268,16103601167376523787,12804369398762617970,2484734083376198836,13772835588713591419,18378960346368187951,2475383655051093488,8866196061316015435,827329771045391172,17361951748589517670,17847961176832441211,2428760378277040112,1148684098964943583,3125322995631054639,4979611258107982066,6176004026539533733,6582590696214029637,17418251135398190674,11194721937636678640,6625075494911724379,11593491788328157019,17705253270973100218,6566823447506968349,6076574302475645663,6144051554428472150,6985740896776308052,1955140943699919333,1106573055270167877,16126104321787629142,1964992351162135538,6072352429736019269,1032552148448335173,2762474457665758498,4774454774837167682,7089264931862041634,3338951167230435877,1955215709528412386,4765341985472267589,4990643888078529858,820187343561797813,4778974952433279412,1028426707573293634,2612831203600015938,4478279404168177054,4733875961663201764,16464638948979647524,2470440183995334177,2616360436871611020,431822605485509662,2625367624717838308,16463888258002247470,12804860683737837041,4968279132107945031,2463225197222833982,4774345862132412174,2518710822362909732,2158525141114559268,2679120524458272074,3310345102301676827,2674616070123574703,1018345740108686494,4778970888150326043,16439304277037302338,16432243214332874928,8883270773264564404,13313839027531818930,2614253992451433505,14646847435429334194,17603643263548095300,4480153970805067565,8881698610831536843,13236865605094483067,3369905015017455148,8921399928877670210,14637396973483869307,215653481580048866,2180335001975792100,8897780785940152802,10106713142890604466,3573295943139867]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w284,w0,w1,w2,w43,w42],[w495,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w496],[w64,w431,w0,w1,w2,w42],[w431,w495,w0,w1,w2,w42],[w431,w0,w1,w2,w42,w496],[w0,w1,w2,w497,w7,w42],[w64,w0,w1,w2,w36,w7,w136],[w64,w0,w1,w2,w286,w7,w42],[w0,w1,w2,w286,w7,w42],[w0,w498,w1,w2,w7,w42],[w498,w240,w1,w2,w7,w42],[w499,w240,w1,w2,w7,w42],[w240,w1,w2,w7,w42,w136],[w64,w240,w1,w2,w7,w42],[w13,w0,w1,w2,w7,w112,w42],[w126,w13,w0,w1,w2,w7,w42],[w126,w0,w1,w2,w7,w42],[w13,w0,w1,w2,w7,w42,w96],[w0,w1,w2,w7,w42,w96],[w13,w0,w1,w2,w7,w42,w136],[w64,w13,w0,w1,w2,w7,w42],[w433,w13,w1,w2,w7,w42],[w13,w1,w2,w7,w112,w42],[w292,w13,w1,w2,w7,w42],[w126,w13,w1,w2,w7,w42],[w13,w1,w2,w7,w42,w96],[w93,w13,w1,w2,w7,w42],[w13,w1,w2,w7,w42,w136],[w64,w13,w1,w2,w7,w42],[w500,w0,w1,w2,w7,w42],[w501,w0,w1,w2,w7,w42],[w253,w0,w1,w2,w7,w42],[w0,w2,w254,w7,w301,w42],[w0,w2,w254,w7,w42,w101],[w0,w1,w2,w7,w42,w502],[w503,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w94,w136],[w64,w0,w1,w2,w7,w94],[w0,w1,w2,w7,w94,w250],[w93,w0,w1,w2,w7,w94],[w0,w1,w2,w7,w94,w504],[w503,w0,w1,w2,w7,w94],[w17,w505,w0,w2,w7,w42],[w17,w114,w0,w2,w7,w42],[w64,w17,w0,w2,w7,w101],[w159,w17,w0,w2,w7,w42],[w0,w1,w2,w506,w7,w42],[w17,w296,w0,w1,w2,w7,w42],[w255,w0,w1,w2,w7,w42],[w17,w131,w0,w1,w2,w7,w42],[w17,w0,w1,w82,w7,w42],[w0,w1,w2,w507,w7,w42],[w64,w33,w0,w1,w2,w7,w136],[w256,w0,w1,w2,w7,w42,w315],[w0,w1,w2,w7,w42,w315],[w256,w0,w1,w2,w7,w42,w136],[w64,w256,w0,w1,w2,w7,w42],[w508,w0,w1,w2,w7,w42],[w64,w0,w1,w2,w7,w249]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1168 [1967141623112082043,4934616671044023268,4957071512736580811,6077138078521437733,4759814777547673826,5062681782861057602,16456966824248092596,15195814618126672992,5063209077558240321,2603331443769427470,2604528949458658532,16438787664291349540,17592972479840928288,5166282245346201389,4910087162722140702,4984963679757673538,3325464895400714852,2747834272233964573,17024839910175172125,7225583542058312738,2604248431035986402,2615221715778954212,6463868461025480258,6215571258948645301,1034208699199190306,4763438531393299099,5887945517722522916,6614865094750352795,17848016159325967429,4910370848650889261,796647035513356866,6221941255666972363,5818354809582015628,14658280395128328741,2603614184962737163,16091842346627477941,6565497956224753650,17992366175968410671,2430177643868389437,12980775976310256155,16112544676251915593,5886685354742072067,16086925992948751140,279112325204890883,1955155543372569430,5388279736647660610,17429416222546573887,17438579838713917,16439304003383591903,2180390394092600816,4492827478863774687,14239067161828282946,4748219240405685338,17697835934342159166,5310839229421760573,2613685100431645470,4464382445301836836,13980263599266546896,1032531251558366714,7230056773160424994,16457392068332167765,11683774842487592032,4998436892930556453,3081693060730130004,16077359951245942338,10119098182443942130,11188221600384790756,805654235693863140,4661828443628942052,12973478822579160091,795731124760022592,8866192859569054843,12962497920767352587,5057056458635730752,12988806696668120606,810157082036371008,814659727040121772,841059990945808820,811354777709310180,16463765005481669092,16072074982563135671,805653624883397651,2179940180127989236,2615118185059378187,2603724564032762894,3005042400470228802,14200939371093433154,8159953820761448266,14043379545959345220,11189672957957836360,13014033224245201140,2158431145507823169,5933972212647500718,1029552046773387842,5069277351487881794,2472953705616242021,3335394791453368901,12990092023934784223,4464557431925372233,16461006255653276433,10465785974615831984,18068692536434904244,2442266306580601133,4997801784151106718,12732329318084756773,4662528225061839287,2676622885034134395,13000796058534851109,6077082192177192768,17344781793615828010,4615920353905713469,4927136206732681396]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w505,w0,w129,w2,w7,w42],[w509,w0,w2,w7,w42],[w510,w0,w129,w2,w7,w42],[w114,w0,w129,w2,w7,w42],[w64,w0,w129,w2,w7,w101],[w159,w0,w129,w2,w7,w42,w101],[w131,w0,w129,w1,w2,w7,w42],[w0,w129,w511,w2,w7,w42],[w512,w0,w1,w2,w7,w42],[w83,w0,w1,w2,w7,w301,w42],[w0,w1,w2,w7,w42,w513],[w64,w514,w0,w1,w2,w7,w42],[w303,w0,w1,w2,w7,w42,w262],[w303,w0,w1,w2,w7,w42],[w302,w0,w2,w7,w42,w262],[w64,w0,w1,w2,w7,w262],[w303,w0,w1,w2,w7,w262],[w0,w1,w2,w7,w262,w515],[w305,w0,w1,w2,w7,w262],[w516,w0,w1,w2,w7,w262],[w302,w0,w2,w7,w262],[w302,w509,w0,w2,w7,w42],[w264,w131,w0,w1,w2,w7,w42],[w0,w306,w1,w2,w7,w42],[w0,w306,w1,w7,w42],[w0,w436,w1,w18,w2,w7,w42],[w0,w517,w1,w18,w7,w42],[w64,w0,w1,w2,w7,w518],[w0,w1,w519,w7,w42],[w64,w302,w0,w2,w7,w101],[w83,w302,w0,w1,w2,w7,w42],[w302,w312,w0,w1,w2,w7,w42],[w520,w0,w1,w2,w7,w42],[w521,w0,w1,w2,w7,w42],[w114,w0,w1,w18,w2,w7,w42],[w163,w114,w0,w1,w2,w7],[w64,w114,w0,w1,w2,w7],[w83,w0,w1,w2,w7,w42,w101],[w310,w0,w1,w18,w7,w42,w101],[w209,w0,w1,w2,w7,w101],[w0,w1,w522,w2,w7,w42],[w79,w0,w1,w18,w2,w7,w42],[w79,w0,w1,w2,w7,w42],[w0,w1,w18,w2,w99,w42],[w159,w0,w1,w18,w2,w42],[w312,w0,w1,w2,w7,w42,w101],[w310,w0,w1,w2,w7,w441,w101],[w0,w1,w2,w7,w441,w101],[w310,w0,w1,w2,w7,w523,w42],[w0,w1,w2,w7,w523,w42],[w310,w0,w1,w164,w7,w42],[w64,w310,w0,w1,w2,w7,w101],[w310,w0,w1,w2,w99,w7,w42],[w310,w0,w1,w2,w99,w42],[w64,w131,w0,w1,w2,w7,w101],[w131,w0,w1,w2,w7,w101],[w64,w0,w511,w2,w7,w101],[w64,w0,w265,w2,w7,w101],[w64,w0,w1,w82,w2,w7,w101],[w0,w1,w82,w2,w7,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 981 [5053516140452649762,3005109081500992036,7080306547786783586,7197988928152027746,2612618180329350347,12836992108208736450,4934553383002317233,17926130057376976674,4616062369114337597,7384631370358481332,13839434829054656996,4463702416679630440,16112544325717795521,3220604459423152659,12872943884652782148,2616065697144787489,6111734277603659338,2428093370546437292,4774491007042157350,5047203005067305189,11908954623002599602,815808057149899301,13136509391089662805,13133099511299973703,800308176602658400,14609694122458484548,12988857279487821510,7372235219265850865,17253535778830608044,12819140627903102448,4735002186289454688,17779098334408865350,3310680206416806461,1004502877077398761,13767297400387668983,6989322674302858336,16073049036774487567,5051706235686007075,1040174142535795956,7516372496951507723,1964048941716293190,17502752101930480654,5063952612676006205,3325387620397405261,2613180983009813540,2757537864418112548,13072298368463414414,18312450155705671233,15450199121127951104,3045759659274816325,4783458642418770668,4903050338843763812,12673767488608150626,4487757524074536512,5098607543346185324,4463544580287259718,3052919539456418866,4819447866066608667,7226692047437185250,2604170261377541154,4464339332645370442,2584835583751439442,3343399215267024453,5072148784666190815,2473614629410830260,17952437864637146079,7834895420257116733,16432298808507096843,10107293889768145074,13421362702066012900,10322730019329034785,17663780489351002308,2469136171765183560,2157475027207905092,2182209811282609306,2585008650968572895,14646881040336559609,5098326339488899652,18024495411161754670,4909065289706289693,2115395922183265862,68789849580970975,1100114211188373098,12973582202666267712,2604247325610746945,5024379196399690788,5354298665607514658,17639274004527990302,5642080340133484061,17645452949044913355,17919571245293892157,12768795089967514429,16100718276952701639,12733848458167302931,4661426707053297847,67751966826859534,2157844206666304196,12686374374033278170,14043361693880229441,11850]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w64,w0,w1,w2,w99,w101],[w64,w159,w0,w1,w2,w7,w101],[w64,w159,w0,w1,w2,w101],[w159,w0,w1,w2,w99,w7,w42],[w524,w0,w1,w2,w99,w7,w42],[w524,w0,w1,w2,w7,w42],[w525,w0,w1,w2,w99,w7,w42],[w525,w0,w1,w2,w7,w42],[w159,w0,w1,w2,w7,w262,w101],[w526,w0,w1,w2,w7,w42],[w0,w1,w527,w2,w7,w42],[w528,w0,w1,w2,w7,w42],[w529,w0,w1,w2,w7,w42],[w0,w155,w18,w2,w7,w42],[w41,w1,w2,w266,w7,w42],[w41,w0,w2,w48,w7,w42],[w186,w41,w0,w2,w7,w42],[w186,w0,w2,w266,w7,w42],[w0,w1,w2,w266,w7,w42,w212],[w0,w1,w18,w2,w7,w42,w49],[w0,w1,w18,w2,w7,w49],[w83,w383,w1,w2,w7,w42],[w83,w0,w1,w2,w48,w7,w42],[w83,w0,w2,w48,w7,w42],[w83,w186,w0,w2,w7,w42],[w83,w0,w1,w2,w7,w42,w212],[w83,w0,w1,w18,w7,w115,w42],[w83,w0,w1,w319,w2,w7,w42],[w83,w0,w1,w2,w7,w42,w49],[w83,w0,w1,w2,w7,w49],[w0,w1,w2,w7,w42,w49],[w0,w1,w2,w7,w49],[w83,w0,w1,w2,w530,w7],[w83,w0,w1,w2,w7,w42,w136],[w64,w83,w0,w1,w2,w7,w42],[w0,w167,w18,w2,w7,w42],[w0,w1,w18,w2,w7,w318],[w186,w383,w0,w2,w7,w42],[w310,w0,w18,w48,w7,w42],[w310,w0,w2,w48,w7,w42],[w0,w2,w48,w7,w42,w212],[w209,w0,w2,w48,w7,w42],[w0,w18,w48,w7,w115,w42],[w0,w18,w2,w43,w48,w42],[w0,w18,w2,w48,w7,w42],[w0,w2,w48,w7,w42,w136],[w64,w0,w2,w48,w7,w42],[w310,w186,w0,w18,w7,w42],[w186,w0,w2,w7,w42,w212],[w209,w186,w0,w2,w7,w42],[w186,w0,w2,w7,w42,w136],[w64,w186,w0,w2,w7,w42],[w312,w0,w1,w18,w7,w42],[w209,w0,w1,w2,w7,w212],[w531,w0,w1,w2,w7,w42],[w163,w0,w1,w2,w7,w212],[w64,w0,w1,w2,w7,w212],[w0,w532,w18,w2,w7,w42],[w0,w1,w18,w82,w7,w42],[w311,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 1120 [5166766965782772491,16108327227955759300,812812531560893459,7226812937791385828,14027659673215050724,2723311370238889514,13060969589513069870,4775260716857050448,4776703078544296778,2182772590809048100,6077117187783732773,1991789797753115938,5035697164832236610,4981636780838363678,5932442828786689058,5351439341082264738,4845298955055680110,1055454939002420410,5528823018215762523,12442543813161536187,12977982856163470378,6727000437443384491,16126083009198316381,6578151223233720994,5024788889070181147,13485224290164038491,795830309679936479,13068131833122802191,3737722000468996325,4464673684107163064,17081690839929805731,4464672186435308379,16115493772586802099,18139033850397176883,2473068978686841661,17054101612092710683,2430292723867822828,17740768940220631746,12320260079774044989,4192284685604600411,17074058737959034715,11189831053788638235,3737832925693221723,14899524693651731898,818329318671628974,4464293990785897028,5783712513563931827,17627358682993783218,1035482348221979181,6175942884895835103,5336584902971556575,13067807818434696629,1103581726608997877,13406946758935859802,841839637746027297,1083972921196224690,6129213752367792714,6328084534805082591,17657302983640416991,4464491493115911072,12733100229922197457,6624051701927394800,6070288045036553183,16533908235950113759,1104987493764035648,6489506005820674810,5424802651919399109,11736170303285146964,1991756673486009001,11939784389097186370,12304575964606444511,12446373412520608735,4465912382053092107,11874600947447176019,1991874486017974203,4943727235394979258,2615002738094553787,4952638295198289474,4795853890294799195,11864084689568713538,5351502631854688500,16436807948235164446,3221380268055022768,13457958216745825247,13027574799014760012,13016709840228716097,8874260031370583617,14636220176090156610,14631704957002916475,6603487289148131252,11176557315895204778,5456217462601267899,6609645915789308340,11176750905515109051,18061046783343372868,13095265725676037181,13381806040686377397,12746483586230954181,12987807044130326972,16117455195796560843,3313183443637258819,5062299185487056122,11987282403681265078,6072453951637285467,2428642396017992206,11593568244640457995,796655841268408548,7080901357119519323,4945615577900168262,5363305862728925762,4466071826876573114,5089706101728660388,12835511440285240228,10588161890746770001,4464563347338711637,659394]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w209,w0,w532,w2,w7,w42],[w0,w532,w2,w7,w42],[w209,w0,w322,w2,w7,w42],[w209,w0,w1,w82,w7,w42],[w467,w0,w1,w18,w7,w42],[w117,w0,w1,w18,w7,w42],[w117,w0,w1,w7,w42],[w0,w280,w1,w18,w2,w7,w42],[w0,w1,w2,w7,w42,w533],[w64,w467,w0,w1,w2,w7,w42],[w131,w0,w1,w2,w7,w115,w42],[w0,w393,w1,w2,w7,w42,w441],[w312,w0,w1,w534,w2,w7,w42],[w312,w0,w1,w2,w7,w42,w441],[w0,w1,w2,w7,w42,w535],[w19,w312,w0,w1,w7,w42],[w64,w312,w0,w1,w2,w7,w42],[w313,w0,w1,w2,w7,w42],[w163,w0,w1,w2,w7,w441],[w536,w0,w1,w2,w7,w42],[w251,w0,w169,w2,w7,w42],[w0,w169,w2,w7,w42],[w251,w0,w1,w2,w7,w42,w537],[w0,w1,w2,w7,w42,w537],[w251,w0,w1,w2,w7,w42,w136],[w64,w251,w0,w1,w2,w7,w42],[w64,w0,w1,w2,w7,w89],[w19,w0,w280,w1,w2,w7,w42],[w19,w131,w0,w1,w2,w7,w42],[w19,w0,w1,w82,w7,w42],[w538,w0,w1,w2,w7,w539,w42],[w540,w538,w0,w1,w2,w7,w42],[w540,w0,w1,w2,w7,w42],[w541,w0,w1,w2,w7,w42],[w0,w1,w2,w235,w7,w542,w42],[w543,w0,w1,w2,w235,w7,w42],[w543,w0,w1,w2,w7,w42],[w544,w0,w1,w2,w7,w42],[w163,w0,w1,w2,w7,w144,w42],[w163,w0,w1,w2,w145,w7,w42],[w545,w0,w1,w2,w7,w42],[w163,w0,w1,w2,w7,w546,w42],[w163,w0,w1,w2,w413,w7,w42],[w269,w0,w1,w2,w7,w42],[w0,w547,w1,w2,w7,w42],[w548,w0,w1,w2,w7,w42],[w270,w0,w1,w2,w7,w42],[w549,w0,w1,w2,w7,w42],[w550,w0,w1,w2,w7,w42,w136],[w64,w551,w0,w1,w2,w7],[w550,w0,w1,w2,w7,w42],[w552,w0,w1,w2,w7,w42,w136],[w64,w553,w0,w1,w2,w7],[w554,w0,w1,w2,w7,w42,w136],[w0,w2,w555,w7,w42,w136],[w556,w0,w2,w7,w42,w136],[w554,w0,w1,w2,w7,w42],[w0,w188,w2,w555,w7,w42],[w0,w2,w555,w7,w42],[w556,w0,w188,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 856 [13015654306272358954,11942031362592214592,13422068559947908187,13901023992794689712,795910363689532922,7225574485674101595,5023119150226138715,4734976722406697502,2181110775429717963,4890740782106200972,4464416762090504638,4820615334980739060,13132010811469802998,7729266733943104588,2748394524949759302,5937244465291912228,13070770090721832022,2474202781954876852,16625993797003699798,818289683465375312,7301500643152388714,5000759264867898909,4922911722047952450,13052934480676017738,7197988862562268496,1029710553907520612,7071850304179937509,1965051950024451365,6189272027646731330,14619822376998306527,2604299142880904523,12746352568213709860,2705708197905902512,5527412854737361093,4463858057628795995,2613792304777136917,6043649426780986950,4851466707383743665,1028426467024510453,16112505026903299039,6137920925554439507,2457630745479629595,6134096972457722395,2468172991025141218,13062219987103232699,4766114922379742811,13068131400571358036,4784024991952118012,4776747274078610468,16438734875360119362,6243225296802587169,4909174429656958242,14676708800458519890,4768381964109618754,6205470274283119198,2473008476176916964,12889097398196131019,2689126330173562444,10107685415529685572,5443836604402156613,12989927403578212582,10133702453666384705,5311913594039198906,13134260546211957172,12851944820541039680,13971446168302183461,13381806040686377400,13899405090837801157,7251399148485630392,12273511133835121733,12025766910873970098,16464638948979646948,12275506002419310371,11189961894195685979,43962]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w557,w0,w1,w2,w7,w42,w136],[w64,w131,w0,w1,w2,w7,w136],[w64,w0,w1,w2,w183,w7,w136],[w64,w0,w1,w82,w2,w7,w136],[w64,w0,w1,w200,w2,w7,w42],[w231,w280,w1,w2,w7,w42],[w231,w0,w1,w2,w183,w7,w42],[w209,w0,w280,w1,w2,w7,w42],[w0,w280,w1,w2,w183,w7,w42],[w558,w0,w280,w1,w2,w7,w42],[w0,w280,w1,w82,w2,w7,w42],[w64,w281,w0,w1,w2,w7,w42],[w281,w0,w1,w2,w7,w42],[w64,w0,w462,w2,w7,w42],[w64,w0,w559,w2,w7,w42],[w64,w0,w1,w560,w7,w42],[w64,w0,w1,w332,w2,w7,w42],[w64,w0,w1,w332,w7,w42],[w457,w131,w1,w2,w7,w42],[w457,w0,w1,w2,w183,w7,w42],[w457,w0,w1,w82,w2,w7,w42],[w561,w131,w0,w1,w2,w7,w42],[w131,w0,w265,w1,w2,w7,w42],[w131,w0,w1,w2,w183,w7,w42],[w558,w131,w0,w1,w2,w7,w42],[w64,w282,w0,w1,w2,w7,w42],[w64,w131,w0,w1,w2,w7,w73],[w562,w131,w0,w1,w2,w7,w42],[w282,w0,w1,w2,w7,w42],[w64,w563,w0,w1,w2,w7,w42],[w561,w0,w511,w2,w7,w42],[w64,w0,w1,w564,w7,w42],[w64,w0,w1,w519,w7,w42],[w565,w0,w265,w2,w7,w42],[w64,w566,w0,w1,w2,w7,w42],[w64,w311,w0,w1,w2,w7,w42],[w64,w0,w532,w2,w7,w42],[w64,w0,w322,w2,w7,w42],[w209,w0,w1,w183,w7,w42],[w64,w237,w0,w1,w2,w7,w42],[w64,w567,w0,w1,w2,w7,w42],[w558,w0,w1,w82,w7,w42],[w64,w95,w0,w1,w2,w7,w42],[w95,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 681) (nx := s17_x_5) (decHints s17_P 497 [7317321098331974068,795910127424408716,6104177055100034891,6043695726088375051,3122084435794845481,16094497473582355423,2715158191408095571,14212785714660002340,3162335357365431370,11579956838247639662,13413195209719352868,7234157737296404660,2453137031623369188,7255492578351188763,2453066954937404190,5052553099730887755,13406060770152723540,6043733608449225248,13020102125387751614,6043818871334418016,6967667516947751095,10884626072224088500,1431909696660242676,17675391703921742010,12980788364126708029,5422537721233759956,13073073268446191396,11192935007799872320,2618028593999141151,13095260131889820226,12733176029603118581,17585284457361879479,8872666588363630141,4662320844959179332,5022112493023126539,4661757826286543906,1964737385082419982,8872730360078446820,4463266603714628421,5022112477778500406,4661757826286543906,811873938408599732,4890804415759432219,813111632482841676,12973538151328953499,1027018920866824369,5434819266116509941,4662721716238344006,4463318311302859611,4775298550993248086,5886803832026780639,6072354592618994210,16078763199494696442,366111735408]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (((((((((((((((((((((s17_d_6_0 ++ s17_d_6_1) ++ s17_d_6_2) ++ s17_d_6_3) ++ s17_d_6_4) ++ s17_d_6_5) ++ s17_d_6_6) ++ s17_d_6_7) ++ s17_d_6_8) ++ s17_d_6_9) ++ s17_d_6_10) ++ s17_d_6_11) ++ s17_d_6_12) ++ s17_d_6_13) ++ s17_d_6_14) ++ s17_d_6_15) ++ s17_d_6_16) ++ s17_d_6_17) ++ s17_d_6_18) ++ s17_d_6_19) ++ s17_d_6_20) ++ s17_d_6_21)
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) s17_l_6_2) s17_l_6_3) s17_l_6_4) s17_l_6_5) s17_l_6_6) s17_l_6_7) s17_l_6_8) s17_l_6_9) s17_l_6_10) s17_l_6_11) s17_l_6_12) s17_l_6_13) s17_l_6_14) s17_l_6_15) s17_l_6_16) s17_l_6_17) s17_l_6_18) s17_l_6_19) s17_l_6_20) s17_l_6_21)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 1301 = s17_d_6.length := rfl
def s17_d_7_0 : List (List Nat) := [[w14,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w568,w42],[w3,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w335],[w5,w0,w20,w2,w7,w42],[w5,w189,w0,w1,w2,w7,w42],[w37,w5,w0,w1,w2,w7,w42],[w5,w0,w1,w2,w7,w42,w136],[w64,w5,w0,w1,w2,w7,w42],[w14,w0,w20,w2,w7,w42],[w15,w0,w1,w20,w2,w7,w42],[w15,w1,w20,w2,w7,w42],[w29,w1,w20,w2,w7,w42],[w189,w0,w1,w20,w2,w7,w42],[w37,w0,w1,w20,w2,w7,w42],[w0,w20,w2,w36,w7,w42],[w17,w0,w20,w2,w7,w42],[w0,w129,w20,w2,w7,w42],[w302,w0,w20,w2,w7,w42],[w0,w1,w344,w2,w7,w42],[w569,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 798 [1215761952561893599,1036942891547517939,17446679303982834675,18311370432539725411,12962314048113684067,16281657104614362614,7202400257826885855,9261057930536805278,292979743455608878,3350853921747428126,578218907921190431,2237727224492974878,1175408158154359614,1256472414460961566,16393912523869855518,640365343921943298,12906777648369361758,7712050287026954294,7710445196811306672,635912115734044720,4468476856720432656,12913704557974598507,16258823046893650742,9286540108111748609,16221410273168199904,1004849234076306930,1170672978957009393,3472293102726690864,2167270544917131760,3691544388299864891,3725378151532138497,4256942753223639283,2237751487266034609,135957787044441630,3691826769997868862,3545391995981871328,3480772544958685489,230213214765890335,9363196862650004419,16357323449442504720,72344768506430210,17511934048420837695,3573920007739305908,16374083559106687939,3499644360499149832,16364270279887568719,10245745631138931456,6786948691307540016,10030044356574491105,2166240986649303280,6853925238682547168,74313450666789040,626907109756275457,1779204190862097039,626143232641605007,8937121543437025566,17510526419644975280,16358021642326369252,877953450114216708,7940514250901094702,4338042842628633057,1580770052920636899,17565094336648974352,11030972490439462965,626153722552983089,6787028249419645185,11463753426723897483,18293648553732989696,1022844941931262163,16178302273452192704,2167096820356071442,13971011572957908707,16425686672058049267,1025713765544609852,10456849459271643417,16177176359133635353,16361823809326419440,2166319258718561026]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w0,w1,w122,w20,w2,w7,w42],[w0,w1,w122,w2,w7,w42],[w0,w1,w2,w7,w570,w42],[w120,w0,w1,w20,w2,w7,w42],[w120,w0,w1,w2,w7,w42],[w571,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w341],[w342,w0,w1,w2,w7,w42],[w0,w1,w20,w18,w2,w7,w42],[w310,w0,w1,w20,w2,w7,w42],[w0,w1,w20,w2,w7,w42,w136],[w64,w0,w1,w20,w2,w7,w42],[w0,w1,w20,w2,w7,w42],[w379,w0,w1,w2,w7,w42],[w0,w1,w22,w2,w7,w42],[w417,w0,w1,w2,w7,w42],[w14,w0,w1,w2,w7,w358,w42],[w0,w1,w2,w7,w358,w42],[w572,w0,w1,w2,w7,w42],[w14,w0,w1,w132,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 950 [10029762918459912928,626528711796982531,13851979608016237512,14105291697597128195,615639635290095891,39125618826167027,4323517970895274241,72339666018960320,14769752049110105915,1832748624815132896,1424438802515620785,6908540775820040508,4323987569151837120,135442450275687664,3678879105266344200,14857103261561905200,17153632135295517491,627060140985418209,1158516416832355358,18195390254567113664,14448541566671814712,9804633285371051059,16204498472898526927,72198365948957425,9800781928661531649,16786032919343794176,3954179748881054737,16145651929417236528,16167379382194659344,535647138445394882,270237701068700814,2167079204410355935,16172160115597643855,16221404076339228802,1014175339503542320,1193821142835403119,1225260642357805328,4504768127561993,1023376176522761161,4561927890385439519,4481097229561707534,17564104578632989756,11471724039956913940,9494647528088153649,1024766592112906047,4084774429252589969,17033393857421372,4088125928352972860,4340964004274606350,14168196043051877347,4085830548969784259,13334613207891042574,12795166415539188504,9295722580063164440,2168677918077157640,10876539652472308107,11452899161322557441,17959820187212519731,2168504873951224198,16362011882700017743,3498786957692560129,16145651508256632990,17510526544548921360,17356606916666786658,3882206443574726159,3459291928051385086,26989716239222558,1424201870643360707,115147330471125953,1009403352351703918,16221468934333861377,621283459431411205,270743812213700767,1025698126788494094,134859515853026243,252351140086168579,9240264658895504256,1157428952583636992,14366346233562283904,1215999645201500211,16072925825868886248,220127997062092801,16178602347683920910,16221468925744783121,270366194126495237,16145424320207839292,16213024849288627141,18072513]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w0,w1,w132,w2,w7,w42],[w0,w1,w2,w7,w42,w365],[w573,w0,w1,w2,w7,w42],[w14,w34,w0,w2,w7,w42],[w14,w15,w0,w1,w2,w7,w42],[w14,w15,w1,w2,w7,w42],[w14,w29,w1,w2,w7,w42],[w14,w189,w0,w1,w2,w7,w42],[w37,w14,w0,w1,w2,w7,w42],[w14,w0,w1,w18,w2,w7,w42],[w310,w14,w0,w1,w2,w7,w42],[w14,w0,w1,w2,w7,w42,w136],[w64,w14,w0,w1,w2,w7,w42],[w0,w1,w23,w7,w42],[w0,w24,w1,w7,w42],[w0,w1,w2,w7,w574,w42],[w0,w575,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w374],[w0,w1,w2,w7,w374],[w34,w189,w0,w1,w2,w7,w42],[w37,w34,w0,w1,w2,w7,w42],[w302,w34,w0,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1058 [17294732526375415552,270427212455587869,1220508461264826171,270219529583570960,12686657758326665276,17298853057118610675,2386330288601960733,16085936425359593275,3175481670430749969,10456797038865792367,3531121248052514832,72340172838023424,10649043004350857232,16226910575816466748,1239881337571188209,1011073525628287456,18303687578161385951,229417524433665030,16362138238495621934,16155289287378607637,134826521883837235,3738041571283689219,13915549721418203184,12745242884120117729,221644914315782918,63898375961117155,4326006767013084211,17775954080774751025,3573920841406861597,8011956720617128704,3882130989860859455,6786977278520727264,232812806307447265,17559541954357167918,12900758909053046982,16171051880422601526,1009659745509705392,32429764861223019,8277649169743550129,17302260904242970736,1288147169926189072,2440796792535858227,13971051098144783361,13399250969682740163,7712048446824499516,1022383089935381360,14083654993200771888,14428550388179038211,16389443703812829187,4340394940731332880,4380301569703033992,16216960048503690185,2120962403323711890,16081246032621473822,217018311271912225,1828213068053690681,1420359974497935104,17356893923343078223,1828199297753248285,12760670128632830270,16253805450569522675,1267187020315353584,2157367286605820384,3472328296225575058,2440847772545331248,2440672834712961819,217018311070834444,16293444022134048995,36081787790631391,72339653146738696,16393158722530108163,1000646855773859841,224600435897958670,233633623779871505,3675219872754731779,2159670707368112608,3472329266918538003,13308521934916432643,76578855379394579,3472276480951582992,229687090034716686,16213801090652570416,9430892890570300912,17307391504949648881,3472292977264579357,3474300471437635598,1815477879043087920,9375923588146198704,1155367371479578368,626154262921294303,135390061657796099,10306681859274214206,8949649925126097081,16149374115295834368,15140529104112973763,15857189264791482496,16180162430499336672,16074438390676906041,33079366125361]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w34,w0,w1,w2,w7,w42,w136],[w64,w34,w0,w1,w2,w7,w42],[w15,w0,w1,w25,w2,w7,w42],[w15,w0,w25,w2,w7,w42],[w0,w1,w25,w2,w7,w42],[w0,w25,w2,w7,w42],[w379,w15,w0,w1,w2,w7,w42],[w26,w15,w0,w2,w7,w42],[w26,w0,w2,w7,w42],[w29,w15,w0,w1,w2,w7,w42],[w29,w15,w0,w1,w7,w42],[w29,w0,w1,w2,w7,w42],[w41,w15,w0,w1,w2,w7,w42],[w41,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w55,w42],[w0,w1,w2,w7,w55,w42],[w58,w15,w0,w1,w2,w7,w42],[w58,w0,w1,w2,w7,w42],[w53,w15,w0,w1,w2,w7,w42],[w53,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w42,w142]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1148 [16136944034384942049,3683364921750855201,1157574706818314465,16073364860296093579,17298379188811120400,1779451315193689073,2530443803822734080,17524547388432191489,1955089543787647360,16229592204151062769,13033947221274598896,217020580927247283,2160143425690862350,135393990679846883,216227621262867470,1009666147509863182,1009666147559342851,72341550952169951,2159107549070177359,11487385354370146116,17420232604359335422,13835369499994072093,7712044929774387971,13894763674559442960,4746528208348786691,17542370599794442511,5899460361061601543,3521868648055562259,3521868648054534368,9286498426535555296,2167888385071386848,7286243862532452832,217228382272036336,72349316253503967,4121140356844245471,229715818479689201,8429978498564144,3315511414632806896,16098968018728518403,8070732221438103905,18317880576997122835,17537544075457191688,16097586863524667146,14636944441858717537,17422845720646786545,16099003203053662733,7052474040135891809,3589195040253419005,2178370987688489439,16364998155515846428,2158475324933664911,8205472819131309911,16095367130643897847,1007242671797697312,12613300384744800434,13200106446285504769,1167344906213521592,3674991383408767456,16154432620537445344,1346448244521442803,4242423932581044254,16145651263711772896,6789985772775268368,9358316660264972769,12913702667878951729,12808615532303605622,7729335821649472278,6875719768924437355,12947632786262990332,13216775956343468486,16102488654960772790,7770387759215966593,12712491996280452019,13136818655837298163,10511150939196308211,7760254873478887090,13165903436752317243,4291151013202097843,10176758824983258039,14101548551567602615,2158704022728988625,17343087415782399971,14264791973199208209,17690024955002388959,2159636409579163543,15617658733993447321,2157277233062393815,10511341185917902761,17950783592241049661,4494339669140053495,7731823830999621424,2157587188989157227,16643247170029477722,11664191883109183371,10037662117089455752,13520333478083273183,9452634640146567672,14920980472248959872,9190297964963291012,2159428534076998539,16724268602269945611,13190879941302623728,410354260944549558,12640314555594650475,1636697489176029975,7776026821293665100,13166474405059984491,13380721756490610822,13216776025062945222,16102527137867744950,613488453624822705,17724060612214763999,16778160076216603112,13166474415073795857,12988253142549837496,13972549543846938358,14347469953643058929,3674999396757347969,3727558824205087488,8943575747559601847,4746657796450148305,8511224273465253360,13165005958266609467,16108001437731994355,14538146865019537841,18279017964648781042,16121793711543857149,16104522484738292929,3521739003866775489,3251020389724392945,3806068367048766267,15004643415512298299,17563615634702678847,13245613359475658554,16119213958594633203,12934335919375498257,16117571612544146931,15123031602244074449,3331383840103183053,18239002015034167775,3187174275238977533,2158002344005066749,13963853493939682110,2158085259814625041,2157726225326150038,6781842449628228492,14317443156467618273,257633286890593777,13940859519912575761,17420788688481972596,8943574510609403421,7039772]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w0,w1,w2,w7,w42,w142],[w161,w15,w0,w1,w2,w7,w42],[w161,w0,w1,w2,w7,w42],[w15,w0,w1,w35,w7,w42],[w15,w189,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w90,w42],[w37,w15,w0,w1,w2,w7,w42],[w75,w15,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w42,w65],[w15,w1,w2,w7,w42,w65],[w70,w15,w0,w1,w2,w7,w42],[w70,w15,w1,w2,w7,w42],[w15,w0,w1,w36,w7,w42],[w33,w15,w0,w1,w7,w42],[w15,w0,w1,w2,w7,w301,w42],[w302,w15,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w42,w101],[w15,w0,w1,w18,w2,w7,w42],[w15,w0,w1,w18,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1159 [16076128693190246881,13960628816167639777,1373344006556680497,1382869050470568719,15778802525494088128,1238772717068229649,16275758493009382988,2054143708786167006,4137518390910771020,7714124337349587051,2047764669123326431,12751574782100708971,7753261178865476063,13106001703773782495,2047755439776025622,4548056278570824159,7753345955580999452,17300280958770077459,4569761722603265968,18010422154546322931,2167574894573563677,4543594025325080939,12750166571638636821,1267648173102854369,3738040556475965849,10046386305654267376,17361341508439105387,7718626465446690589,7726073265910124395,4281522819449349811,11664189679108059615,16275755967524334472,7740333175811544761,16073350926420062435,483862890010816514,30153204187265776,2158315474204503543,17908193384013361334,2167641952517021642,16146214982450139616,16568873883317317107,13258879906207695616,8139894257377045382,7712417518785358699,12817093566621510451,11542155210754035718,5899436127265319787,13164027697442876167,13627323826796433030,8100711228649643505,482376693097869419,3314089532610232176,73940442742710512,8205290660589080529,15123120618758975494,84987855088066063,15428756044273226463,17922276473217424880,654498687558470941,13763566568234106377,16099806332349845505,13866988840413950738,1359894870251024388,2157255014029848582,2021569096255074500,17599817317040689631,17428679989880011805,17307597289432191250,14105278159852146736,1806752217772928497,5484277395518439756,1030220066462076976,16225888971427615935,3545200175276946625,16216953644644511251,1156887099474646704,2159106621687404208,2157623472306482090,12784330687658713534,10336288979266109718,13970507662330605841,12759660027849030675,16075234659072568086,12745739029061770561,501794712415968758,7741157733660672479,1088480303063307457,2512855489738378779,1016002698029275025,16069691528980810828,16125452893944742690,5700996247869848241,229124333321256462,1432235038826749710,215613340613743072,2159198179940314627,125539909453608921,4251451047600578926,17573153695446285192,2162257245347279405,17428983347601817091,216351100300923437,12839185156859245331,946564522859832031,16154694450802459502,135454920089284659,3473084622032470976,17294670558909249215,2170402826532466567,3310263509137486303,1382024557119135986,4327402610146423264,2162572453063179264,3687867613629855679,5993715178428105472,16084340194407538432,17831737997471398481,9744442707732360103,14554822503325082079,7742582723372595569,248198455671397879,16389693061887897079,3978664426048265232,8205337541209247534,542604532008744816,16107000449003494903,17518001750296887233,3310276840454573971,6930467014036027299,1359859685976518135,879010282077347704,17522929882223162079,17540380600448267015,1281023504358163323,122875854620]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w310,w15,w0,w1,w2,w7,w42],[w19,w15,w0,w1,w7,w42],[w163,w15,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w42,w136],[w64,w15,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w35,w7,w42],[w37,w0,w1,w2,w35,w7,w42],[w0,w1,w2,w386,w7,w42],[w576,w0,w1,w2,w7,w42],[w577,w0,w1,w2,w7,w42],[w0,w1,w2,w35,w7,w42,w136],[w64,w0,w1,w2,w35,w7,w42],[w15,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w403,w42],[w0,w1,w2,w10,w7,w42],[w0,w1,w2,w7,w42,w87],[w0,w1,w2,w7,w87],[w9,w29,w0,w1,w7,w42],[w9,w189,w0,w1,w2,w7,w42],[w9,w0,w1,w2,w7,w90,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1023 [17777678666092218040,17777680540301224816,2023025250558542762,8206602086242116375,16275743100202026867,2177240224627104881,230883006686367287,16405470925425795843,10961181925971256082,11218338792878416351,16086357930981974495,1237912376631489282,16075872729349303801,3311626629060727330,16212986658707700068,1369157420333430448,1289036040012011283,10886011599092572019,4321609760778976687,1006995296652223351,8205308184052727793,17492290404562832881,16081260383866206749,3310927140862301153,3312545653005082484,13950209466799434884,17307387314569655492,18033221534725889931,1496255202854155309,17776748482687537807,5971760109293068083,3312628283721249712,3940657036913502997,16103956435422900992,16085619046467310930,12858303728140096337,9557165329049132531,5628923058633804207,14181239150837898737,14200657875962514452,14137607445656914932,14019439653801663476,5971499822344963860,12889430640836874246,521862307715221254,8142636966454178675,512855112226778609,1157566324556038430,18190095038524895968,72339550168450816,3473119956679459587,1228919816551858947,1016215785692127115,234125736963816331,13055363646950466334,576601696786977160,3473123243134554128,1288044991842496560,1896823686764036913,85621389830199310,217020518464749825,3321736880290017283,3978676296533020688,1208422621211885963,10024476969331099664,17382613867632463873,2112996366551721261,11088303292799668959,208029297529066417,16149398116913992159,6338934706032146096,77905573219211087,12712254434132897840,13514117839847686,1361120572611953411,3312501091757461987,13330910021428635893,3462758688333639160,1362530409406937134,17561192014591946984,15416774659376602992,17465767797407854651,7124575547075548717,3462758276025167351,13358484825236713710,16398647244974599667,1806442826183355895,5516928136941343631,1432990081393615617,10465855572916187359,2202549586809466361,8277526198261833624,5129023225340571121,1008493597594433785,8587791037702988643,16370025058260681481,18302960974432288263,14408904939532312834,4058782593627011,13327609217250164795,13127419730101924790,7740557559050891999,16102252008516038659,7716560014077331826,16171237887365285632,17908516503898131824,1716417013103797805,17001616896280392415,16122673365798122207,12759545471684178039,65798]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w37,w9,w0,w1,w2,w7,w42],[w9,w75,w0,w1,w2,w7,w42],[w9,w0,w1,w2,w7,w42,w65],[w70,w9,w0,w1,w2,w7,w42],[w9,w0,w1,w18,w7,w42],[w9,w0,w1,w2,w7,w42,w136],[w64,w9,w0,w1,w2,w7,w42],[w0,w1,w578,w2,w7,w42],[w383,w0,w1,w2,w7,w42],[w29,w0,w1,w2,w7,w154,w42],[w0,w1,w2,w7,w154,w42],[w579,w0,w1,w2,w7,w42],[w29,w0,w151,w1,w2,w7,w42],[w0,w151,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w412],[w580,w0,w1,w2,w7,w42],[w29,w189,w0,w1,w2,w7,w42],[w37,w29,w0,w1,w2,w7,w42],[w29,w1,w2,w7,w42,w65],[w70,w29,w1,w2,w7,w42],[w29,w0,w1,w18,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1006 [7748083438044230456,3940715673426815795,17811164140492207795,12791031117909504256,12684317985615713974,3311661812714210998,12930643522401775974,17295712631400437430,8966674226159233069,13033695842420194577,16232993899236538499,1157542782278266369,9430256317306757373,11004895354588045268,656984100964885215,9079542184379550028,3310305777563304671,3312259945562570856,16227331584101908616,7723676733346727601,12682535770853019185,7124530783536106518,2143456899367827120,16145406223481596702,3311240478706440561,17800319711531512744,10905517037768800251,1025838712512966707,17949515790903914032,1266859082130647085,17739108909194973465,14499401162340745625,482003431063105010,17947300274972590865,1817546813995948333,3311052878928285903,11974501017542588745,4148659916619821881,17372515576606547726,13297178689680480524,1822860057371449619,9430424445572538257,3526283431450304927,220116731176170976,76007100078284558,16095304185728205070,9151569460848363922,5481409238711475716,16167381391346028512,9190449033241894388,16146777387982455044,17428963612050001521,14411659579563751197,17418003542916497423,9259542104068114733,10583318455820451843,8940505643469450893,9286853512675627743,18050337151372156686,15997082749089874103,9849619079691283969,10019962103183110880,76007962687050208,14102865969323128606,8205306680838762511,10016070478745013518,12914949355638685952,454735141559562483,3311184364629070094,265777265042460954,17922271129720520961,1245858793606822445,72340173324630923,72076286020816897,13792342595141889,3310675217354588209,3310448180955570522,16145714923727741290,11736114581708522701,6780584238876987399,12718283330568773488,1154948397928612099,16070831417553248286,32430303563773522,7732119678439256433,16174447168571617408,16193024444082675729,10057030617313697815,1167523129130425881,2166252174494064414,1504252935000691168,1225279029866726593,72075255212936720,8576828290421586288,12390377908131598175,11736164544176584823,16102346720198204562,3490350304849234850,3681442079259701262,55]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w310,w29,w0,w1,w2,w7,w42],[w163,w29,w0,w1,w2,w7,w42],[w29,w0,w1,w2,w7,w42,w136],[w64,w29,w0,w1,w2,w7,w42],[w37,w189,w0,w1,w2,w7,w42],[w37,w189,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42],[w415,w189,w0,w1,w2,w7,w42],[w189,w0,w1,w416,w2,w7,w42],[w0,w1,w416,w2,w7,w42],[w417,w189,w0,w1,w2,w7,w42],[w418,w189,w0,w1,w2,w7,w42],[w41,w189,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w420,w7,w42],[w422,w189,w0,w1,w2,w7,w42],[w197,w189,w0,w1,w2,w7,w42],[w197,w0,w1,w2,w7,w42],[w75,w189,w0,w1,w2,w7,w42],[w75,w189,w0,w1,w2,w42],[w75,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w152],[w0,w1,w2,w7,w42,w152],[w231,w189,w0,w1,w2,w7,w42],[w231,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w90,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1192 [8574986148998770696,3976682637857616096,16750918079284887822,3717471300397009776,4753683619974711,8133519619077011735,1577270970130891665,1014614895239552787,1216837460090528479,16216953403616144881,7651036193464259780,12754484969850847457,72305615008574968,12817678920530199299,13808844730145898520,220677481548668691,1496850438580025136,1919341657852033816,4287487251959614254,14952247663347741407,12684036238470753777,1637253138361317048,9256787756635097963,9839076057466599432,10046276685491241980,17921714459432630123,12884649775289031469,16729811960416299123,10359378845600243569,1045741661109291011,15890970037261927299,482413252531750543,15861044672484376683,16717644425782083696,13164268106653596689,8554424263765601782,16069097120139579616,1154948364960992434,12712319273204280108,626528986434923272,13105507969862833075,10017043993620848136,16069002967827615872,3390650928279195058,10376590414131170830,16946464870336160030,1157643854173728992,8556754487987069035,2163612247133259627,9225495801292566536,12809045533598986635,12696610021580740792,1155370339261406982,15027257442602924939,7740340542977389496,271024147523617503,4281646389481388907,12747070869178274271,13165643350712497843,14317724640531033974,12932428787981989553,5696617257485131638,576714436572056438,13216775216506501303,1111099481938495608,4251516160609531575,14317301853563828075,13168456502563581426,17828400086329506102,13360821558594735149,8552344726684480438,16075801731596499712,8554789300060912066,8698575334341834159,12747310612283438987,3311127037836556408,8579175833020690604,17420332924791109808,10047843906910403629,10893635149151303863,10194099566206749559,2079587674212587405,13817852286520443615,13963160440585293176,3316901723048376497,4259851128261341325,6410907062989699979,18158546767590420960,8554423862619528707,269655093618278881,1009103252317175566,16229715472869277185,10020839416000985269,13817442854842960684,1781370332820402886,1040484361884929643,7740298530412218251,12801250978937303521,1250643867717525272,143142209722454524,7867209506591086731,10016342858837725889,1079758663963557907,4087248517798023903,14465492952065171339,110549059564809714,7714123908642515985,8553373660257378155,8028629007258752875,1015398398560376500,12825150796142161003,16099026419357259443,12914917461140032466,2076968064984232950,7718641732981566478,8028753950111635121,1419055824836169236,13916073229053833531,1260938881728175999,9046441867884968748,135422646455828619,3317041926381743902,517401552641458433,9575460986685743839,1060368]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w189,w0,w1,w2,w90,w42],[w189,w1,w2,w7,w90,w42],[w189,w0,w1,w2,w7,w42,w65],[w70,w189,w0,w1,w2,w7,w42],[w189,w0,w16,w1,w2,w7,w42],[w189,w0,w1,w2,w36,w7,w42],[w17,w189,w0,w1,w2,w7,w42],[w33,w189,w0,w1,w2,w7,w42],[w189,w0,w129,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w301,w42],[w264,w189,w0,w1,w2,w7,w42],[w302,w189,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w101],[w452,w189,w0,w1,w2,w7,w42],[w189,w0,w1,w18,w2,w7,w42],[w189,w0,w1,w2,w7,w115,w42],[w310,w189,w0,w1,w2,w7,w42],[w19,w189,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w206],[w163,w189,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42,w136],[w64,w189,w0,w1,w2,w7,w42],[w37,w0,w1,w2,w90,w42],[w75,w1,w2,w7,w90,w42],[w1,w2,w7,w90,w42,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1181 [16347793330512519296,3311799520838475525,266240272723075271,17874233539071031472,3312592750145732141,265777377292794685,3310963767083141128,16117870631797688478,12686659426399558626,39293762200984584,18284767404319224289,1576277499092934701,3310300760715948151,14317226339801280990,12784329576076025375,1634807633265388310,12754324674860548572,12754593396632510230,8589327073171996934,8302157218455320249,482002908220354816,1421034117502366640,16153550357387993823,16070735537649158355,4272635802161122,15195268300121440737,8776248931365128,12928480000846278136,7726831928194496691,428650121596826335,9489092622331898683,10317174943875011512,10392961878962813755,16073356773283804080,4268009127907931858,4296203094250160240,526361965048852960,8302155045949946632,13296629440751722752,10030608060440425270,15218704621881732592,16085457852355579912,13308342704916577010,1154957308241938440,15254732902819248940,12684585385114763544,4469822759483137800,74374266948190267,9860696833792679425,10228483784634273799,10030425872488004632,4291095366133657856,255330793926918152,1013014006031674142,265836129143403231,17524547424987676929,2164012614370253869,16083348171485802760,18243502901757480642,17333015829085619889,17500810054415155261,8143597819082572489,145204819998641408,16228355124961865856,12785966732725685040,3459630585411091219,265995918880092987,4004694095981425585,505307726552823659,8338410509454861175,8553465850482104108,17800328547232039647,12947954747947307069,9766180529635031171,10054489247996680504,9875881579156356600,9730031051537615646,9331526563556506382,4251546138853785079,10630773996921129080,1047501117987174199,10032672739590834391,13166008988866720895,14042060064496541443,4263808753585882038,10020008565409396865,4263945347188055949,16105684667204644345,14533924720660416994,18162473877282951479,3714273689978974716,16077010501574013803,12712261733065816802,4288465752504154883,16102505513927511672,33407590178979010,1402745337105813819,15195141229520303921,17830168614072293239,1237513631898013757,1353526170781035659,8106544234924967982,12950165660223679624,12745468509617897414,16099026224346497974,1674087214512061138,16111974266772856449,13390010023188238802,4290676007365252019,9236464886028468539,2296867558593663280,72111335015456272,576989883716338174,13312363279960375777,4463086188441452024,16146270938056548385,16069196679741509060,1432228648137393427,0]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w70,w1,w2,w7,w90,w42],[w0,w16,w1,w2,w7,w90,w42],[w17,w0,w1,w2,w7,w90,w42],[w0,w129,w1,w2,w7,w90,w42],[w581,w0,w1,w2,w7,w42],[w0,w1,w18,w2,w7,w90,w42],[w19,w0,w1,w2,w7,w90,w42],[w0,w1,w50,w2,w7,w90,w42],[w0,w1,w50,w2,w7,w42],[w0,w1,w50,w7,w90,w42],[w0,w1,w50,w7,w42],[w427,w0,w1,w2,w7,w90,w42],[w427,w0,w1,w7,w90,w42],[w427,w0,w1,w7,w42],[w0,w1,w2,w7,w90,w42,w206],[w163,w0,w1,w2,w7,w90,w42],[w64,w0,w1,w2,w7,w90,w42],[w0,w1,w2,w7,w42,w582],[w214,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42],[w37,w0,w1,w170,w2,w7,w42],[w37,w0,w170,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1041 [16162888904205012993,72078347589390352,8290554278337134064,1431889680153383903,72344437125943305,1292779920847551278,16253653646270599048,726169186866810881,17329075115224674352,1222876630020370749,15114429927534756611,265958797956341527,652460229174743342,3462727012124262448,1360234284854574128,2233805171351166728,2163979750321938177,17298880399648239624,1156880309157888573,3521956610595372256,16177088054033387744,16070725139008360466,1047082472415625507,1294243795444824123,17520092243537575408,15603064197472076349,16075075362863964039,9762975516607772451,2584935929285718639,17296032741539741065,1955652437754611729,17858746004562256863,17887040557989506605,9788917074274222397,9476562979923721486,644645834681736974,17308423181596231790,16226607027514774333,1311637141207391873,3963228342810904606,65071258515404544,1431881983570544647,4845296178230736648,4465037784064667935,1292548571572011169,9015788029156003968,8304065293554139411,15149537202459309841,1816040782119771153,10234568698698266638,137621520517115393,2166372287421494239,3310398561716330512,4463085373709218023,17348778292999483681,17362289150444688189,9810792790060171837,1458586028634612703,15125477891891918865,1360230986555227911,16150820791781328352,137480739226131987,9502628317195547615,1161383896116369632,7939849647797833952,3463286256701403616,1239683933066506288,1238824219091591903,3544676177154261008,9530706529559346449,217654782526888061,4785176894833457,8521900697308754145,15643534849391934961,3548260232321691927,4121883374087508753,1419444708422267185,16073348238334087903,15857583572448172067,1446745363100831169,16076218856518842494,9302242470984225347,2198143510973088481,667622396372386273,72198435110060846,17379705435469242385,1014647889490703165,72340172843122968,1153204083406995472,16281143740559777536,4259846055878779267,454708991716554419,16145963679828611342,72073540721641137,72347880949221121,9312178594532014215,622690751647613056,16075616510468393347,5031940199423043,504685767247859463,3961056678757040252,17359284090783915912,16446574647444558909,23607717651235807,108614740866001694,1082836794653889503,16073883636071925761,6577812307]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w0,w1,w170,w2,w7,w42],[w0,w170,w2,w7,w42],[w37,w0,w98,w1,w2,w7,w42],[w37,w0,w98,w2,w7,w42],[w0,w98,w2,w7,w42],[w37,w0,w1,w2,w450,w7,w42],[w37,w0,w1,w121,w2,w7,w42],[w0,w1,w121,w2,w7,w42],[w0,w1,w2,w7,w90,w42],[w37,w0,w1,w2,w7,w42,w73],[w37,w0,w1,w2,w7,w73],[w0,w1,w2,w7,w42,w73],[w0,w1,w2,w7,w73],[w583,w0,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w449],[w37,w75,w0,w1,w2,w7,w42],[w37,w75,w0,w1,w2,w42],[w37,w75,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w65],[w37,w1,w2,w7,w42,w65],[w70,w37,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1109 [4463314143571668960,16145651027213869125,16177176362039173264,423787554128584720,577427261813350174,577678869604663553,1842421420976439553,4039170004981374849,8949646455211946115,9837337093534089472,10046130748568976881,4465974199882124139,17366030211174860981,2199863816915567933,9841224968687574908,10178034268949820127,16090955009524728590,10596391477112078163,8554788396645573599,10046266759237764971,14378663467256341471,8959416643019634631,16752396411005907167,7367317801383452209,17898395043039359199,17911675468229350157,9455458704524088893,4463604848818336542,64943309468196774,13868771546974683243,9764217140210231303,17854676045365788152,16090947015046391101,7196502103865294179,17904208437813380799,1729918851878422333,8970202305545728991,2159203161901330679,4465468011995690859,16101621970298074919,4017324383389468019,8349542302335092487,8135784048015307207,8349423120213347971,8943734420485169017,628038808874283463,137364178117462142,2167079341991594623,17870301875935252608,6043692042246260764,4465501815637884407,9286945880376086998,7766244242627147793,15914602573742727132,4466937816570650475,16100505040808120311,1290418147137712259,4890661271338172032,16106347751565180412,16072937381192171619,7749405561676795491,1746819310727687051,9502432242257409720,2199745581069334706,6358503296855830799,9764894117180961256,589392727803814174,9817268690226322673,14758314592234388977,17417739666974437407,15581876213260601405,1438968241034116593,4465460403127794896,16130813311562137881,6430564758908048275,3932732809017086925,16249402237687205313,18271001377428528128,16113930019333407261,3312576604998072402,16111977279736743995,18128079063921588355,16134495299348449597,17412005819426836371,16089740735370177085,17844351795971261859,15900589576790444605,581966835557678584,9443629747333211103,10366310036491460483,3321431210930675222,1290331974259511063,9333987889182218204,17965949114005143025,17743602988563830333,1635335980762824929,15861045771997053291,2198567514442625393,2174658634214112705,17941644254015667720,16251588837803829053,16145422807952281089,6410874242131299313,11808306774955528416,7939266606976212509,8680730329283057904,1233951173950824209,616480774985582622,16177227283940239368,6410904022396124658,12770869270066098440,2197774281218210563,1765716391195524593,11004374024077959307,9502340887266934265,125852367593348632,16073368925211165407,555032402155407027,39277959975995328,6043550684690296856,14284842146844786170,1216050230742736779,5484752727294475713,17342022958930190219,74503780815649597,4465522155443924481,4463624949154562539,16081296470464257804,1496285639549391811,10032680695996080011,14347932406978051521,9286828638655757855,16075318498216116449,10970189734979991651,1157707749345293793,17216479]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w70,w37,w1,w2,w7,w42],[w37,w0,w16,w1,w2,w7,w42],[w37,w0,w1,w2,w36,w7,w42],[w37,w17,w0,w1,w2,w7,w42],[w37,w33,w0,w1,w2,w7,w42],[w37,w0,w129,w1,w2,w7,w42],[w37,w302,w0,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w101],[w452,w37,w0,w1,w2,w7,w42],[w37,w0,w1,w18,w2,w7,w42],[w37,w19,w0,w1,w2,w7,w42],[w37,w0,w1,w2,w7,w42,w206],[w163,w37,w0,w1,w2,w7,w42],[w64,w37,w0,w1,w2,w7,w42],[w0,w1,w459,w2,w7,w42],[w75,w0,w1,w2,w245,w7,w42],[w75,w246,w0,w1,w2,w7,w42],[w246,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w247],[w457,w0,w1,w2,w7,w42],[w75,w0,w16,w1,w2,w7,w42],[w17,w75,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1172 [1674798580361969943,7799655211051972375,1320644409324944881,16647264953681269727,15509831705179930096,4463485311186492439,11258419494584709516,12411348221630602257,3713061611189140929,3965708704518998391,16116199397880443763,4251521676607978387,1119267686115357663,3238218980334493457,9261585802973397984,61992599304401888,135610731675008497,8948097211011616606,18175963788350618640,13911394399089100800,4265890194668731895,4018116592734892859,16120702971721811907,17328858580389002643,536724262350757181,4412955618478426048,13934097766801527775,14114205631958221751,14254982969511313527,16172672760848780807,4463472952447807603,1187833229185507817,4289412568055218192,9455312175935008992,4466589926409927731,10055138321894574329,9839307441456513032,8965890538468788167,1764422031374321665,9441864826910273665,11808183205112307507,74317123800800784,8003038237698326529,3681396983989222917,16077696596619850719,15266989466026122627,16074438159178653448,9024639518651582915,13837218861669024000,4463292896825827095,13970509160853799133,13942043895597752631,8935424103037278231,17370648747154046001,8943603518059702333,6043716589109383548,3524262687632734341,11808166909644927800,9766186664030214277,9001919361375384543,17403895261217766903,4465257942816853565,1045741702095288418,16075948454072562563,13837247184973104803,13769687570153240711,16950978188718671810,18202192831663752159,3585771032821448179,4466938078036890051,3709982891487058985,17574135483057697592,9065117901787339565,17357279166793760880,10914615428836249149,535936638408449911,8968324782184536000,16245388974943728503,1259063355996363888,17834170823468233695,17814865837037497661,35030113490022470,9489339576591304572,10826077051242667800,16130909672264562840,15891937651462801299,15905937597487432671,16419843389184284801,1009666174050446854,75999403404296735,18433512129972739728,12961199203186954471,4289743590264626688,8205837170024186337,2167278721560481808,1241650993913787104,3980933595789385783,15122866821063995616,16102589540074616053,504526334135965923,8354194694917390599,15700638398342525936,16244977652138507647,1288061258464902640,4551144664731664,1157442700983734273,76562361913184272,1355271088530911936,10249613532102278641,2288252889304265697,2162622831989329409,284816595450191923,16157576231537086400,10655620157155095486,1184570065810562569,9816455221846794256,17310462593915281723,4463132505687674685,4256948948542962527,1011390176933395953,3314931916087296771,1115380792123]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w75,w0,w129,w1,w2,w7,w42],[w264,w75,w0,w1,w2,w7,w42],[w75,w0,w1,w18,w2,w7,w42],[w75,w0,w1,w2,w7,w115,w42],[w310,w75,w0,w1,w2,w7,w42],[w19,w75,w0,w1,w2,w7,w42],[w75,w0,w1,w2,w7,w42,w206],[w163,w75,w0,w1,w2,w7,w42],[w75,w0,w1,w2,w7,w42,w136],[w64,w75,w0,w1,w2,w7,w42],[w70,w0,w1,w2,w7,w65],[w0,w16,w1,w2,w7,w42,w65],[w17,w0,w1,w2,w7,w42,w65],[w0,w129,w1,w2,w7,w42,w65],[w264,w0,w1,w2,w7,w42,w65],[w261,w0,w1,w2,w7,w42],[w0,w1,w18,w2,w7,w42,w65],[w0,w1,w2,w7,w115,w42,w65],[w310,w0,w1,w2,w7,w42,w65],[w19,w0,w1,w2,w7,w42,w65],[w163,w0,w1,w2,w7,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1144 [1009705580173177824,522139393453384671,9168752365985075259,522202040601445344,1675122526444854800,18266742890894848129,16253277687664112632,72347896229613057,9302249961787426830,3473184638937807672,8336412754802865072,4292971423480800223,12627516910202717104,13292502405619985904,12735966388128070403,15076692640684082099,15220112411358115983,4465759101351856319,12718318242233945054,16077432515605628931,16108111288038071539,4288464820925138691,4148809322412765576,8758355850298880823,12683139103021330664,4251463141477905331,351279937504731195,3176079767291036592,3725518383743533371,13899158362873740046,16105927597092737970,16229614678479441315,18320063712600375604,2022134044188250337,1158748774736135391,13275219856418934800,4463481853984100739,12745468493450707342,1663819882318510211,10872249349823520590,16284034257720851953,14035469341986718080,12682560831185143938,16145686275485813779,15253973490271720368,1827924960862925759,1098298734298325983,17572832544059343073,6048666356383486908,3315494858260280033,71502013700898959,17296564768364001463,3526565425365166909,10417916860638009529,361659093153089792,1080929195379470384,1011463071372402705,351026886909860025,351009457901346329,2162022163282956298,3461313186120015369,1369939468872620304,4467870928369091807,13775647240221455,3526471469213987807,4468418682934202265,1155366878678287119,3527179438728343776,3462991994346746097,1246916808067117360,626809666422114304,5616423111194810763,16071293045734236465,17501006341151454228,5858604635507428144,5616042555819471631,5616054203836465249,10439410869418328177,1216114071143743712,5616076561319989472,16254020051539255377,11623210611257724402,15081987893716143600,3312418275390991856,10942407885117660248,1084827508304449175,17514217634243104243,15066679903012492080,2471903423501421948,17295793178715301087,13362828763937591885,2656985576437684408,2657032770410198841,10441799796266861499,16828712696685536479,10038128542267672833,10059224320598418655,2656858321533319307,40536735871449374,39129690636260243,1845025260924078987,9302388097274596747,16108121326485026955,17359539764523548980,16684598069279558448,10031965477062703280,16109622816844331022,12474566387321140020,10633862495377160593,8308567594517922560,4465768811854041823,16807519543851474689,3809779858761398576,3809926071824109048,4572284880066151354,1806360392572016917,14073178708996126478,2167138464459478007,16075486917037210615,10482569173029319443,8723913250056515825,16084908560292477305,19385566605737524]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w0,w1,w104,w2,w7,w42,w65],[w0,w1,w104,w2,w7,w42],[w0,w1,w104,w7,w42,w65],[w0,w1,w104,w7,w42],[w116,w0,w1,w2,w7,w42,w65],[w116,w0,w1,w7,w42,w65],[w116,w0,w1,w7,w42],[w64,w0,w1,w2,w7,w65],[w0,w1,w2,w181,w7,w42,w65],[w0,w1,w2,w181,w7,w42],[w171,w0,w1,w2,w7,w42,w65],[w171,w0,w1,w2,w7,w42],[w0,w1,w473,w2,w7,w42],[w161,w70,w0,w1,w2,w7,w42],[w584,w70,w0,w1,w2,w7,w42],[w0,w1,w585,w2,w7,w42],[w231,w70,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w586,w42],[w583,w70,w0,w1,w2,w7,w42],[w0,w1,w2,w458,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 955 [17573129430182969792,16074558692708584509,17922270588560081476,3499670681906394189,16249917611129185503,16071444922809315697,28233213488862276,247701771426153695,504517704892304496,17889668811838259463,16401274074272845,49625327748533751,17806671080527430415,4962834346611257933,1497249084565900796,16104068385312399217,14361012849224946228,16162343745835765268,5618486898228739573,16108122373617541348,5616007791549222996,16069165962135416900,3314935563289494356,17351856924868341836,17317833635580115773,17331344465681409357,17298344178835583053,16119876178803660109,93533329446149204,5618675477360937262,342433968189182421,1165374521238171129,10511850928318839264,16160127058547265009,16069113185786191635,10511596341205930084,1325429454835415435,16095307342094921742,17429218621398057923,16081796150671259213,3459014115895346532,16009718195569963310,1166485149044129264,15087918527654334480,8524735091378830588,16073854590498923743,15809005861688105572,14775779746537426428,4465200144989033423,5473301671630507912,17405192299204849137,14177635933440655677,5616481651302354420,5616288142032679169,11767334873686400913,6115625670911804639,1737937417487666686,4471250758168082571,18149524127833185419,16137327589843345997,17676048009598535236,14922872945222503920,16595185781526530835,17321176163008689120,13028843420946303021,4463071285270011784,12686657767249775441,12683045847658674947,1184813886001466867,17920820390409777168,1421088764381038413,4322482647734549756,10024946524023218684,10022565191264112064,4463501606577823641,1014119139682410888,310169472843418398,5615993497896568031,5616423116886372358,14419972403069225974,4071257863635862415,1010060719770766979,16147683430155192337,36196120093863409,9228139592019873800,2197774281344160991,14844387939082685889,16165475080808300041,8421465234489278485,10376590414131498502,72366656419389726,8679808058667622167,8566337002049991903,8149074344789766369,16212981479653864929,17400630088457052016,8133907144525472219,143569890719962897,16249235175812107792,10923218125285969392,16649809867187517409,8175125470207111441,16244790881442427361,63346030281818207,3666448301414056417,9205764324635804385,9112153235971448769,1674804165602644254,16217147184047331095,13697350680280306881,2266681788091862544,1419061451050316721,6463974145086]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w70,w0,w16,w1,w2,w7,w42],[w70,w17,w0,w1,w2,w7,w42],[w70,w0,w129,w1,w2,w7,w42],[w70,w264,w0,w1,w2,w7,w42],[w70,w0,w1,w2,w7,w101],[w70,w0,w1,w18,w2,w7,w42],[w70,w0,w1,w2,w7,w115,w42],[w70,w310,w0,w1,w2,w7,w42],[w70,w19,w0,w1,w2,w7,w42],[w0,w1,w30,w2,w7,w42],[w11,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w587,w42],[w12,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w428],[w0,w16,w1,w2,w7,w42,w136],[w64,w0,w16,w1,w2,w7,w42],[w31,w0,w1,w2,w7,w42],[w32,w0,w1,w2,w7,w42],[w0,w2,w36,w7,w301,w42],[w0,w2,w36,w7,w42,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1004 [1153451018744443105,1657607237748069143,8185176874411884913,1216096152276454897,10398270051052544307,76826429691080976,104854785068433680,1807778396256919440,8952576725000619231,16073541619487805441,12750219629458102404,1177495521541588191,1153345070307151665,17370568815646019088,12749972126427976112,9574401084320356721,9574388972496363035,17429268224220917788,12749972286845804464,1085368610111861041,5616464759449294619,1671080728830534120,17294104804205728000,17866062631292047280,89511112720904929,703651561716264451,16197281753168404398,6775957344866553332,8581348778281767799,13296723105282102495,186019187209514355,16672675428466614135,258076798294099857,1043392025471286031,17803141958697015065,10608573703345625421,16111355322915939039,16828572002919061140,5618653061912399344,648775131993239673,10481862700929251225,1771286256045033241,17908409124254873368,1184454361950394445,1715054583082844279,1130677415714021239,10727308729051074043,3578477112670106489,13295674156098599313,16102903082840509939,17408971608290270100,17803819600722131224,8751032013352971325,218140922926961887,906594676282098558,2175239779678816270,16365521608660366817,10456677597880818033,216422431433234809,3459609145178615923,10453753165782192176,9263505169826833177,16357323491099185166,10486929155303072524,3462775072132993038,16362396691622530608,16365680484582224821,3310481291394060399,5616297774271033838,3465959789398298920,3544635346277961265,3539320362885132307,1271386248478523678,17357859129333009913,9421840003588264208,4051138715934364056,10624959298189988073,3726447713698321329,16399629348463394451,4292969567742817200,9489384484375490961,1495644889520116120,7130851983981384089,18315560105269015520,4314466997562802400,14845519266649741024,5616235579452809267,16157191501251665994,575904266782957590,17294351700534092547,4026334949939370573,3472468689610087952,11880317709024616734,343927326834839031,16081793081630908718,68260]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w0,w1,w2,w43,w7,w42],[w0,w1,w2,w43,w42],[w431,w0,w1,w2,w7,w42],[w431,w0,w1,w2,w42],[w588,w0,w1,w2,w7,w42],[w0,w1,w2,w36,w7,w42,w136],[w64,w0,w1,w2,w36,w7,w42],[w0,w240,w1,w2,w7,w42],[w240,w1,w2,w7,w42],[w13,w0,w1,w2,w7,w42],[w13,w1,w2,w7,w42],[w0,w1,w2,w7,w481,w42],[w0,w1,w2,w254,w7,w42],[w0,w1,w2,w7,w42,w94],[w0,w1,w2,w7,w94],[w17,w0,w2,w7,w301,w42],[w17,w0,w2,w7,w42,w101],[w17,w0,w1,w2,w7,w42,w136],[w64,w17,w0,w1,w2,w7,w42],[w589,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1038 [3477392384789724928,13424650015282772739,8776248931951839,72340152386503647,5619829187716252419,6507120933101167466,3472691262838014435,5616763963507421662,16081261490692111338,6845490242572759220,16069741024904425474,216455372521538228,16069128470342337283,16073684696978102436,17878736922651522484,1216110652070001485,224618236299501441,72207128410847235,72113669986779905,16072925824844948225,16524418528385460,224618730961703651,3531104695282106627,1013837810888609299,1017713318729813523,72340172843122968,1153204083406995472,10448647871318319872,17433716735830258401,814574019326580995,1210146629942872081,16274687376185395216,17356888425799306737,18036337320864067968,13033169608817774593,17501438822264467743,4256342662168121728,4474806576805426399,220117408946173151,131694065446215438,220117340225667342,76007099947343630,3593975933569990926,1165392097244475440,3463285912600850448,14186123656695066910,424198231367541524,9765427830407952158,14186076576821986527,3463611495942475256,3467261749377610736,12771628478595805198,17334741160352890359,3459767578970386509,3679971963989852928,17523994668181020433,18285986455605273554,17353741141461167181,3264539104753818957,15339030008430843103,10773981999087386756,9863739578960251619,17523934774397141294,76366777469428712,1221513693230919951,7515936052965781775,16357886923881074233,16396847528214875632,4295675324606898951,2168829758163047647,1428730800758526739,10482213832608313745,1374443652616093966,76052331060335379,1014175107555459379,5618730152718573104,4078806469332341197,15267151325909147534,15339222182814236148,5620444916643521438,17501847983748036878,3473138305199209805,5615998691082961840,3680338113743356190,218733549418778161,1789300341454418691,217179061832715825,1193741783768101599,3336586820632216799,10462706578655220195,5618531944714526478,17947905402487386446,9840674779208592461,3801488598813479212,6795354358817524025,1801737848208953593,1221488164679514513,4292178088826583299,16110422485665821497,4099646752900225748,10642256166605490441,5616286237801964767,11042067605117440332,11300903213533268241,1268256211115527193,4258597533868702617,3459609395325362201,2175502365654782176,1505]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w590,w0,w1,w2,w7,w42],[w591,w0,w1,w2,w7,w42],[w33,w0,w1,w2,w7,w42,w136],[w64,w33,w0,w1,w2,w7,w42],[w0,w1,w434,w2,w7,w42],[w256,w0,w1,w2,w7,w42],[w302,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w249],[w0,w129,w2,w7,w301,w42],[w0,w129,w2,w7,w42,w101],[w0,w129,w1,w2,w7,w42,w136],[w64,w0,w129,w1,w2,w7,w42],[w592,w0,w1,w2,w7,w42],[w505,w0,w1,w2,w7,w42],[w302,w0,w2,w7,w301,w42],[w0,w1,w18,w2,w7,w301,w42],[w0,w1,w389,w2,w7,w42],[w64,w0,w1,w2,w7,w301,w42],[w0,w1,w2,w7,w42,w593],[w510,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 890 [75999403403393760,16167379381344469758,49062342901686330,14848899508053671425,252484161693816857,10439626514511347969,2009976598747873537,12905081225372557086,3967672439961293587,1736522605224989043,1278545041192182075,1576452481462843360,16352816747506585568,16357092401151508704,16361031603186785809,1234543758339939849,10974700401134986463,216703850406490129,1725968303567069043,3472460365425561072,1382919752356212784,4314483510890876401,75999403403391200,11390134526534683390,4544533611800171283,1102804397610365208,3544667267878866177,1382626187600400689,9507483853408771632,14429300186752691244,217020513683308930,85372611265955848,4561574895758336769,16362475953443771185,3481086736611772432,564039581258756144,8002347352701567985,3534767032623820807,3548332720445787697,17492764075887702302,9796700314936635213,10055164561378689841,17436128822188583953,14033647645327802593,9452073480032387122,16068908907252253059,5844676107286772,3724652048927109345,17382636795525804979,1503939747929783885,12745610229848769216,1495541676378026691,1025535720732995976,442161583159253007,1216025642249618190,1839859950698893536,16190244882369732702,75999403617345584,5615990817843710142,4469226250396098607,4036630455104253443,16149363112646139960,2512740263437512721,3462758559395645241,9453505403528165422,7074582298034214371,229861899230025472,5618522229181581319,3459014103765410666,1251492584867508995,1239355771038308249,1815954504231686552,16249433726374581169,1015612396880335251,2200255258482638344,9230160504021385697,1288062555550449920,3522180006913382670,4521260802695185,357155532715331585,4474757856842748161,3608]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w0,w594,w1,w2,w7,w42],[w514,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w301,w42],[w0,w1,w2,w7,w42,w262],[w0,w1,w2,w7,w262],[w264,w302,w0,w2,w7,w42],[w64,w264,w0,w1,w2,w7,w42],[w0,w436,w1,w2,w7,w42],[w6,w0,w1,w2,w7,w42],[w0,w517,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w518],[w565,w0,w1,w2,w7,w42],[w302,w0,w2,w7,w42,w101],[w452,w302,w0,w2,w7,w42],[w302,w0,w1,w18,w2,w7,w42],[w310,w302,w0,w1,w2,w7,w42],[w302,w0,w1,w2,w7,w42,w136],[w64,w302,w0,w1,w2,w7,w42],[w595,w0,w1,w2,w7,w42],[w114,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 864 [3521880744108505056,1009103219266142432,16221462144829570561,616931018789629493,9574508723977261342,8287468714484498717,3472328295688703616,16105174844134395920,16154658363091721716,216701865716358712,1377556132737909217,17392040946865200915,16095005148357669197,9574596741274926836,16074212596427862045,3463517784511811589,17396896485041123347,1015580432899344476,10228483505638395088,3485207793694096888,6771411974064702943,4039832187044488032,3593929629455375859,6768916696130445358,208013524833743712,3463286257540411649,16640114219495710,9291827300091299295,9491581740533213201,1179376682320531337,4287700317385310600,13691373979082391832,423213026520265439,220116944544620025,16122324875691821070,15273360406057032453,3521868650760762336,18221582646882894048,1835633425988512557,3738153720499533662,2162625091621384240,1267650120001839155,72342574563602435,1014208293993733619,72340172839977369,72340168811483393,4785147619574017,423125167415103977,3675216576503094813,37137164967842272,3738091121734778369,18303972351754121952,16221404633895614722,1157434166647741937,222330130680373278,72340035400118753,6770983995690778881,3472290912832879024,3668479022429321566,10390767443833122875,1216960992646270512,1575978952470770073,10047962949269782577,4121782338661005433,9430961556958547512,1015577178123671615,16249290386310696976,5369684407878017,3716335767904980993,1014349579931451673,1262381512341128671,16113317719605970399,1149226106206687010,215610991819229198,269659494157889025,16072792976389431054,3449776969160196885,17644822063937150992,2168918163693985285,6216497782658527]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w0,w1,w18,w2,w7,w42,w101],[w310,w0,w1,w2,w7,w42,w101],[w163,w0,w1,w2,w7,w101],[w0,w1,w164,w2,w7,w42],[w64,w0,w1,w2,w7,w101],[w0,w1,w2,w99,w7,w42,w101],[w0,w1,w2,w99,w7,w42],[w159,w0,w1,w2,w7,w42,w101],[w159,w0,w1,w2,w7,w42],[w0,w596,w1,w2,w7,w42],[w597,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w598,w42],[w0,w1,w2,w599,w7,w42],[w41,w0,w1,w18,w2,w7,w42],[w0,w1,w18,w2,w266,w7,w42],[w0,w1,w2,w266,w7,w42],[w83,w0,w1,w18,w2,w7,w42],[w83,w0,w1,w2,w7,w42],[w383,w0,w1,w18,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1112 [17958032076315756671,649434643113179213,16110379599147499747,6771509009104910357,31535786062606737,6769820729511450079,15086488359559029633,6459897468131480,6769159889362032095,2729058391540425601,16068984248907930001,8112354651889701413,16110379599147535225,10584376520631793685,8241017094036334047,4148131364576204952,10474802147141818643,1377558202997223913,1016357620942102291,3679690567670690073,16362449557485883697,68167483748061584,505300579567992983,1023664018012832007,72905317740970752,11062962335818128897,3757654784875815697,15194928648765902385,3727051808520925471,12948515179882241521,6772329581942758899,6772518292506599890,12795081880946946832,17370470684783009555,16492069293850714461,6769256684698155795,10747241911275536880,16075632017906831641,3173258728386301733,10633526566873476611,4259859928389851539,17382506428544971057,3314952094965883485,1149226299580297951,17559538477029350896,996386015179448381,3724480443924939009,4251680623715957504,3881895474614638047,7088096066170762133,13911865649368868319,17561856205378501426,3716322865812734339,16077308705873268745,9173262267003633973,1801608186048811744,3881825105842691569,3881964205171097089,1045829073337058183,9804633292188648323,446664633030359091,72348415672842249,9801210338088378121,16239408514571700224,98220370436887016,220117271515628414,76007100088966926,2176892491720950030,16226717066057353953,3315178892493382016,1157443800278306305,4521260802379280,63332281558642689,16213299374814475745,16227280008445616384,16213206103965032754,16361913058756452620,8320222260175781393,17829881987695074809,8198799951736077357,2195082020745246585,16383522855765014331,2049638361889747895,8102112300457948087,11623214163029077495,3527266248900505719,9033972848729913145,3634254365052498301,16101362864609507128,7928361603408950308,9152719624549434335,9041177476231560970,1009103219265307105,8104007160974675969,6771007593653695368,9185000831014264596,12911247781206625910,5034874580543713511,8522463575372324724,8594521169336958076,9155387333988462815,8937122181242384630,4464051703589664883,6769318391451250706,5034958816350166948,5034992557450649469,9358330248723647518,17492789624766926449,8859670767000293949,2976307407090291935,5618178397646500063,8168957703492697279,8968856520438636412,6773209192477882311,6187830677626478341,16419974093487683441,6769411010087304057,6771004193174550309,3845501489736902452,8174527258043855792,30523]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w0,w1,w18,w2,w48,w7,w42],[w0,w1,w2,w48,w7,w42],[w0,w18,w2,w48,w7,w42],[w0,w2,w48,w7,w42],[w186,w0,w18,w2,w7,w42],[w186,w0,w2,w7,w42],[w589,w0,w1,w18,w2,w7,w42],[w310,w0,w1,w18,w2,w7,w42],[w310,w0,w1,w18,w7,w42],[w310,w0,w1,w2,w7,w42],[w0,w1,w18,w2,w7,w42,w212],[w0,w1,w2,w7,w42,w212],[w209,w0,w1,w18,w2,w7,w42],[w209,w0,w1,w2,w7,w42],[w0,w1,w18,w7,w115,w42],[w163,w0,w1,w18,w2,w7,w42],[w0,w1,w18,w2,w7,w42,w136],[w64,w0,w1,w18,w2,w7,w42],[w467,w0,w1,w2,w7,w42],[w600,w0,w1,w2,w7,w42],[w64,w0,w1,w2,w7,w115,w42],[w439,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1030 [3310220896370374547,16359048445936890819,4292937120316711794,10872599063708636131,3810099024206225438,1009103189200548320,16155256417473998339,8205840068524433457,8103459930490353119,8752666908311761631,1504048030955730747,16381102523624159614,8457187690011541876,16102714884167776025,10763026636546978901,3665811017686388281,3318170920574725624,72355372157174751,3843223298672373769,3479960888861989169,6187863828110311683,3937517875567518492,17866727465961781214,17522929135703778397,5618024425877107171,17806737415695615985,6187803320310887181,15374710664250388943,359779736823772131,18434323175357940703,16069492178843320125,17513924885297886100,9165070528857269727,6769878787902272302,3706586160356713408,3681570710640013424,16688119776298956855,8855015154408190770,16081935851275392796,8697328865779397221,4267362456472919667,4049718297706649055,14343456578980410243,16413360080300809329,1117316996684514048,10919946964316524164,5034773825861160163,9044036313542843888,17422487541992709902,14548137464433698141,10923793280224457202,14488336420964517805,9456216955119178178,11032959241569662851,3174542919010823196,17422537232763116249,2024735255709959773,3585685478817144464,12509060852325010697,2033847045011660697,10837313459158094232,16117569536093504284,8608171063724897125,8761619338214078259,17814961797440399132,14373535568044225885,1041377895046864369,10626636806095926079,17559670624581477855,10668981741331662429,4285591568785546254,16126673072684921575,4292976739633164580,10923390296290881769,12948380627166140311,7340640791137902072,17526137616309231166,17579341481395848541,2198745713469884253,10915273531027517923,11058756522801043591,16399597970839246643,7340752016428360464,1351329973205014389,9793127936098780639,1223666140766716616,9887714743796752172,10441763485337262232,6771025364909570103,4300220434415565591,4255395559370864947,6769257172791877111,12848206249520263429,4268222079174785836,12797409479571367391,10718913714425033411,7939899186865543560,16107993818332724336,9772302764253082229,5618172700309031710,9898417638272285049,16154658411152373215,75999403617345664,16406051789774652286,6771365109611585041,9515975803070419783,3989622969269650447,1045091403267879297,5618550052206743177,16357919249064855913,4465568727563553046,16306964282575128704,38448311127912681]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w310,w0,w393,w1,w2,w7,w42],[w0,w393,w1,w2,w7,w42],[w310,w312,w0,w1,w2,w7,w42],[w312,w0,w1,w2,w7,w42],[w310,w0,w1,w534,w2,w7,w42],[w0,w1,w534,w2,w7,w42],[w0,w1,w18,w2,w7,w42],[w310,w0,w1,w2,w7,w42,w441],[w0,w1,w2,w7,w42,w441],[w601,w0,w1,w2,w7,w42],[w310,w19,w0,w1,w7,w42],[w163,w310,w0,w1,w2,w7,w42],[w64,w310,w0,w1,w2,w7,w42],[w0,w442,w1,w2,w7,w42],[w251,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w89],[w19,w0,w1,w2,w7,w42,w136],[w64,w19,w0,w1,w2,w7,w42],[w538,w0,w1,w2,w7,w42],[w602,w0,w1,w2,w7,w42],[w0,w1,w2,w235,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 997 [4539782903498801640,8683368297847621511,8661415163414001799,17717309430543914891,16206198725853324333,76001602640601136,8673404947212927246,10197968007377391232,9760953020805668728,9742257383408681183,16757199835740469299,8325756070076213360,4106287043866294031,17836328171934354232,12644057763375974733,8696987977435254394,17908800921202636683,1006799801755177309,8493663038142805764,6771166497807502713,580461281857800359,10896767784687509040,12554081070191491255,9080115558785188329,3593926242077847043,3459061386490098144,17800320258871255326,4289803867726743509,16115390127227370199,1665831370396415652,4483366627447385372,8493654163551959945,10994949274534381959,17906585585627740337,16684016461980369501,10957126193335777072,9945037716085047545,14772736951088791032,14775425776796582137,9836127569236759775,3586008353406316777,4681940970677456137,14092905749507596185,4042412556882647761,6771170852625468621,16766206762004527319,8207843824707780850,16725966493759018891,530848075578177905,16365664208942920424,11046758934974423943,15526572618246807097,16750917941853624346,3976981322386348400,8615799260295295246,13229483211926762467,2200416573973559480,9491401161206783761,16107141159299108120,16144992937959290149,10232563229765075004,9286501531517132291,16221468741376938208,4572806249864707637,8116117609800306224,602903419871370744,11399062096046032351,17572898565513817591,3809820219728219647,16109428521718570868,16081331969285026437,3809932224543718435,17163388144105569941,17431532215274049072,1022768849367943261,9910330517266231577,14453532107572058513,10441764202707714754,10642913605492245379,9646493880091753292,16400202823320335285,1267914578983883696,10465125873598301663,7218694890082295289,2205133100938313209,16357356619631728792,9826287055556054547,13914581194095065208,1374463275035292865,1495560174664356067,3535856969490567955,1009859654245420563,1012049734334418435,12538423798854127105,17561192109029855715,18268252708376920125,16088051885717317725,3480782980108236003,12473873303862128654,11156466116406652219]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w603,w0,w1,w2,w7,w42],[w161,w163,w0,w1,w2,w7,w42],[w0,w604,w1,w2,w7,w42],[w580,w163,w0,w1,w2,w7,w42],[w470,w0,w1,w2,w7,w42],[w0,w1,w605,w2,w7,w42],[w209,w163,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w606,w42],[w601,w163,w0,w1,w2,w7,w42],[w0,w1,w2,w91,w7,w42],[w296,w0,w1,w2,w7,w42,w136],[w296,w0,w1,w2,w7,w42],[w551,w0,w1,w2,w7,w42,w136],[w551,w0,w1,w2,w7,w42],[w0,w607,w1,w2,w7,w42,w136],[w553,w0,w1,w2,w7,w42,w136],[w553,w0,w1,w2,w7,w42],[w0,w1,w188,w2,w7,w42,w136],[w0,w1,w188,w2,w7,w42],[w395,w0,w1,w2,w7,w42,w136],[w64,w0,w1,w2,w7,w136],[w231,w64,w0,w1,w2,w7,w42],[w64,w0,w280,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 1042 [64167902190239976,9515966936812675843,10668899501049000206,8075380807323119587,6770896040466388791,10483728571088893705,8753151464875464561,11387736493169153913,10799365837740932609,13691239739876183554,5509275962709219223,16073709212889865713,1013311640319366562,8415381723358402455,8751461706671067155,4148120465230559385,8725470779951092595,8726034010904519025,8753046664728646033,936187529417691417,3521867690228801027,1216113600718827744,8680510237695807712,4681337018156267281,8753078432526473111,16688501387196602638,16719747061027204752,10413308064320317696,16805208640794957854,8581670903535455873,10929522923361343405,2195919533883383703,16793493751996192648,4890692632493029641,11255867217924734454,10633436946800612190,1817546707070522126,13371970906466321385,9800080370585966728,9734551215479532683,3971755686316049096,8320192364073910529,63482487712898931,1665786640858909457,2288387223024310039,8278039616446324503,6778700366629383304,14424493148318588697,72488671584851999,6771195128467720236,16197580823950254265,75999403617345664,3208863860357204126,10799371054705669601,10576846116677716765,1014086999785140729,3176026782679877760,10728000583094076291,1156883607130833297,10991465968144619536,4314705032824887313,1216025640183042272,10381606933816676576,17378298691162347912,8183849369124075869,1083781957540392072,16760289779141964481,3208876930663979025,10917501651435907116,6770888760343654903,10583309265092937514,664166241271318386,16086610798254990815,16827748908406355365,2024149302304509570,12508626917569255341,11952291281344502487,9879087241363001750,9452079443125395373,16758431016458750099,4285841296753670289,14454969255355342638,4293611270462294148,6770854773713842831,13712884436521925561,4251706911841187560,11952440415737691100,1421399013373709850,4304647358707901919,12760733809523505937,1419674900346680003,7782201897859899,18277259922596699585,1228178675969550941,1613659818058375563,16249333909386813246,4937967198069121]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w0,w280,w1,w2,w7,w42],[w457,w64,w0,w1,w2,w7,w42],[w64,w131,w0,w1,w2,w7,w42],[w131,w0,w1,w2,w7,w42],[w561,w64,w0,w1,w2,w7,w42],[w64,w0,w1,w511,w2,w7,w42],[w0,w1,w511,w2,w7,w42],[w565,w64,w0,w1,w2,w7,w42],[w64,w0,w265,w1,w2,w7,w42],[w209,w64,w0,w1,w2,w7,w42],[w64,w0,w1,w2,w183,w7,w42],[w558,w64,w0,w1,w2,w7,w42],[w64,w0,w1,w82,w2,w7,w42],[w0,w1,w82,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 1301) (nx := s17_x_6) (decHints s17_P 714 [17861300177730402784,1010144285563038557,8493716333983239688,14102707052807239857,13105208918489902623,7736604810440315156,17572784046043805151,6955369153691920,1924689862873445297,135454532882731953,13105215094775478075,16103946337249877496,8817468730496646581,10471677528372034524,14258136626574876153,4272822893332528576,15890474087590715195,14386149903709888476,72400627659831069,3978689675156112863,5538450079606398455,9757327634909355025,15194988399827160513,10830577738589345562,1793803845170479580,16072810533628736735,16101624170504329509,1017195320068281989,11028817667937080240,12823119420092979215,5502819558565474579,4256324904874619825,1419673175505816876,1153286945946406913,13375149594567586107,12795167557826842131,1418998981016295443,16185741279132384769,16162308569009029141,1290562840697036848,1250978122108713838,16073773627738971641,16074385012836801797,1419725951358375877,3724496456987513777,1095284539719236371,10114505574133772568,6699778306522084273,12770943108680060475,1102277690068434131,4268201188606993336,6769213377002845105,12948319923146013596,4255501491059318259,8340004464142704428,13388179117287643451,14759074130823602035,14582085201293456306,4446706065488127455,17956868512929788825,13805967037471717696,11197319872516579227,9489340854994833694,12747872356464689432,16794379058129509075,16085530062540690353,11041018600578334629,15653274239043713843,16072043013210840732,12941516813712194229,18184964904831016819,1248305516894347161,16098448906573108703,4268026723787930724,13294972700653790687,18000268939947986195,17834526754783337053,17800228341618779437,4465169028259206445,7268599754010785652,520182289217419645,1115174031750483447,17986574126740410264,3979237781151807296,1839510379881088015,10914577022999485943,10668817482939069455]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := ((((((((((((((((((((((s17_d_7_0 ++ s17_d_7_1) ++ s17_d_7_2) ++ s17_d_7_3) ++ s17_d_7_4) ++ s17_d_7_5) ++ s17_d_7_6) ++ s17_d_7_7) ++ s17_d_7_8) ++ s17_d_7_9) ++ s17_d_7_10) ++ s17_d_7_11) ++ s17_d_7_12) ++ s17_d_7_13) ++ s17_d_7_14) ++ s17_d_7_15) ++ s17_d_7_16) ++ s17_d_7_17) ++ s17_d_7_18) ++ s17_d_7_19) ++ s17_d_7_20) ++ s17_d_7_21) ++ s17_d_7_22)
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 s17_l_7_1) s17_l_7_2) s17_l_7_3) s17_l_7_4) s17_l_7_5) s17_l_7_6) s17_l_7_7) s17_l_7_8) s17_l_7_9) s17_l_7_10) s17_l_7_11) s17_l_7_12) s17_l_7_13) s17_l_7_14) s17_l_7_15) s17_l_7_16) s17_l_7_17) s17_l_7_18) s17_l_7_19) s17_l_7_20) s17_l_7_21) s17_l_7_22)
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 479 = s17_d_7.length := rfl
def s17_d_8_0 : List (List Nat) := [[w5,w0,w1,w2,w7,w42],[w0,w1,w20,w2,w7,w42],[w14,w0,w1,w2,w7,w42],[w34,w0,w1,w2,w7,w42],[w15,w0,w1,w2,w7,w42],[w0,w1,w2,w35,w7,w42],[w9,w0,w1,w2,w7,w42],[w29,w0,w1,w2,w7,w42],[w189,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w90,w42],[w37,w0,w1,w2,w7,w42],[w75,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w65],[w70,w0,w1,w2,w7,w42],[w0,w16,w1,w2,w7,w42],[w0,w1,w2,w36,w7,w42],[w17,w0,w1,w2,w7,w42],[w33,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 479) (nx := s17_x_7) (decHints s17_P 1101 [2309770378079092157,16994085867081109181,15054358378480243952,3395392162880486361,908614475009093824,13977817602946997949,13655460303493643533,4543247859146043182,13891846484100166905,18283444740465672393,929144352927628740,17351191563418406077,428055191364796429,3392896685130185359,14573380171798343878,15203513796548896249,16787675250654158043,10340810930800673631,17870528645034733775,17351594788123511926,11244657511433871331,13672099008136400079,17554958328681471756,928583538907536201,15044768002963595487,15045348553961230539,13749449435443351755,17843152713630464461,13036759354810670323,15010457008119680509,15488124372937142507,15047067131680518635,15784232401354550233,11244554844045922060,6826854218130562060,17998052834278109407,1007629760602009510,17460174409186729967,6898723109570596745,134949787850966006,135020156632925688,15478854455845177084,2386328436634361328,5977455223297078095,17130461374259524511,18203357408000934896,17947371649159520214,13172959769648931101,1287989755603975613,18280148132848663998,16078446565552493085,17663645347731059489,14977672866700906348,14952546660085886198,134895627282869686,14565167914976935351,13534141173756643776,12834678739157373165,12740944738109034203,16112995303994290413,16130727957480996385,1070470355932262449,16083231619182375391,17793082009337050161,16101246067925537565,11753816751213508657,13344111661468561887,17442193810729595629,877879912133943205,4601512262850523615,296657858737436144,17604302817675264479,17996613656604787741,14821585855131182109,6846594850197640176,4746753682302889399,16072392748016988360,3376306313380874817,16072462018439600908,15824764894755798081,16137556323511189983,3827480786231738449,5899527624177504735,15818082185513344502,18283015657731215839,15356707732981527837,970790022854082463,17537543778761531871,16355753345775275786,15706622418453655887,17753716767034196447,13114375565094123037,8717106166408017807,18186062743578763743,16138119293129709085,2818681135744020593,2158475326038176223,17838607619610238807,17838609661790488349,2165238542200973085,7052369230048578719,1944947429453733365,14086984885101362956,17348621803011829961,2890731249739959367,14812071834384391436,11244534134471708080,9358416244838334220,907508278083140342,18257552653910215899,11306319839156477002,12672456566055755741,5736571010553596357,2962789657776017607,9797439611692112861,18282523076824285149,15828215335416076573,15981337719022279645,10511135301787578799,1881924797348781566,15249715966653652957,16135849867002116560,9447982616689441520,1944940957618749919,17771731182723310047,11664193421227057165,13411154545085128185,15976513630147311791,17991845386845806557,15987058488473758493,2158827171488856751,16131295791011651435,14812866080754489265,14712992299285007792,13380721176669638064,18136523100433264845,11244657215350202361,868522768066464895,906100870017572638,5340692460130926495,11244534349220389343,9154968248550121228,908615089182208205,11293608129093628015,16112925623717380575,16077301586532890817,14569671514855962897,2157444544199925232,11356966147669340135,15042252324672085005,14754319100031135952,13893255064222178800,11813167981625196745,945192704953604876,15694111409790112223,17713184671826571497,15784145953878040551,15123047541592989452,15122822143835708922,17352037173722741196,16140089615013842020,980848063605752033,17996913936474807309,11255888420642987049,5628929771164524507,17789745864381948383,11280987075356098077,16133848701517611487,4746684825387781137,11105299092225793531,2159969537926799839,17999165733885287596,15778866940448910877,18003642871485238940,17428665704448519709,14544895932267878849,17428890078359383481,2158490472861396403,2160533610329759674,15802882563853389726,8006820616285052686,17442166473984118491,15842292367787786013,3376522272187464783,16118134520589971935,11244533947321863009,17866604034444417804,15847918590261976795,1070449533998194462,18000251916643130125,17432793979838996525,3310688562787074093,9236309911644856160,3310688579966930651,13671187743914377120,2160709532959626493,17442435988057087768,7988014625975159837,1121074339067572671,15789900681371987442,16100046536459533263,1070468225443934226,2158611463987452685,12101398018983386081,432023461478308876,43981761974296476]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w0,w129,w1,w2,w7,w42],[w0,w1,w2,w7,w301,w42],[w264,w0,w1,w2,w7,w42],[w302,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w101],[w452,w0,w1,w2,w7,w42],[w0,w1,w18,w2,w7,w42],[w0,w1,w2,w7,w115,w42],[w310,w0,w1,w2,w7,w42],[w19,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w206],[w163,w0,w1,w2,w7,w42],[w0,w1,w2,w7,w42,w136],[w64,w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 479) (nx := s17_x_7) (decHints s17_P 790 [7002531949778505435,16581678704985317083,17297760468788740575,13763246468884185567,1359821948148644589,10461285711650811320,17297757642629791451,14825569457379414751,16072462907966599360,15072968238756319073,1359819785626291980,6052202041252563406,15821477478732513243,10336093131854777563,15986472392082902449,926575019481501659,2377260471623422687,14538220891996430043,2512898856429076697,15803744555199680708,8227507993145696014,15821758984666160859,15020031830761737502,17014018922531519965,2512901780548746671,2512970113695346106,14709564575744839131,1797161800975565552,2223372137862210271,11244657102564356623,980662314708443871,13766938571775610075,1665752203638350303,14537841426855747340,16130727390522633648,13824664569178339874,12984686808212041927,3665821086668143053,15784004931387862517,2818673708245262815,17996606048052031244,17349892023029390877,15817536828335918243,13824884463131131867,15842277202240319683,940421147380144909,11357193854219301487,16078129650166898139,15842265944542788658,3312904619282046364,878815389582286819,17576909153034580703,18153371002751099949,13669905769747399725,16112814168644368861,15815508216234230449,11285349536192204094,17744991615262080987,4818715459266469765,296669415114812921,3448590947979502047,1105621003465399801,16275742000703014647,2953308984881937662,16130728332147704543,3310799794157252690,3314013489109850881,18140355253133892403,971916523345207243,17893609963871687391,3314013468047152429,13245046766186512293,14208284871540157949,8205381342880158431,13714269947373149653,2098099151776379629,5971497123561143983,15136558031505583546,1070464574387793405,16124854644658758367,3311359437539504738,7362819957054431046,15842275003435803359,15054891864170429375,18292041548955513053,15203502333345379885,4746754268432547535,17636623759754862077,16073098523848941837,3314013523816591888,2381838754108136259,18186343568905075647,2381838725603336461,17739099411165593565,3313221817981669083,15054884236296117126,16077528865495510448,17442365467682797425,71735578629103562,8277370863578014431,2158892945409256946,13969984753491894151,5129034486655865046,15028491845130727131,18280350417031589296,15976364506009528109,16078118192608574905,13772287622157039986,2376901006001552830,16139758538195841167,17811171870643386706,17127333277732659935,15808230617475129585,9358364705774755803,18001124938276871678,1094053227082370333,13489089703007288754,12938801825665634525,15695274301440708829,18045776366136389849,4746695043180360221,15619011126697074175,9430282730330511824,4048171327765675474,17438746444188386015,15974599875276824621,17355142130002223069,13678314838149519405,14208284540889738749,15697807578465557981,15978166209099607536,15050390601003838973,11326005197579866329,17343300789845811101,16138699835822823469,3310588687723396529,10583258111006464809,3314005642737561077,16130637320907054969,15821954358620043666,18167412836206760160,2159513266055757621,8205282672469204978,980691768538258171,2159987130432085917,1360069692630425487,16118996534302821364,981172488254838322,18284339806740864925,11316997884224550701,935511950047]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := (s17_d_8_0 ++ s17_d_8_1)
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append s17_l_8_0 s17_l_8_1)
def s17_x_8 := toC16 s17_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_8 : 32 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w0,w1,w2,w7,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 32) (nx := s17_x_8) (decHints s17_P 40 [18027683879748497951,3423294404855275266,18108855285696123636,16500432317122019341,62954670155956047,17392620346016778480,2733685934342811490,15199649700154047295,917135]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 168136583696830704
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,41,43),(2,0,4),(3,5,13),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,10,[5,4,0,3,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,10,[5,4,0,3,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,12,14,16,17,18,19,20,21,22,23,32,34,36,38,40,41,42,44,46,48,50,52,54,57],[0,1,2,3,8,9,10,11,13,15,24,25,26,27,28,29,30,31,33,35,37,39,43,45,47,49,51,53,55,56,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,4294967296,17179869184,68719476736,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,70368744177664,281474976710656,1125899906842624,4503599627370496,18014398509481984,144115188075855872]
def stop_QM : List Nat := [1,2,4,8,256,512,1024,2048,8192,32768,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,8589934592,34359738368,137438953472,549755813888,8796093022208,35184372088832,140737488355328,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w7,w42,w608]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [208864]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18278607490012720911
def wit : Circuit := ⟨[⟨.and, [0,3]⟩, ⟨.not, [6]⟩, ⟨.or, [7,1]⟩, ⟨.or, [8,2]⟩, ⟨.and, [0,5]⟩, ⟨.or, [2,4]⟩, ⟨.and, [7,11]⟩, ⟨.or, [12,5]⟩, ⟨.and, [3,4]⟩, ⟨.or, [10,14]⟩, ⟨.and, [9,15]⟩, ⟨.not, [13]⟩, ⟨.or, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 24) (p3 := 57) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127298__k13

theorem PEqualNP.Outside.V_meta_127298__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18278607490012720911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18278607490012720911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127298__k13.upper, PEqualNP.Outside.V_meta_127298__k13.lower⟩
