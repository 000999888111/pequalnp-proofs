import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127811__k14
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
def memQ (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => bif Nat.beq x z then true else ih) l
theorem memQ_eq (z : Nat) (l : List Nat) : memQ z l = mem1 z l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (bif Nat.beq x z then true else memQ z l) = (Nat.beq x z || mem1 z l); rw [ih]; cases Nat.beq x z <;> rfl
def avQ (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec false (fun x _ ih => bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else ih) P
theorem avQ_eq (d : Nat) (P : List Nat) (m : Nat) : avQ d P m = avD true d P m := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change (bif Nat.beq x m then true else bif Nat.beq x (Nat.xor d m) then true else avQ d P m) = ((Nat.beq x m || (true && Nat.beq x (Nat.xor d m))) || avD true d P m)
    rw [ih]; cases Nat.beq x m <;> cases Nat.beq x (Nat.xor d m) <;> rfl
def csQ (m d : Nat) : Bool := bif Nat.beq m 0 then true else Nat.beq m d
theorem csQ_eq (m d : Nat) : csQ m d = (Nat.beq m 0 || Nat.beq m d) := by unfold csQ; cases Nat.beq m 0 <;> rfl
def cutRestQ (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc)
    (fun v _ ih acc => bif csQ (Nat.land v d) d then ih (Nat.add acc 1) else bif avQ d P (Nat.land v d) then ih acc else none) l
theorem cutRestQ_eq (d : Nat) (P l : List Nat) : ∀ acc, cutRestQ d P l acc = cutRest true d P l acc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons v l ih =>
    intro acc
    change (bif csQ (Nat.land v d) d then cutRestQ d P l (Nat.add acc 1) else bif avQ d P (Nat.land v d) then cutRestQ d P l acc else none) = _
    rw [ih, ih, csQ_eq, avQ_eq]; conv => rhs; unfold cutRest
    dsimp only
    cases h1 : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases h2 : avD true d P (Nat.land v d) <;> simp
def cutBodyQ (d L p : Nat) (P : List Nat) (k a b z : Nat) (ka kb : Bool) (s0 : Nat) : Bool :=
  bif (bif ka then (bif csQ (Nat.land a d) d then false else !(avQ d P (Nat.land a d))) else false) then false else
  bif (bif kb then (bif csQ (Nat.land b d) d then false else !(avQ d P (Nat.land b d))) else false) then false else
  bif (bif csQ (Nat.land z d) d then true else avQ d P (Nat.land z d)) then
    Nat.blt (Nat.add k p) (Nat.add L (Nat.add s0 (Nat.add (bif csQ (Nat.land z d) d then 1 else 0) (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
  else bif (bif csQ (Nat.land a d) d then true else avQ d P (Nat.land a d)) then
    bif (bif csQ (Nat.land b d) d then true else avQ d P (Nat.land b d)) then
      Nat.blt (Nat.add (Nat.add k p) 1) (Nat.add L (Nat.add s0 (Nat.add 0 (Nat.add (bif ka then (bif csQ (Nat.land a d) d then 1 else 0) else 0) (bif kb then (bif csQ (Nat.land b d) d then 1 else 0) else 0)))))
    else false
  else false
def cutEvalQ (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  Option.rec false (fun s0 => cutBodyQ c.1 c.2.1 c.2.2.1 c.2.2.2 k a b z ka kb s0) (cutRestQ c.1 c.2.2.2 rest 0)
theorem cutEvalQ_eq (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) :
    cutEvalQ k rest a b z ka kb c = cutEval true k rest a b z ka kb c := by
  unfold cutEvalQ cutEval; rw [cutRestQ_eq]
  cases cutRest true c.1 c.2.2.2 rest 0 with
  | none => rfl
  | some s0 =>
    change cutBodyQ _ _ _ _ _ _ _ _ _ _ _ = _
    unfold cutBodyQ
    simp only [csQ_eq, avQ_eq]
    cases ka <;> cases kb <;> cases (Nat.beq (Nat.land a c.1) 0 || Nat.beq (Nat.land a c.1) c.1) <;> cases (Nat.beq (Nat.land b c.1) 0 || Nat.beq (Nat.land b c.1) c.1) <;>
      cases (Nat.beq (Nat.land z c.1) 0 || Nat.beq (Nat.land z c.1) c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land a c.1) <;> cases avD true c.1 c.2.2.2 (Nat.land b c.1) <;>
      cases avD true c.1 c.2.2.2 (Nat.land z c.1) <;> rfl
def nthQ (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ ih n => bif Nat.beq n 0 then some x else ih (Nat.sub n 1)) l
theorem nthQ_eq (l : List α) : ∀ n, nthQ l n = nth l n := by
  induction l with
  | nil => exact fun n => by cases n <;> rfl
  | cons x l ih =>
    intro n
    change (bif Nat.beq n 0 then some x else nthQ l (Nat.sub n 1)) = _
    cases n with
    | zero => rfl
    | succ n => rw [ih]; rfl
def get16Q (cs : List (List α)) (i : Nat) : Option α := Option.rec none (fun blk => nthQ blk (Nat.mod i 16)) (nthQ cs (Nat.div i 16))
theorem get16Q_eq (cs : List (List α)) (i : Nat) : get16Q cs i = get16 cs i := by
  unfold get16Q get16; rw [nthQ_eq]
  cases nth cs (Nat.div i 16) with
  | none => rfl
  | some b => exact nthQ_eq b _
def hintQ (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16Q cuts i)
  else hintOK true k n0 n1 nl cuts kwms perms nx rest a b z ka kb i
theorem hintQ_eq (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintQ k n0 n1 nl cuts kwms perms nx rest a b z ka kb i = hintOK true k n0 n1 nl cuts kwms perms nx rest a b z ka kb i := by
  unfold hintQ
  cases h : Nat.blt i n0
  · rfl
  · unfold hintOK; rw [h, get16Q_eq]
    change (Option.rec false (fun c => cutEvalQ k rest a b z ka kb c) (get16 cuts i) : Bool) = (match get16 cuts i with | some c => cutEval true k rest a b z ka kb c | none => false)
    cases get16 cuts i with
    | none => rfl
    | some c => exact cutEvalQ_eq ..
def appQ (l m : List Nat) : List Nat := List.rec m (fun x _ ih => x :: ih) l
theorem appQ_eq (l m : List Nat) : appQ l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons x l ih => change x :: appQ l m = x :: (l ++ m); rw [ih]
def bindQ (o : Option (List Nat)) (f : List Nat → Option (List Nat)) : Option (List Nat) := Option.rec none f o
def chkBrQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  bif (bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) then true else !(Nat.beq m allM)) then some hs
  else List.rec none (fun p hs' _ => bif hintQ k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb p then some (p :: hs') else
    List.rec none (fun h hs2 _ => bif hintQ k n0 n1 nl cuts kwms perms nx (appQ prefWs bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none) hs') hs
theorem chkBrQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) :
    chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs = chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z ka kb m hs := by
  unfold chkBrQ chkBr
  simp only [hintQ_eq, appQ_eq]
  cases Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb)))
  · cases Nat.beq m allM
    · rfl
    · cases hs with
      | nil => rfl
      | cons p hs' =>
        change (bif hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some (p :: hs') else _) = (if hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p = true then _ else _)
        cases hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p
        · cases hs' with
          | nil => rfl
          | cons h hs2 =>
            change (bif hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then _ else none) = (if hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h = true then _ else none)
            cases hintOK true k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h <;> rfl
        · rfl
  · rfl
def chkOpQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs) fun hs1 =>
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) fun hs2 =>
  bindQ (chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) fun hs3 =>
  chkBrQ allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false (Nat.lor kRest kz) hs3
theorem chkOpQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    chkOpQ allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs = chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs := by
  unfold chkOpQ chkOpKill
  simp only [chkBrQ_eq]
  cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor (Nat.lor kRest kz) (Nat.lor kaM kbM)) hs with
  | none => rfl
  | some hs1 =>
    change bindQ (chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1) _ = _
    dsimp only
    cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor (Nat.lor kRest kz) kaM) hs1 with
    | none => rfl
    | some hs2 =>
      change bindQ (chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2) _ = _
      dsimp only
      cases chkBr true allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor (Nat.lor kRest kz) kbM) hs2 with
      | none => rfl
      | some hs3 => rfl
def skipQ (z : Nat) (s : List Nat) : Bool := bif Nat.beq z 0 then true else bif Nat.beq z full then true else memQ z s
theorem skipQ_eq (z : Nat) (s : List Nat) : skipQ z s = (Nat.beq z 0 || Nat.beq z full || mem1 z s) := by
  unfold skipQ; rw [memQ_eq]; cases Nat.beq z 0 <;> cases Nat.beq z full <;> rfl
def zQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif skipQ z s then some hs else chkOpQ allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs
theorem zQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s : List Nat)
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) :
    zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b z kaM kbM kRest kz prefWs bsWs hs =
    (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z kaM kbM kRest kz prefWs bsWs hs) := by
  unfold zQ; rw [skipQ_eq, chkOpQ_eq]
  cases (Nat.beq z 0 || Nat.beq z full || mem1 z s) <;> rfl
def pairQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) fun hs1 =>
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) fun hs2 =>
  bindQ (zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) fun hs3 =>
  zQ allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
theorem pairQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) :
    pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs := by
  unfold pairQ pairKill
  simp only [zQ_eq, Bool.cond_true]
  cases (if (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = true then some hs else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
  | none => rfl
  | some hs1 =>
    dsimp only [bindQ]
    cases (if (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = true then some hs1 else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => rfl
    | some hs2 =>
      dsimp only
      cases (if (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = true then some hs2 else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
      | none => rfl
      | some hs3 => rfl
def goBQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x _ ih prefWs bsW sfs prefK hs => List.rec (some hs) (fun _ bsWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM x.1 x.2.1 x.2.2.1 x.2.2.2 (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
        fun hs' => ih (x.1 :: prefWs) bsWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) bsW) bs
theorem goBQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (bs : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs bsW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs prefWs bsW sfs prefK hs = goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs bs bsW sfs prefK hs := by
  induction bs with
  | nil => intro _ _ _ _ _; unfold goBK; rfl
  | cons x bs ih =>
    intro prefWs bsW sfs prefK hs
    obtain ⟨b, ub, vb, kbM⟩ := x
    cases bsW with
    | nil => unfold goBK; rfl
    | cons w bsWs =>
      cases sfs with
      | nil => unfold goBK; rfl
      | cons sf sf' =>
        change bindQ (pairQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM (Nat.lor prefK (List.rec 0 (fun y _ _ => y) sf')) prefWs bsWs hs)
          (fun hs' => goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') = _
        have key : ∀ kR, bindQ (pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs)
            (fun hs' => goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM bs (b :: prefWs) bsWs sf' (Nat.lor prefK kbM) hs') =
            (match pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
              | none => none
              | some hs' => goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sf' (Nat.lor prefK kbM) hs') := by
          intro kR
          cases pairKill true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kR prefWs bsWs hs with
          | none => rfl
          | some hs' => exact ih ..
        rw [pairQ_eq, key]
        conv => rhs; unfold goBK
        cases sf' <;> rfl
def goAQ (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → List Nat → Option (List Nat)) (fun _ _ _ _ hs => some hs)
    (fun x xs ih prefWs asW sfs prefK hs => List.rec (some hs) (fun _ asWs _ => List.rec (some hs) (fun _ sf' _ =>
      bindQ (goBQ allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 xs prefWs asWs sf' prefK hs)
        fun hs' => ih (x.1 :: prefWs) asWs sf' (Nat.lor prefK x.2.2.2) hs') sfs) asW) as_
theorem goAQ_eq (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (as_ : List (Nat × Nat × Nat × Nat)) : ∀ (prefWs asW sfs : List Nat) (prefK : Nat) (hs : List Nat),
    goAQ allM k rlen n0 n1 nl cuts kwms perms nx s as_ prefWs asW sfs prefK hs = goAK true allM k rlen n0 n1 nl cuts kwms perms nx s prefWs as_ asW sfs prefK hs := by
  induction as_ with
  | nil => intro _ _ _ _ _; unfold goAK; rfl
  | cons x xs ih =>
    intro prefWs asW sfs prefK hs
    obtain ⟨a, ua, va, kaM⟩ := x
    cases asW with
    | nil => unfold goAK; rfl
    | cons w asWs =>
      cases sfs with
      | nil => unfold goAK; rfl
      | cons sf sf' =>
        change bindQ (goBQ allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM xs prefWs asWs sf' prefK hs)
          (fun hs' => goAQ allM k rlen n0 n1 nl cuts kwms perms nx s xs (a :: prefWs) asWs sf' (Nat.lor prefK kaM) hs') = _
        rw [goBQ_eq]; unfold goAK
        cases goBK true allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs xs asWs sf' prefK hs with
        | none => rfl
        | some hs' => exact ih ..
def stQ (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else goAQ allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s (s.map (mkWI true blkM pow2N repM allM PM QM)) [] s (suffOr (s.map (mkWI true blkM pow2N repM allM PM QM))) 0 hs
theorem stQ_eq (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) :
    stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs = stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs := by
  unfold stQ stOK; rw [goAQ_eq]
  cases !(asc s && !(mem1 T s)) <;> rfl
def loopQ (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun s _ ih hs => Option.rec false ih (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs)) ss
theorem loopQ_eq (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) (ss : List (List Nat)) : ∀ hs : List Nat,
    loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs = levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs := by
  induction ss with
  | nil => intro _; unfold levelLoop; rfl
  | cons s ss ih =>
    intro hs
    change (Option.rec false (fun hs' => loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs') (stQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs) : Bool) = _
    rw [stQ_eq]; unfold levelLoop
    cases stOK true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => rfl
    | some hs' => exact ih hs'
theorem stepQ {R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN true T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : loopQ T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN true T (k + 1) Wpart := levelStep_fast hs hC hI hnl hnx (loopQ_eq .. ▸ h)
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
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := stepQ (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_P_3 : List (List Nat) := [[9,14,0,1,2,3,4,5,6]]
def s0_d_3 : List (List Nat) := decS s0_W 12 [0x21c940421402134,0x214021e94021d94,0xa140216402154f9,0x184021741a021402,2]
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := stepQ (nl := 15) (nx := s0_x_2) (decH s0_P_3 17 [0x800f700f8765432,0xfc00fb00fa00f0,285]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s0_d_4 : List (List Nat) := decS s0_W 1 [531]
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := stepQ (nl := 12) (nx := s0_x_3) (decH s0_P_4 12 [0xf900f876543210,721146]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)
def s1_T : Nat := 16782920098433788136
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5,6],[1,2,4])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64]
def s1_QM : List Nat := [2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := []
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := stepQ (nl := 0) (nx := []) (decH s1_P_3 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)
def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := decS s2_W 1 [8451]
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := stepQ (nl := 0) (nx := []) (decH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)
def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 2 2 4 5 15 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [258]
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := stepQ (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)
def s4_T : Nat := 1794711836636485864
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
theorem s4_s_1 : SliceProp true s4_R s4_T (255,4,[0,1,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_2 : SliceProp true s4_R s4_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_3 : SliceProp true s4_R s4_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
theorem s4_s_4 : SliceProp true s4_R s4_T (20560,3,[1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
theorem s4_s_5 : SliceProp true s4_R s4_T (12336,3,[0,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(65280,5,[0,1,2],false),(255,4,[0,1,2],false),(52428,3,[0,2,3],false),(43690,3,[1,2,3],false),(20560,3,[1,3],false),(12336,3,[0,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_5
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 18 [9007199523438672,4539883561484560,0x1031002101002001,0x2200213100203100,0x32210320032210,0x3112002001011002,12903842304]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,6,7,11,12],[1,2,4,8,9,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,64,128,2048,4096]
def s4_QM : List Nat := [2,4,16,256,512,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 18 18 511 6 9 512 35253226045953 18014398509481983 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf000f000f000f000,0xeeeeeeeeeeeeeeee,0xe0e0e0e0e0e0e0e0,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0x8888888888888888,0xecececececececec,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeaeaeaeaeaeaeaea],[0x3300330033003300,0x5500550055005500,0xee00ee00ee00ee00,0xeee0eee0eee0eee,0xbbaabbaabbaabbaa,0xc0f0c0f0c0f0c0f0,0xddccddccddccddcc,0xa0f0a0f0a0f0a0f0,0xf000f000f000f0,0x6666666666666666,0xfeeefeeefeeefeee,0xec00ec00ec00ec00,0xb3a0b3a0b3a0b3a0,0xd0c0d0c0d0c0d0c0,0xd5c0d5c0d5c0d5c0,0xea00ea00ea00ea00],[0xb0a0b0a0b0a0b0a0,0x3222322232223222,0x5444544454445444,0x1010101010101010,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0xfa00fa00fa00fa00,0xf500f500f500f500,0xeecceecceecceecc,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xfc00fc00fc00fc00,0xf300f300f300f300,0xeeaaeeaaeeaaeeaa],[0x2222222222222222,0x4444444444444444,0xfafafafafafafafa,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa00,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc00,0xf000f000f000f00]]
def s4_P_3 : List (List Nat) := [[0,1]]
def s4_d_3 : List (List Nat) := decS s4_W 2 [568584521236]
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := stepQ (nl := 0) (nx := []) (decH s4_P_3 2 [16]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_P_4 : List (List Nat) := [[0,1,3,6,18,19,2,4,13]]
def s4_d_4 : List (List Nat) := decS s4_W 22 [0x25305990953050a4,0x5461243461254561,0x45257045153012a9,0x412a951a0412580,0x53013a2530192a25,0x531c92395301b929,0x95304a12530d9492,0xa15305a125312e95,0x28a53017a2530696,17491972161]
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := stepQ (nl := 2) (nx := s4_x_3) (decH s4_P_4 28 [0x1460205140121030,0xe00f08037020256]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 22 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[0,1,2,6,4,3,5,26,19]]
def s4_d_5 : List (List Nat) := decS s4_W 38 [0x1253056126305094,0x5991263012aa5306,0x5045125304512630,0x91253051250512f9,0x6302ba4301924301,0xa430ca2430122979,0xfa0124ea0124302d,0x300b125301239796,0x963012e9530d9125,0x3012895963014928,0x1b43069143069125,0x43013b43012b4301,0x6b1255b01244b012,0x301c925301b92530,0x4125380125370125,71625026381168]
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := stepQ (nl := 22) (nx := s4_x_4) (decH s4_P_5 231 [0xf3103f00f38210f0,0xf510f02524101410,0x1302680125204610,0x2520510f710f3204,0xf720910f1810f016,0x1016610f0410fb10,82507628501014032,0xf1014010f4c10f1,72340189481997009,0xf031212f10f1312,0xf240120f2020f470,0x212220f120401700,0x4040213020f0320f,0x2521313101220f0,0x10103110f3420f01,0xe10f462060101010,0x1a00f23520f05023,0x32130202f10f0313,0x10f0420341041430,0x10f12620f7021218,0x50102020720f7109]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 38 = s4_d_5.length := by decide +kernel
def s4_P_6 : List (List Nat) := [[0,1,2,3,6,5,4,21,18]]
def s4_d_6 : List (List Nat) := decS s4_W 20 [0x7b53051253012095,0x1229530128b53012,0x3012ab539b012530,0x953012bb53012395,82525033088614696,82636201883554763,0x53012795301eb253,85449663150490642,50409397]
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := stepQ (nl := 38) (nx := s4_x_5) (decH s4_P_6 254 [0x1018010180120301,0xf310f6501014510,0x10f2452610f74041,0xfa10f1910f5810f7,0x16700f010121700,0x14101020a00fa10f,0xd10f0c10fb10f104,0xf800f010121800f1,0x2020ff10f0101e10,0x220f2030130120f,0xfb00f01013127101,0x32121210420f1320,0x141620f2120520f2,0xf032820f1720f314,0x101b20f01a20f920,0x20900f0720f900f,0xe20f20d20fc20f1,0x270101f20f203013,0xf0820fc00f101030,0x130f202020301030,0xe10f060230f20231,0x20710f132302320f,0x20430f23121330f,0x530f10810f130323,0xf1730f302630f012,0x301730f201010910]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
theorem s4_n_6 : 20 = s4_d_6.length := by decide +kernel
def s4_P_7 : List (List Nat) := [[18,19,20,21,22,23,24,25,26]]
def s4_d_7 : List (List Nat) := decS s4_W 1 [196900]
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := stepQ (nl := 20) (nx := s4_x_6) (decH s4_P_7 21 [0x10f300f876543210,0x10fe10fd10fc10fb,0x20f220f120f020ff,22027706611]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)
def s5_T : Nat := 9114861777597660798
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64]
def s5_QM : List Nat := [1,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 6 2 4 1365 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xdcdcdcdcdcdcdcdc],[0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0x2222222222222222,0x4444444444444444,0xa0a0a0a0a0a0a0a,0x5050505050505050,0xc0c0c0c0c0c0c0c,0x3030303030303030]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 15 [0x1319213092130433,0x4913625323913292,0x179306913059130,0x9302993028938713,45690922]
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := stepQ (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 15 = s5_d_2.length := by decide +kernel
def s5_P_3 : List (List Nat) := [[5,10,0,1,2,3,4,6,7]]
def s5_d_3 : List (List Nat) := decS s5_W 12 [0x21c940421402134,0x6021402154021d94,0x2714021f94021e94,0x11a40210a4802140,2]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := stepQ (nl := 15) (nx := s5_x_2) (decH s5_P_3 17 [0xf800f870065432,0xfd00fc00fb00f119,3584]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 12 = s5_d_3.length := by decide +kernel
def s5_P_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s5_d_4 : List (List Nat) := decS s5_W 1 [531]
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := stepQ (nl := 12) (nx := s5_x_3) (decH s5_P_4 12 [0xf900f876543210,721146]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)
def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5,7],[1,4,6])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32,128]
def s6_QM : List Nat := [2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_2 : List (List Nat) := []
def s6_d_2 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := stepQ (nl := 0) (nx := []) (decH s6_P_2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)
def s7_T : Nat := 3384506763443711736
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
theorem s7_s_1 : SliceProp true s7_R s7_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
theorem s7_s_2 : SliceProp true s7_R s7_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_s_3 : SliceProp true s7_R s7_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s7_B s2_B s2_L (by decide +kernel)
theorem s7_s_4 : SliceProp true s7_R s7_T (17476,3,[2,3],false) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,5,[1,2,3],false),(3855,4,[0,1,3],false),(13107,3,[0,2,3],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 23 [3299071819840,0x1110021310020010,0x2001021002101002,0x2100202100302212,0x1320032210220021,0x2003112032003022,0x311202200301213,0x220010110010010,0x2102002031003211,529]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,6,7,9,10,11,13],[0,1,2,8,12,14,15])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,64,128,512,1024,2048,8192]
def s7_QM : List Nat := [1,2,4,256,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 23 23 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xfff0fff0fff0fff0,0xf000f000f000f00,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc00,0xf000f000f000f0,0xf000f000f000f000,0xf300f300f300f300,0x2222222222222222,0x3300330033003300,0x8888888888888888,0x22aa22aa22aa22aa,0xf3f0f3f0f3f0f3f0],[0xfcf0fcf0fcf0fcf0,0xc0ccc0ccc0ccc0cc,0xcc00cc00cc00cc,0xeeaaeeaaeeaaeeaa,0xcc0ccc0ccc0ccc0c,0xc000c000c000c00,0xaa00aa00aa00aa00,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0x7700770077007700,0xdd00dd00dd00dd00,0xaa88aa88aa88aa88,0xccc0ccc0ccc0ccc0,0xf0fcf0fcf0fcf0fc,0xff0cff0cff0cff0c,0x33cc33cc33cc33cc],[0xf8f8f8f8f8f8f8f8,0xf2f2f2f2f2f2f2f2,0xccc0ccc0ccc0ccc,0xcf00cf00cf00cf0,0xff88ff88ff88ff88,0xf500f500f500f500,0xfaf0faf0faf0faf0,0xfc00fc00fc00fc00,0x30f030f030f030f0,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa,0x88f888f888f888f8,0x30fc30fc30fc30fc,0x33f033f033f033f0,0xccf0ccf0ccf0ccf0,0x222a222a222a222a],[0xff22ff22ff22ff22,0xff0aff0aff0aff0a,0x3f003f003f003f00,0xfc00fc00fc00fc,0x3330333033303330,0xf0c0f0c0f0c0f0c,0xff00ff00ff00ff0,0xcfcccfcccfcccfcc,0x300030003000300,0xc0c0c0c0c0c0c0c0,0xee88ee88ee88ee88,0x1144114411441144,0xc3ccc3ccc3ccc3cc,0xf800f800f800f800,0x700070007000700,0xf080f080f080f08],[0xf7f0f7f0f7f0f7f0,0xf888f888f888f888,0x7770777077707770,0x8f888f888f888f88,0xf200f200f200f200,0xd000d000d000d00,0xf020f020f020f02,0xfdf0fdf0fdf0fdf0,0x2e2e2e2e2e2e2e2e,0xee22ee22ee22ee22,0xf222f222f222f222,0xddd0ddd0ddd0ddd0,0x22f222f222f222f2,0x2f222f222f222f22,0xcc08cc08cc08cc08,0x3f303f303f303f30],[0x3f0c3f0c3f0c3f0c,0xcfc0cfc0cfc0cfc,0xfcc0fcc0fcc0fcc,0xf0ccf0ccf0ccf0cc,0x22a222a222a222a2,0xcecccecccecccecc,0xc4ccc4ccc4ccc4cc,0xa2aaa2aaa2aaa2aa,0xffa0ffa0ffa0ffa0,0x5f005f005f005f00,0xf0faf0faf0faf0fa,0x2a2a2a2a2a2a2a2a,0xffc0ffc0ffc0ffc0,0xc000c000c000c,0xff30ff30ff30ff30,0xcf00cf00cf00cf00],[0xf030f030f030f030,0xc0f0c0f0c0f0c0f0,0xaaa0aaa0aaa0aaa0,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xa000a000a000a00,0xa0aaa0aaa0aaa0aa,0xa0a0a0a0a0a0a0a0,0x3030303030303030]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 22 [0xb64419049400a684,0x419029441a064102,0xaa412a93b4419304,0x430aa41930aa4130,0x4b64159684415964,0xa4416b6415b06410,0x972a4121c7412a96,0x169b904126a2c420,320783614839044]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := stepQ (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 22 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[0,2,28,3,43,1,23,4,24]]
def s7_d_4 : List (List Nat) := decS s7_W 132 [0x517a0930517a2705,0x5c514c230517a305,0x209305ba27041230,0x17c230512306c5ba,0x5209300a51200a65,0x65119204952300a8,0x495104968541049,0x309c518c23051792,0x1230ac512302b512,0x85418a30518a2705,0xcc51bc230518a30,0x230dc57b23055123,0x51ec2305121a0651,0xc6521a3055421a30,0x29512029c95120f,0x2968541029651192,0x9202951200d70510,0x299a5110d230517,0x3a02951220d30512,0xb90295123030d512,0x250d04123040d512,0x54ca23058b230551,0x551da09305ca2305,0x58512b90d951da30,0x13065119230530d9,0x413060d541309b54,0x512703b51e92a975,0x54ea23051e923a0,0x3051e92890517923,0x5ab5ea2305514a2,0x130c9854130c9523,0x555a270445a3065,0x1930541930655a23,0x1923051193085169,0x5541930441193054,0x1706512596419230,0x512070d651706854,0x3051039685410396,0xbb65413a0654169,0x92a93513080d6541,0x12a97512a93fa517,0x3fa59517923595f9,0x1235951209359512,0x5123595512359854,0x551790930514a270,0x706a51272a417930,0xf92097051206a412,0x512304b51270cb5,0xa55120932a5125b3,0xd305123090d51232,0x930514a2039512a0,0x9305516930851690,0x399a516930c9516,0xb903954093039512,0x1309a51289039512,0x541236b5130db44,0x5512b90b0d541389,0xd0551389085130db,0xd5512d0d05512c0,0xfb512eb0c95123e,4745]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := stepQ (nl := 22) (nx := s7_x_3) (decH s7_P_4 111 [0x880d00f761065031,0x10f031910f56910f,0xf0d00fe00fa10fa,0xa00f07a10fb10fb1,0xf2d10fd10f22030,0xf8e10f20231312e1,0x120f2020ff10fb10,0x420f320f120f220f,0x20f2320f420f220f,0xf1010720f620f15,0xe10f220f10500f12,0xf620f03820f0720f,0xf07320f01820f920,0xa20f0f00f820f420,0xf24a20f2540f00f4,0xc20f010f0010f520,311823]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 132 = s7_d_4.length := by decide +kernel
def s7_P_5 : List (List Nat) := [[0,1,2,3,4,5,6,8,7,89,76,77,84,86,9,107],[55,90]]
def s7_d_5 : List (List Nat) := decS s7_W 109 [0xa5ba1230517a2305,0x495120496512300,0x496120930496127,0x4956123049864123,0x1230518a23051230,0x1202965121a3057b,0x1209302961270295,0x1230298641230296,0xf0d1230512302956,0x58b12305123001d5,0xb6412300b61ca230,0xd961da2305123050,0x8641230d96120930,0x51230d9561230d9,0x61209301b6111d23,0x6512321d4123051b,0x9b531d123051230,0xe927054130c05123,0xe92305641e923061,0x51230ab51ea23051,0x55a1230661230c9,0x66123041d55a123,0x7065119230511923,0x4123066120396512,0x566130685413065,0x1d30551d12305123,0x23759512a9375126,0x9512709951235941,0x3051792370612309,0x270512370fa61792,0x2370612093706f91,0x1237056123708641,0x6f912093061232a4,0x51230cb5f912305,0x30514a2309961237,0x951271d3099614a2,0x6120930996120399,0x416923051230599,0x303961381d041693,0x3986412303961209,0x9a5123039561230,0x4109305123055123,0x1233a064123091d6,0x41230bb61233a054,0x1d44130554123056,0x3b90512b1d04123a,0x8541230512b90412,0xd5612305c1d61305,0x5612305c961230d1,0x5612305fb612eb30,320546379282576]
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := stepQ (nl := 132) (nx := s7_x_4) (decH s7_P_5 825 [0xf810f710f0310f0,0x3030b10f3a10f91,0x313d10f0430c10f3,0xf0b10ff10f10e10f,0x4259220f120f020,0xf59020f010320f2,0xf3710f050520f42,0x720f02620f5020c1,0x320120fd10f810f1,0x920f02420f40820f,0xf2520f220f320401,0xf01910f0b10fa20,0xf3e20fd20fc20fb2,0xf31030f303030f20,0xf1230f0505050130,0x530f430f0f20f330,0xf01830f7902630f,0xa30f930f05905923,0xf0505053b20fb30f,0xe30f041d30f79c30,0xf30f30430f31c20f,77703603687722756,0xa30f1d20f240f04,0x30f7904f20f340f,0xf30303010101530f,0x4170817540f30440,0x86640f30740f640f,0xf010740f540f860,0x41840f6718940f84,0xf3a40f080c00f70,0x60b40f1940f076b4,0x9320201010376730,0x1032430129020201,0x40f12e40f1202040,0xf010f40fe40f29e,0x90250f320150f105,0x2550f0393350f12,0xf2391850f750f49,0x301493030750f35,0x79193920242850f3,0x1b50f02590198909,0xf324343030410f3,0x2031d50f303131c5,0xfe50f10202349204,0x1d00f040830f320,0xf0060f1f50f01201,0xf060f360f260f160,0x2c50f32021202460,0x760f660f01560f20,0xa60f960f2103860f,0xf091021032160f3,0x9360f260fe50fb5,0xf660f930f420f690,0xe60f1d60fc60f960,0xf520f060f892910,0xf0202a60f760fa3,0x2101010292460fd5,0x50f50070ff60f20,0x370f270f205170f2,0x70f470f560f02020,0x23870f770f670f5,0x12270ff60f031492,0x24040c30f620f202,0x9010a70f970f2020,0xf0170f370f070f23,0x3e70fd70fc70fb70,0x70f1201470f7f70f,0xf091570f8e70f209,0xf2180f053660f080,0x23760f891670fc00,0xf01a70f770f62010,0x280f380f3280fb70,0xf580f3480fe70f7,0x2053f70f01310638,0x110f1870f2320139,0x680f870f02024040,0x680fd70f03491013,0x780f0480f580f203,0xf02119980f880f69,0x101a80f880f69f50,0x80fb80f0780f1190,0x80f3960f180f169c,0xfd80f0510f080fc,0xfe80f0210a60f188,0x30f2190210401980,0x20261f80fb80f21e,0xf3f80f1610f31313,0xf808090f3131c80,0x42403c60f009119,0x250f01039040f202,0xf0913d60f216932,0xfa00f2040101029,0xf2d80f321030124,0xa00f3a40f1390fa0,0x103229181d80f321,0x90f89090f490f313,0x790f690f63b40f15,0xf606040740f940f,0x92990f460fa70f89,0x750f980f20990f0,0xf04290fa90f2a90f,0xf2550f101492e00,382506438632]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 109 = s7_d_5.length := by decide +kernel
def s7_P_6 : List (List Nat) := [[0,1,4,2,3,5,7,9,82,11,117,118]]
def s7_d_6 : List (List Nat) := decS s7_W 18 [0xd512302951230495,0xd9512300b51230e1,0x30c0512301b51230,0x51230651e9230512,0x3051237051230f1d,0x303951230995f912,0x5412305120930512,1249924686600]
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := stepQ (nl := 109) (nx := s7_x_5) (decH s7_P_6 362 [0x2910f810f01710f0,0x10fc10fb10fa10f0,0xf01020ff10fe10fd,0xf320f0202220f120,0xf720f620f520f420,72798731750021152,0xf10202c20fb20f02,0x2021f20f0e20fd20,0xf230f130f030f020,0x530f02021430f330,0x730f102121630f4,0x830f1210f0210f01,0xf1030310a30f930f,0xf1830fc30f010b30,0x40ff30f0e30fd30,0x40f240f140f30107,0x10f640f540f440f3,0x1017070107320f0a,0x40f1840f030740f3,0xf10c40fb40fa40f9,0x40f501010e40fd40,0x10f05150f050f02f,0xf835050505420fb,0x140f3550f450f135,0x40f3c30f0301650f,0x50f850f083750f07,0xf02c50fb50fa50f9,0xf010e50f4d50f750,0x60f83009350ff50,0xf440f3260f160f1,0x3030940090090136,0x60f4560f460f0830,0x960f1860f760f06,0xa60f460f840f060f,0xc10fd60fc60fb60f,0x30f10121520f800f,0xe60f101530f800f0,0xa60f560fd50f850f,0x20f6d10f070ff60f,0x70f64130fd20f616,0xfd30fb30f1604601,0xb60f4950fa40f940,0xf440f40370f270f,0xf192919070f1047,0x70f01770f01229f6,0xfb70fa70f970f18,0x4230f1720fc00fe1,0xf4a50fb40f1c00f,0x600f0d70fc70f1c6,0x80f140ff70f0e70f,0x919380f280f180f0,0xf600ff10f1b70f2,0xf330fe20f600f182,0xb50fc40fe30f1630,0x2919d60f660fe50f,50959]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 18 = s7_d_6.length := by decide +kernel
def s7_P_7 : List (List Nat) := [[23,4,24,25,26,27,28,29,30]]
def s7_d_7 : List (List Nat) := decS s7_W 1 [74500]
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := stepQ (nl := 18) (nx := s7_x_6) (decH s7_P_7 19 [0x20ff10f876543210,0x20f320f220f120f0,0x20f720f620f520f4,8]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)
def s8_T : Nat := 1930384845616847562
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (255,3,[1,0,2],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
theorem s8_s_2 : SliceProp true s8_R s8_T (13056,3,[0,2],false) := mkSlice (w := 8) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_3 : SliceProp true s8_R s8_T (20560,3,[1,3],false) := mkSlice (w := 4) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(52428,3,[0,2,3],false),(255,3,[1,0,2],false),(13056,3,[0,2],false),(20560,3,[1,3],false)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [1099511758896]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,128,2048,4096]
def s8_QM : List Nat := [1,4,16,32,256,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 511 6 9 512 35253226045953 18014398509481983 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0x3030303030303030,0xf000f000f000f000,0xcf00cf00cf00cf00,0xfcccfcccfcccfccc,0xeeeeeeeeeeeeeeee,0x5500550055005500,0xc0c0c0c0c0c0c0c0,0xf000f000f000f0]]
def s8_P_4 : List (List Nat) := []
def s8_d_4 : List (List Nat) := decS s8_W 2 [0x715305216045]
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := stepQ (nl := 0) (nx := []) (decH s8_P_4 0 []) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 2 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[0,1,2,4,5,3]]
def s8_d_5 : List (List Nat) := decS s8_W 8 [0x9042130095218305,0x521044213045211,85613753462432083]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := stepQ (nl := 2) (nx := s8_x_4) (decH s8_P_5 42 [0x1010101010101010,72921879166324752,4383113473]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 8 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[0,1,4,5,6,7,8,9,10]]
def s8_d_6 : List (List Nat) := decS s8_W 1 [135940]
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := stepQ (nl := 8) (nx := s8_x_5) (decH s8_P_6 15 [0xf8716504310120,11]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)
def s9_T : Nat := 3378314219465354978
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s9_B s2_B s2_L (by decide +kernel)
theorem s9_s_1 : SliceProp true s9_R s9_T (255,3,[2,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_2 : SliceProp true s9_R s9_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
theorem s9_s_3 : SliceProp true s9_R s9_T (17476,3,[2,3],false) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(65280,3,[0,1,2],false),(255,3,[2,0,1],false),(3855,3,[3,0,1],false),(17476,3,[2,3],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [1100048498736]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,10,11,13],[3,4,8,14,15])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s9_QM : List Nat := [8,16,256,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 31 7 5 32 1108378657 34359738367 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_5 : List (List Nat) := [[0,2,1,3]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [205060]
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := stepQ (nl := 0) (nx := []) (decH s9_P_5 4 [12816]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)
def s10_T : Nat := 1880844493789993498
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (51,3,[0,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(51,3,[0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16]
def s10_QM : List Nat := [1,4,32,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 2 5 32 33 1023 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P_3 : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [8451]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := stepQ (nl := 0) (nx := []) (decH s10_P_3 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)
def s11_T : Nat := 434041037028460038
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (15,3,[0,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(15,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4]
def s11_QM : List Nat := [1,8,32,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 2 4 16 17 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := stepQ (nl := 0) (nx := []) (decH s11_P_3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)
def s12_T : Nat := 241509215155913562
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (51,3,[0,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,4,[2,1,3],false),(52428,4,[0,2,3],false),(51,3,[0,2],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268435488]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,6,8,9],[2,5,10,11,12])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,64,256,512]
def s12_QM : List Nat := [4,32,1024,2048,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 31 6 5 32 34636833 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P_5 : List (List Nat) := [[0,1,2]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [205060]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := stepQ (nl := 0) (nx := []) (decH s12_P_5 4 [513]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)
def s13_T : Nat := 241768090014772940
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,1,17)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,8,[0,3,4,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (252645135,8,[0,3,1,4],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
theorem s13_s_2 : SliceProp true s13_R s13_T (1431655765,7,[1,2,4,3],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
theorem s13_s_3 : SliceProp true s13_R s13_T (16711935,6,[1,4,0,2],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
theorem s13_s_4 : SliceProp true s13_R s13_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
theorem s13_s_5 : SliceProp true s13_R s13_T (168430090,5,[1,3,4],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
theorem s13_s_6 : SliceProp true s13_R s13_T (808464432,5,[0,3,4],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
theorem s13_s_7 : SliceProp true s13_R s13_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
theorem s13_s_8 : SliceProp true s13_R s13_T (983055,3,[0,1,4],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_9 : SliceProp true s13_R s13_T (855651072,3,[0,4,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_10 : SliceProp true s13_R s13_T (5570645,3,[2,1,4],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
theorem s13_s_11 : SliceProp true s13_R s13_T (11141290,3,[1,4,2],false) := mkSlice (w := 1) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_12 : SliceProp true s13_R s13_T (252641280,3,[0,3,1],false) := mkSlice (w := 16) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_13 : SliceProp true s13_R s13_T (15728880,3,[1,4,0],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_14 : SliceProp true s13_R s13_T (1347440720,3,[1,4,3],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_15 : SliceProp true s13_R s13_T (83887360,3,[1,4],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
theorem s13_s_16 : SliceProp true s13_R s13_T (286326784,3,[2,3],false) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
theorem s13_s_17 : SliceProp true s13_R s13_T (13369344,3,[0,2],false) := mkSlice (w := 18) s13_B s3_B s3_L (by decide +kernel)
theorem s13_s_18 : SliceProp true s13_R s13_T (3342336,3,[0,2],false) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(858993459,8,[0,3,4,2],false),(252645135,8,[0,3,1,4],false),(1431655765,7,[1,2,4,3],false),(16711935,6,[1,4,0,2],false),(4294901760,6,[0,1,2,3],false),(168430090,5,[1,3,4],false),(808464432,5,[0,3,4],false),(50529027,4,[0,3,4],false),(983055,3,[0,1,4],false),(855651072,3,[0,4,2],false),(5570645,3,[2,1,4],false),(11141290,3,[1,4,2],false),(252641280,3,[0,3,1],false),(15728880,3,[1,4,0],false),(1347440720,3,[1,4,3],false),(83887360,3,[1,4],false),(286326784,3,[2,3],false),(13369344,3,[0,2],false),(3342336,3,[0,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_18
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 194 [0x10600500010f0011,0x131200300d004002,0x3201200e00c00202,0xb0101160210150,0x1016021316020115,0x702031603101102,0x21102131000900a0,0x6030312032212031,0x1011201011002001,72925110861836624,0x1012021010031111,0x1003131101021602,0x1313210322100203,0x1021216032111042,0x1003231103212122,0x211100102100200,0x231021010211001,0x1012000003001104,0x212100213150420,0x5021211040131021,0x1103201003012132,0x211150201160211,0x1031010221021215,0x1001001104213102,0x2200410321210201,0x221030211010132,0x1601013202004321,0x2212210101150103,0x6020015010310043,0x1001002111602021,0x432213220202150,0x1032321031131021,0x2021004012102004,0x1200313100202110,0x1043121221042210,0x4213122104003112,0x310100430211210,0x1030121026032011,0x4112002004213002,0x1320220310312210,81069338193432641,0x1004321002104102,0x541102310310323,0x2331121010110020,0x1002104002112004,0x1310210322110421,0x32121021011021,0x3232104022102004,0x3201200303100412,0x1221041332121041,0x2102123132103102,0x212102210432202,0x3110221032110221,0x1022104133232104,0x210300321210421,0x3221232131043110,0x2131104213022105,0x1313210403211200,9292046320947250,0x2103103212103101,72394057484149523,0x1053221230331052,0x3103105013102113,0x321323210401311,0x231032121210231,0x4312022105213101,0x2212200430211200,0x1042140131031043,0x3104105433113103,0x310310643311401,0x3121231031053110,0x3105302121023105,0x1102310532102212,0x1032110231054332,0x6432114013104105,0x2310542212321310,0x1131041052131332,0x1023213106035433,0x531212303310532,0x1041053221230131,0x1022106503114013,0x200412200200323,0x2143221231041132,0x3103104223132005,0x311310310421402,0x1053242131331050,0x3211024104332112,0x2321212410632212,0x3221210231063210,0x2005321023233105,0x212321310313203,0x1032143121231053,0x3133103213102123,0x321212310321212,0x1051332121231051,0x3233105213103233,0x300323210521313,0x3321221043020120,0x3132103103232104,803]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,9,10,11,13,14,15,17,19,20,22,24,25],[0,1,4,5,8,12,16,18,21,23,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,512,1024,2048,8192,16384,32768,131072,524288,1048576,4194304,16777216,33554432]
def s13_QM : List Nat := [1,2,16,32,256,4096,65536,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 194 194 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xf0f00000f0f0000,0xff000000ff000000,0xff000000ff0000,0xffaaffaaffaaffaa,0xccffccccccffcccc,0x3300330033003300,0xffffccccffffcccc,0x5555000055550000,0xaa00aa00aa00aa,0xffaaaaaaffaaaaaa,0xafafaaaaafafaaaa],[0xfff0fff0fff0fff0,0xaaaa0000aaaa0000,0xff0fff00ff0fff00,0xffaa0000ffaa0000,0xffccffccffccffcc,0xfff00000fff00000,0xf0f00000f0f00000,0x3333000033330000,0xf0f0c0c0f0f0c0c,0xff000000ff00,0xffffff00ffffff00,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xffaaff00ffaaff00,0xaaaaaa00aaaaaa,0xaa00aa00aa00aa00],[0xff00aa00ff00aa00,0xfff0f0f0fff0f0f0,0xfa00fa00fa00fa,0xffffaaaaffffaaaa,0xccff0000ccff0000,0xffff0000ffff00,0xf0000000f0000,0xf0f0fff0f0f0fff0,0x5500550055005500,0xffccccccffcccccc,0xeeeeeeeeeeeeeeee,0xff550000ff550000,0xff00aa00ff00aa,0x5555550055555500,0xf0f0f000f0f0f00,0xf3f0f3f0f3f0f3f0],[0xf000ff00f000ff00,0xf000f000f000f00,0xaaaaaa00aaaaaa00,0x2222222222222222,0xaaaa0000aaaa,0xff00cc00ff00cc00,0xa0a0aaaaa0a0aaaa,0xa0a0a0a0a0a0a0a,0xf0a0ffaaf0a0ffaa,0x55000000550000,0xaf00aa00af00aa,0x5550555055505550,0xfffff0f0fffff0f0,0xafafaeaeafafaeae,0xff00cc00ff00cc,0xcc00cccccc00cccc],[0xbbaabbaabbaabbaa,0xffcc0000ffcc0000,0xff55ff00ff55ff00,0x3300000033000000,0xfafa0000fafa0000,0xfaf00aa0faf00aa,0x303000003030000,0xf0f0a0a0f0f0a0a,0x5555444455554444,0xffaa00aaffaa00aa,0xfffaaaaafffaaaaa,0xffaaaa00ffaaaa00,0xfcfc0000fcfc0000,0xffaacc88ffaacc88,0xf3f00000f3f00000,0xffff3300ffff3300],[0xccccffccccccffcc,0xff0fff0cff0fff0c,0xcfcfcccccfcfcccc,0xaaaa8888aaaa8888,0x33000000330000,0x3f0f33003f0f3300,0x3333330033333300,0xfff00000fff00,0xf0f0ff00f0f0ff00,0x505000005050000,0xf0000000f000000,0xf0f0ccccf0f0cccc,0xf5f50000f5f50000,0x5050555050505550,0xffa0ffaaffa0ffaa,0xff55aa00ff55aa00],[0x3322332233223322,0x3333222233332222,0xff050000ff050000,0xee00ee00ee00ee00,0xf0f0fafaf0f0fafa,0x88aa88aa88aa88aa,0xff33ff00ff33ff00,0xaf0faa00af0faa00,0xfff0ccc0fff0ccc0,0xaaaaa000aaaaa,0xf0a0a0a0f0a0a0a,0xeecceecceecceecc,0xddddccccddddcccc,0xf0ff0000f0ff0000,0x5555505055555050,0xaaaaffaaaaaaffaa],[0xfffafafafffafafa,0x5505550055055500,0x4455444444554444,0xff00f000ff00f000,0xfcffccccfcffcccc,0xffcc0000ffcc,0xcc00ff00cc00ff00,0xffffaa00ffffaa00,0x55aa55aa55aa55aa,0xf0a00000f0a0000,0xffaa5500ffaa5500,0x5500ff005500ff00,0xffaaeeaaffaaeeaa,0xaa000000aa0000,0xfafafa00fafafa,0xfffaf0f0fffaf0f0],[0xbbaa3300bbaa3300,0xff0aff0aff0aff0a,0x5f0f55005f0f5500,0xf0f0a0a0f0f0a0a0,0xeeeecccceeeecccc,0xc0f0c0c0c0f0c0c,0x5454545454545454,0xff00f000ff00f0,0xddccddccddccddcc,0xcceecceecceeccee,0xaaffaaaaaaffaaaa,0x8caf88aa8caf88aa,0xfffaff00fffaff00,0x55550000555500,0xaaa00000aaa00000,0x5550000055500000],[0xffaaff88ffaaff88,0xff0f0000ff0f0000,0xffafffaaffafffaa,0xf0f0c0c0f0f0c0c0,0xaf00aa00af00aa00,0xcccfcccccccfcccc,0xffaa0000ffaa,0xff005500ff005500,0xbbaa0000bbaa0000,0xbbbbaaaabbbbaaaa,0xcccceeeecccceeee,0xfff00000fff0,0xf0a0aaaaf0a0aaaa,0x2f2f22222f2f2222,0x55ff000055ff00,0xaaafaaaaaaafaaaa],[0xaf00ae00af00ae,0x5550505055505050,0xeeee0000eeee0000,0xff22ff22ff22ff22,0xdd00dd00dd00dd00,0xfa00fa00fa00fa00,0x55ff000055ff0000,0xfc00fc00fc00fc00,0x5150515051505150,0xff00ffaaff00ffaa,0xfffcccccfffccccc,0xbbaaaaaabbaaaaaa,0xf0f0f000f0f0f000,0xee00ee00ee00ee,0xafaaafaaafaaafaa,0x3330333033303330],[0xafaaaa00afaaaa,0xffafaaaaffafaaaa,0xfa000000fa0000,0xfff0aaa0fff0aaa0,0x5555aaaa5555aaaa,0xff05ff00ff05ff00,0xeeee0000eeee,0xffff5500ffff5500,0xf0f0fffaf0f0fffa,0xffeeccccffeecccc,0xafaaaaaaafaaaaaa,0x3303330033033300,0xaaaa00aaaaaa00aa,0xdddd0000dddd0000,0xaaff0000aaff0000,0x5544554455445544],[0xaa00ff00aa00ff00,0xffffffccffffffcc,0xcc55cccccc55cccc,0xffa0aaaaffa0aaaa,0xfafa00fafafa00fa,0xf0f0aaaaf0f0aaaa,0xfcfc0000fcfc,0xccddccccccddcccc,0xa0a00000a0a0000,0xfaaaffaafaaaffaa,0xf0fafafaf0fafafa,0xfafafa00fafafa00,0xfffa00aafffa00aa,0xfff0faf0fff0faf0,0x5505550455055504,0xccffcc00ccffcc],[0xaeafaeaeaeafaeae,0x88aa888888aa8888,0xfafaaaa0fafaaaa,0xe0e0e0e0e0e0e0e,0xffff2222ffff2222,0xc8fac8fac8fac8fa,0xfafac8c8fafac8c8,0xfffa0000fffa0000,0xfca8fca8fca8fca8,0xf0f03000f0f0300,0x3322000033220000,0xfc54fc54fc54fc54,0xababaaaaababaaaa,0x5550fff05550fff0,0xabab0000abab0000,0xafaa0000afaa0000],[0xaaaf0000aaaf0000,0xf000fa00f000fa,0xf0faaaa0f0faaaa,0xf5f5f0f0f5f5f0f0,0xaaa0aaa0aaa0aaa0,0xaa0aaa00aa0aaa00,0xff54ff54ff54ff54,0x7755000077550000,0x5555110055551100,0xaa22aa00aa22aa,0x3330000033300000,0xffff00aaffff00aa,0xf0fff000f0fff00,0xa000aa00a000aa,0xffeeffeeffeeffee,0x1111000011110000],[0xf3f3f0f0f3f3f0f0,0x300030003000300,0xfc00fc00fc00fc,0xf0fff0f0f0fff0f0,0xaa00aaaaaa00aaaa,0x555aaaaa555aaaaa,0xff05cc04ff05cc04,0xfffafaf0fffafaf0,0xf00fff00f00fff00,0xf0f5f5f0f0f5f5f0,0xe0e0eeeee0e0eeee,0xff002200ff0022,0xccffcceeccffccee,0xccfeccfeccfeccfe,0xfefeccccfefecccc,0xfffa00fafffa00fa],[0xff0a0000ff0a0000,0xff0a0a0aff0a0a0a,0xaaffaa00aaffaa00,0xfca8ffaafca8ffaa,0xf0f0fffcf0f0fffc,0xccdd0000ccdd0000,0x3f2f33223f2f3322,0xf0a0f3a2f0a0f3a2,0xffaaf0a0ffaaf0a0,0xff03ff00ff03ff00,0xfaaaff00faaaff00,0xfff0aaaafff0aaaa,0xff0faa00ff0faa00,0xfff05550fff05550,0xfcff0000fcff0000,0x4455000044550000],[0xc0f00000c0f0000,0xfcf0fff0fcf0fff0,0x555f0000555f0000,0xc0f0ccccc0f0cccc,0xff0aff00ff0aff00,0x5f0055005f005500,0xaaaaaa88aaaaaa88,0xff00ee00ff00ee,0x5555554455555544,0xf0f0f0c0f0f0f0c,0x1100110011001100,0xf2f2f2f2f2f2f2f2,0xfffafffafffafffa,0xf0a0f0a0f0a0f0a,0xf0faf0faf0faf0fa,0xfafaf0f0fafaf0f0],[0xfffcfffcfffcfffc,0xf0c0f0c0f0c0f0c,0xffcfffccffcfffcc,0x8888aaaa8888aaaa,0x2323222223232222,0xf0f000f0f0f000f0,0xfaff0000faff00,0xfa00c800fa00c8,0xfa32fa00fa32fa,0xfbfa3300fbfa3300,0xfffaffc8fffaffc8,0xfffafa00fffafa00,0x5050000050500,0xc4f5c4c4c4f5c4c4,0x50a055aa50a055aa,0x55cccc0055cccc],[0xaffaa000affaa,0x5f0a55005f0a5500,0xaf05aa00af05aa00,0xf0a0ff00f0a0ff00,0xfcf00000fcf00000,0x8caf8cae8caf8cae,0xfafaeeeefafaeeee,0x4f5f44444f5f4444,0xaeafaaaaaeafaaaa,0xaeaf0000aeaf0000,0xef0fee00ef0fee00,0xeeff0000eeff0000,0xf200f200f200f2,0xffaa2222ffaa2222,0xddd0ddd0ddd0ddd0,0xfff22222fff22222],[0xffcdccccffcdcccc,0xfafaff00fafaff00,0x3b0a3b0a3b0a3b0a,0xaa55aa00aa55aa00,0xaf0fae0caf0fae0c,0x55aaaa0055aaaa,0xffff3322ffff3322,0x55004400550044,0xa0a0a2a2a0a0a2a2,0xfcecffeefcecffee,0xfc00ff00fc00ff00,0xf0aaffaaf0aaffaa,0xfaa00aa0faa00aa,0xa0a0aaa0a0a0aaa0,0x3ab00aa03ab00aa,0xff55cc44ff55cc44],[0xfaf0cae0faf0cae,0x5454fcfc5454fcfc,0xafaa0f00afaa0f00,0xf000a000f000a,0xf000aa00f000aa,0xb0a0bbaab0a0bbaa,0xaaaa2200aaaa2200,0xb3a0bbaab3a0bbaa,0x33ff330033ff3300,0xfff0ffccfff0ffcc,0xff22ff00ff22ff00,0xffffaaa0ffffaaa0,0xfafaffaafafaffaa,0xffaaffa0ffaaffa0,0xccefcceeccefccee,0xff500000ff500000],[0xaaaa0000aaaa00,0xf0f00000f0f00,0xccaaccccccaacccc,0x88aaaaaa88aaaaaa,0xffffeeeeffffeeee,0xf0f0fefef0f0fefe,56075093029632,0x5ff000005ff0000,0xffff00faffff00fa,0xff00fa00ff00fa,0xfafafffafafafffa,0xf500f500f500f500,0xfffffcfcfffffcfc,0xcc88ffaacc88ffaa,0x3333303033333030,0xaaffaa00aaffaa],[0xccccffeeccccffee,0x5500000055000000,0xf0f05000f0f0500,0x3322330033223300,0x33002200330022,0xffcceeccffcceecc,0xdd00cc00dd00cc,0x7755330077553300,0xaaa0fff0aaa0fff0,0xcfcccfcccfcccfcc,0xa8a8a8a8a8a8a8a8,0xaa88aa88aa88aa88,9570295239278626,0xf0c0ffccf0c0ffcc,0x2222000022220000,0xaaaaa0a0aaaaa0a0],[0xaaa00aa0aaa00aa,0xfcccffccfcccffcc,0x3322222233222222,0xddddddccddddddcc,0xfafa0000fafa,0xffff0f00ffff0f00,0x33fa00fa33fa00fa,0xfbfa0000fbfa0000,0x3b0a00003b0a0000,0xf0a33220f0a3322,0xf0a00aa0f0a00aa,0x5aaaa0005aaaa,0xf0afffaaf0afffaa,0xafffaa00afffaa,0x50fa000050fa0000,0x5550aaa05550aaa0],[0xff05ffaaff05ffaa,0xf3f0ffccf3f0ffcc,0xff50cc44ff50cc44,0xf0a0e2a2f0a0e2a2,0xf0a0a2a2f0a0a2a2,0xc4f5ccccc4f5cccc,0xdcffccccdcffcccc,0x8caf88888caf8888,0x4050444440504444,0xc8faccccc8facccc,0x4c5f44444c5f4444,0xfcacffaafcacffaa,0x3a300aa03a300aa,0xfaafffaafaafffaa,0x55a555aa55a555aa,0xeafaeeeeeafaeeee],[0x8faf88888faf8888,0xaaafaf00aaafaf00,0xaaafafaaaaafafaa,0x33aa000033aa0000,0xffaa1100ffaa1100,0xff55ee44ff55ee44,0xeeaaee00eeaaee00,0xbbaa1100bbaa1100,0xff55ee00ff55ee00,0xf0e0ffeef0e0ffee,0x1f0f11001f0f1100,0xfff01110fff01110,0xeeeee000eeeee,0xffe0ffeeffe0ffee,0xff0d0000ff0d0000,0xff2fff22ff2fff22],[0xdf0fdd00df0fdd00,0xfff02220fff02220,0xddd00000ddd00000,0x2f0022002f0022,0xdd0ddd00dd0ddd00,0x3705000037050000,0xc8fafafac8fafafa,0xfafffa00fafffa,0xccfeccccccfecccc,0x3333003233330032,0x405040404050404,0xff0acc08ff0acc08,0xffceccccffcecccc,0x55aa000055aa0000,0xf050a000f050a00,0x550f5500550f5500],[0xaa0faa00aa0faa00,0x357000003570000,0xffaafca8ffaafca8,0xffaa0302ffaa0302,0x54fcfc0054fcfc,0xf0f03020f0f0302,0xf0f0f3f2f0f0f3f2,0xffafffaeffafffae,0xfffafcf8fffafcf8,0xf3a2f0a0f3a2f0a0,0x33aa00aa33aa00aa,0x50fff00050fff0,0xffaf0000ffaf0000,0xccaacc88ccaacc88,0xf0e0c0c0f0e0c0c,0xf3f2f0f0f3f2f0f0],[0xfcfeccccfcfecccc,0xff555500ff555500,0x3ab000003ab0000,0xcc55cc44cc55cc44,0x5f0f5d0c5f0f5d0c,0x5050a0a05050a0a,0x5500aa005500aa,0xfeaafc00feaafc00,0xabaa0300abaa0300,0x5150f3f05150f3f0,0x505aaaa0505aaaa,0x5505ff005505ff00,0x4455cccc4455cccc,0xf3f0a2a0f3f0a2a0,0xfff0ffaafff0ffaa,0xc0f0c0e0c0f0c0e],[0xff0f5500ff0f5500,0xf3f05150f3f05150,0xf00aa000f00aa,0xfaaaa000faaaa,0xddd0ccc0ddd0ccc0,0x88aacccc88aacccc,0xff540000ff540000,0xffabff00ffabff00,0xff545454ff545454,0xababab00ababab00,0x5454ff545454ff54,0x5566556655665566,0x5f4f55445f4f5544,0x33ffcc0033ffcc,0xbfafbbaabfafbbaa,0x8faf88aa8faf88aa],[0xf3f0c0c0f3f0c0c0,0xfbfaaaaafbfaaaaa,0x80aaaaa080aaaaa,0x33aa330033aa3300,0x330f3300330f3300,0x5550777055507770,0xaaaf888caaaf888c,0xfffaeeeafffaeeea,0xa222a000a222a,0xafaa8c88afaa8c88,0xff0fcc00ff0fcc00,0xf000cc00f000cc,0xffa0ffa2ffa0ffa2,0xfaaafbaafaaafbaa,0xffaa8888ffaa8888,0x9999aaaa9999aaaa],[0xcc33ff00cc33ff00,0xfcf0ff00fcf0ff00,0xccf0ccc0ccf0ccc0,0x5455444454554444,0x5050550050505500,0xfcf0ccccfcf0cccc,0xff23ff22ff23ff22,0xdc00dd00dc00dd00,0xdcdc0000dcdc0000,0xefcceeccefcceecc,0x50ff000050ff0000,0x505ff000505ff00,0x3320332233203322,0xffa00000ffa00000,0xab00aa00ab00aa,0x55f5000055f50000],[0xbbabbbaabbabbbaa,0xaa55aaaaaa55aaaa,0xccf0ccccccf0cccc,0xe0f0e0e0e0f0e0e,0xf4f5f4f4f4f5f4f4,0x5455545454555454,0xf3f0f0f0f3f0f0f0,0xfe00fe00fe00fe,0xfefe0000fefe0000,0x11ff000011ff0000,0xffee0000ffee0000,0xee000000ee0000,0xff110000ff110000,0xffeeff00ffeeff00,0xf0f0e0e0f0f0e0e,0xff00ee00ff00ee00],[0xff00ffeeff00ffee,0xff11ff00ff11ff00,0xeee0eee0eee0eee0,0xe0eee0eee0eee0ee,0xeeeee0e0eeeee0e0,0xefefeeeeefefeeee,0xeeeeee00eeeeee,0xeeeeee00eeeeee00,0xeeee00eeeeee00ee,0xee00eeeeee00eeee,0xf2f20000f2f20000,0xff220000ff220000,0xdd000000dd0000,0x22ff000022ff0000,0xf0f02020f0f0202,0xff002200ff002200],[0xd0d00000d0d0000,0xffddff00ffddff00,0xdd88dd88dd88dd88,0x7777222277772222,0x2f222f222f222f22,0xddddd0d0ddddd0d0,0xff222222ff222222,0xdddddd00dddddd00,0x2222ff222222ff22,0x22ff222222ff2222,0x32003200320032,0x3232000032320000,0xfac8fac8fac8fac8,0xc8c8fafac8c8fafa,0xfffffa00fffffa00,0xfeccfeccfeccfecc],[0xfaff0000faff0000,0xff00fa00ff00fa00,0xccccfefeccccfefe,0xff00fffaff00fffa,0xfa00fafafa00fafa,0x3302330233023302,0xfdccfdccfdccfdcc,0xaff00000aff0000,0x3333020233330202,0xff000a00ff000a,0xfdfdccccfdfdcccc,0xfff5ff00fff5ff00,0xeecc0000eecc0000,0x1133000011330000,0xfaf00000faf00000,0x3333220033332200],[0xf0f0a000f0f0a00,0xddffccccddffcccc,0x50f0000050f0000,0x54fc54fc54fc54fc,0x55ff44cc55ff44cc,0xbb33aa00bb33aa00,0x55ff50f055ff50f0,0x55ff550055ff5500,0xccaaccaaccaaccaa,56221121917730,0xf3f2f3f2f3f2f3f2,0x3333332233333322,0xf0f0f0a0f0f0f0a,0xccee0000ccee0000,0x3311000033110000,0xf0fa0000f0fa0000],[0x3333002233330022,0xf0f000a0f0f000a,0xffddccccffddcccc,0xf0500000f050000,0x33bb00aa33bb00aa,0xff55f050ff55f050,0xddcc0000ddcc0000,0x2233000022330000,0xddccccccddcccccc,0x3333110033331100,0xccccddccccccddcc,0xf0f0f5f0f0f0f5f0,0xeeffcccceeffcccc,0xa8fca8fca8fca8fc,0xaaff88ccaaff88cc,0x7733550077335500],[0xaaffa0f0aaffa0f0,0xa0f00000a0f0000,0x5000550050005500,0xffeeffccffeeffcc,0xee00cc00ee00cc,0xfa00f000fa00f0,0xddccffccddccffcc,0x5544ffcc5544ffcc,0x5555ff005555ff00,0xaaaaff00aaaaff00,0xfcfca8a8fcfca8a8,0xffccaa88ffccaa88,0xccff88aaccff88aa,0xff33ff22ff33ff22,0xf0ffa0aaf0ffa0aa,0xffaaaa00ffaaaa],[0xff00aaaaff00aaaa,0xf0fff0faf0fff0fa,0xffccffeeffccffee,0xcc00ee00cc00ee,0xf000fa00f000fa00,0x3300332233003322,0xffccddccffccddcc,0xfcfc5454fcfc5454,0xffcc5544ffcc5544,0x3300bbaa3300bbaa,0xf00afaa0f00afaa,0xdd00cc00dd00cc00,0xd0d0c0c0d0d0c0c,0xffddffccffddffcc,0x3311330033113300,0xeeccffcceeccffcc],[0xa8a8fcfca8a8fcfc,0xaa88ffccaa88ffcc,0x5f550f005f550f00,0xffa8ffa8ffa8ffa8,0x5757000057570000,0x3ff000003ff0000,0xfffc0000fffc0000,0xfc000000fc0000,0xff030000ff030000,0xfffcff00fffcff00,0xff00fc00ff00fc,0xff00fffcff00fffc,0xfcfcfc00fcfcfc,0xfcfcfc00fcfcfc00,0xfcfc00fcfcfc00fc,0xfc00fcfcfc00fcfc],[0xaabb0000aabb0000,0xf0f30000f0f30000,0xffccf0c0ffccf0c0,0x33003000330030,0xaaaaffeeaaaaffee,0xf0f0f3f0f0f0f3f0,0x88aa000088aa0000,0xccffc0f0ccffc0f0,0x3000330030003300,0xff55ff44ff55ff44,0xf0ffc0ccf0ffc0cc,0xf000f300f000f300,0xdd00ff00dd00ff00,0xbb00aa00bb00aa,0xf300f000f300f0,0xccc0fff0ccc0fff0],[0x3f330f003f330f00,0x3033000030330000,0xdddcdddcdddcdddc,0x5555555055555550,0xaaaafffaaaaafffa,0xccccfffcccccfffc,0x2322232223222322,0x5f5500005f550000,0x3333030033330300,0xc00cccc0c00cccc,0xdddddcdcdddddcdc,0xff55ff50ff55ff50,0xffccfcccffccfccc,0xccffccfcccffccfc,0xf500ff00f500ff00,0xafaf0000afaf0000],[0xfa00ff00fa00ff00,0xececeeeeececeeee,0xa0aaaaaaa0aaaaaa,0xafafafaaafafafaa,0xa0a0a0aaa0a0a0aa,0x2222332222223322,0xfafaf0fafafaf0fa,0xcceecccccceecccc,0x2233222222332222,0xeeffeeeeeeffeeee,0x2200222222002222,0xfcfffcfcfcfffcfc,0xfefefefefefefefe,0x3232323232323232,0x500050005000500,0xfffffafafffffafa],[0xcececececececece,0xffff0a0affff0a0a,0xfaf0faf0faf0faf0,0xffffffaaffffffaa,0xf5f0f5f0f5f0f5f0,93458488382720,0xfffffff0fffffff0,0xa0aaa0aaa0aaa0aa,0xf0000000f00]]
def s13_P_4 : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := decS s13_W 10 [0x941ddd504093d3e5,0x576d5a9209695505,0x510dc94a155000d1,0x21d324d5023a1cad,0x7d6955021cad5502,0x5935d1e0d5029]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := stepQ (nl := 0) (nx := []) (decH s13_P_4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 10 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[0,1,2,7,3,18,23,12,4,107,196]]
def s13_d_5 : List (List Nat) := decS s13_W 240 [0x91d416082fb145d6,0x29043ac9a60b986d,0xc4ba362904ba39a6,0xd629040939a6292b,0x1d43196290431996,0x62904319edd62909,0x1953d6290dad4319,0x2904319fdd629043,0xdcb4136060ed4136,0x9a601edcb4136034,0x4093e99a600b43e9,0x4d61356009359a50,0xa5a600b59419a603,0x4093ac9a600b419,0x13ddd6034d596416,0xca6059628d416064,0x72d413ca60592a41,0xca44d602ed641360,0x60413ca3ed602a41,0x409ba3602e3e4093,0x356231d09355231d,0x24093f3e602094ed,0xd415e2d79a94150,0x416e2dc984150792,0x20d2416e2d63da92,0xd5608215ed560ead,0x1f2d5ed5602fb1f2,0xda9416c9816a5502,0x5082fb1e1d607920,0xd20d241620da9417,0x56013d21503d6063,0xa9216956013d2fb1,0x4e6040d21695629,0x6a9221d135602135,0x214cf96a921356ed,0x560a9214cf96040d,0xc92fb136a92169e9,0x350a607900d13560,0xed6c9a921356c981,0xf0d1314e6c921357,0x69561aa921695602,0x6082096956000d21,0x921524e6a9216957,0x21560a9218ed560a,0x3608135e0d608a7d,0xd135da60234efb1,0x3544e6061351c600,0x135602fb09356021,0xa9213555d6a92f0d,0x9235d156a9209355,0xc560a92ea141d60a,0x6c92b2135602b212,0xb2182d562b216957,0x3cc602b2165d5602,0x56038d213560c921,0xc921549638dc9213,0x49608a00d135610d,0x613ccda608a5915,0x13cc57605921cc56,0x93cc5605961cc566,0x4e560093cc576020,0x1699ed576021695,0xd616956616957496,0x496086d615496000,0x209695496061576d,0x1549600969574960,0x606165d549605999,0x5d154960591549da,0xa415059409495063,0x60f1d4a41360a6d4,0x94a135604a214cf9,0x94a416c94a13550c,0xd604a641696010dc,0xaed169604a216903,0x57604a61695604a2,0x8a4a5941604a169,0x23d5504a2ea141d6,0x50241b6d64e6c913,0xd7a416048d20d41,0x6024173d6960ead2,0xa16989602173d695,0xf962ba169895624b,0xc92189560218958d,0x956074e21695610d,0x5c97a13550209698,0x8a41355d6c91353b,0x502d68c216939560,0x2139576d6c92139,0xa154d60209693956,0x10d2bed136010d23,0x356023a164d02d60,0x2d594168d6020969,0x960594112d68d607,0x24324d602094c3f,0xd560221d69319629,0x84e21d3562902324,0xdf96290243ced602,0x61324d5629023ce,0x74d413601324d576,0x96074d2414c60f1d,0xd58df96074d214cf,0x60221d131c6021a0,0xcb1351c6094e2135,0x5d602ded21d3dc60,0xf95c75d60cb13f97,0x6033d2a4e1f96013,0xf9775d60613f975d,0x550592b4e1f96013,0x55c9214b55c9219b,0x10d2154d56c92093,0xcad502164d502d60,0xd5059413e0d60241,0x24093eed605941e0,0x9355020978d3560,0x560209c4e356250d,0x596151c602d4e693,0x1576d606151c5a60,0xa6086d2155a60592,0x969543d6216935c,0x50c602096950c602,0x2096988d56026c69,0x4e5602096992d560,0x2093f4e5602093e,0x905e3560c6d09355,0x15605951d2156020,0x209315e56059a7d2,0xe1360209db92d560,0x9921335e6099225,0x55e550245efad136,0x5ca5996f0d135021,0xd605999155a69913,0x99635d16059135e0,0xd5a605915e0d5059,0xd2198d5a60996198,0xed3560297d355084,0x60265e093560209f,0x93eed560209375e5,0x2d6041312dca6020,0x920d4161a08a5911,0xca608a20d41508a5,0xd20d6416072d5941,0xca602ed596416072,0xd20d64160594112d,0xdca6064185e360ea,0xbd41ca44d6041385,0x44d600bd413ca620,0xa44d3ed600bd41ca,0xd604195e3ca6041c,0x7d3a5e602ea09341,633941421064777]
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := stepQ (nl := 10) (nx := s13_x_4) (decH s13_P_5 226 [0x510310f0b0f310f1,0xc0f015251b0f310f,0x13c0f03c0f1c30f2,72340177216931333,0x50f106120f103101,0x350f02350f10403,0x40f1009109140408,0x1409242419190501,0x901023040101194,0x35c0f5c0f141e00f,0x70710102e00f204,0x20140106c0f6c0f1,0x306c0f7160206030,0xf07c0f27c0f4010,0x10f08420788c0f8c,0xfe00f5b00f01071,0x39c0f17c0f9c0f9c,0x5ac0f34503890f02,0xf2150ac0f80192,0x30323bc0f230313b,72340907515493391,0x201010101020606]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 240 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[0,1,2,3,7,11,4,12,18,16,15,5,17,14,24,33],[23,60,21,19,63,20,268,9,29,107,64,83,341,98,81,102],[66,196,13,22,38,230,383,199,32,254,65,295,331,200,44,237],[286,289,297,303,319,34,332,58,395,404,75,202,209,210,52,213],[214,220,226,45,253,255,261,267,273,277,278,287,301,305,309,310],[316,317,77,42,344,367,368,369,394]]
def s13_d_6_0 : List (List Nat) := decS s13_W 229 [0xa94a1d1508a1d155,0x21bd1560b5e24150,0x4a1d150c5e241508,0xb1604a24d5e1604a,0x50241e5e50794a41,0x24093a8d60f5e241,0xfd13560241fd1360,0x135604a1d0935021,0xe5622fd13550206e,0xc92495d136021316,0x413d6d6026e24136,0x560c9241336e7c92,0x56e24136046e213,0xd991356064133fd6,0x1356066e213560a5,0x6099b5d13560276e,0x4fd2416b8d8a9241,0x32bd5086e2413608,0xd602496e136043bd,0x82145d560824145,0xa92416082fb1ab57,0x63da9241ab704fd,0x3945d60245fd1396,0x370213945d560241,0xfd2413606fdc9241,0xe135602135a6e606,0xa60b991d413602b6,0x95962a41708c4139,0xe629024c8d31970b,0x641c8d3602413c6,0xac9a629022a43ac7,0x9702bc413ac70413,0xa31972960d22a431,0x2a409ba372922a4b,0x9a629022a4ba3702,0x2bc4ba13704ba13,0x199a729022a40937,0x29043199a6290243,0x431972902bc43197,0x62a431972902d8d,0x1972902a43197729,0x43195c7290cb2a43,0x604131996d62902a,0xed4136091d41319,0x53d606bc41319702,0x90243e99a7041319,0x6d7290244bd39a72,0x91d2413729024139,0x372902413edd7290,0xad24136290dad241,0x79a729064139a70d,0x90cb4139a7290413,0x35c9a70cb4139a62,0x29034d2413729041,0xd2413702cbbc4137,0x2cbd8d41372901e,0x3fdd7290241353d7,0xb22a43e97290241,0xc9a70241d6e3e970,0x2a4093e970413e9a,0xd70413e99ab0d702,0x2413e9702413e996,0xa706413e99a7091d,0xdbc43e970413e979,0x7034d2413e97025b,0x3596d602413e953d,0x59a6091d21356021,0x1356013579a60613,0x56026bc1357034d2,0x62bc1350a626bc13,0x228d13560213553d,0xa0935602b7d13560,0xe6e60c5d40935022,0x60e8d26413702413,0xd24130a706bd2413,0x7e9a7024f6e350e8,0x7fd24139a7024130,0x15a6086d91d24160,0xfd91d24137091d24,0x39a600b24139a707,0x606bd6413606bd41,0x6419a5a60596419a,0x139a600b64139a70,0x602470d139a700b4,0x40939a50409139a,0x26bc417034d64136,0x13600b2bc4137059,0x60c6d64136028fd4,0x922a41702409301d,0x1705924153d600b5,0x2a415a71a05962a4,0xd7072d2415a600b2,0x2d6413700b241353,0x13606b7d41361a07,0x62a413ca70628d4,0x7dea13602a413ca6,0xac702409317e602b,0x3d243197022a4093,0x356027e241362908,0xb83d2413707bd21,0x197037e7bd241370,0xd4ba136231d4ba13,0x35762631d1356231,0x70231d40936231d1,0x641eb70b98bd6413,0x902439fd1970b959,0xeb72924ba319eb72,0x20935eb602409ba3,0x1eb700b8bd241370,0x24094ed3600b5924,0x2d16024093aceb70,0x6021393d56079842,0x8a92416e2d079841,0x2416e2da92415e2d,0x136020d24150820d,0x92413d5d6e2dc924,0x41f2d60821f2d56c,0x50241f2d47e60a92,0x241f2d5602d91f2d,0x9816a56021f2d550,0x16a6079a9416a607,0x5608241e1d60c984,0x816a5da60821e1d,0x416a75082fb16a57,0x16a7020da92416a9,0x241afd5063da924,0x4157e607961d2416,0x56061d2d915061d2,0x5061d2155061d241,0x61d6415061d7a41,0x41e1d396061d4175,0xfd36021e1d395602,0x6021bfd3f960241b,0x641e1d36c92136a5,0xe1d356041e1d3760,0x7e5601e1d3576061,0x35021377e5602136,0x5041afd75046c9bd,0x6da92415046c6a0c,0xa92416082193d56e,0x82c7d156013d]
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := stepQ (nl := 240) (nx := s13_x_5) (decH s13_P_6 1234 [0x2302303030303030,0x1010210210c10f23,0x242020203010102,0x303030103030302,0x30b906049010603,0x4010121219050f01,0x14011c5010101010,0x1010201010101040,0x90e9101010101010,0x12c0f0229702c0f1,0x14a107907914a129,0xb90202521202012,0x1bac90101ba7101,0x1a91a914213c0f01,0x1a920965920291a9,0xa94348a014140094,85907837333113476,0x8059059059040a92,0xf5c0f0380fa9590,0xf45c0f81591096c,0xa081806c0f80182b,0xf2c9c0f4b61801e,0xf1ea8a5c0f598abc,0x6016c0f6190f6190,0xb8cc0f2c060164b0,0x142592cdc0f0a904,0x90f9c0fa9418184b,0xf30315a15915914c,0x40a92020ec0f1ec0,0x241a9cc0f141218,0xf2814ba92016168a,0x12c420843a0f09c0,0x914d90f0bc0f28,0x18a390104d90fa93,0xf8a39081a9ea084,0x90fa9434304014e9,0xf5a102814ea014e,0x20fc0f84231061fc,0x23910610d0f5a10,0x8041cc0f4800d0f8,0xcfa1243c041dc0f4,0x24ca94c020208a83,0xa1423b0f2020a908,0x808216014c4123cf,0x3040431481841801,0x1a943431404014a9,0xa1843d0f81401080,0x4134d0f15a101015,0x913414104d0f8130,0x141484015c41241a,0x2121242121212125,0x103d0f1018018281,0x14134141a9091018,0x4201416141415b09,0x944943c0f140241,90705397482012993,0x9141645b091414,0x944a6c40090140a4,0xc014147c04034144,0xa9290f3ca94097c6,0x8144cea81414a941,0xf3d0f17d0fea591,0x409d0f4d0f10108d,0x160a90a918d0f013,0x890141a91492125,85586451127343193,0x1414494140109134,0x17c09abd0f0ad0f,0x6a14a90104140427,0xd0f1014241dd0f8c,0x8cbd0f101dd0f2a,0x120921fd0f0ed0f1,0xe0f080591818912,0x9127d0f021818981,0xf202402412342423,0x16342124942081e0,0xe0f02592128149c2,73625504533520673,0x3e0f018011e0f059,0x591890240189c21,0x28901893e0f14e0f,72340221155354000,0x1ca015e0f010101,0xe0f01010101a7e0f,0xa0201010798e0f15,0xe0f109a0799e0f1c,0xae0f10169606907,72340177315492161,72340172838076673,73201361290661652,0xf01caee0f6b0101,0x17e0f0490120795e,0x40e910101016b010,81349214872862223,0xe0f1fe0f0101046b,0xee0f010f0f0be0fa,0xf0f0799a0791f0f1,0x10108e0f1f0f1010,0x3032092320301009,0x203232023203202,0x202502012020202,0x2106b16907020202,0x2990f0420990f040,72341272349712448,72903123379695873,19]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := decS s13_W 247 [0x5087a155082c7d15,0xd60a97a415059215,0x241cfd50a9241cf,0x3d2d9150813d2156,0xd2155013d2415601,0xb70821503dbb7013,0xa9241bb7082fb15b,0x362902f8d436063d,0x2f8d13560792f8d1,0x1387e68230d13560,0x136a9230d4136024,0x60a7e24136097e24,0xabd4136a92413d7d,0x9570a92413b7e702,0xb92fb13570b98216,0x26b437082bbd1360,0x3708250d41372908,0x821309d60a926b41,0xba13660da9241360,0x729079843197a924,0x413197079a941319,0x5708213c0d570c98,0x21db195708216919,0x957094d213195708,0xa9413197602fb131,0xa92413608213c7e6,0xd136082d7e136dfd,0x8213dbd57a924cb,0x71d570821db71d57,0x602413dbd602fb13,0x40d241370213dbd5,0x1360f1d824137079,0x9a9241357040d2d9,0x16957040d2413572,0x708221d135729082,0xa921356298a92135,0x13560840d2135729,0x40d2a4d136040d2,0xbd136040d2413f97,0x970a92413f97024e,0xd213f972908214cf,0xd6040d213f960840,0x8214cf960213f9ef,0x13f970821ffdf960,0xe7e213f960880d2,0x13f96082ebd13f97,0x608a9213f9702ebd,0x213f90c60a9213f9,0x24160a924136ed70,0xe40d24137033d40d,0x18e60208e41360f7,0x7024fb13e9708413,0x169e957a92413e95,0x57094d213e957082,0x9213e95702fb13e9,0xfb136a9213e9568a,0x5707981350a70792,0xc9821357079a9213,0x470d137c98213560,0xa707900d41360798,0x84130a7079a94130,0x370a9241328e70c9,0x24137ed70c9a9241,0x2135602fb13560c9,0x9136082f0d1360a9,0x70fbd21356000d2d,0xe4fb1370a9241db5,0x5702f6dfb1360200,0xda921357000d2413,0x570a9213503d7063,0x27b1695708992169,0x616957081b4d5508,0xa71a08216957082,0x821695770821695,0x7b1db570a9216956,0xd56082fb1db57082,0x708261db5708218e,0x921db5608a921db5,0xd1356021db50c60a,0x3570810e1356080c,0x2abd1356082abd1,0xe135608220e1357,0x13570992fb136022,0x60a9992135708996,0x2fb13da6082c4d35,0x35da708135da0a70,0x60821330e570a921,0x503dd4d7021330e5,0x1357021351c60213,0xa92fb1357094d26,0xb13570200efb1357,0x7026fb1357051d2f,0x2f0d135702fb1357,0x213571aa92135608,0x56000d213560800d,0x57a9213576082093,0x9a92156038ea9213,0xd35504aa92135705,0xa608aa92413702e7,0x70a92135b608413c,0x1355d60a9241355d,0x5d61a59a92416024,0xa92ea4137a924135,0x141d6082ea140e60,0xc60a92ea136082ea,0xd4137602ea130,0x948e36a941370a6,0x41760a9240936024,0x60a92f6d13659a92,0x7d2413704a59241,0x7d241303d7063d,0xe41370a9241358e7,0x3d241319d70a9268,0xe435082f6d1db606,0x2415088e24150278,0x13702b7a415e6d2b,0x2b24ba13602b26b4,0xb2412c62b4131976,0x41370792b2135702,0x702b2416960c92b2,0xb21695602b241695,0x5da702b992135702,0x162b21357602b213,0x8a2b241370592b24,0x4093602b24e7d360,0x1502193d549602b2,0x61d21ec5061d2a3d,0x241496061d413b50,0x49607ad914950a6d,0x2c7d1549607a415,0xaa3d149507a15495,0x9d43607a1ec49507,0x6079229d13629022,0x241398e60229d135,0x350e6230d1354960,0x970b9213cc570241,0x59414960b9216954,0x9729026b434970b9,0x319cc570250d4134,0x970213c0d5497021,0x3195497021691954,0x707960e241370991,0x4134972902412c49,0x960241370e60f1d2,0x14cf9496021370ef,0x97080d213f949702,0x12c549602412ce94,0x35497079213cc602,0x60c9213549707961,0xdc924137c9213549,56]
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := stepQ (nl := 240) (nx := s13_x_5) (decH s13_P_6 1294 [0x3030302030203010,0x203f0f2f0f301010,0x312f0f010101290,0x10101023f0f2f0f3,0xa020f40f01901190,0x60c80f02030aa0a,0x239022a023903901,0x9019296010190190,0x96691326ac219011,0x219567960321211,0x2092907900903202,0x1945621915969590,0x79102195ba020242,0x2391032020219290,97117182584977721,0x3201950191031519,0x1216392019315059,0x2390121216691369,0xa39239202a503920,0xf4f0f02a6396162,0x102135656022a35f,0x202a07f0f6f0f150,0xf07f0f5024f0f120,0xf28f0f029202c80,0x920239023951535f,0x5193919563923903,0x6563965135791079,0x569f0f20399f0f03,0x1920239206560256,0x39af0f2063907039,0x9571945194562426,0x5021940519539423,0x20256562af0f3920,0x1202390392065390,0xa794020398f0f020,0x2097920800f2fa2f,0xf21bf0f026fa2020,0xf020130aa2020e20,0x20292e20f202bf0,0xb2bccf0f1791912,0xcf0f6cc51213201,0x1910cc12120b1013,0x1f1c90b1191496b1,0x1201800f02021000,0xb10a6910a1bc0a79,0xcc16130796910320,0x323011931001f496,0x1f1501016921202,0x5163021902120101,0x1010931379119319,0x307432316161bc0,0xf3e901b5a2013403,0x1f0301f413e9201,0xf30303dc20832194,0xfe9bf0f4f0f30601,0x1f241437013dc201,0x632701f02801f170,0x1010190321612301,0x191070101960190,0xf5191031011910fa,0x321901f215451320,0x1f10101019141210,0xb2ec901f10cf0fa0,0x7410101cc2320230,0x13d917c901207301,0x1305125323d9d01f,0x9e01f12021450f35,0x15a1011b10101011,0x201f2f01f1715315,0x1f2011f0310f01f1,0x401f0202153ec030,0x1fc01010e01f181,0xf3030101010dc1fc,0x303010303020211,0x210101010120161,0x101012011f101a12,0x309303009010092,0x2601692161610379,0x11f2319690190690,73835642603118739,72621785390077458,0x1fc0101010121012,0x320793210790103,0xa020616102010101,0xa14179603941213a,0x202021201263132a,0x1021020592096009,0xc9411f20411f1009,0x9200d16109000d21,0xe9049e9494126e90,0x410711f21010d232,0xdc913202811f12,0x492021010d12101,72341273970344450,0x9012323201010102,0x230302329030106,72341895139828481,0x20ba02070aa02012,0x1291292290602020,0x9696190f6ac62129,0x5650757507010910,0x91210920190194,0x920920910969671,0x5202192457502752,0x1703411f14240656,0x230c9bc09911f109,0x1c9a11f16911f7a,0x11f160717a01300d,0x1f617ac11f1bac9b,68273]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := decS s13_W 205 [0x9241497038d24136,0x6000d6d9136010dc,0x6413cc60596d9149,0x16954970413cc760,0x4960416957497064,0x7041697496064169,0x6415497000d64135,0xcc608a6135497059,0x70213ccda6099213,0x613cc5602613cc5,0x13cc5760213cc577,0x95497021699ed560,0x27b1695497099216,0x9549602616954970,0x9602169574970616,0x213550e60169574,0x7d549602139d5496,0x60991311d4960211,0x613549702182d549,0x49602165d5496099,0x613549da702c4d35,0x3574960592154960,0x35497000d6135661,0x5059615496084d61,0x209354960591549,0x9417496009357496,0xd413606409349605,0x600b594149608a00,0x141d49608a594149,0xb502409a8e3602ea,0x218993d56040933,0xb8ef9602193d3956,0xd36c9213fa560213,0xa0794a416026b4b3,0x20d241604a7a415a,0x1360794a3a13604a,0x794a413704ae5d4,0x3f9604a2413f9729,0x9704acb413604a21,0x94a13560794a413e,0x311d60c94a413607,0x3604a1358b604a41,0x4aa2d413604a6d91,0x4169604a24169570,0x95604a64135704a2,0x4a13511d604a216,0x13503d704a135da6,0x604a2aed135704a2,0x604a1357604a6135,0xa4a6413704a59641,0xea13608a4a413608,0xd60791323d5604a2,0x323d5da60c941323,0x3396099213395701,0x241b6dc8e602409,0x1b6d60241b6dd8e6,0x60797a4189607924,0xd7a4150a6d24189,0xe56048d7a4189602,0x230d138956021380,0x41f8e3602e8e4136,0xd360b92169895702,0x24173d35702d9173,0x173d3602173d3560,0xd19704173d376064,0x241309e6024189f5,0x389729026b438970,0x4ba1389570250d41,0x89c0d72ba1389562,0x241698919702413,0x91957021389c0d57,0x90241349d7021698,0x3897290241892c72,0x214c89f960f1d241,0xe97080d21389f970,0x1892ce970241349d,0x2c56021349d56024,0x60c9213895702189,0xc9241897c9213895,0x89702190e356010d,0x21cd413570264169,0x9519e6021cd41360,0x7702616989570216,0x2159d35602169895,0x9d35602139d89560,0x5602117d89560216,0x218982d56021329e,0x9d35609961389570,0x5602165d89560217,0x21cd135602c4d389,0x9389560592189560,0xd608a59241897020,0x9339e602ea18941,0xe413609c7a415024,0x35606b4133b60249,0x60791353b60797a1,0xa6d21356aac92135,0x413da60c97a41360,0x41360c94133b607a,0x360997a413602cd2,0x8d7a135603cd7a41,0x135601353ba0e604,0x560991353b60997a,0x2135b0e603cd213,0xa135da602cd21356,0x2135601353bda607,0x5503cd7a1356059e,87041398763001761,0x2093ec5024093ec6,0xa4093508a4133b60,0x89d6041369e3b607,0x6b1d1389d606413,0xb1d09350592b1d15,0xd41509906d135602,0x56079e2135609ce4,0xcd241396099e4d13,0x213560289e413604,0x137c92135bb604cd,0x921399d602cdc924,0x99e6021399dda609,0x3602135a9e602135,0x24b9e136026b432d,0x1695602a9d409360,2498]
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := stepQ (nl := 240) (nx := s13_x_5) (decH s13_P_6 1273 [0x109a11f109102021,0xa20200a010c11f49,0x9209024920249020,0xf12092091492120,0xd11f25102092183,0x907b31091302090a,0x21507a7bd11f094,0x520d10911f175121,0x2021f0d915020d51,0xb2221fd95020d58b,0x8b1012321f01018,0xf423e91218b2421f,0x71947621f43e9521,0x9821f22b413301f0,0xf010d32ba21f9b24,0x21f0621f22b02b21,0x3202427020212b2c,72340650375262320,0x30d0424503711f14,0x1e21f032811f1412,0xe21f2d901070107,0x21f2ab1ec20d7a2,0x28b1213ab30d024,0xa5ec02821f012b21,0x1f129b3105020200,0x249031f9bab30222,0x1f2108321f232020,73220812932448690,0xd21020101c21f01,0xf0140d0101010214,0x21d11f0a79201800,0x6a00902290102020,0x92417b497902020,0x301010101010202,0x901401c392039013,0x1f01ca0101016916,72340177133109539,0x1201012010101021,0x65751711a1331f27,0x7920256572431f65,0x171510720292702,0x1f1060d50d121291,0x60d50d1015901073,0x201071010101720,0x7e90172102102101,0x1831fe9161210710,0x3931f717251831f3,0xf20707070701a31f,0x71450f027370db31,0x151060d50d721210,0x31f7931f15101010,0x102b31f30450f01a,0x5170d02070202015,72480700528132353,0x15010e31f2171012,0xbb0101bb01010426,0x103213104bb01214,0x1012010230102120,0x1ca01010102041f,0x141f01010231f101,0x6a09a0791a241f79,0x7012010106a141f0,81391417236139920,0x41f165593341f212,0x3991590201535324,0x90d70f913f909971,0x2641f90d120541f,0x1f23145102020212,0x1f103145541f2034,0x9907199641f20244,0xf752399f90331f71,0x210741f245202431,0xd3101017991f917,0xd1607013493f905,0x31f841f104916bb6,0x831f13070841f37,0x941f701017121715,0xf032013b31f23753,0x20313023070d2a41,0x1021430301303070,0xf932453101314103,0x521510107013131,0xa41f18a0d2013017,0x7027034180d01020,0xb23201010102e31f,88669028645863692,0xdb3b0490b9db0101,0x40490b9303030b91,0x1db01010429013b0,0x5040313450401410,0x101013b040303040,0x503232040101db0,72427241220604161,0x20b95013b9010b95,0x90101043b0429023,0x6101010101db012,0x1010203050323204,72340205302976528,72906434211480577,0x2150140101205015,0x9070050f01010101,0x750105010b9015b,0x1010106101010129,0x91099b90301050f0,618132600424741]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := decS s13_W 250 [0x9c641370599c6416,0x33960641355d608a,0x30d13395629230d4,0x3395725cd4133962,0xb9216939578c241,0x6b433978c2133956,0x60250d4133972902,0x339c0d72d9ba1339,0x7021339c0d570241,0x4133970216939195,0xf1d241339729c92,0x339f970214c39f96,0x9241339e97080d21,0x9570c9241b9d397c,0xc921339560c92133,0x33960c92413902d7,0x2b2d43396024c4d,0x93396242d133956,0x57099641339702d9,0x6169395702409339,0x3957021693957702,0x13982d5709921c9d,0x7709961339570992,0xc4d3395609913395,0x395a702093395602,0x6241339ca608a241,0x936cd602ea13941d,0xd7024093c9e60240,0xd2135602409339c3,0x41360d9d641360d9,0xe9e24159d370d9e2,0x10ae360f9e241360,0xd3d6024131ae6024,0x529230d355024093,0x3a1354d72925cd43,75937923600944274,0x64d70c923a1302d7,0x92bed1360c923a13,0x33ae5602412ae50c,0xd50b926931957021,0x79b95941643197c2,0x169370b964169370,0x70b9616935708c24,0x21693570b9169357,0x560216935b0d708c,0x602093550b951d13,0x95941370b959415a,0x1708ab95941608ab,0x4112d7072db95964,0x70594168d50b9596,0x93c2d50b9641385d,0x392d624134ae5240,0x26b41f4d3702409,0x17c3729026b47c37,0xd241f4d360250d4,0xf4d360217c309d66,0x57024097c3624ba1,0xc6919570217c3c0d,0x70217cdb19570217,0xe319570215ae3195,0x56021f4d356021c0,0x21c0e3560217cdb,0x7c35b6099217c357,0xd6026b413e9d7021,0xb43c1d70241c1df5,0x250d413c1d729026,0xc0d5724ba13e9d60,0x136ae19570213c1d,0xd702169c1d195702,0x41d0e660d02413f5,0x36026b41f9d6026b,0x50d41362960d26b4,0x6024ba13f5d760d2,0xd4ba136026b4093,0x19702410fd319725,0xf5d1977290243f5d,0x29026b43a0d70413,0xd43629026b43fc7,0x729027ae43629025,0x39ae7028ae50d413,0x6d250d4360250d41,0x414b6026b419b601,0xac5702126d55026b,0xd024132c7021693,0x37cd660dc9241366,0x37292d9ba3502409,0xba132c7024ba1fed,0x6937c924ba136024,0x2ba169357024ba1,0x4093f96024093fc6,0x32c19702093f9502,0x2902469319729024,0x3195629026931957,0x290244c31970221d,0x197629024c319f97,0x7606413c0d6c9413,0x241324d60413c0d,0x3c0d560416931977,0x1957013c0d576061,0x21324d56021324d,0x93195702131951c7,0x5701693195770616,0x1e0e356021e0e319,0x956051d213195702,0x4093f0e5051d131,0x13bae760413aae76,0x972907974d413704,0xd213f96074d2413f,0xae7074dcb4136074,0x41a0d2c72902413c,0xf1d2413a0d72902,0xa0df9602414ca0d6,0xd213a0df970214c,0xfc7033d241a0d608,0xd2413fc70f1d2413,0xf970214cfcf96080,0x213fc57080d213fc,0xce9729028cd35099,0x24179d372902432,0x137290241dae3729,0x413fae70eaef1d24,0xc702410be360f1d2,0x99cb413629024131,0x351c70221d169360,0x702cb16935729021,0x21d3dc502169355c,0x2d57099221d13602,0x99cb13562902138,0xbe213560991355c6,0xd1357021352be601,0xe221d135702ded21,0x2155001e21356001,0xd702a4d10ad5033d,0x14c35c7290241375,0xf96080dcb4136024,0x241f90ad6033d241,0x241f96080d641360,0x75d70241f95a6059,0xb14c3f97290213f9,0x970214c3f95c702c,0xb13f9629021358df,0x80d13f95c6080dc,0xd21f95033d213f96,0x75d6021f90ad5033,0x2614c3f970213f9,0x213f960214c3f977,0x96021358df9603be,0xd13f976080d613f,0x3f96024be13f9608,0x5a505921f9505921,0x50595be2416021f9,0x2416be5011e4105d,0x7be350d1d4126d50,0x2d35059d1d415041,0xe97028be1350409d,0x413e91c7024179d3,0xe9570213e951c702,0x1ec924136021382d,0x9cd60c924139cd72,13181971]
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := stepQ (nl := 240) (nx := s13_x_5) (decH s13_P_6 1171 [0x920d41f49020490,0x29909902060d41f2,0x1f29100900999010,0xf9029032e41f12e4,74344718230821264,0xa0f0312d80f0d80f,0x2990f92032321234,0x2524502392392513,0x99023f9399109939,0xf41f490199010990,0x90101089010f41f1,0x1010101010109908,0x51f3232182189120,0x1203102151f02300,0x2151f12801010992,0x299009210120101,0x9059089202096092,0x9018928059020185,72340188123107445,72638449827512577,0xf990c96060aa0601,0x29351fb9251f2251,0x1f1602451f2907a0,0x60692351f699945,0x2910229129160629,0x910290c40f0c40f1,72794550061666818,0x83a21212193a2931,0x292102912920101,0xf02904ae80f01291,0x4a10291651f01e80,0x1f651ff90f02751f,0x3208901010129075,0x2126691326512610,0x9790190090320191,72692237028361618,0x416320323021957,0x9145630119319532,0x6710910092609601,0x5927109109696ac,0x3701037037541195,0x59010460690cb016,0x161ac20705690801,0x1b96036960606060,0x96071691306b90f0,0x3730230303010162,0x1406960690596310,0xf060380f08059189,0x801310890590380,0x190d0107541f3169,0x90d107641f325a0f,0xa0f82018910893a0,0x1951f01028b0d200,0x1f6063ab51fa51f0,0xd51f06c51f0602a5,0x129059b0de51f089,0x59bacb010a90f040,0x59097cb59951f090,0x50402a90f0405902,0x50f0701207cb7301,0x9061ff51fbab51f6,0x191061f02f51f021,81084653776736786,0x7261f1161f271201,0x56572361f6565751,0x7397199270279202,0x261f72393f90161f,0xf245202361f75202,0x3213231992034461,0x9252405239239250,0x6971371991023213,0x16913061e90f0603,0x241097109012070,0x1f5020522a22a504,0xf661f0120a51f256,0x1f0130231761f561,0x2901023a0313276,0x502902a5205861f2,73467185175997008,0x510aa01041310401,0x20502906313861f2,0x5a0129101061010,0x1097109012010203,0x5040241028903132,0x9010401020390390,0xf1640f0720203903,0x1f0750239a61f961,0x1f02b0d050739296,0x39461f370f041a6,0x2392029206050204,0xb61f394020205396,0x7a80f07520702020,0xf07502d61fc61f39,0xf02b0d0507392c61,0x80f041c394219d61,0x540204039741f41,0x5396239201950206,0x2020e61f39402020,0x880f020299a0390,0x201302020880f02,0xf10601012910202,0x99199169199183]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := decS s13_W 239 [0x32c50a7026132c57,0x2c700b24132c7021,0x792b2d3502470d13,0x2138b7c9242d1350,0x6079592156010dc9,0x79219b560792155a,0x921356079214b560,0x9356c921350a61ac,0xd57c921357607920,0xdc9213570c921354,0x570c9213502d7010,0x1354d560c921364d,0x2d610dc921356c92,0x921364d56c921350,0x41da61a07959416c,0xca60796419b60592,0x60c92419b6079413,0x2413e0d70c92414b,0xe0d602413e0d60c9,0x6c941370a6c92413,0x9240936024099be3,0x4d7010d24154d60c,0xd24137016d24135,0x10d24131ad7016d1,0xd6010dc921311d70,0x41302d7024164d02,0x24131ad02d7016d2,0xd70c921311d02d70,0x2d3da5016d241364,0xbe62b2d42d35502b,0xb2d3c3d502b2d43a,0x16935702b2d35502,0x1356021693577026,0x15a6099135760996,0x362d913ca50592d9,0xd13bbe60231ef0d1,0x502d909392d602f0,0x1ea2d413602cbe37,0x4d3602409352d604,0x7047b131c609941b,0x409693570641351c,0x416937064131c602,0x36024091693700b2,0x51d47b1360240969,0x135b60a7d2413570,0x1370599924160996,0x599964160599964,0x413e0d60996415a6,0x55a7099413e0d606,0x8a5921357059241,0xa2155a608a592156,0x5ca60261385d5708,0x357020935da62413,0x409acd3602409acd,0x3d602409392d5702,0xbcd61356020935c,0x215f7d60bcd13576,0x356020935f7d6059,0x991351c60991b4d,0x1351c6027b1351c7,0x570dbe216935707b,0xe16935702ebe1693,0x7020ce16935702fb,0xb4d3570216931ce5,0x169b4d357706169,0x693570251e169357,0x6169351c7061e21,0x1351c701693571c7,0x2ad021351c70251e,0x351c7061e21351c7,0xc0a7061351c60261,0x57013571c6021351,0x616955a705926169,0x76d7086d26135702,0x70213576d6026135,0x169357700b216935,0x69361a2616935726,0x216933ad602f0d1,0x5743d721693570a7,0x702169570c702169,0x9169357020969357,0x3577020969356020,0x60c6d61356026c69,0x28fd13560c6d1357,0x2ce602f0d1301d60,0x2133ad01d602135,0x501d602093501d77,0x6051d99135602093,0xdb82d5609913ccd5,0x56051d27b1357021,0x8d1db56051d7b13,0x57051d2133ce5702,0x4ce21357051d2613,0x560a7d261357051d,0x59261db570a7d213,0x93db5605921db560,0x99290d13c9d7020,0xce6099290d1382d7,0x4d99213dc7021355,0x56099213dc4ad709,0x2fad13602117d69d,0xd135702fad135099,0x992136ce57099208,0x7d57094d21c9d560,0x82d54ad6094d2132,0x7021327d54ad7021,0x921357099217ce35,0x5a60599921560599,0x602135e0d6099215,0x996135761a996135,0x9961560599961357,0x5a609961355a7059,0x606135e0d6099615,0x2f0d136099135e0d,0x4b56099219b56099,0x992162d35709921,0x92093569913570a6,0xc357609909357609,0x579984d135760996,0x65d350a7026165d3,0xda60592135da7021,0x602155ada6059215,0x19b5da602f0d13da,0x35da70214b5da602,0x5984d215602162d,0x155a6084d21355a7,0x602635d1357084d2,0xd59261570592155a,0xd60592635d157086,0x9235d15605921503,0x55a70261398d5705,0x26f0d1356026198d,0x1ef0d13572135ca5,0xc602093543d6023,0x6026c350c6020935,0x9acd3560209357cd,0xd560209388d56020,0x59218d4160209392,0x94137024112d5a60,0xa0641312d71a08a5,0x413ca60592409361,0x24170592135b6059,0x924112d7072d0b59,0x608a592112d600b5,0x9a924171a08a5941,0x1a072d59641708a5,0x112d70e8d5926417,0x5059240951a05964,0x5920d641605941ca,0]
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := stepQ (nl := 240) (nx := s13_x_5) (decH s13_P_6 1575 [0x2021310130c90310,0x4010101010101020,73184656589259009,0x1c0d0101010105c,0xdc0d16901d0d0101,0x50b4101491410d0,0xd010101e0d010101,0xc910101010616e0,0xf3271f061271f993,0xb9010617a049841,0x7371f3f41f371f16,0x49b96949bb1c9160,0x13b490b94969c11f,0x9969174916077a49,0x2101a10691696049,0x19a31290310ca11a,72341036126503952,72340172838076673,72568661055904781,73201155120038209,0x131e0d0101010101,0x1251f830f1471f49,0x63199340f271f49,0x91b90f0201290f01,0xf451f1471f4917a6,0x490b949160290371,73748248036189841,0x9013023010606089,0x20401023a03132d,0x212021210101054,0x2526921b20102521,72340175119778409,0x904010101070201,0x4950102818135091,0x3072023130102d91,0x3a10890598918918,72941702608156953,0xa014041010410401,0x80f401571f412101,0x40141241671f404f,0x4671f571f010210,0x1414101344915014,0x404916203427b014,0x4070eb2eb7b04079,0x401730c90c905c01,0xd01760f010101401,0x8911a0f8080101e0,0x8189771f80590591,0x971f08018871f101,0x28421401241a9108,0x1a71f01821344a21,0x17507507104189c2,0x7019101735751903,0x12b71f0213207372,0x271073073212d932,0x310d91c912130230,0xfc71f31502135d91,0x101050d9d01f1d71,0x2c71f0e71f34d913,0x9bda3d71f01da023,0x21f7e71fd903d901,0x2051f17c9012010a,0x21b081f102b30290,0x81f212142151021b,0x202181f010d70d30,0x81f381f281f0dc28,0x10c21f20101281f1,0x81f8181830720232,0x41fb21f401f581f4,0x1781f0681f151fa,0x3a0101381f210a0d,0x4014a90434314102,0x2521018401881f81,0x101025245a102521,0x12124241410421b2,0x8981f03a81012010,0x11911918108881f1,0x31311c1401451912,0xd123134057191571,0x3054202fb1f0d2f0,0x6320fb20fb801f21,0xc81f0183a24f0d21,74103944658820897,0x19f81f74e81f0107,0x4091f10161303074,0x25191f1454031410,0x6145191453191f15,90093167578239329,0x10404010234030d4,0x40901f145b05b23,0x401010391f14291f,0x691f40591f20c141,0x245402400c791f40,0x404020c4891f20c0,0xf591f04040402040,0xf5101015455b4791,94663643468198545,0x1010104391f14145,0x1010101010101010,0x21f1301010101010,0x2023213131d9013e,0x4fb3429ab014923,0x5c012907ab0140eb,0x9010101012901401,83599171919073298,0x3049202323101d0d,0xa991f4da14343430,0x31f13014101041d,0x21da40c02043202,0xf13c71f9be71fda4,0x44a031f120fb3691,0x2f0d020234134343,85657668665946420,0xa891f7991f2323d9,0x291f4a10f4d71f0d,0x2081f40a10f0560f,0x18a0d21325391f0,0xd10101181f21a91f,0x101281ffc01218a0,0xf21a91f216760f10,0x818b91f102101381,0xa0f080808971f080,0x91f108781fc91f11,0xfe91f8010481f18d,0x10201d81f581f781,0x49249109134494a0,0x9106a16a14149021,0x2101040d10f91f7,0x91f8c10890fbd0f2,0x3296c029102012f,0xa1f794a494eb0304,0x200a1ff80f044940,0x9080d792a1f01a1f,0x405a1f4a1f3a1f14,0x6a1f0a1f1208d0f1,0xf890f0240d089079,0x1f791a1f06a1f3a1,139475947338]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := decS s13_W 77 [0x592415b6020d6415,0x20d2416059215b50,0x5a7024185d5a6059,0x18d15a600b218d41,0x508a2b2415a708a2,0x5041ca5a5024095a,0xb241385d70215b5a,0x9361a0641385d700,0x608a6419b608a240,0x8a2419b608a413ca,0x419b7508a2414b60,0x414bca52419bca56,0x35bca5236d13ca52,0xa44d6241ca71e521,0xe6241ca44d52413c,0x41ca71e52413ca81,0xa44d50413ca44d60,0xb50413ca81e6041c,0x7504099b75024099,0xb5024094b5046c9b,0xea162d41d6020935,0x41d60240962d3602,0xa137d41d6024137d,0x1d7702ea4093602e,0x502ea093502ea134,0x6246c3ca524093ca,0x4093ca50413ca0c,0x413cada6046c3ca5,0x37e0d60413755d60,0x97d3602418ce5041,0xe3502497d3502409,0x60240991e3602491,0x9dcd75024099ce3,0x9d602409178d3704,0x24093ace6024093e,0xe4093604093ecd50,0x2409f4d392d702bc,0x3cce602409f4d360,0x40978d3c3d702409,0xc3d70240978d3602,0xd409360250d4093,0xfcd502409dcd5025,0x36020930dd502409,0x240926d50240926d,0xe4093602409a1e50,732]
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := stepQ (nl := 240) (nx := s13_x_5) (decH s13_P_6 331 [0x96a0f7a1f792a1f0,0x14140201a01a0207,0x717024029a01a020,0x2014141017017c04,0x19a1f6a8a1f20210,0x1010106a2a1f06a0,0x10101010109a1f8c,0x1010101010101010,0x204010109aa1f10,0x202fd0fba1f10102,0x1f2a0f022a0fed0f,0xfd0fea1f10da1fca,0x2601012010101010,0x242124010269090,0xa1f0920101012097,0x1010fa1f8102012f,0x2901012010212020,72340172840173825,0xb1fb50f101010101,0x2101021212a91f10,97109970788622593,0x5915910101010201,0x8108908908089181,0x9159181010105901,0x80871f8901b1f18,0x971f080608918918,0x8908908901010159,144183312]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((((s13_d_6_0 ++ s13_d_6_1) ++ s13_d_6_2) ++ s13_d_6_3) ++ s13_d_6_4) ++ s13_d_6_5)
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 s13_l_6_1) s13_l_6_2) s13_l_6_3) s13_l_6_4) s13_l_6_5)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 1247 = s13_d_6.length := by decide +kernel
def s13_P_7 : List (List Nat) := [[0,1,2,3,4,7,5,11,9,16,12,14,18,17,15,8],[21,19,24,6,13,23,45,20,32,34,22,33,42,29,26,38],[66,55,44,52,84,28,67,56,77,58,65,71,70,27,63,74],[73,35,37,31,85,81,91,39,64,79,43,25,86,94,76,75],[80,425,527,760,946,1177,245,92,87,121,46,99,341,93,372,526],[568,759,1175,1176,1178,254,298,105,377,83,100,611,626,706,831,95],[103,113,1149,109,1382,151,116,110,119,268,125,51,111,312,130,536],[598,713,60,936,947,122,1058,117,1137,1157,1179,1204,1210,1247,1300,1329],[123,246,247,259,260,263,270,115,286,289,291,299,303,304,305,336],[343,353,358,359,386,393,402,409,137,10,421,426,439,456,462,464],[492,501,510,515,517,518,521,522,551,569,580,585,596,597,601,603],[128,616,625,627,635,636,638,639,640,645,649,666,667,668,673,681],[704,705,709,710,714,716,717,102,720,724,738,751,769,797,798,807],[809,53,814,828,830,132,72,865,879,896,897,901,916,927,937,944],[954,956,963,988,1003,131,1006,1013,1014,1015,1022,1116,1130,1136,1139,101],[139,1299,1311]]
def s13_d_7_0 : List (List Nat) := decS s13_W 68 [0x8241d6d6084a1d15,0x9241b160821b1560,0x4149602b241b160a,0x7024149d6d6b1e02,0x1b1496079241b149,0x960241b1549702d9,0x641b1496021b154,0xa241b16041b17496,0x1dd6024a1d189604,0x79241b1897024189,0x1895702d91b18960,0x16021b189560241b,0x24a1d139609c241b,0x13ece6021b139560,0xa8d702fce4136024,0x2413a8d77026413,0x9a1d136024130de6,0x356024a1d135702d,0x604a1d137602a1d1,0x1de2413605ad2135,0xe24136024132de60,0x6d702d91346d603d,0x213546d60241354,0x13746d60641346d6,0x1dd560242fd13604,0x13704de241360213,0xd995d1360792495d,0x135602495d135702,0x13502135de50295d,0xd502413ecd606de4,0x2c1e1b1360413ec,0x7de2413602c1e135,0x41360792413d6d70,0x3602136ad5608de2,0xc9241b1370249de1,0xbde136024ade1360,0xb1370241bd136024,0x602cde1356099241,0x921b1357021bd135,154952132105]
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 518 [0xc0f2c0f30369c60f,0xc0f0203064c0f303,0xf0202b2c0f03035,0x2020d1d20303063c,0x20d1d26906c0f20,0x320201010210162,0x203020230102023,0xf0e1d8c0f7c0f02,0x7c0f02e1d202019c,0xf163010ac0fca02,0x203202010102109c,0x202302021020230,0x203bc0f203202023,0x10410a9020423020,0x2902290204034304,0x2039cc0f02101052,0x323020401042020,0x32304dc0f523032,0x242304ec0f230304,0x34032fc0f032c0f0,0x214082030300d0f,0xa102101212020692,0x2020202101202026,0x303202303020210,0x9030342d0f1d0f03,0x4a30101a911d0f0a,0xf04a304a04a22a0,0x4a2303203032323d,0x6930340230202030,0x1010101a93860fa9,0x23040402a9301010,0x7c103010401a9420,0x30304d0f2a07c03,0x320125d0f07c307c,0x290294232323030,0x3d0f026d0f022a04,0x423032041045d0f,0x1210101991230212,0xc0f2402030401010,0x232040104207d0f5,0x202d1d0402102503,32]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := decS s13_W 65 [0x1b135b6024ede136,0xe1360241b70d3602,0x3602ea1b136024fd,0x240ee1360241b09,0x1ee4136024133fd6,0x30a70262dd413702,0xa5d2d9136022dd41,0x213560a5d2413570,0xa61a0a5d41360a5d,0x2ee241360a5d4130,0x5d1396024133ee60,0x136024134ee6024b,0x24b5d135702d9b5d,0xb5d13602b5d13560,0x137b8d0824161a04,0x2135ee5b8d07924,0x24132bd606ee4135,0xd137ee704132bd50,0x3708ee2413602447,0x947d1360792447d1,0x35602447d135702d,0x608249ee160247d1,0x8241ab57082d91ab,0x9241ab70821ab560,0xb0c60a9241ab608a,0x60241aee3960241a,0x24139ab709c241ab,0xb5702d9139ab6079,0x2139ab56024139a,0x2413ab70245fd136,0xdab602413bee60c9,0x6024cee136024156,0x41345d6024152dab,0x3ab57021345d5602,0xb60dee2413609921,0x24eee136059241a,0x13ab5b602414bab6,0x2dab602413fee602,9238]
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 540 [0xa902024020202e1d,0x801601040202020,0x40232fc0fcc0f01,0x4148d0f101410104,90425602595213553,0x209d0f1018908913,72340172854893076,0xd0f0801030590101,0x2808108104bd0fa,0x80140b930b902b9,0x10680f0201014031,0x1691401010201092,0x1010101016019b10,0xf08010316c01810,0x20808081dd0f04cd,0xed0f069020104b08,0x4010101010fcfd0f,0x83410e0f01016901,0x1a969860fa969b90,0x1d1e0f0101010140,0x921012a9f1d4b01f,0x2e0f107910103107,0x73d073d20201010,0x73d010793210182,0x1616160273d03082,0xe0f05901016b0136,0xf3594e0f01010133,0x61fd0fc9020605e0,0xe0f03010201ed0f0,90367313977610182,0x1030120680f10632,0x320301010308e0f,81101119605076018,0x8e0f120230ae0f23,0xbe0f0414102e0f14,0x1401402e0f2ace0f,0x4020304201030104,0x9e0f3e0f81801040,0x704390f4804390f4,0xf83780de0f19bd0f,0xad0f01040ae0f4e0,0xee0f10bd0f1dd0f,90349864240549908,0x10131020303030b9,0x2010420202401030,12320]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := decS s13_W 79 [0x4130fe602ea13ab6,0x31fe6024093ab602,0x136024132fe60241,0xb94139a60b9c5d4,0x62a4137023fe4136,0x2d708c22a41370b9,0x1c8d3197022a413c,0x3ac70241c8d36024,0x22a413198022a41,0xe760d022a413760d,0xba13198022a413d1,0x7022a4ba137022a4,0x3199a729022a4319,0x1970413199a60241,0x62a41319702bc413,0x43e9702a41319770,0x29024139a729022a,0x8d41372902bc4137,0x3802d8d41362902d,0x2a41378290262a41,0x2902cb2a41382902,0x4135c802cb2a4137,0x802414fe3629022a,0x9b0d8022a413e9ac,0xa41d2d37022a413e,0xe9702413e99a7022,0x62a413e9802bc413,0x356022a413e97802,0x56021359a602c5d1,0x3572bc135502bc13,0x1a022a13570262a1,0xa13577022a1350a7,0xe75fe022a4137022,0xc5d4137022a413e1,0x1e6026fe4136062a,0x70c5d4137602413e,0x24130a703dd26413,0x1370e8d2413603dd,0xd22a4137f1e022a4,0x9a7062a4139a7091,0x244bd1360244bd13,0x4139a70241396d60,0x91d24139a7f1e02,0x64139a7091d24136,0x39a0a7064139a602,0x4136041379a60241,0x25bdbc4137027fe,0x4d24136025bd4136,0x130a7026bc413703,11204]
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1315 [73378382727880770,0x4101041010101301,0x414fe0f141601010,0x891f0f1640f0f141,0x8901016101890891,0xf0f10891891212,0x219a19a189101891,0x1995995141212121,0x10141512f0f45014,0x15354f0f14143f0f,0x952395158905895,0x93d83d5053cdc89,0xf0f0913959909905,0x1272150199041418,0x21212099042ec232,0x59a215421cb25323,0xf415993902527251,0x31315990120419f0,0xf0f39af0f12fa392,0x39fa25121039199b,0x39df0f0cf0f99390,0xf8f0fdc2f0f4045,0xd942c0d1dcbf0f9f,0x1fff0f404d94d92,0xa3d40201f40101f0,0x1414601f1501fb3d,0xf0f1419959954090,0x15c3d1414151514f,0x59983d5410a801f5,0x1f40a10914cf0f99,0x901f19914c70f00,0x40101df0f93d2101,0xc3d10141014101f1,0x2544f0f5051a01f4,0xda3d8958909525,0x12150a01fb01f505,0xd3912139150c3d14,0x2721dc23901391b3,0xd40d01f249202d40,73466202097316051,0x4313149211f111f5,0x2d02d02d001fff0f,0xf5411f311f412d41,0x24711f151611f511,0x11f04180f42101f4,0x1f4212911f4d3d8,0x4011fa11f04e3d22,0x4141e3d41212b11f,0x11f4051a3ddc2491,0xdc0d239501311f0c,0x11f0391b3d8904d3,0xb501fdc249239014,0x11f511f0d11f4053,0xb89251513095215b,0xf611f50891589053,0x4011fc0d21250911,0x1711f0391601f50,0x1f40f3d2f9161239,0xd5021f0250dc39f1,0x221f020208964004,0x2525159a2159a092,0x14d4210d05212501,0x21f402d131421f0,0x2d4f945221f183d5,0x42621f521f47a0f0,0xf042420721f2193d,0x2f9215150414d821,0x39521f0921f40f3d,0x21f0202014d04d89,0x40122d4030203046,0x141424d50105d0d1,0x151c21f543131313,0x313232143424d21f,0xd30d0de21f101431,0x51414154d2144d34,0x9258513531e95052,0x21f5050231f58908,0xa1271215044d34dc,0x331f121231815a15,0x431f59a215121312,0x1392154d2525a251,0x510139d0d1531f39,0x21f1039139139239,0x214212321213910d,0x1391391cb2132121,0x8913513910139139,0x1501053521357a51,0xe0d0301032d6014,0x91290101631f0101,0x42d517a1731f518,0xf1519a1931f519a1,0x1042d43434310a31,0x212a31f42d10a31f,0x8912915153521214,94946476174774609,0x5151353518913515,0x9599d01f41090141,0xf010400a01015159,0x3d39c3d17b141b31,0x517b5150d0d114dd,0x7a51545151c31f54,0xd31f513515105151,0x91291091517a5154,0x913569f31f1e31f2,0x801f5fe0f1892910,0xf01f8905890041f2,0x510510524d7b421f,0x4130901931f50151,0x17a15151515141f,0x51341f241f501051,0x41f2912910915010,0x929109135541f134,0xf8983d5741f641f8,0x91c21f7a521f311,0x17a51454841f731f,72393294336295248,0x1f3917aa41f941f1,0x4134d21f1621f41,0x1412120d721f4141,0x91020d0403010414,0x1821f811f990121a,0x1f1013b41fe21f13,0x193dd41f202013c4,0xd44d34d10189a01f,0x121250b41f101342,0x4d21212e41f12142,4629]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := decS s13_W 77 [0x608fe41350213ec5,0x41302e50241302e,0xfe241360249fe136,0x301d70c6d241360a,0x1a0241301d702641,0x1d770241301d0a7,0x7059262a41702413,0x62a41380262a415a,0x3700b22a413700b2,0x641353d7072d2641,0x130a70241353d602,0x71a062a4137062a4,0x8d4136022a413d0d,0xa7022a470d137022,0xe4130a7022aea130,0x602b7d4130a70212,0xa41370a702b7d413,0x936022a40913702,0x9702bfe4136022a4,0x413cfe6083d24131,0xe9729083d2413702,0x83d21356083d2413,0x130a7083d2641370,0x607bd24136083d24,0x222e135602dfe413,0x13ffe602413efe60,0x13602413000f6024,0x9231d413702100f4,0x3560231d4131970b,0x36231d13550231d1,0x631d41370200f241,0x3eb70231d4137702,0x8c2413eb70b9641,0xaceb7024139fd197,0x24ba1319eb802413,0x19eb7024ba13eb70,0x641319eb7290243,0x413eb7041319eb77,0xb77026135eb702cb,0x8bd26413702135e,0x413eb80592641eb7,0x700b2413eb700b26,0x4093eb60240913eb,0xd1396082422d1602,0x6023a422d3602422,0x300f13602422d3e9,0x13702413400f6024,127025709]
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 961 [0x41041041a943034,0xf141410101042a93,0x17b589091017bf41,0x98909852910f41f5,0x8e41f1cb12712152,0x35421512141fb231,0xea10391212520915,0x39139ea5164d391,0x151f505621391391,0x52905291f0f5260f,0xf00b441f5050251f,0x51351351f0915c41,0x30d5151515451f20,0x51f5150541f10101,0x41f0651f890451f1,0x893131da89289016,0x41f89089daf3d895,0xd41f890896741f1,0x98930d0929189289,0x142d74d57a505152,0x95017a1013501aa,0x151589651f51251f,0xf17b1012101aa515,0x1f1921fc11f89b01,0xf1252092851f1223,0x51f12074d12b9351,0x13212b51fa51f129,0xd21201a912121212,0x2951f1312331f140,0x2892109a2142524c,0x51f59a212841f9a0,0x9a2513542125272c,0x51f535c51f121252,0x431f131212012128,0x12b51f12851f1312,0xc0d3916120101212,0xf10391539139104d,0xf0fd51f101390941,0xf531f1e51f39c0da,0x101064d10a41f631,0x5151f51f4c999252,0x49f51f249030310,0x61f252125449242,0x4242f90521254249,0xf21293084d312543,0x2105125151515261,0x5123b932512b9514,0xb984d320520361f2,0x310103401612152,0x303010101010203,0x20a1215c145c1212,0x2140561f461f20a,0x3232434321040a02,0x232313434a4d94d2,0xb994d22902022921,0x21861f212121201,0xf12121a4d2121213,0x21212a61f1210961,0x9254c91289126101,0x950ab61f99054c99,0x5895235252023529,0x2461f09901099252,0x393992025c61f215,0xd61f39561f202099,0x420b61f252523921,0x2121c61f2420f51f,0x2525212589c92124,0x2121212099052121,0x252352525023589,0x5252594d25023525,0x1f21393101212123,0x139a4d21239015e6,0xf61f50bb92921239,0x5251529520961f52,0x90c90b9290290510,0x91529a61f5071f22,0x71f6010f61f212c,0x9262020261f89252,0x9101621012da2528,0x171f10121212139,0xf1271f2d61f861f1,0x1f066906c60f0e61,75072463544910135,0x2020202a92020ab,0x1060371f10260202,101715990]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := decS s13_W 66 [0x2d135702d922d136,0x1360222d13560242,0x60422d137606422d,0x4157d3602500f413,0x824160213fa5602,0x13702413600f6e2d,0x213700f5e2d07924,0x4800f13607a41350,0x702413d5d900f702,0x13d5d60792413d5d,0x5602413d5d5702d9,0x8241f2d60213d5d,0x798416a60241f2d5,0x416a57082d916a60,0x16a7608216a56082,0x6a608a92416a7084,0x602416a0c60a9241,0x61d2415061d24139,0x16a39709c2416a60,0x702d916a39607924,0x16a395602416a395,0xa397606416a39602,0xf602413a00f60416,0x2416afc602413b00,0x6af96024136af970,0xf3604136a5c60213,0x792136a570241c00,0x136a60c924136a70,0xf60d9136a7606d9,0x2416a52d602413d0,0x1d35704136ae3d60,0x570241e1d360241e,0x4136a577064136a,0x2136a57021e1d356,0xa5602136a5da7099,0xf60136a57606136,0x2416a4b602413e0,0x419bd3602136a5b6,154773399042]
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 638 [0x16020232d032d602,0x6020232d01020602,0x19b412026020232d,0x80303450d0101414,0x671f0690201571f0,0x60202f0d871f771f,0x140101010571f102,0x3410301a71f01690,0x401602a9303b9308,0x1301010201210210,0xe0d2b71f0101010,0x4032102180e0d602,0xd023080e0d01020,99476184488747054,0x610d71f169c71f1,0xf71f106010e71f1,0x71f1371f181f081f,0x1f381fb4d1012105,0xf5010160f71f1048,0xb4d10081f1010581,0xf15781f681f01010,0xf02181fc71f0881,0xfc9c4d01010101c6,0x201671f0d71f1871,0x1ff0da81f0101010,0xb90c9b81f1381f77,0x3232610c81f1c4d0,0x30d81f3202023232,0xf091f0f81f3e81f2,0x91f391f032d4d191,0x303d81f030120324,0x360303f81f201010,0x301091f23591f072,0x2020191f230691f2,0x491f2020a920391f,0x602040120ab01aab,0x42024791f506c0f2,0x2024891f020d950,0x301050560202102,0x2a101e4d0150b4d1,0x1f1b71fa71f02903,0x4d212ae4d0101048,0x1210f4d602a9030f,0x10302020e0d21012,0x2027858152028212,0x581f8752d7505758,0x20180108202591f,0x5b91fa91f0852d01,0xf4d0102a9252a91f,0x282121b91f27010,0x2691f681f852d056,0xfc91f03780454560,76158708007067025,0x5e4d0160f91f105,0xd02c91f0781f1015,0x212d91f0202a92f4,0x4b21021010102103,282578800148737]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := decS s13_W 75 [0x16a70c60419bd376,0x36a76040936a7604,0x4160824f3d16046c,0xa60821fa56e6d082,0x824181d60a9241f,0x6087a415aa082156,0x60592415aa0a9241,0x813d2416082415d1,0x2d91bb6013d24150,0x15bb6082415bb708,0xbb608a9241bb7082,0x702410cbb60a9241,0x823a137290823a43,0x41360823a1357079,0x708230d413702f8d,0x413d7d732e082413,0x4137082413dc7082,0xb924371d60a923a,0x98641370b9821357,0x41370b9a9241370b,0x7082413c2d708c82,0x41f00f370826b413,0x13760d0824137082,0x29082431970824ba,0x9131970798413197,0x570824131958082d,0x841319770821319,0x3190c70a92413197,0x3708241319d70241,0x413010f7dfd08241,0x1d70824cbd137082,0x21371d5729082437,0x1d70a9241371d708,0x1319d602110f4137,0x71d6024cbd136024,0x79241371d7290243,0x71d5702d91371d60,0x97021371d5602413,0x798241382908243e,0x35829082d9137290,0x2908213572908241,0x13f9829082a4d137,0x7082413f97290824,0x8213f962908213f9,45117174190976]
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1092 [0xa1f1014b010a1f01,0x10101012a1fc4d01,0x6202a1f10a1f010,0xd13a1f0101010101,0x15d0308034a1f005,0x203603033a1f005d,0xa1f0207a1f6a1f30,0x8a1f3030308c3038,0xf325d03025d30369,0x6308c3fc0ca1fba1,0x1016101020106690,99184814004099615,75188977905082865,0x3ea1f7a1f10115d,72356257255850241,0x1b1f0b1fda1f0301,0x10315d130202b1f1,0xc93b1f1030101020,0x490649010ca1f10,72621663668441161,0x9010106905b1f101,0x6b1f3030305906b5,0xf4b1f1a31a0235d0,0x1f1a01a016b1f5b1,0xc0100c0300c08b,0xc20101ac935d00c,0x22b59492499b1f0,0xd0106b249ab1f049,0xd201d02bb1fc9001,0x690159103cb1f001,0xf90f90db1fc90f90,0x30208a030303020,0x9b1f01aeb1f01ac9,0x91fb1f010301cb1f,0xb6181016060c1f15,0x620106b916061062,0x1206101010161610,0xf120260601016010,0x2106202b910101c1,0x1d912c1f59010a10,0x3c1f591d9995914,0x20210100a04c1f99,0x9709903212021299,0x5c1f25901010cb9,80389058018775145,0x5901010203010101,0xf09903999fa01020,0x45d0201022c1f7c1,0x69991690204d94d9,0xf1ca159145d59010,99096925902600641,0xc91416010909901,0x1f014d94d9592159,0x596dc1fcc1f059bc,0x20210301fc1f55d,72341925191680514,0xc90104c1f10c965d,0xc97c1f6c1f0211d,0xc9041419c1f60c9,0x101010a01602165d,0xf90f90210f90630,0x1d001d0321201d02,0x1f09910691d1f990,0x49049010106b992d,0x3060249028a03d1f,0xc0db200c0100c0,0x490106494d1f0992,0x595d1f049020490,0x7d1f3592b06d1f3,0x8a03020303030203,0xc90c94d1f2d1f02,0x401030301030308a,0x10300c060f908010,0x1059103049304040,0x3030301010101a10,0x302b030598d1f070,0x32049d1f03030359,0x202030230302b02,0x5d04920247470212,0x426915914d902044,0x9010bd1f10ad1f49,0x490490649049024,0x49049cd1f049022b,0x947470206b749402,0x1f1ed1f0dd1f5904,0xb00e1f49747402fd,0x1f1e1f0206202026,0x4903014e1f3e1f2e,0xb049049064904902,0x2490495e1f049022,0x494747020174940,0x9590159159496e1f,0x490490107e1f4974,0x959d949049590590,0x98e1f25904959d94,0x24907474029e1f4,0x9be1fae1f0206202,0xee1f2de1f4975d24,0x40f1f49590fe1f59,0x22b492b2f1f1f1f,0xf1f3f1f022b20202,0x11e1f0202085d494,4724915157745439]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := decS s13_W 75 [0x4130c7290a924137,0x290840d241382902,0xd241370840d24137,0xd7040d2413629040,0x7ad41372902413ef,0x2d3608d1d4136082,0x60824142e370841d,0x82413e98024142e3,0x958082d913e97079,0x8213e957082413e,0x13e9708a92413e98,0x702413e90c70a924,0x982135708241366d,0x413707984130a707,0x792413d4d7079a92,0x1325d70c98241370,0x8b70821358b70824,0x264134dd70a92413,0x1356024134dd0a70,0x30a70826d9137082,0x70a92d9136082d91,0x82135708241352e,0x41373c0a9241373c,0xfbd241363c0fbd2,0x490d13708241db57,0x35708247b1358082,0x58024fb136024fb1,0x8241350a80826413,0x2169560a92413570,0xd13570821db5608,0x1d7082135dc70829,0x899213570821351,0x27b1357082135da7,0x135608213503d708,0x56082fb1357094d2,0x570826135702fb13,0x821350a71a08213,0x8a92135708213577,0x135d4d70a9213560,0x24137021350c6082,0x2e708a82413700b8,0x241362e60824136,0x92641371a0864137,0x3d0d70264130c70a,33345]
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1494 [0xd1f0474706020202,0xf1f8e1f03012e1fd,0x904920db06f1f494,0x9049049028a04904,0x2ae1f49020285d04,0x3e1f498a03c94901,0x20202490c918a2c9,0xf5e1f04904747060,0x902498a49be1f6e1,0xa202037f1f49202c,0x48f1f49049ad1f08,0xed1f0cd1f494c949,0x920498a021c94e1f,0x9049049028a04904,0x9f1ff96596275d04,0x9c9af1f202821212,99916111806540944,0x610691061242f92,0x96f942410df92021,0x2f9202f92f90210f,0x1bf1ff94202f902b,0xf9410d410d210202,0xd4202df1f020cf1f,0x20202632f9ff1f95,0x9213102f002f2020,0x632f9002f206102f,0xa2020208a2026020,0xf9102fcf1f041a41,0x210f9632f90f9202,74749268716425376,0x6959202f15905901,0x98a5d159138b4d13,0x10c5db5d10402f35,0x802f169169702f10,0xd5d12a5d12010169,88824268073274973,0x4c9101204049c1f1,0xe91b9d5dd5d402f1,0x4010c02f15ab02f1,0x1f1010101e910101,0x2014ac1f1012948,0xc5db5d10141e9102,0xf12d02f1e9e5de5d,0xb910101692010c02,0x1022d10159102102,72340172871929945,0x9101010103010101,0x515189129051218,0x151059a1519a1451,0xb83860d343015983,0x60101290309c3022,5331669860094465,0x3030212010112f1,0xf0c80f020630303,0x59210102109c30c8,0x2023592f9202f90,0x9c03032023212f03,0x3030212f5932023,0x210212f30206303,0x4141593101591593,0x49030490312f121,0x495902b59059059,0x1590715910902049,0x1591593147475919,0x9359301035935937,0x307590412f593735,0x12f3bf1f759c9159,0x60d202f359107345,89105865701945801,0x5901215e95e90159,0xa5d71510109612f1,0x202b9312f3157570,0x2020303030303010,0x3402fcf1fdd1f020,0x303462d34712f30,0x43a12f912f598121,0xf5930343b12f0303,0x1ffd1f593cc1ffb1,0xfe12fd12fc12f8df,0x9122f159022f3f12,0x22f808021222f415,0x26d1f12dc1f12803,0xd12622f522f1422f,0x59020301059059f5,0x2f08030202030590,0xb22fa22f03922f82,0x301020205905935d,0x90591d22fc22f080,0x5901912f01901905,0x1810e22f17141401,0x14f22f1014015903,0x5910032f10321313,0x931212b132f59813,0x2f1590c5db5d5985,0x332f1590781f1023,0x90122fa12f10432f,0x2f0ba01301747405,0x15985930ba632f53,0x59359315960d3590,0xf362d19591b1f353,0x5d159360d7159732,0xd70d395d75903235,0x1222f303e9317106,0x81f38222f5e0f359,0x7d1f35902022b1f8,0x59373a32fba35910,0x2f59e22f75935973,0x3593ba3ba3593723,0x32f59373ba3ba3ba,0xfc1f0c1f5907590b,0x359ba8c32f0ff1f7,0x2fe32f7d32fe9707,0xd50f22f130422fc1,0x2080130301d32f06,0x71cb101d12f02020,0x2318102012ff32f1,0x201031081042f010,0x2e12f242f142f020,0x31020217575332f0,0x2f03122b342f0310,0x2010e32f13901f1,0x32f62d522f316d01,0x32020230303020a,0x23030121002f1e1f,0x32f60622f2022f3,0x23e9542f462d432f,0x208c642f32023020,0xf102f2e1f0206303,0x30316d042f028742,0x202373732f29c30,0xc3243842f0343e93,0x30203010202f5d9,0xda89da0606010202,0x5901690606260189,0x59e9169159159e91,0x21202021201026d1,0x1212026912426921,0x101a42f0210b9210,0x126d0c90b93030b9,0x1216010b91051510,0x2101020100901290,528]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := decS s13_W 67 [0xa924137082135b6,0xd1371aa9241361a,0x36082ea413708247,0x800d24137082ea1,0x41370a7000d24136,0xc0a70a924130a708,0x6082409137024130,0xa92413770824093,0x4137d4d6a9241376,0x137007d8a9241382,0x92413d4d7007d824,0x24137059a924160a,0x7007d24136007da9,0x9241370a9241319d,0xa9241303d7063da,0x2414b504aa924137,0x310f502413210f60,0x33b5024133b60213,0x4d7082472e137041,0x2f6d136082f6d13d,0x72e1360a92413608,0x7d13602f6d135024,0x4136024e7d35024e,0x360b92404d3609c2,0x4410f1362902404d,0xd13702413510f602,0x2d904d1360792404,0xd135602404d13570,0x37606404d1360204,0x2610f41360404d1,0x4130a70265dd4137,0x702413710f6025dd,0x3810f52ad0792413,0x1fa62ad241376021,0x37aa02b241602b24,0x92b2413702b23a41,0x413602b24131970b,0x792b241370910f2,0x3a10f702b24138b7,0x2b2d913602b241]
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 901 [0xb42f10121010131,0x42f01031b9102021,0xfc42f102b42f1310,0x20213e42f102d42,0x10620262120f42f1,0xa4c702f020669020,0xa159011b1029a4c9,0xa1715901415a1595,0x52f2010052f15915,0x2020269252f09591,0xa1415ac969020659,0x352fc90235901595,0x1202020691036d10,0xb910169269142f10,0x26902020269b9010,0x914091802f690206,0x242f612f0112f14c,0x42f01b946d69b969,0xd01010201246d12a,0x103352f052f20272,0x72d0251510d5d202,0x12036d1201d42f09,99361770602299538,0x52f1010101010121,0xf0310852f342f107,0xd01010101018a852,0x4d1013172d010116,0x72d1060665d56dc,0xa064904928a2c901,0x3028a0204908a08,0x630320c930a52f3,0x66dc90642f30306,0x356de42f025d30b9,0xa08a049030102030,0x52f0d52fc52f4908,0x108a03010490492e,0x2b901f52f063040,0xff908a0c90c94d1f,0x81f7e0f3f90c9062,0x2fc52f43b1f3b1fb,0x2f3c934c93020206,0x2b9c931010151571,0xc93c93c93c93c920,0x962d34c93c94d52f,0x21010b966dc901c,0x1c91b9742f101202,0x340203a93031010,0x2a93010101010101,0x90f96102f9062f91,0xc932a52fc910302f,99909336012764960,0x4512f30103659203,0xb93b930a52f3023,0x20210102b99c38a3,0x30303a942023040,81382702779482867,0x9202028208020203,0x12106a0102020206,0x76d076d020201010,0xd010202021020202,0x2020276d02020276,0x5141419b4262f101,0x17a17a891518913,0x12512519a19a0915,90089653723857410,72348088729665793,72218210294833618,0xb024202028562f02,0x201026162021a207,0x202010662f102061,0xf602009762f02db,72623322031997641,0x404010962f12104,0x9109a62f14091012,0x101010b62f12121e,0x2f09101009012010,0x9209280921092c6,0x2027b27b29b027b2,289]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := decS s13_W 72 [0x2b2135602b241357,0x4130c702b2641370,0x3771a2b2413602b2,0x962b24137602b241,0xd0241496024f3d14,0x549702d91fa496e6,0x6021fa54960241fa,0x181d496aa061d241,0x96aa079241497024,0x2415497aa02d914,0xd1496aa0215496aa,0xaa021ec496aa02a3,0x417496aa0641496,0x1495aa07a41496aa,0x36aa0413b49607a4,0x23a434970229d41,0x49707923a1349729,0x30d413497023a135,0x349702413dc49702,0x3a4137497063a41,0x135497024167d496,0x970b964134970b92,0x6b41349708c24134,0x9497024ba1349702,0xd913194972902431,0x4970241319549802,0x4131974970213195,0x413498060e241360,0x2413f9497290792,0xb4134960213f9496,0xb10f604135c4960c,0x8024105d49602413,0x2c4960792413e949,0x70241366d4970241,0x6413497079213549,0x4970c92413497079,0x26d913497021358b,0x13749606d9134960,0x4960c10f241360d9,0x413e3d4960a2d413,0x413cc602413cc570,0x9496024169549702,0x2490d1349702416,0x354980247b135498,9793]
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 970 [0x218010c62fd62f2,0x7b827b07ba62f028,0x2ff62f0e62f21202,0x96d232028027b807,0x5210a6d120231d09,0x2101472f21010210,0x28102121212102b9,0x201012572f02021,0x4b014b121296d012,0x462f210121286d10,0x1010310f71f1021d,0x81f080101010081f,0xf772f3203672f031,0x10102972fd4d0872,0x2f010690101d81f0,0xd0830303f81f23a7,0x6d03010091f202b6,0xbd72f030191f202c,0x6d030772f23d6d09,0x2f6d030872f202e,0xb90491f24b0391f2,0x90f6de6d30d4d202,0xd3690202562fb93b,0x972f23d6dc6d0b6,0x82f182f1aab1a269,0x482f1901a01382f2,0x6202182f02012d0,72340341115126017,0x2f19021901069069,0x1a4207d02126a038,0x90210202021a0202,0x1902682f1907d01,0x202302020202023,0x4782f1610120212,0x160601882f602142,0x17d6160616206212,0xf6a1212016010101,0x91662f01d916ac70,0x919169a82f6a0131,0x202169190b82f16,0x762f2099fa392db,0x6909902019010102,0xa82f02d942e10f02,0x2126b010190f021,0x9425941092160101,0xf1901201090990d,0x2f022b024c82f2c7,0xf82f202e82f019d8,0x186d212990210210,0x92f026920210212,0x402120242120d90f,0x192f2092f01d94d9,0x210292f169191020,0x92d926a242392f19,0xd190202010231925,0x92f22b24492f2012,0x9269202019692f05,0x26421212a9269236,0x1310d410d4060626,0x9313962f1792f210,0x6a892f1792f192f9,0xf190101010101010,0x62f0122d34014992,0x892f1210121906aa,73321172652856992,0x136910e91802f691,0xa16927d101012012,0xfd92f1e914140107,0xf92f1b62f01e9e92,0x7d37d7a010202013,0x9101201019317a14,0x101112f010101011,0xa2f27a210120230,0x3127a07a2357d27a,0x27b2021212121212,0x12427a26927a2120,0x710826a8716a8212,0x87e70f71971976a8,0x1807101982019072,0x8992fe70f20916a8,0x19483a2f122a2f09,0x1930916ad62f836a,0x4a2f3231931936a0,0x303c62f838385a2f,0xa2f0983209123130,0x2026a06a07a2f126,0x9747594710202020,0x5251091191201910,0x9023010109612fe9,70768906257]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := decS s13_W 67 [0x1357497064135497,0x6954960213cc5604,0x970290d135497021,0x3511d49702135dc4,0xda70992135497021,0x27b1354970213549,0x1354960261354970,0x5749602135749706,0x3497059241496013,0x8a241349700b241,0x4137496064137497,0x641496000d641366,0x1349705941495059,0x608a641349700b64,0x2135b49602414b49,0x1349602ea4134970,0x97024114d49602ea,0x2409349602409134,0x14d749604133b760,0x4960409137497041,0x6046c37496040937,0xf3d1396024f3d189,0xf6024d10f136024,0x2d9f3d13602413e1,0xd1356024f3d13570,0x56024f10f13602f3,0x213fa92e6021382e,0x392e502413020f60,0x135024120f136021,0x24320f13602220f,0x57d35702d9157d36,0xfa602157d3560241,0x4a241fa6013d241,0x89fa5702d9189fa6,0xfa602189fa560241,0x602139fa5609c241,0x1520f3602413420f,0xf9602413faf97024,0x2413620f60213fa,56325390246]
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 902 [0xf4a2f8a2f22a2f72,0x2f02367d217a06a2,0xa2f71a9127a07aaa,0x21217a2f5a2f2123,0xf7ca2f19ba2f76a8,0x3701920190728e70,0x782f283780770d19,0xfa2fea2fda2fc82f,0x62f831b2f8480b2f,0x903233b2f2b2f6ae,0x2f23803193019201,0x2f5b2f4b2fe82f88,0x24206a0477b2f6b,0x8b2f19020212d06a,0x7d029b2f19026a2,0x190632f190219019,0xb2f019102ab2f190,90558180446277659,0xff62f01412131214,0x1010bb2f119012b2,0x1012f82f10cb2f12,0x1370d121022ddb2f,0x12fb2f6a2eb2f192,0x4014ca2f1947d37d,0x177d01016a072f01,0x2f0bad22f0ba0574,0xba0ba011901ba3b,0x2f02242f025da2f2,0x77ddb2f0122d024b,0xea2f241d0287d021,0x77d4c2f05b2f3c2f,0x131041da7d97d27a,72504897739291183,0x16b2f027c2f0201,0xb2f2a9241d02101,0x2f41d8c2f2010101,0xd20b903620b9217b,0x7d30369217d69331,0x6201382d02693698,0x60202026062da892,0x6a1e916a1260290f,0x191016a01a6d017a,72698403696841065,0x120282d0212b7d02,0x16910216910141d2,0x20269b969b90269,0xbc2f690202026902,0xf20a2fb60fc909c9,0x9b946d693c2f8a2,0x7d6902020269b902,0x693d7d690202692c,0x2d6997d67d257d29,0xa7d32323b909b98,0xf60202c7d020202,0xbc2f69e7d0906029,0x20e7dd7d69290e7d,0x7a1aa2f7a0169020,0x2121212121212121,0x319215a16a15a16a,0x2f26925a24212121,0x2010c81f126920ec,0x210101021db01016,0x2f10fc2f10101210,0x7d7c2f1012101057,0xf1010101f1df7d0b,72640412526969249,0xd121010f7d121012,0x2f1d8c2f101010b7,0x60c010103012121,0x1016310106910104,0x6231010406160610,0x340e903636060160,0x202010310308c30,0x9430363021234016,0x101040160490106a,0x3101040301030103,72904230910832705,0x103ea1f101010801,0x1010fa1f10310103,0x300b1f801081d2f0,0x32d2f01010c81f10,0x101010308020a930,0xd956c05904915150,0xb02492043d2f0490,2207647924738]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := decS s13_W 66 [0x413fa7079213fa57,0x570241720f360c92,0x241393d60241393d,0x3d56021393dfa570,0x213fa5820f702139,0x3fa570213920f560,0x60213fa5da709921,0x24093fa60213fa5b,0xd3196023a4b3d360,0x6024b3d3e96024b3,0x13b20f60a20f2413,0x3607924b3d137024,0x4b3d135702d9b3d1,0xc20f602b3d135602,0x70266dd413702413,0x4a2416026dd4130a,0x19704a23a4137aa0,0xa2413a2e704a2413,0x2413702413a2e604,0x604a2413e972904a,0x4a4138b60794a413,0xa2413704a2d91360,0x35604a2413573c04,0x3604a26413704a21,0x4a24130a704a641,0x4d20f13604a41376,0x23d607941323d602,0x241323d5702d913,0x1323d76021323d56,0x4133970213395604,0xb6d5024133977026,0x9702418981d60241,0x7a41896aa0792418,0x1380e607a4189502,0x9729023a43897024,0xa13895707923a138,0xd702e5d413897023,0xd41389702413898a,0xf60241389dc70230,0x418967d602413e20,2]
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 910 [0x51010440f10306c,0x101010101010108d,0x16c10101010108d0,0x21515313534106c,0x35050d1010313141,0x131010104a1f3410,0x4160252132105605,0x4a1f130130e95041,0x102d2f301d2f672f,0x50d31030353050d,0x5010f91f50150503,0x16c08d0160e91f10,0xb010101010101010,0x2f0801020ab020da,0x1a910202320ca5d,0x1021010102128201,0x20d0202010101210,0x20202102020220d0,0xd02020220d0104a,0x5141417b10141022,0x5150101891518913,0x6d2f01212519a142,0x1f0d8d2f7d2f0201,0x1ad2f09d2f12010,0x6010210c901011a1,72340177397809409,0xca0ca1040ca0101,0x747bd2f062020202,0xf0dd2fcd2f210104,0x6210108a0c901ed2,0xd2f0202021602062,0xd2f9c0f1241a41af,0xd2fbd2f99129d2f6,0x8d121e2f130e2f1f,0x19b103e2f1010101,0x34e2f1810121210,0x15e2f02801012021,0x2027e2f6e2f10310,97415712634097945,0xf0e2f10120201081,0xe2f10141314133e2,0xe2f02029e2f81038,0x18b14ce2f0be2f1a,0x2020808015ade2f3,0xf28dee2f02020620,0xb966dc90319c742,0xf2fb901010120101,72622751638225408,0x2f118d012f2f1f2f,0x10b91ee2f8e2f24e,0x202310b903f2f120,0x1b913111d210121,0x69161028d101014b,0x5f2f4f2f10121010,0x3040101010101010,0x408b0104f2f1010,0xa0f01080816f2f08,0x7980d02380101018,0x2091229032323230,0xea4b02900922920,0x9f2f2320121012ac,0x903bf2f020af2f20,0xf0106d2f1020202a,0xf2f01cf2f0101bf2,0xb97d2f0b9f0d0b9d,0x203ef2fb903cf2f0,0xa011aaba903ff2f0,0x3f1aab1a31901,0x101020820f20180f,0x4a1010109d2f14a0,0x902420124a010210,0x91638d03020003f1,0x1010ad2f101203fc,0x10303f1901201010,0x21a424201014a019,0x1902102020203020,0x4a04a23010338d0,0x61616161610202]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := decS s13_W 72 [0x4138970b92138957,0x9708c24138970b96,0x4173d36024173d31,0x97026b4138919802,0x41389ac7026b4138,0x9197024ba1389702,0xd913891972902438,0x9570241389195802,0x6413891970213891,0x1389804138919770,0x241389f972907924,0x413897021389f960,0x98024105d89602cb,0x1349d6079241389e,0x66d70241892c6024,0x7921389570241389,0x90e360c924138970,0x7024138911d70241,0xd91389702138958b,0x5702a2d413897026,0x2416989602416989,0x895802490d138970,0x247b138970247b13,0x9895602641389580,0x70290d1389570216,0x89511d70213895dc,0xa709921389570213,0x7b1389570213895d,0x8957702613895702,0x9605926418970213,0xb24138970592418,0x389708a264138980,0x2413f20f608a241,0x13895b60241894b6,0x38970241030f3602,0x602ea1389602ea41,0x913897024114d89,0x2416024093896024,0x602413981d6aa09c,0x7a41395027a4139,0x3a413602130f4136,0x3ec603a4133b607a,0xb60b97a41360b921,0x230f241360b94133,9684332128]
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1115 [0x61606403f14e30f1,0x626101026212610,0x910c901201260102,0xd0ca099416029909,0xc94991202020ca11,0x111d39903c90ca14,0x3f703f603f0503f,0xa4140101099903f8,0x94a15d2f4aa03f12,0x10131910791b03f1,0x90d03f1191c03f4a,0x2620119023010301,0x23020262020202a5,0x901010202020fa39,0x21c03ff03fe03f01,0x3f1020820f20d94,72375358837555461,0x113f14d91019013f,0x3f2119010603f20,0x19213f01d94240e,0x20120313f24b30f2,0x26f03f021020703f,0x2620210803fc9020,0x903f102020202a5,0x13f420bd2f216201,0x3f191020513f2794,0x231914ad924a061,0x20cd2f2d924a201,0xf2421c20180f1902,0xdd2f2019813f0713,0xfc9028a022a52020,0x2011902023020ed2,0xfd2f40210630626,0x10121a13f2913f42,0xf1913f413f4a1013,0xf513f4a131313b13,0xa010104ac13f1a13,0xf140121904a01014,0x3b13f14a24f2f0e2,0x48d14a10c13f1210,0x5f2f1e2f1401058d,0x201013f13f102914,0x1058d48d1014a020,0x30023f1010310210,0x101018d104a13010,0x1910120023f14a20,0x301210303e2f1010,72673397940875521,0x20205e2f10130101,0xe2f84a19714a2301,0x8731931934a71936,0x231303037e2f8383,0x212123f832113f1,0x4710204a2020204a,0x91207470223f1917,0x1010101323fc9011,82174606684782880,0x90238e2f0130e952,0xf8371974a2381011,0x9201903239e2f423,0x3f403f2380319301,0x24a04a623f523f31,0x68d19202020204a0,0x4a38d02823f1920,0x78d194a202042019,72498509512644896,0x747119019ae2f019,0x1218b12140101190,0xc23f121080db23f,0x4a1088dd23f10121,0xf4a2f23f121398d1,0x4014a58d48d12033,0x41010796f2fbe2f1,0x133f0ba011901747,0x5e920ba0ba0ba0ba,0x10d23f188d0523f2,0x3f02ee2f02029c02,0x2023020101020223,0x23f139eb102333f0,0x95b9020228d02106,0x900f2fc90b930302,0xb91020101433f00,0x3f30303066db9362,0x606da8921302b923,0x2f0126d606020202,0x14a101433f29511f,0xa1010294a1692f2f,0x12121212a9119104,0x202a921212121212,0xa15a14a212012124,0x4a21212137215a14,0x20533f203f2f25a2,99643295523741712,0x101012101021db01,0x3f101010ac633f10,0x205d2733f032033,0x3733f0305d03032,0x303a9303a9d4d303,0x1606402030203030,0x606101610360606,269488182]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := decS s13_W 65 [0x30f136aa026b4137,0x3b6021319ec60243,0x60213e9ec6041319,0x413e93b607a413e9,0xdec602a3d1381d60,0x7a41381d6021381,0xf24136041381d3b6,0x6079241381d70430,0x1381d5702d91381d,0x1357021381d56024,0x60797a4136aa0792,0x9c9241380794133b,0xa7aa0c924137aa07,0xa6d24137aa02413d,0x41360a6d24136079,0x504138b3b602530f,0x27ad9136021399d,0x2d9133b607ad9135,0x99241370d9133b50,0x1356027a41357aa0,0x3b60241353b707a4,0x7aa0992135704135,0xc7d1356aa02135da,0x7a135602c7d13502,0x21353b607a135502,0x7aa3d13601353b50,0x133b607aa3d13502,0xc70a3d133b502a3d,0x2413ec77026413e,0x7a13ec5027a13ec6,0x3ec3b50213ec3b60,0x13ec7602613ec601,0x30f6aa08a2413702,0x36064133b6024136,0x2730f4136aa02409,0xa4133b607a413760,0x7a4150c2e2413607,89]
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 770 [0xa05bd90100a0100a,0x933f06905b833f02,0x20a0403040100a01,0x240101933f010a0,0x303202020260202,0x6030123030360236,0x3030305b030365b0,0x30365b3602020360,0x301076023602020,0xd05bb33fa33f0303,0x369315bd33f05ba8,0x3f3030210630cf2f,87007725461086371,72132340225212705,0x290102a1012a415b,0x29e901a8d0290290,72444691990940932,0x151d04010101143f,0xf3102a135b1015b3,0x303060630df2fa72,85586271272124208,0x30383a9301010103,0x3a9b6d3036b6d030,72340172838119728,0x1401010101a93a93,0xd5031052d71243f0,0x303051d243f50152,0x303a33f50345c6d0,0xd3051d343f560230,0x930443f30203a9c6,0x101010403010101a,72340172883312400,0x20320230543f303,0x80d0132320170a93,0x843f7743f643f07,0xd05b7602320943f7,0x9010107a43f05ba8,0x160231c43fb43f07,0x9d72f6a1f1323210,0x30943fd43f10202a,0x910201a97a1f9ba9,0xf643f04843f0232a,0xa1f03028c0303b43,0xfe43f60232d6d028,0x90d6d2f43f323b43,0xf0231032943f040a,0xc43f02301c43f743,0x32320232032053f,0x303a9e6d303e6d03,0x93010101010101a9,0x902980290129029a,0x14153f0101010298,0x6d03030301010393,0x303030a9f6d3a93f,0x304030292a93030,0xf030203040208023,0x29029020ea04253,0xe9353f06905be901,0x4b1a91014b10e90,0x3f0104b013030102,0xf03a01ac01010135,0xb9f7d453f253f153,0x920a90140b90b930,0xd030860f453f030b,0x303036901010151,0x6960606065c0301,0x5d30369f43f30303,2]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := decS s13_W 63 [0x7a41360c2e7a4136,0x3b60243bd136048d,0x4133bb2e6043bd13,0xa0e60830f4133b60,0x2415d139604133b,0xf241360b92415d36,0x3702413a30f60930,0x915d1360792415d1,0x35602415d135702d,0x70241389d60215d1,0x2b1d136026b1d413,0xe9602b1d131960b9,0x1db30f13602b1d13,0x3602b1d1389d602b,0x2b1d1376026b1d1,0x4131960b906d4136,0x3602413c30f6006d,0x6d241357006d2d91,0x41396006d2135600,0x60d30f2413602e4d,0x4dd91360b9e4d413,0x35602e4d4135702e,0x241b6d39602e4d1,0x4139bb709c241bb6,0x3602e30f41360792,0x413040f60f30f241,0x13bb702417cbb602,0xb704cd24136026b4,0x92413bb70792135b,0xdbb602413140f60c,0x7021399d56024156,0x35dabb70992135bb,0x3bb7059241bb6021,0x7024093bb608a241,0x1339702432d33919,0x41339d2e7024240f,0x3196023a432d3602,0x2432d3e9602432d,0x13602432d13340f7,4460324]
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 571 [0x2f369360606065c2,0x443f3030250630ff,0xa010651d50b8d2a0,0x100a010603040100,0x10101010101553f0,0x43f1010043f10160,0x1261610a90102025,0x6026101016046102,0x62160202c8d0c8d,0x2c8d60202c8d0102,0x653f141413101410,0x53f1018901890130,0x420ca040ca016106,0x8d10141010101020,0x53f0b9753f14141d,0x53f01753f0140b98,0xca01040101010149,0x101010ca01040ca0,0x801031410101010,0xd02290810403a53f,72445728978305569,0x81010101016019b1,0x4c53f08010314101,0x32320808081d53f0,0x12021db53f123202,0x1030e53f10bf2f30,0xa016101aab0ab010,0x30ac0f30ca01040c,0xf53f197c0d917c10,0x13101210e53f1010,0x63f17c013104063f,0x91401e8d01010100,0x8d0101143f263f0e,0x230104010103101e,0x230463f19363f760,0xf70383a9563f3030,0x31d53fa53f01363,0x663f1970170c53f7,0x101e8d016010463f,0x7c10203030853f30,0xf101010e907c0e91,0x420a00930103a953,0x925090102009200a,0x2101790092302020,0x2030301210103026,0x23200a763f0300a0,0x1031079020203020,0]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := decS s13_W 77 [0x432d13702413d2e6,0x5702d932d1360792,0x232d135602432d13,0x41377026a9d41370,0x3709c2414b602a9d,0xc241319709c23a41,0x913602413540f609,0x5609c24135709c2d,0x609c26413709c213,0x609c4137609c6413,0x91377d6024640f13,0xd560241377d5702d,0x6041377d76021377,0x3a4339702413740f,0x707923a133972902,0xd413397023a13395,0x707dd241339702e5,0x398ad702413399ad,0x230d41339702413,0x3840f60241339dc7,0x70b9243391970241,0x91339702413398dd,0xb9241339580b92d,0x4133970b92133957,0x970b941339770b96,0x1339b0d708c24133,0xe602413e2e197024,0x4136cd19702413e2,0x97026b4133919802,0x41339ac7026b4133,0x9197024ba1339702,0x2413391982902433,0x5802d91339197079,0x3391957024133919,0x9770641339197021,0x7924133980413391,0xf960241339f97290,0x2cb413397021339,0x339e9802413395c7,0x792413f2e7079241,0xb9d39702413f2e60,0x24133966d7079241,0x3957079213398b70,0x7926413398079213,0x3980792413390a80,0x2413397079c92413,0x7924133925d80c9,0x3940f60241339da7,0x702403e133970241,9683833117]
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1032 [0x3027903030101031,0x303030790863f790,0x20301a070790230,0x230070f040230793,0x3912125120252290,0x212121213021963f,79393645410656545,0x20201602db10102,0x1232121213120202,0x123123135a171414,0xa242010a63f21214,0x120230232a920215,0x23b63f2010d42f10,0x13121d63f20c63f1,0x2451030323202062,0x302408b035230425,0x92320211a2020202,0x63f049020f20f204,0x790379017907903e,0x3420302790302790,0x201416f8d032020,0x9012020090103032,0x5c210120205c107,0x1010101031010101,0x79073f020790a020,0x2020200c42009010,0xf8d0790e63f2300c,0x420f920790792f92,0x7912161610262612,0x1015c21206161016,0x6060314160615c10,0x62273f1242173f1,0x2373f02302620616,0x1210202062018921,0x6012020206189210,0xac631620373f173f,0x9099099020a20101,0x2421232099414209,0xa00a020990202120,0x10990990c900a600,0xa763f790a240940,0xa279101010279279,0x790a0473f7900a00,0x230302079573f00a,0x92025096201790,0x202392fa2030262,0xd80f07901ac0202,0x2024d9ac473f673f,0x4b0f03099020f20f,0x1020a20a20210a40,0xa200a62673f020a,0x24079773f00a6020,0x9403790320202091,0x924079873f00a24d,0x230200a202973fd,0x9620202020202602,0x6201020200920250,0x204924a244923921,0x279b73f0a73f7910,0x4920279d92010249,0x2d92420497902492,0xd202079d73f0c73f,0x2020102025092085,0x310210179009230,0x40210131012101ac,0x137910e73ff924f9,0x323232122a179179,0x3f17917903013131,0x790790a0302012f7,0x101010307900a010,0x7930104032790790,0x9379032792012792,0x21090179019d09d7,0x29179011b092013,0x32a1291092021091,0x40401079029f73f1,0x2283f29014290129,0x9e73fa73f0202029,0x17901019d09d2902,0x21ea12791b212a29,0x1017902912383f79,0x9062123212791010,0x792029120101017,9441321]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := decS s13_W 73 [0x958b70242d413397,0x7026d91339702133,0xd41339702d913397,0x70241339e3d702a2,0xd133970241db395,0x7099241339580249,0xb133958099241339,0x580247b133970247,0x4133957802641339,0xb395602169395602,0x70290d133957021d,0x39511d70213395dc,0xa709921339570213,0x7b1339570213395d,0x3957702613395702,0xa705926413970213,0xb241339702641395,0x39708a2641339800,0x26413397708a2413,0x3395b71a26413397,0x3970213395b60241,0x2ea1339602ea413,0x93397724133970a7,0x9602409133970240,0x246c339770240933,0x413702aad4133970,0x413b40f70a40f23a,0x29023a4313e7023a,0x59d370d9d23a4137,0x23a43d3d7023a41,0x59d360d9d2413629,0x3d70213d3d560241,0x2413d3d7026413d,0xd7702413d3d0a71a,0x23a43a0d702413d3,0x3629023a43fc7290,0x9023a3562907923a,0x5d43629023a3f962,0x62902438ad62902e,0x30d4362923a30d43,0x62923a43d7d62902,0x9230d136290243dc,0x3a1360c923a13607,0xad602e5d13560992,0x50230d1356021359,0x2413c40f6230d135,0]
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1089 [0xa02483f010101010,0x29d030279229d01e,0x201229030103079,0xea21202920292292,0x12012121012683f0,0x290092020912290,0x238010121010ea21,0x9379320212427179,0x204920207904237,0x7932131410797102,81383630526460464,0x3f80d1210120fb21,0x317901717410378,0xb01b101b79320747,0x7901020090090101,0x90783f1302091250,0x290379023212025e,0x1079032883f02291,0x79238312392101ea,0x3038a63f3437797,0x983f973f273f2303,0xd23779779238a83f,0x2020424907920f5,0xf8d0230302790202,0x2792020420f9079,0x902907929d020303,0x790790717401901,0x1321235301040401,0x3f323b83f2012523,0xd83f7902020101c8,0x792379279303e83f,0x80d792f83f792793,72347384341450909,0xb079080d74740101,0xa0230ba030320201,0x79302983fe9250b,0x302020302029d83f,0xf020202303790202,0x3f2a83f123902093,0xd0929020202010e8,0x290b90b63f090331,0x5100923020902020,0xa0193f1202091b92,0x606020202062892d,0xf2915090c63f1a6d,0x1792901079290193,0x2901079290790290,0x9210101010a9101,0x2121279293f01b90,0x212124212121791,0x1027912795a12021,0x2290201b79020372,0x20393f36d202425a,0x1209293f1201b790,72374322375692816,0x3921203026206101,0x9010201202020201,0xd1593f2039d92d07,0xd01010164d963f92,0x1693f01010101092,0x21093f883f0683f,72340310288237057,0x11a11a0199010101,0xa21a02020201a010,0x319010101a02401,0xa01a01901011a11a,0x1a01a01a0201a01,0x12130301a0490449,0x10993f893f793f10,0x1191a93f03202303,0x793f3434068d3030,0x3f092903468d3030,0xab0290893f0903b9,0x3f0190fb01029009,0xf09040fb031ab1c9,0x10502030401b0d93,72340506015754768,0x2049010102020e3d,0x1c02c40403049020,0xd30f04040404040,0x41a01c040401c49d,0xa3f040402c0401a,0x1a420401a01a043a,0x40449d0402e63f0,0xb40e9040090f0404,0x3a3f2a3f1a3f0406,90190027895884351,0x4020301a04040406,0x3021a03040403020,0x40449d0e9f8d38d0,0x160f07d35d01a01a,0x391a040104030104,26]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := decS s13_W 66 [0x3e40f60d40f24136,0x360f40f241360241,0x50f24136025cd41,0x2413602413150f60,0x1600cd241360250f,0x23a415a605923a4,0x13350f600b23a436,0x14b6023a419b6024,0x602450f4136023a4,0x3a4093602550f413,0x23e602650f413602,0x4167d33e605ad241,0x7d560241750f3602,0x70b92d9319602136,0x92319560b9243195,0x431960b94319760b,0x6024319c2d687d02,0xb9641370b924366d,0x2d70798c24137079,0x9b9241370792413c,0x913602850f41360c,0x360b9d913760b96d,0x2d913b0d608c2d91,0x41360b9241352d70,0xb9413e3d60b9a2d,0x3a50f60950f24136,0x360b924169370241,0x2443e13609dd241,0x94135770b9641357,0x5b0d708c2413570b,0x70b9216935702413,0x99213570b9213db5,0x135609dd213560b9,0x5760b9613560243e,0xd608c213560b913,0xb9592413702135b,0x92415a60b9592416,0x964137b96413760b,0x5a70b95964160b95,12149779]
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 599 [0x403104061d013014,73184731214184705,0xfa0a3f03a073f03,73201365323677956,0x3030306030410104,0xda060da020d1dab0,0xab01a01a03010da0,0xf03010203020e1d,0x1a590f0301a01a49,0x10603a03ae93f010,0xf061a404071d6130,0xf61613606a3f16a3,72342373511940003,0x401601a2d4013016,0x30f012c59d0102c0,0xaa3f0101459d0109,0x1616101061089061,73780052034165264,0x10104681d1010101,0x1f70f43a1410681d,0x1010a9081d606164,0x13a01061d6013010,0x6121621206101010,0x41061d6016010460,0x611914145c15c010,0xf1ba3f4109413131,0x4616136041012ca3,0x892160289ba3f160,73192414608754717,0x6289ca3f1a901016,0x173f60161d89210,0x3a016f70f061d089,0xf414140101016390,0xf403f3232882ffb1,0x3019036190104273,0x3fa2da2d410e30f6,0x1469d2fa3fea3fda,0x26120201b3f14024,0x6106160464212121,0x6364640302010404,0x681d60289da3f262,0x6160239ea3f1040,0x61d06289fa3f20a9,0xc60304060373f606,0x617d101023969d1b,0x605caa3f60610160,0xe80f06101016017d,0xf0b2d610a61f1f0f,0xb3f06208918914b3,0x2d67b3f6b3fe80f5,0xb2d610616208b3fb,16]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := decS s13_W 75 [0xb9641370b96415a6,0x19b60641368d608a,0xd60b92414b60b924,0xb92135b60b9243d0,0x162d371a8c241360,0x360b92ea1360b924,0x68c2413760b92409,0xb940937624137c2d,0x37c2d6b98c413760,0xd687d8c24136b941,0x9241dcd68c2413b0,0xdd60b9241fcd60b,0xd50241fcd50b9213,0x9241b50f3702130d,0xc2d60b92bbd1360b,0x602bbd1352413b0d,0x240935024093b0d,0x17c370d1d413b0d6,0x60d02417c37026b4,0x4d3197024ba17c37,0x290247c31970241f,0x3195802d917c3197,0x217c3195702417c,0x1f4d360417c31977,0x17c370217c356024,0xd702417c3771a024,0xa13c1d7026b413c1,0x702413e9d197024b,0x1d197290243c1d19,0x13c1d195802d913c,0x770213c1d1957024,0x26b41370413c1d19,0x97026b4ba13760d0,0x6b4319702413f5d1,0x70250d4131972902,0x26b43606b413197,0xb41370250d413629,0xd5026b413771a026,0x6290243ac6024126,0x2413ac5702d913ac,0x1d0e1960213ac560,0x9602413f9d197024,0xd2431960241f9d1,0x9d502131909d6296,0x60d079241370241f,0x2c50f135021309d5,0]
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 848 [0x3f4b3f010b2d6160,0x610109b3f891065b,0xf016101618b3f020,0x216201014012130,0xd016301046064216,0xc0159d0179d01379,0xb3f0159d01010102,0x301401610161013b,0x602161621234a930,0x179dbb3f04606421,85597616416235300,0x3a03aac0189d0101,0xaca591020306bc,0x69159d99959d9199,0x590a0eb3f990db3f,0x32ca20590fb3f69,0xca990c3f099cb997,0x1c3f059030103030,0x9fa3030209901069,0x590199d2c3f0993,0xdb3f02cac90c90c9,0x4160c92c3f0c3f03,0xd999d0eb3f200901,0xa600a00a00a10d94,0x160c909c90909900,0x4c3f00ad94d93590,0x7c3f46c3f5c3f059,0x6b020200a608c3f,0x303038a030139101,0x9c3f30321c9038a,0xc3f59bc3f34ac3f3,0xc3f322b20302030c,0xca990131ca10309,0x12031dc3f0fb0303,0x6a010101016b99d0,0x91ec3f01d910ad91,0x11910d3f6a0fc3f9,0x2302021691901d3f,0x1010202d3f20fa39,0x1023202069020190,0x41422d3f0210ec3f,0x94210d3f02009201,0x901601012101310d,0x1190320109109109,0x3f40193d3f01d942,0x2023201205d3f24d,0xf016d3f992121010,0xcb9d3f8d3f00a7d3,0x4ecad3f099040ec0,0xd3f9929901069040,0x39039fa39039a9db,0xf090a1d9093dd3f0,0x94bd3f6d3f094fc3,0xf409a03f2aed3f00,0xb3f00e3f0942afd3,0x2a9d9d3f0d90d3fe,0x41d3ffb3f0fd3f4,0xd3fad3f012a0d92a,0x104040460091091d,0xc1f0400e3f391010,0xe3f473fc03fa82f2,0xf4d94d94d942e3f1,0x5e3f12a404e3f3e3,0x2f3c1f032a16e3f3,0xf7e3f4573fd03fb8,0x10403c43c403c3e3,0x9041d9109e3f8e3f,0x10a9d39104040d99,0xae3f303010101039,0x10305b0fdc22c040,0x93503c603c03c09b,0x8908030560209208,0xe903c0503c52035,0xe3f303c602b9d504,0xca017d3f0ca080a,0xa4200a020a00a2,0xa6038d3f030200a,0x406b0f8f0f29d3f0,0x2099a9303021c3f0,0xcb03030101ce3f99,0x3f09906909940ec0,0x234010109a0f99de,0xa9426940205c1f]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := decS s13_W 70 [0x4ba3196024093196,0x7024ba13d50f7292,0x9ba36024ba136cd,0x7cd729024ba36024,0x7924ba137024ba13,0xba135702d9ba1360,0x4093602ba1356024,0x290243a0d1972902,0x43197290243fc197,0x2902d93196290792,0x2319562902431957,0x972902a4d3196290,0x2319f9629024319f,0x1976290643196290,0x6290cb4319629043,0x43195c60243195c,0x1977024132c19729,0xc92413197079413,0x913197606d913196,0xd197024e50f1360d,0x41319e3d60241352,0xc0d602413c0d1970,0x6024169319702413,0x241319702490d319,0x9577064131957099,0x213c0d195704131,0x3f50f560213c0d56,0x9570216931957021,0x290d319560213db1,0x3195609921319570,0x9b19601319576061,0x96024134b1970241,0x213195b602414b1,0x19743d70413f0e76,0x7604131970c70413,0x413197da70409319,0xa0d829074d241370,0xd13a0d6290792413,0x602413a0df9702a4,0x413a0d70213a0df9,0x290792413fc802cb,0x3fcf9602413fcf97,0x5c702cb413fc7021,2364412]
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 998 [0xc9d0101a9d0199d0,0x2620c61f9f0fc9d0,0x202d3f20fa39230,0xfa3999260190101,0x990339d022c3f099,0x1faf0faa0f39d010,0xc9dbf0f2d9d010d6,0xfe3f0c9d0420f040,0x390fa602390f3f2,0x9039d9d99019dd3f,0x39011f3f99230103,0x2f3f0990390391a0,0x3f603a673f0fa301,0x2393f3f20fa0fafe,0x392301fa0fa0fa60,0xfa039303a0e03ffa,0xa0304602394f3f20,0xfc0d2bcf03f0302f,0x3a0104e9d0100a0,0xd94211e3f0adf9d,0x24d9e9d2e3f0202,0x45d10a50f4040202,0xf0d9040408f3f420,0xf0d90d90d93afe3,0x404029f3f404092,0xd90d9423a040d30f,0xf3f0d902af3f4040,0xd93a0d9bc0d30fb,0x4d902cf3f4040d9,0x3f4040d90d942f9d,0xfa3d20ad0d902df,0xfb3d20420f02c07b,0xf09b0f501f208b0,0x30ab0f601f201013,0x141f3fce3f0910a1,0x109418f3f4091009,0xad01010991013910,0x2a09a0f2a0401291,0x1ac1f2f3fde3f01a,0xad02a04046009109,0xd0a90a9000d02011,0xc2d106b000d6000,0xa204043010c2d601,0x4010410504041020,0x6099091040990990,0x170ec40417353715,0xec4773f013f09904,0x90a004fff3f04ec4,0x94104f090a019080,0xa4113f090a3f3f20,0xa9f3f4090d90940,0x104104040204f094,0x20920ff3f5050160,0x5000d520a9020560,0x4f1004f0704000d0,0xc2d392016023920,0x4c3f0405050c2d01,0xc4046027c3f53d3f,0x370e95427353725e,0x3f213fd82fbc1f04,0x40404404f304f87,0xf35c3f20a4240203,0xf3037c3f019085d3,0xb9d4a2d604f19504,0x3fe82fcc1f44f3f2,0xf704f55d0973f31,0x4faf3fa2d4d90b3,0xb04fa04f242904f8,0x4f21ac3f6c3f2020,0x4021dc1f20d04fc0,0x41cc3f050504040,0x4f0560555d2f82f,0x402000d602804f53,0x239904f2404f040,0x18e3f0ca020c2d6,0x10121010a00a10ca,0xc3f0401019e3f030,0xf9924b1e04f0201d,0x1012186d01620f04,72579872359192066,94462346789183567,0x209903911ad01601,0x4747114f06202020,0x4f0314f214f21010,0x4f010108a0c90141,0x20614f23514f4211,0x12121210714f1910,0x2814f1949d919210,0x20214f2d924a2010,0xf2421c20e3d19020,0x314f2019a14f0914,0xfc9028a022a52020,79097429026735124,0x4f79302049212449,0x79d14f02492790c1,0x902024920279d920,0xf0e14f2d92420497,0x92075d202079f14,0x7902302020102025,0x7903e9d020202303,0x602020139210]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := decS s13_W 63 [0x13fc560060f24136,0x3fc77026413fc702,0x3629027ad4360241,0x79243e9729024d2d,0x6d629024132c7290,0x90c9241372902436,0x4136290f1d241372,0x29024156d370f1d2,0xbd913602160f4136,0x693702d9135c602c,0x2909924137290241,0x41355c702cb41357,0x5dc6290216935702,0x6290992135729023,0x2cb13560221d135,0xcba4d136021355c6,0x4c3702a4d135c602,0x9080d24137290241,0xf95c702cb413f972,0x97080d2413602413,0x2413f977026413f,0xf9dc6290214c3f97,0x9080d213f9729023,0x3f95c602cb13f962,0xdf960214c3f96021,0x80d213f960213ff,0x13f9602260f13f96,0x241370213f976026,0xa629059241629059,0x33d241372902415,0xad629033d241629,0xc6033d2415290241,0x11e413e960240935,0x53e604360f13e960,0x4105d3dc7024105d,0xd35602413460f602,0x241add6ad602105,0x560f602413adddc7,9235]
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 953 [0x24f0232321212312,0x9229232323230790,0xea2302902290202,0x2642021ea0ea2e9d,0xd2d4216040124f4,0x324f0490d9040404,0x192f491424f49049,0x8f3f4491614f513f,0x9109449449d2dd2d,0xf049249204040410,0x4a80f40602901a73,0x14f0714f49249240,0x92fbd1f04043b06c,0x2a1624f3524f12a2,0x3b43b4b73f0613f3,0x30490403b03b43b4,0x49049724f0190404,0x303b0870f03a0104,0xa0103b60209b0230,0x7249824901010103,0xf3f24928824f7020,0xfb01497212094499,0x71924f0410104060,0xf50209201010ba0f,0xb53b0924f5089ba0,0x3b8902080130303,0x39303a01010103b,0xf4a24f7401010101,0x24f7020723282fd1,0xfc24faf3f232328b,0xf040404e949d0d24,0x34f72f24f704e24,0x34f134f070024f61,0x24f4434f70334f72,0xf24f40e24f46b42a,0xe1f23723534f21a0,0xa9bf3f4070f0200,0x40434f7734f634f,0x34f04334f02c24f5,0x20802834f0303b1,0x24f1bc0302434f04,0x3b0201234f0239d,0x103b602934f02303,0x14f24901010103a0,0x92d9a34f70207238,0xb34f209449cf3f24,0x1010406d14f01497,0x201010d971c34f04,0xc34f5089d950209,0x4f02d34f04903b52,0x20870f03b8902e3,0xb34f1039d9f9d049,0x2870f3920170139,0x9103f34f1414141,0x520f34f5089d9502,0x4f02044f0490a80f,0x20780f0d90890214,0xa1039d904f9d0490,0x402780f39201701e,0xe14f914f29e1f437,0x2d9721c244f70207,0x41c0444f344fdf3f,0x14f544f721704040,0x44f644f0706f14fa,0x2344f89d9701c057,0x4f844f644f0401c0,0x20d90402a44f0294,0x239444f20ad75d0,0x1f4924342402744f,0x3f713f249592f2de,0x44f190f1f70194c7,0x2c44f4d9721c707b,0x1f20e44f2424d44f,0x692ffe1f541404ee,0x813ff44f520f1f72,0x5154f054f04d73f6,0x2254f0404d9701c,0x54f0401c02c44f5,0x2554f02454f354f,0x2040ad85d020d904,0x4902154f0239d44f,0x4904906490b92020,0x60490b90b90354f2,0x454f044f03030490,0xaa0160203654f02,0x4f202049554f144f,0x44f24904906490b1,0x490604908a04908,0x1f02944fd34f0303,0x34f934f01602037f,85712769315915006,0x2020208754f20101,0x54f0854f20202020,0x61610f905b120267,0x4f2636d8d2426161,0x6410190602f96085,1601]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := decS s13_W 68 [0xd3e96024139d3e97,0x24126d3e9702490,0xa1ee96024126de96,0xac600b243e960241,0xd1d2d91360d1d413,0x213560d1d2413570,0x3760d1d641360d1d,0x6024093e960d1d41,0xd13e96041d2d3b0d,0x2d36028cd135028c,0x241d2d35702d91d,0x1d2d376021d2d356,0x60f36024131ad604,0x7024132ce9702416,0x13760f60c92413e9,0xe9702413860f6024,0x41693e97024156d3,0xe9570992413e9702,0x290d3e956021693,0x413e97099213e957,0x5a6059241e960592,0x602419be960241e9,0x213e95b602414be9,0x92413702ea13e960,0x7924139cd721e07,0x132c70c92413b9d7,0x24132c25d70c924,0x179d36024960f136,0x132c702132c56024,0x36024132c0a70264,0xc92138b6079242d1,0x7926135702ea1350,0x350a71a079213570,0x5607921357707921,0x416c9213550c9213,0x70792415a6079592,0x79641370790b2413,0x19b6026413da71a0,0xd70792414b607924,0xc9241370792413d0,29451195998624]
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 827 [0x4040204042f90f90,0x902020f92f906f90,0x954f60606f90f90f,0xf062602020f9069,0x954f20bb0ff3d242,72341272352412912,0x54f0202102020102,0x606036060203016b,0x4f020cb0f04d22ad,0x940204124f22ada5,0xfe2d2046b124f426,0x56045152e2d60d54,0xb08b2e2d050359a2,0xad0202e2d6040408,0x2d420403c0103022,0x94d2df91012f96e,0xe54f0f9010d04091,0xf9d2d4a13f792ff9,0xf92f92404062904,0x3a0102124046e73f,0x20404046f9063041,0x902f9210942f9019,0x60104060602f54ff,0x9242404040f92f92,0xdf1f469db9d23201,0x4920f2064f95d02,0x606060404040404,0x96f9040164f95d26,0xf9020f92f902020f,0x96f9069b54f60602,0x26020260202020f,0x1020420240260202,0x64f0130140101010,0x91321ea179103012,0x412464f364f17917,0x4f1264f0129132a1,0x14f73f132a464f36,0x101291012914142a,0x1b130142a1429129,0x1010141b102a4141,0xe54f324f4a131210,0xd30303e9343498d1,0x1564f4c13f892f98,0x1e912910102664f,0x94764f091291009,0x411b10091564f2a1,0x2109142a409864f,0xf01664f2a0910091,0x3ad0e93ad0103964,0x9a94269402ab64f1,0x64f01c64f0310508,0x505a5564f89227dd,0x64f15a05a1010e90,0x18b4ad01010f64fe,0xa5d5a50e95013154,0xbf2d0505664f9a20,73063733736177934,0x4e94045ad010101,0x3574f2474f37db5d,0x58d48d3774f2674f,0xe9419d09de8da8d6,0x4d45adf2d4ad0e90,0x4f874f08d47dc5de,0x3f2de9b74fa74f97,0x3061063aa3f6930,0xb3c74f69c64f303,0xad64f10121091d10,0x9060764f8923010a,0xc74f010896896da8,0x4f010101010e74f1,0x1bb1356010bb01f7,0x210101050191d010,0x84fe74fe64f101,0x184ff64f1012101,0x84f1010101610cb1,0xbb4ad01010184f0,73048196115398916,0x484f1410106061]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := decS s13_W 73 [0x370a70792470d137,0x70c924130a707941,0x240913702413da0a,0x1377079240936079,0x5d6c92413760c924,0xd79c924138241372,0xd70c9241325d7010,0xc9241370c9241354,0x70c9241302d7010d,0x9241370c9241364d,0xd7016d24136016dc,0x21311d60c924131a,0x35b50241a60f50c9,0x9241b60f325d8021,0x4d35024c60f13607,0x6024169d38b7024c,0x4169d3602413d60f,0xf8b702156d35602,0x6024117d502413e6,0x2d438b602413f60f,0xd43602b2d413602b,0x602b2d43502b2d42,0x13da60242d43070f,0x550242d13560242d,0x60992138b6242d13,0x2414b8b602419b8b,0x1693560240938b60,0x7b13560992135602,0x213576026135602,0x26d91605926d9137,0x135a70592d915059,0xa5026d915a6026d9,0x600b2d913602d915,0x1a26d913626d9137,0x2d914b502d919b5,0x133ad502d913d0d6,0xd13502d970d13602,0x3762d91370a602f0,0x502d90913602d909,0x2d96c37602d9093,0x363e73c041e24137,0x21352d5602a2d41,0xe3d702a2d41352d7,37827885]
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 845 [0x864f9a20702f3060,0xf04c09a010609a06,0xd010101010101f74,0x10e5d16ad4012903,0x2af2d0502a009109,72508477640344528,0x390161010101016,0x684f1010101011a1,0x84f010784f274f10,97619109349441863,0x6061ad1014103d01,0x4f0912a1003d1010,83898995677282742,0x402a11b16ad41291,0x295f2f1e91401040,0x1884f2a464f364f1,0x4f2a12a984f21a3f,0xf2af92f291874f47,0xf5b2a3ff13f29884,0xb64f0b040b84fa84,0x74f574f29429c84f,0x17a291b8d2901099,0x401291e914140104,0x3a3f283f1d84f2a1,0x4f094f1f84fe84f2,0xa2912a4029a74f67,0xa79194f4a3fd84f2,0x4f1b74f774f2a292,0x90194fe84fa84f98,73187912828847106,0x2a40401290da0403,0x90404040f84fb84f,0x94fc84f2a3ad0e,0x91791021234a9434,0x3f014042792a12a2,0x104a10101043a438,0x3030301014a1010,0x301036063030303,0x23043030434078d3,81197903190718675,0x204204343010901,0x46301406410964f1,0x4f01294f03a103a0,0x483f01494f010439,0xa0694f964f594f3a,0x3ad013104171d143,85603647135951183,0x394f41404694f29d,72340172889451280,72340172838076673,0x43870d3034383424,0x131214104a0d290d,0xbb0dcc0480d61312,0x90d5020304043108,0x8c030e9cc040e902,0x4bc03020eb020802,0x201b0d0239a0d10,0x29657d0213d01029,0xd09b13d00b602010,0x3012308c3030357,0x3d010120213d0102,0xaa0aa9b0aa602031,0xa910da6da606da08,0xc94f010101010101,0x3a940da91040d9b,0x12a1d6020a1d2a93,0x4c602a90212a9102,85543447100859584,0x1c94f0a905a02020,0x301606101016b010,0x94f0103a03a03a61,0x10bc3a03a683f01f,0x10100a4f101013a0,0x31011a4f01859120,72520424028640272,0x2292323232421023,0xea2104022902091,8860532993]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_22 : List (List Nat) := decS s13_W 68 [0xf24136024170f136,0x7702641352d70270,0x2a2d13560241352d,0x59241602135e3d60,0x9363c02415a63c0,0x60370f241363c024,0x2416937024470f13,0x3570247b16937099,0x241351c70241b4d,0x6935780264169358,0x1c602413bdd60241,0x3702641693702413,0x416930a71a024169,0x13db702416937702,0x7051d2413570247b,0x413db5802413ccd5,0x357099247b137026,0x7099413577099641,0x1327d6099241327d,0x41370992135b6024,0xa70996413609926,0x8099413760992413,0x573e80208d47b135,0x647b13570247b13,0x83e4136047b13577,0x641358047b137602,0x1560592641570592,0x702641355a805924,0x24155a60264155a,0xa26135700b241357,0x6413572641357708,0x14b5602419b561a2,0x35702413d0d57024,0x2413570a702470d1,0x4091357024093577,0x6c35770240935602,0x1356021357da7024,0x702570f13560bcd2,0x35f7d77026135f7d,0x992169357021]
theorem s13_l_7_22 : LevelN true s13_T 7 s13_d_7_22 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1186 [0x9122921212312032,0xf0ea210290229020,0x2304021010122a4,0xc030302040302402,72347899645800488,0x6064bc03a03a2a4f,0x181fb040613010da,0x18183a4f17474713,0x409871b741414103,0x900941b87814709,0x5019709747474a4f,0x40319303a4f5018,0xa32016a181035303,0x4a4f1716a1e90136,0x4155a4f11913136a,0x13e9024a2f835713,0x384312943435a4f0,0x7139134346a4f031,0x10303101025a2f39,0xf824f991e9101210,0x809297a4f70d1f54,0x902902123f6a2f09,0xe97a4f0900912900,0xd29ba3f098a4f210,0x18123182fb121290,0x23212141fb231318,0x921b20932428218,0xf10190ea13181212,0x2f1ea0914aa4f9a4,0xf10ea10ea202ea7a,0xf140137142a0d204,0x1414714137170ba4,0x13159ba4f1715917,0x2121593159315913,0xc06c1010101010e9,0x9027150901010316,0x14141235201ca4fe,0x9157104010414540,0x4545892575710158,0x531391417505bb75,72343566173668241,0x418b401041030501,0x1ea4f0108bda4f1,72340410375143685,0x251b4f0b4ffa4f16,73470472791982369,0x2b4f5ccda4fbb0bb,0x35bb014010513b4f,0x101bb13101510101,0x59059c94170b0d10,0x74734711b5974713,0xb507095119120191,0x450a9075727450b,88225929771789573,0x6407ad0107397171,0x3c90950101040460,0xb50b10950fa4f1,0x95e9035b4f67d23d,0x5091d5350201295e,0x4f500bc909500b4f,0x3d00b050b50b036b,0x91dea4f56067d682,0x30c64f303063030,0x10920b5251091303,0x101190223d0aa520,0x5023023daa525109,0x7b4f50101b4f51aa,0x20aa0160280aa0aa,0xf20aa0aa0d64faa0,0x89da6089062898a4,0x50da089060601da,0xf0196b4f5b4f0505,0x358b4f892aa2f7b4,72340894620126864,0xe91bb50150101501,0x202810160289b4f0,0x3a940d040de64f10,0x30f64f3020301602,0x2602021602020a9,0x20624c60202a1d01,97408026927891648,0x103a140103a10101,0xa4f101010101033d,0x101a070396061399,0x9306063a39230160,0x39aa4f6a4f103a03,0x4fbb4f0d9d39164d,0x531f3adb4f0101cb,0xf3a03a883f01e61f,73078109661433524,0x103971d13a01071d,0x1601031010101010,0x433d01395ad0b0d,0xf12fb4f548140101,0x25080431284d50c4,0x94d20fb4f50284d5,81382697191417125,0xf123952c4f213931,0x21239139a4d200c4,0x8522b2f912f47414,0x1713c4f074735323,0x4703212313874c4f,7]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_23 : List (List Nat) := decS s13_W 73 [0x3bdd57027b169357,0x570213bdd5602169,0x1b4d35602169b4d3,0x51c602169351c702,0x2169670f3570213,0x2169357026169357,0x57702169350a71a0,0x60c6d21356021693,0x13501d702770f135,0xa71a0213501d7026,0x3501d770213501d0,0xb57099213db57021,0x2870f1356027b13d,0x3ccd56051d213560,0xb57702613db57021,0x6099290d1360213d,0xcd2135602139d35,0x213dc60210e13560,0x7d5502117d356099,0x1d6021970f550211,0x9927b13570992131,0x3c9d5709927b1360,0x94d992135709921,0x82d5709921354ad7,0x7021382d56099213,0x327d5709dd992135,0x57021327d5609921,0x7099613560992613,0x21350a71a0992135,0x3576099213577099,0x609984d213570991,0x2c4d35502165d35,0x6135da7027b13da6,0xa0a71a02135da702,0x208d7b135702135d,0x3573e70208d13560,0x560283e1356027b1,0x5707b13576067b13,0x59261357084d2613,0x5926156059213560,0x261355a705921550,0x2155a5026155a60,0x261357600b21356]
theorem s13_l_7_23 : LevelN true s13_T 7 s13_d_7_23 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1465 [0x12f7872373247474,0x3878373ba43b2fa,0x319746c4f5c4f707,0xc4f28c4f7c4f1932,0x3019019303231939,0x1938193190304047,0xf21932ac4f70d193,0xc4f3019019306bc4,0x3c4f0408019dc4fc,0x19b12f0302040303,0x193219ec4f201938,0x19319319319fc4f2,0x1d4f0d4f13193193,0x2101321019218194,0xd4feb136a0102d4f,0xf16a19e94d4f0103,0x313136c4f5c4f4c4,0xf6a704f16a313131,0x16d4f5d4f064fb24,0x383832198d4f7d4f,0x2193271971921972,0x7434252537319319,0x23ad4f89d4f32529,0x523f5b2f4b2fc12f,0x19bd4f301920983f,0x6dcc4f03dd4fcd4f,0xe96d4f5d4f0d4f0,0x4fda3fb9ded4f2e9,0x743d0e4fa0d43d80,0x23282d12f721e4f,0x7a0d0e4f23232871,0x790d282328232e4f,0x3e4f7d4f702e12f5,0x9125e4f384e4f434,0x6e4f401903130eb1,0x29e4f69d8e4f7e4f,0x391713913990d43d,0x23f7b2f6b2ff12f2,0x1d4f1dc4f60a83f6,0x4fea3f10eb08d4f,0x31314143e4f243d9,0xae4f543131321301,0x1050124d5be4f151,0x90d8903020304d0d,0x4d50ae4f505324d5,0x58523532295244d3,0x1010271525395892,0xde4f2cb17ce4f2cb,0x4fee4f5239252328,0x252554d2525252fe,0x32d0d39103903925,0xd39521f4f390f4f2,0x391391039be4f1a0,0xf4f1474725253921,0x2150d7213103f4f2,0xd7ba41747474f4f1,0x706f4f5f4f703260,0x4747122fba7f4f73,0x4f5f4f2f4f159802,0x160dc32f4131596f,0x2d04fc04f1b3f128,0x4f19f4f208f4f201,0x80450d0eb12e9af,0x25290d0808013f4f,0x20cf4fbf4f217174,0x2fef4fdf4f209f4f,0xd12eb10124712142,0x7139a0d21ff4f2f5,0x7005f02121212121,0xf34340404040105f,0x8d205f304823f9b2,0x40203822f040306,0xf506922f02030404,0xf30434040405f305,0x8d3230430a23fab2,0x5fab2f304340307,0x5f605f089b40305,0xf1414710401bb2f7,0x404010404575805,0x905f0131401005f5,0x51512b83f12a05f1,0x5f1e22f71305f712,0xf1014b05f15913a0,0x4f1401ba2f7274c4,0x5f12171405f732f,0x41105f57d05f12c,0x5c83fc05f1310521,0x4f4f3250d3513151,0x8d3030343230356c,0xf6c515c23fcb2f38,0x41641515164f034,0x5041e05f05050274,0x30405040d05fb05f,0x15f0f05f10505020,0xddb2ff22f115f510,0x8ad050215f505206,0x89057575e90153d,0x615f515f606bb045,0x23f52725815f715f,0xf915f50605d83f0d,0x78ad05b0d53d0a15,0x15fc15f1b15f70bb,0x53108bb0d8ad010d,0x150e95cc010e15f1,0x1015a019ad050572,72919891403206672,0x10eb019ad53d0101,0x1225f125f0140104,0x13971cc53d040104,0x83f0121216016039,0x19ad0325f70106e,0xcc56054057357105,0xf34358b0325f7589,0x8d70d3014f23feb2,0x3a4525f1425f4309,0x3f033ffb2f132f04,0x25f50404705f04f8,0x89e90cc5e956024,0x5f01725f0625f105,0xe914ad0160177d82,0xfa25f925f1cb1010,0x10c25f1215f50b25,0x15f2d05602525f50,0x74740805f70332f,0xf4f30ba0ba01b059,0x3059805f060d3597,0x88d323032303030,0x19017030ba057403,0x757560604040ba01,0x904040206ad04cc0,0x50207adb0d073973,0xe25fd25f530e9050,0x5052bd4f4c2ff25f,0xf9d4f5e90cc5eb04,0xf50515f625f30df4,0x263d02029035fbd4,0xf4f1c4f3020297d0,0xd343625ff05f602e,0x3fa7d87d303063d8,0x9c3023a930363023,0x5615f725fd25f030,0x863d00b335f235f,0x5f725f015f60697d,0x3f43f0360535f343,0x35f23642f0a7d87d,0xf02ad4f502030256,0x263d0210715f1e25,0xf028c63d05735f20,0x280aa815f825ff25,0x4f20aa825f115f60,0x9606da60406289ed,0x53d0eb0143d5a90e,1053]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_24 : List (List Nat) := decS s13_W 65 [0x2f0d13561a261356,0x2134b560219b550,0x213d0d560214b55,0x162d35602133ad56,0x570a60270d135602,0x35602135743d7213,0x60213570c702114d,0x5020913560209357,0xa6026c3576020935,0xb59241370592415,0x312d708a59241370,0x3705924137702641,0x241393e61a059641,0x924161a059241370,0x41708a59241600b5,0x264112d7072d5926,0x9641605924176059,0xc7059a9264171a05,0x924193e605926410,0xd41371a059241605,0x700b24135a702618,0x8d415a708a24135a,0xa602b26415a70261,0x8a2415a600b2415,0xa06415a6024175a6,0xb241371a02415a61,0x7702641385d708a0,0xa08a6413708a2413,0xd1361a08a241371,0x1376026409360647,0xc376264093761a64,0x19b6024093762646,0x4b60264134b70264,0xb60264135b702641,0xb602413ca6026135,0x1a26414b61a26419,112310276406]
theorem s13_l_7_24 : LevelN true s13_T 7 s13_d_7_24 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 1062 [0x35f8ad08b020e4f5,0xe4fcb1e4f72935f8,0xa925fcbb15f7602d,0xf32f23723a35f25,0x8835fa95a05a0202,0x40da9a25fc15f602,0x323010232323a908,0x15f6023232323232,0x2020232023b25fd,0xe4f52e4f7102a1d6,0x160231312101602f,0x1a902128ba98b414,0x3c25fe15f02323a9,0xf024c60202323232,0xd023e4f505a01935,0x28d162039eb1319a,0x2b35f02010196d0,0xd8d043021014e4f,82757623264356611,0xd35fc35f0103116d,0x3a33d0101015e4f,0xf6e4f104c35fb35f,0xf28c2f01125f00f4,0x70f046062397e4,0xe4f2c4f03026063a,0x35fe35fff4f1f4f8,0xf0045f3a33d025ff,0xf333f7c2f342f145,0xcd35f02071d04093,81732206407339803,0xb9693245fb962062,0x69b2d02031d20b90,0x45f29130d0910202,0x6926963d23d013d3,0x1f151f690f01b912,0x9da06060c7d62007,0x9290606260189da8,0x529b92a1d7d69296,0x4b3f0290433f29b9,0x4290b0202040469,0x445f6929695b4f29,0x89c90b129026d10b,0x989345fc92905129,0x30b915545f152952,0x2d1010101fc645f0,0xf351f2101010108,0x74d1445f0b9202f8,0xb90b9745f02545f,0x10b9102021030303,0xb910845f2fb0103,0x45f690f0603030b9,0x90b060c7d60a45f9,0x690650606065b3f6,0xd696b4f0b0b45f0b,0x45f29b950bc45fd7,0xf945f91d50b290d,0xd095290566b3f526,0x41f09009ea251f30,0xb29050f45fe45f4,0xfa45f5290c905b95,0x2953b45f7b3f5260,0x55fc9ea345fc95,0x30b991d030fc155f,0xfc45f56d82d0ea0,0x55f020055fe45ff8,0x903d45f455f355f2,0x2fc956d0b9052952,0x92960090090c900f,0x9010290b63f31d0,0x4f03030303030090,0x55f555f03030fbc7,0x3f0d755fe42f026,0x51891245f09b9103,0x20515017a101aa29,0xf451f2606da8926,0xe9141406060606ca,0xd191601a6d01aa41,0x2193f0855f19130,0xf2051245f5119102,0xd5151a55f515955,0x25150541f101aa3,0x52101b55f00931d,0x6ca0f955f2602021,0x1aaa55f160606060,0xaa01b55f01aa30d5,0xa697b4faa6902506,0x920201d1dc55f01a,0xaa1021d281d55f0b,0xf55f8926010e55f1,0x92920250896da060,0x9291009009e9091e,0x9b3f2a4f55f855f0,0x5f39109065f18b4f,0x445f101010391016,0xe7d065f74d1c45f0,0x5f1365f0101265f0,0x40bb01010565f46,0x45f01020404bb101,0x5fb7dc55f01155f6,0x1012c0b1d1010116,0xb901014010101040,0x74f01465f0b9f0d0,0x2129129b1d0da0fe,0xd012901010129120,96368899968402209,0x1555f010bb189101,0xa4f0401010101890,0x55f01655f845f01d,0x42f010401030802e,0xc1df74f293f0102a,0x1935f9b4fc94f010,0x5f0101b1d765f010,645838995846]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_25 : List (List Nat) := decS s13_W 67 [0x2413ca61a26135b6,0x6419b52413ca51a,0x6413ca606413d0d6,0x2419b4b60413ca50,0x9b5b60236d139b60,0xb502419bd0d60213,0x2419b5b60236d19,0x2419b760219b5b5,0x2134b5b60419b75,0x14bd0d6024a3e136,0xb5b60236d14b5024,0xb760214b5b502414,0x6024a3e14b602414,0xd0d5b70236d13d0d,0x60213d0d5b602413,0x2135b760413d0d7,0xf5b6021a70f35b6,0x61a02409360213b7,0xa046c3761a040937,0x2d3602ea4162d371,0x2413c70f602ea16,0x1337d7024162d377,0x602ea1337d602ea4,0x4130a702cdd1337d,0x2ea470d13702d70f,0xd13602ea70d1360,0x70470d137602cdd7,0xa130a70241341d0a,0xea1341d0a70212ee,0x340e602ea4137702,0x602ea1341d602ea1,0x240930a602ea137,0x409370a62413ca76,0x13ca76246c370a62,0x70a6041370c0a704,0xa7046c370a604093,0x4e70f37604137da0,0x3d7024114d43d602,0x409343d602409134,2502946969090]
theorem s13_l_7_25 : LevelN true s13_T 7 s13_d_7_25 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 634 [0x865f765f1a65f01,0x5f0b65fa65f965f1,0x1601e65f01d65fc6,0x5f0202455fb91060,0x202b1da90da0f26,0x45f0c1da51f20b92,0xd365fd55f02255f7,0x75f075f0f65f20c1,0x1db51f2275f0c1d1,0x212121212a90202c,0x6020212121212121,0x21a940d02021202,0xa91021a910201a91,0x1e1d375f01a90212,0x5f475f01b1d01010,0xa902014bb1da9157,0x2602020103212121,0x201a91021a93030,0xf010212a91021a91,0x201020101680f675,0x216012a1d6020a1d,0x75f0120260120260,0x128b141410101047,0x10675f375f121212,0x475f12c0775f13a,0xa1242037575f2401,0x75f2692692691425,0x2032692695a24208,0x21212975f0102310,0x15a1415a12420101,0x5a2421212a75f2a2,0x212126920b75f269,0x2021212519a1421,0x4c602020202024c2,0x324a75f23215a720,0x5352121b20925109,0x725a72525272c51f,0x20937b75f875f25a,0xf012092092520925,73061463549365365,0x42025a2421017ad1,0x75a19072424152f2,0x9425a725a70195a,0x93f533f2ec2f252f,0xf36d0d75f2094343,0x75f3910405a04e75,0x1975f0107ad020d,72343062921070431,0xf75f0101085ff75f,0x5f185f0201085f01,0xb1485f0c1d385f28,0x2185f0585f10104,83421051550355986,0x685f10202385f01,73130811892779103,0x785f10101402c01,0x10101021db016201,0x572f985f885f1010,0x1a85f2b35f101010,555819293]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_26 : List (List Nat) := decS s13_W 30 [0xc14d360240914d36,0x7602413f70f60246,0x241bad0c6024e7d3,0x930c602409130c70,0xad60246c30c60240,0x246c3bad6024093b,0x92d770240913da70,0x602413c3d7702413,0x4093da602aad4093,0xd7702409392d7702,0xd0409376024093c3,0x2d7024091388d787,0x913c3d702409139,0x93602409388d6024,0x93180f6024080f0,0x93602409392d6024,0x4093c3d602280f40,0x3ac687d024093602,646844478661641]
theorem s13_l_7_26 : LevelN true s13_T 7 s13_d_7_26 := stepQ (nl := 1247) (nx := s13_x_6) (decH s13_P_7 353 [0x1d101010f7d10101,72409626754220815,72340331752293873,0xfa85fb85f1010101,0xfdbc35f101010852,0xb102a1f1db8a1985,0x2120101012d35f1d,0x390101011a016010,0x6101db89d0102010,0x1010393a0103a010,0x71dc85f101010990,0x101033d1010784f1,0x3a01010101db010,0x2c09901010101401,0x60213016206d85f1,0x9901013910610101,0x9e85f10990106010,0x3a09909901013a13,0x10f85f1089d10390,72490595534180368,72366969056069983,0xd51f295f92d10101,0x5f395f039d990101,0x92d010101010149,0x45fdb4f0f94f1099,0x95f103a01595f011,0x90101d51f39795f6,0x901995f895f0d9d3,0x104040101693f019,0x95fa95f10eb4f3a0,0x5f79d0c95f13a10b,0xa5f0f95f1e95fd9,0x71fe51fea0f2ad01,69055258882]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((((((((((((((((((((((((((s13_d_7_0 ++ s13_d_7_1) ++ s13_d_7_2) ++ s13_d_7_3) ++ s13_d_7_4) ++ s13_d_7_5) ++ s13_d_7_6) ++ s13_d_7_7) ++ s13_d_7_8) ++ s13_d_7_9) ++ s13_d_7_10) ++ s13_d_7_11) ++ s13_d_7_12) ++ s13_d_7_13) ++ s13_d_7_14) ++ s13_d_7_15) ++ s13_d_7_16) ++ s13_d_7_17) ++ s13_d_7_18) ++ s13_d_7_19) ++ s13_d_7_20) ++ s13_d_7_21) ++ s13_d_7_22) ++ s13_d_7_23) ++ s13_d_7_24) ++ s13_d_7_25) ++ s13_d_7_26)
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) s13_l_7_2) s13_l_7_3) s13_l_7_4) s13_l_7_5) s13_l_7_6) s13_l_7_7) s13_l_7_8) s13_l_7_9) s13_l_7_10) s13_l_7_11) s13_l_7_12) s13_l_7_13) s13_l_7_14) s13_l_7_15) s13_l_7_16) s13_l_7_17) s13_l_7_18) s13_l_7_19) s13_l_7_20) s13_l_7_21) s13_l_7_22) s13_l_7_23) s13_l_7_24) s13_l_7_25) s13_l_7_26)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 1845 = s13_d_7.length := by decide +kernel
def s13_P_8 : List (List Nat) := [[0,3,1,4,2,6,8,9,5,20,10,25,13,26,27,28],[46,35,30,39,36,41,7,37,45,43,40,74,59,22,31,48],[47,53,51,62,49,72,61,57,14,17,68,16,23,32,78,69],[89,34,50,42,82,87,88,90,52,697,1312,1347,1449,1657,33,1929],[406,489,490,495,561,654,725,728,729,733,738,953,954,955,119,21],[97,1415,77,1646,1683,1709,1710,67,352,424,555,613,15,659,71,696],[55,768,855,856,869,11,104,1204,1237,1277,1343,1344,1345,1346,1383,1462],[1473,122,1538,1718,1787,1798,1876,134,199,209,226,236,251,304,340,343],[384,385,413,414,415,416,19,461,511,570,576,578,597,625,642,690],[709,717,796,66,882,100,966,968,978,998,1064,1105,1198,1200,1202,1212],[1218,1244,1247,1308,114,1358,1370,1379,113,1404,1414,1416,1450,1451,1452,92],[70,1666,1673,1706,1707,1708,1763,1838,1839,58,1894,116,1932,1949,109,94]]
def s13_d_8_0 : List (List Nat) := decS s13_W 47 [0x241b149608241b16,0x1b13960241b18960,0x8d602380f4136024,0x241ba1d13702413a,0xd24136024a1d1360,0xd60241b1346d705a,0x24131dd60241346,0x5d1360241b95d137,0x6d7b1e0241360249,0x2413d6d60241b13d,0x41b137024136ad60,0x360241b138b70792,0xc0241b13702d91b1,0x1b13560241b13573,0x1b13702641b13702,0x70241b130a71a024,0x22dd41360241b137,0xb5d1360a5d241360,0xd136b8d024136024,0xab608241ab602447,0x792413ab7024139,0x913ab602413ab8b7,0xb573c02413ab702d,0xb70213ab5602413a,0xa02413ab7026413a,0x3ab7702413ab0a71,0x3702413480f60241,194128449]
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1003 [0x19912c0f61019919,0x5c0f10194c0f3c0f,0x6c0f19119bb1946a,0xf8c0ff2d0606016a,0xfbc0f0ac0f1019c0,0x1947aec0fdc0fcc0,0xf017a71fc0f19db,0xf102d0f150503d0d,0x11a15d0f4d0f03d0,0x7d0f11a196d0f129,0xd0f16313108d0f15,0x31313131015ad0f9,0x901cd0f4bd0f3131,0x674bb0101416a011,0xd0f0d0f42c0f6161,0xf1dd0f6561636bb7,0xe0f60e0ffd0f0ed0,0xf016a13d10199011,90425349876552672,0xf01323016a606a01,0x412125e0f45054e0,0x8e0f7e0f06e0f26a,0xf15615b1ae0f9e0f,0xa4023d1003d16be0,0x7a41010101501417,0x3017a14140410150,0x164e0fde0f060134,0xf0f0f0fe0f10ee0f,0x91516b015f2d11f0,0xf0f3f0f5602f0f10,0xf107a019415f0f4,0xb75db0101410406f,0x8f0f509157f0f35d,0x8c0f43c0f101416,0x11a1509f0f1db515,0x3033d1017a16af0f,0x31260322d0f9c0f1,0x3139f0fee0f1cf0f,0x131940130df0f301,0xda010101301ef0f0,0xf101e93d0fac0f1,0x40c915fe0f6e0fed,0x9313ff0f01411940,0x101f3001f431310c,0x91374d0fbc0f1310,0xf7e0ffd0f109130,0xf03414031313150f,0x10401f3301f43201,0xcc0f44c0f1037c9,0xd0e0f078d0f5d0f4,0x5051f0f23d8e0f13,0x41010fa80b933d0,0xbd0f009dc0f04019,0x9e0f0601501f0106,0xf040414194040103,0xf030101010501601,0x5029801f01941701,0x10a01f3901f01010,0x1f0101940404040,0xc01f01014e0f029b,0xec0f040280290301,0x19ae0f1e0fcd0f02,0x35e01fd01f3637b3,0x2129919011f2f01f,0xf211f0111f230123,0x11f511f411f07311,0x9619619711f25056,0x1f65616365b811f1,0xc11fb11f0a11f291,0xb5195e11f196d11f,0x95150390ff11f06,0x21f121f56021f535,0xf30b70f1a19321f2,0x711f521f06010421,0xb70f0b70f621f076,0x191921f821f0721f,0x1f299e11fa21f196,0x21f07d21fc21f0b2,0x1131f1943d2f21fe,0x31f411a195811f19,0x10331f11a7443d12,0x232631f531f0431f,0x3621ff11f731f237,0x30831f2323331f2,0x32037a31f273931f,0x111fe97b1e902030,0xfe92a721fe95a11f,0x4077b207b431fb21,0x31f4740b31f43703,0x2373d31f730737bc,0xf211f70917371720,0xfc21f73821f75b11,0x1f7037b37b303531,0x7c977b0f31f373e3,0x73921f75c11f311f,0xf01f0390631fd21f,0x9039639041f03909,0x39039141f039b903,0x70d11f411f240230,0x41f4720241f45050,0x41f050441f27b203,0x741f307641f47055,0x11f049011f407b20,0x59711f841f070465,0x2020229941f043d2,0x637b059202059059,0x1023135b41fa41f3,0x1f232323232037b3,0xa41f23e41fd41fc4,0x1f051ff41f232323,21]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := decS s13_W 47 [0x2a4137022a413197,0x56022a413e972902,0x22ac5d4137022a13,0xd2413602c5d41360,0x9a6022a4139a703d,0x702413580f602413,0x2bc4136022abc413,0x3b3e7680f0241360,0x602413b3e6022a41,0x262a41370241301d,0x130a71a022a41370,0x36022a41377022a4,0x83d24136024780f1,0x241360222e41360,0xeb70231d4136880f,0x241319eb70b92413,0xe9eb72902413eb70,0xeb702135eb602413,0x1a02413eb7026413,0x13eb7702413eb0a7,0x413602422d136024,0x3602413fa602980f,0x2413d5d6e2d0241,0x2416a396082416a6,0x136a7023a4136a70,0x729024136a70b924,0x24136a7024136ae9,3131356897401]
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1213 [0x51f251f3620328b2,0x3d651f551f53dd93,0x2f933a3951f851f6,0x633aa51f3238b22b,0x930d51fc51fb51f3,0x934f51f2d92e51fd,0x30b2414240b40b4f,0x30a30af0df0da51f,0x361f30261f161f30,0xf661f4561f35461f,0x961f63d42861f761,0x1f30f0d3244b2432,0x453db61fa61f24b4,0x793793d61f4c61f2,0x30379f0d344b44b4,0xf4071f30f61fe61f,0x7170931319373171,0x1f371f271f317171,0x771f671f35571f47,0x29a23232971f871f,0x21212121b71fa71f,0x102616721610c71f,0xf1b0c41f63d71f03,0x31f71fe71f656271,0x81f183d273d19a31,0x3481f381f2623152,0x29a581f212121232,0x3a41f2781f681f36,0xf525981f881f219a,0x212121212b81fa81,0x51fb51fd41f23121,0x371f9ae61f161f3c,0x81fe81f2d81fc81f,0x320313091f15631f,0x121212125232e931,0x312121528ae98a12,0xf23b41f2291f191f,0xe98af61f261f3d51,0x91f262571f471f8a,0x591f2491f16881f3,0x91f791f5607c1531,0x323128a2132991f8,0x9353a91f572ca212,0x3152436b91f5ca1,0x1318a16c91f315ca,0x2b2c3db3da3d93d3,0x1a1ffa2093909fa2,0x923921d9192a1f21,0xd90d98d3dfa22b23,0xd94a1f3a1fd3d028,0x3de51fd9f41f253d,0x71f0939071f561fd,0xf6a1f25a1f1d9626,0x3d26c71f261d97a1,0xf20d81fc81f581f7,0x1d93dd9020d9491,0x219201dd99a1f249,0x771faa1f23424021,0x21ba1fa3d2423289,0x2140f2499a1f2125,0xa1f49363dca1f434,0x141ea1fd9524493d,0x901dd90b1ffa1f2,0xd942d9424944942,0x2871f494d924024,0x94591f20e81f83d2,0x2b1f1b1f201db3dd,0x1f2121881f233b1f,0x10ff51f28202094b,0x1f971f2171f661f2,0x91b1fc3d20f81ff7,0x1f23103131313131,0xb1f7b1f36b1f135b,0xbb1f2ab1f39b1f18,0xf1063db1f15cb1f1,0x1f1301fb1f656eb1,0x1c1f5607c109150c,0x4c1f3c1f4132c1f1,0x7c1f6c1f5c1f1091,0x32329c1f48c1f36,0x323233c1f2021231,0x1f324bc1fac1f232,0x90305b1f369631cc,0xc1f4e3dd9324c1f6,0xd1f323693a3fc1fe,0x2d1f241d1fd933a0,0x43414353407b1f34,0xd1f430a30a40d1f3,0x408b1f3410314323,0x77c34794342e3d43,0xf5c1f35eb1f9b1f3,0xd1f44d1f371376c1,0x1f39093928390395,0x390ab1f3963916d,0x917d1f39098c1f39,0x3dd99d1f8d1fd3d3,0xf0941d1fd9ac1f2e,0x23212342424244d1,0x4242328942412721,0x9409449343414143,0x4244944940bb1f44,0xd1fad1f259121259,0x9c1f20282020923b,0xd1f1945d1f242d1f,0x1fbb6ed1fbbdd1fc,0x1f06bb10343014fd,0xf2e1f1e1f05050e,0x4e1f03e1ff60f0f6,0xb3197e1f6e1f5e1f,0x26358e1f31b31b31,0x101198c15615b126,0x4045195be1f1909c,0x280fde1f0ce1f530,0x656ee1f535095150,0xf0f1f03019529ac5,0x101f1f30960f31e1,0xf1f0404196290506,0xf03f1f960f0960f2,0x6cd1f06065f1f4f1,0x802be1f7f1f6f1f,0xf28f1f60280c60f6,0x1f67bf1faf1f09f1,0x4f3d20ef1fdf1fcf,0x2f414102f19002f,0x9501dd1f194f3d12,0x402f101302f04041,0x2f702f602f502f0,0x35a1b303ed1f05a8,0x2040bb05a902f05a,0x60f9034020205b20,0x2f4740a02f45050,0xd02fc02f01b0280b,0x1e1ff02f06e02f06,0x3029fd1f4804046,0x1f21232e1f204079,0x20302f8f1f2f1fde,0x20112f26012f2024,0xe95e911b2a3e1fe9,0xb01b402f9f1f3f1f,3379905622129]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := decS s13_W 45 [0x136a573c024136a7,0x136a602136a56024,0xa771a024136a7064,0xa604136a76024136,0xb6aa08241608241f,0x70823a413708241b,0x824131970b982413,0x371d608241371d70,0xe972908241370241,0x7079824137082413,0x24134dd60824138b,0x824137082d91360,0x821356082413573c,0x824137082641370,0x413770824130a71a,0x413608a924137082,0xd7a80f0241360a92,0x2413d4d6082413d4,0x404d136024130c60,0x24136025dd413602,0x241362ad02413608,0x14960241fa49602b,0x7023a413497aa024,0x13194970b9241349,721434570223652]
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1534 [0x40412f43030601b4,0xf06070701b512f47,0x7373812f712f7612,0x173734e1f7202804,0x2faf1f4f1f757109,0x1b0012f1b040450,0x3b12f7a12f912f02,0xf71bd12fc12f8047,0xf1f5f1f759c735e1,0x39f12fe12f0602fb,0x2f396395ac66e1f,0xf0212f980f604047,0x22f424596e12f912,0x2f21b20122f47200,0xf3d259322f059022,0x1f2020202bb422f0,0xf59522f0602059cf,0x5962822f722f0622,0x20402802f5957e1f,0x22ff12fa12f0312f,0x1d1010a22f109169,0x22f1010c22f10161,0x2ff22f16019e22fd,0x32f196232f19bc03,0x32f20280801432f3,0x832f07732f632f05,0x9910101004d1932f,0xd32fc32f1b32f992,0x310e32f14a160260,0xa24d142f14df32f0,0x121929910342f105,0x206442f299299202,0xf2127299642f542f,0x616942f842f20742,0xf66ab42f62a42f62,0x20696299d42fc42,0xf42f6e42f992998b,0x52f232f9232f92,0x352f6696252f152f,0x9919934d20452f3b,0x852f752f652f02a2,0x992010101991952f,0x1069b52f1a52f991,0xd52f19919910c52f,0x5e52f03070991303,0x910199199f52f050,0x62f442f99106906,0x362f0262f10162f1,0x240404040b99462f,0x32f990b190201010,0x21d062fa52fe42fb,0xbf90b00b662f021d,0x762f0b30bf90b30,0x1a62f0b962f862f,0xd62fc62fb62f214d,0x62f206020604e62f,0xf272f44d0b0072ff,0x52f05572f472f372,0x184202a1672f0b58,0x4209921d01928410,0x2f24602424d0772f,0xf652f0972f642087,0xb72fa72f41014e52,0x21d9940404044b99,0xb34b794b04bc72f0,0x72f4d72f4b34b794,0x4b182f082f0f72fe,0x32f21198f1f2154d,0x2f22a162f23f42fc,0x92c72f662f31d38,0x13109582f482f232,0x82f882f2782f682f,0x2162026269a26269,0xb82f26a82f202326,0x82f3131313131310,0xf9f1fb21f1d82f2c,0x2f12a1052f22a532,0x9cc1d72f762f2a26,0x5192f1092f2f82fe,0x14d02a0181010101,0xcc41d41d1292f02a,0x2f10492f12602604,0x1d19792f13692f59,0x1d12a24d892f31d5,0x131316992f2631d4,0xaf1fc21fb92fa92f,0x231d151dd32f632f,0x2f31d362f131152f,0x9a82f482f1e72f86,0x92f741d131091310,0xf1715e92f1d92f2c,0xf1a2f51d0a2f7f92,0xf5a2f4a2f3a2f2a2,0x2f38a2f137a2f6a2,0x1f74c0f171aa2f9a,0x1d9c11d1bf1f71d2,0x51d1732f7e22f171,0xf51d13d1252f542f,0x7f72f962f462fb52,0xea2fda2fca2fba2f,0xd11b2f510b2ffa2f,0x9619621616fa0264,0x2a3b2f6080fa0203,0x24b2f608208642f6,0xfc82f20973d20926,0xb2f6ba2fc92f0f82,0xd3b7b2f63926b2f5,0x42121920200c2061,0x1ca2fab2f22a0242,0xb2fcb2f7b2fbb2f2,0x626161252121925d,0x10c2ffb2f62aeb2f,0x6140f022c2f1c2f6,0xf604084604040404,0x82f24983d2492582,0xf6da2fd92f4092fd,0x2174d204c2f3b3c2,0x272997c2f6c2f219,0x20cf1f2026192121,0xf259ea2f2028352f,0xac2f09c2f8c2f3c2,0x19832fdf1fe21f12,0x1d3b23b832fc22f1,0xd652f3bcc2fbc2f7,0x2ff62f71dc52f171,0x3963b263bfa2f108,0x984d1584d123b23b,0xf391f21f395c0f13,0x2f139c22f1391ef1,0x2f1391932f39bcec,0x71d342f1932f3903,0xfc2f452f742f71d1,0x72fe52f1d2f0d2f,0xd2fb82f682f1182f,0x92f192f133d2f132,0xd2f661d0b2fe92f4,0xb2f61d3954c2f194,0xc2f8c2f4c2fdb2fc,0x109156d2f130dc19,0xa011920fcec57d2f,0xd2f12a852fad2f02,0xd84d160260cd2fb,0x41b2f10181010100,0xd2f5741584d12020,0x51950915fd2f353e,0x82f0401504101416,0xe2f0e2f1ac2f5017,0x3d43d00d10d12931,0xb50f34d2b50f04df,0x74d20c64d154d44d,0x30144e2f3e2f6a19,0x55e2f06a10301034,0x80f7e2f6e2f050,0xe2f9e2f08e2f080f,0x139a319ce2fbe2fa,0x2f2ee2f35de2f39a,0x67cc1991911999fe,0x30404191500d1262,0x50e70f1f2f00f2f5,0x63f2f2f2f5350951,0xf4f2f6c0f19fcec5,0x940f6f2f45f2f5f2,0x39f2f438f2f7f2f4,0xf2faf2f940f6e2f4,0x2f940f3cf2f1434b,0x4681dff2fef2f4df,0x3f481d1103f510d,0x7f1f619403f303f2,0x3f503f64f2f19119,0x803f0703f2080260,0x3f5f2f19119903f,0xb03ff2d0404102fa,0xe03f0d03f101c03f,0x3f0113f013f1f03f,0x513f413f6313f21,0xa35a9a6a5a613f06,0x6f2f405a1713f4a5,0x813f6a26a40405a0,0x60260a13f913f9a,0x13fd13f94d04b13f,0x26a12323e2f6a2e,0xa20f13f27207f2f2,0x223f123f023f2066,0x93696a6999669624,0x8f2f690696692f96,0xa423f0462323f626,0x523f6a26a4040696,0xf723f0623f2c70f6,0x4294e2f4923f6823,0x3f4545474994f943,0x23f813f47f2d40a2,0x9a4240d70fb23f05,0x2e23f46d23fc23f4,992244]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_3 : List (List Nat) := decS s13_W 45 [0x41349702413e9497,0x96024138b4970792,0xc0241349702d9134,0x1354960241354973,0x1349602641349702,0xa71a02413497064,0x241374970241349,0xf3d13fa704137496,0x4136024f3d136024,0x70241382e602b80f,0x24136e6d02413fa,0xfa702413c80f6e6d,0x24157d36024157d3,0x139fa6024189fa60,0xfa7023a413fa7024,0x902413fa70b92413,0x13fa702413fae972,0xa702d913fa607924,0x2413fa573c02413f,0x2413fa70213fa560,0xd13602413fa771a0,0x36026dd4136024b3,0x60241323d604a241,0xaa02418960241339,0x413897023a413897,0x9702413891970b92,688013624]
theorem s13_l_8_3 : LevelN true s13_T 8 s13_d_8_3 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1227 [0x9436e2f47033f474,0x94d4247133f49947,0x7a0f233f0404246,0x29a10923237e2f24,0x3f279c0faf2f1f2f,0x433f24913fc03f33,0x33f2233fb23f810f,0x3202124733f633f5,0x26262626bf2f202,0xfe926833f9a20202,0xf2fe95e919a2a8e2,0x3f703fe99aac0fd,0x33f79a4623f249ad,0x419a4b33f24a33f9,0x749a40c33f434347,0x7e33f42d33f46474,0x739e2f73043ff33f,0x43fef2f757109173,0x4d343f620f4243f1,0xf726443f26c00f49,0x13f9ae03f803fbc0,0x3f9a4723f249a24a,0x43f543f424833f53,0xe2f73843f7743f26,0x4943fff2f75cc73a,0xd43fc43fb43fa43f,0xfcc0f79af43fe43f,0x823f023f4f03f903,0x353f253f153f053f,0x39609ee2f3984039,0x81d40396392c2f6,0x40404039453f639,0xf6064123f64553f6,0x3f26a4d633f62653,0x1d642053f543f493,0x95953fbe2f39a1d9,0x13fb53fa53fdc0f3,0x46c53f4a4dd13f42,0xa33fa4d6a4dd53f6,0x9a1d91d153f643f4,0xd452127203f45245,0x29a242e53f474210,0x6466b2f45924f53f,0x43969a2163f063f4,0x942424046449fe2f,0x2f0282021259ec25,0x7263f403f303f23f,0x2626a4463f363f2,0x53f20923f2420259,0xffcb1d594a1d91d2,0xf763f2663f595ce2,0x9a1d91d2963f4863,0xe13f4313fec0f593,0x353f743f4b33f242,0xb1202820230922f1,0x63f503f922f25b15,0x32301065bb63f10a,0x63f2505c63f065b1,0x31073ff63f0e63fd,0x2626313131313131,0xd1018c613173fbc1,0x18c2120a22f10b4,0xa22f24373f010119,0x402dc5157515603f,0x535095152473f530,0x3673f1295656573f,96288272134140913,0x2119010159205251,0x5901021501720201,0x3f873f0301012592,0x62905061323013d6,0x3fa73f0973f20802,0x432f19c73f2606b7,0x9250507203da63f0,0xf0e73f20801d73f1,0x19b63fdc1083ff73,0x283f10119183f151,0x1383f01310913010,0x206020bb20208010,0xf0105010f9030990,0x101019020400b483,0x1683f583f010280,0x8084b01d63f783f,0xb0790309906883f8,81382668673025028,0x83f26983f2028262,0x151e912ae63f120a,0x9c10e73f703f973f,0x201b83f013101010,0xc83f19c010101190,0x102808d91323d83f,0x709131310913f63f,0xf73f803fa73f151,0x3f301010983f1081,0x7193f0093ff83fe8,0x1d1393f293f80871,0xd07323d073f03cc1,0xd17107b73f0505b4,0x83f10083f903f711,0x219202322f020202,0x22f0493f2120201,0x2025b593f012192,0x3f693f7a19020592,0x6010343014893f79,0xf0107a6a93f993f0,0xc93f360f0360fb93,0x638a319e93fd93f0,0xa3f20a3f18af93f3,0xfd73fd73ffc0f191,0x2c4d2c4d3a3f22a3,0xa3f3993f24a3fc4d,0x8a3f7a3fc4d6a3f5,0x3212321aa3f9a3f2,0xa3fda3fca3fba3f2,0xf1b3f20b3ffa3f7e,0x21b3f500d4d2f2b3,0x656163633b3f6191,0xf608a0f60802198c,0xb3f6b3f05b3f24b3,0xa7610d11a18b3f67,0xd430d20d11a51191,0xcb3f51952a3f1940,0x50eb3f1db3f50404,0x693f7a5a0c3ffb3f,0xf5a1c3f4a5a35a8a,0x27a10105a7a103a3,0x4c3f3c3f8a2c3f7a,0x47c3fd4d025c3f0,0x3f27993f2727ae4d,0xa20ac3f2727a1a9c,0xfcc3fbc3f2026927,0xfc3fec3f6924dc3,0xd3f203d69069669,0x84f4d042d4d01d3f,0x369793f7a6903d3f,0x1a69404a3f69f969,0x7a27a6940690697a,0x3f6d3f85d3f24d3f,0x4f94349d3f8d3f7d,0xc3f454041a407a3f,0x40180fad3f04d3f2,0xd3fcd3fbd3f48a42,31277]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_4 : List (List Nat) := decS s13_W 47 [0x4138970241389e97,0x9602413898b70792,0xc0241389702d9138,0x1389560241389573,0x1389702641389702,0x702413890a71a024,0xa024139602413897,0x24137aa023a4137a,0x7aa02413197aa0b9,0x41381d7aa02413e9,0x1370241381d6aa02,0xa024138b7aa07924,0x241357aa02d9136a,0x3d136aa021356aa0,0xec602413ec6aa02a,0x1370213ec5aa0213,0x7aa0241377aa0264,0x27a4136aa027a413,0x7a4135aa07a41360,0x133b6aa024133b70,0x33b5aa04133b6024,0x413602415d136041,0x13602b1d13502b1d,0x602e4d4136006d24,0x24139bb6aa02413,0x413bb7023a413bb7,634631275088786]
theorem s13_l_8_4 : LevelN true s13_T 8 s13_d_8_4 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1265 [0xd4247ed3f47a147a,0x43429893f42f4de4,0xfd3f040408a3f479,0xa3f23b93f240db0f,0x10e3f2323274b3f9,0xfeb3f1e3f272d0f2,0xd3fd10f2e3f243c3,0x244e3f3e3f2fd3fa,0xdd4d2427235e3f23,0x216aa3f23202405,0xac93fe97e3f20202,0xe915b3fba3fe98a2,0x8a15e73fe98a3d0f,0x248e3f78a45d3f24,0x48a40410ca3f48a4,0xe3f718a29e3f4747,0x4dce3fd10f4be3fa,0x3fde3f205dc00f4e,0xf70917373d93f7ee,0x73f4d0f716b3fda3,0xf248a244c3f8a15f,0x247e3f3e3f8a46d3,0xf3f7379b72fe3f4,0xf3f3f3f2f3f1f3f4,0xe93f78a6f3f5f3f4,0xd0f20d7b3fea3f73,0x7d3fbc3f475083f5,0xf39840398f3f7f3f,0x39600d61d39090a3,0x9030d3960b3ffa3f,0x3940390af3f9f3f3,0xff4d04bf3f040402,0xdf3fcf3f28d3fcc3,0x3ffe3f48e3f205d0,0x4742ef3f4242427f,0x24004f28a242ff3f,0x4f204f4545104f4,0xf4491a3f43948a23,0x8c259424240401b3,0x4f504f27404f2591,0xb3f282023927a460,0x3f20259040d8b3f2,0x19704f148f3f209d,0xa04f904f5804f101,0x4f03109104010101,0x82d04fc04f0301b0,0x30aa028081a0210,0x114f014ff04fe04f,0x4f019401214f0101,0x8b414f0101060131,0xf0303a0f901a0690,0xdb80404614f06514,0x714f030790790404,0x4f41301914f814f,0x14f0b14fa14f1018,85625650227778812,0x6b56b6214fe14f06,0x40b03f4d22f10141,0xf14f056b804fdb3f,0x224f124f0024f101,0x420810eb3fc03f1,0x3109324f10f14f13,0x4f524f12424f1601,0x924f115d20724f62,72501801618940495,0x101010201b24f013,0xd03f1c24f0603109,0xd24f15024f12a015,0x34f034ff24fe24f5,0xf30f234fc1d80411,0x5e03f1ca1ca1015d,0x10324f124f130401,0x434f334f53150915,0x34f80414634f534f,0x4a34f934f51834f7,0x20d570f03f4e22f1,0xfc34fb34f224f530,0xf015013f1e34fd34,0x34f57c15a14f1eb0,0x131244f144f044ff,0x44f3513131315313,0x113f109151444f53,0x44f544fb14f53015,0xb313131844f744f6,0x1571717171309159,0x4f714f5514fe04f3,0x9041010fa4a44f94,0x4f30d039213f0401,0x4f344f00900901b4,0x194d44f06c44f94,0x4f15d0106be44f01,0x240d02313f0402f4,0x54fa44f444f0a90,0x101413f011901b1d,0x544ff34f1010904f,0xbc61610825d01ec0,0x9513f639f22f6167,0xf6080904f10fb3f3,0x3606d1df04f63254,0x4f5e24f161424f61,0x4f05629056b34f33,0x1d0a04f15413f105,0x644f044f15c14f1d,0x4f16139139fc25d5,0x50c3f391513f3935,0x4f61d1dc04fa04f1,0xf1814f5d1d6d1d45,0x4f434f5f24f16554,72366831772325571,0x4f1010102613f016,0x60172525d0744f14,0x23013214f654f030,0x2159010260529013,0x14f050d080102159,0x1524f21614f050d0,0x4f534f0034fc24f2,0x613f1b1d05d44fd3,0x550d0151ac25d510,0x595844f244f1d14f,0xf1854f754f50d591,0x9d44f5b1da54f954,0x50dd04f155915915,0xf5134f1914f550d1,0x54f232f19e34f634,0x103430145c54fdbb,0x5306e54fd54f060,0x480f0480ff54f029,0x319264f164f0064f,0x364f3635ca3ca3ca,0x564f31925464fca1,0x4f3864f764f5664f,0x64f5a64f9b35ca96,0x3d64fc64f080219b,0x23212e64f03d54f0,0x74f074f5f64f2301,0x9619619290560501,0x63374f60802274f1,0x5574f2612360474f,0x5029056774f674f,0x607c1091516b1191,0xfcb3f874ffcecac5,0xd1974f414274fb54,0xa501a74f04047404,0xab74f05a35aca305,0x9c54f02040db0105,0x74fc64f0aa564f22,0x282c74f05d54f054,0xf3069669d74f0690,0xf6906d64f03a0664,0x690202f74f0e74]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_5 : List (List Nat) := decS s13_W 45 [0x413bb702413e9bb7,0xb6024138bbb70792,0x24135bb702d913b,0x26413bb702135bb6,0xd13397024137bb70,0x3602432d13602432,0x9c241339702a9d41,0x377d39709c241360,0x3970241377d60241,0xb92413397023a413,0x1339702413391970,0x70241339e9729024,0x13398b7079241339,0x339702d913396024,0x60241339573c0241,0x264133970213395,0x3390a71a02413397,0x3e70241339770241,0xa413d3d7023a4131,0xa43602413d3d6023,0x5607923a13629023,0x23ae5d4137023a13,0xd2413602e5d41360,0xd6023a4139ad707d,0x24138ad6024139a,0xd4136023a30d4137,895012149002800]
theorem s13_l_8_5 : LevelN true s13_T 8 s13_d_8_5 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1362 [0x4040790764f346b0,0x92323f54f2040480,0x4f21084f23232520,0x284f184f202420a7,0x92302305384f0320,0x902020207484f200,0xf5a34fca52a064fe,0xca5532fe9574ff64,0x915353164f715ca0,0x28047674f074f50,0x84fca04045632f72,0x4f7d24f584f5ca01,0x8047774f174f5326,0x5732f7ca784f684f,0xf009a64f464f0390,0x39884f0390505f44,0x2c44f02984f0390,0x4d2590505a9b64f2,0x41059202dba84f00,0xf414141a14141413,0x141d84fc84f41b84,0x4f1a14041011a11a,0x94f301094ff84fe8,0x1a6394f294f06011,0x4f0594f10494f170,0x3131313131794f69,0x1704f994f4894f31,0xd0f4141411941464,0x83f121202f2231f6,0xca94f1721202f621,0x42b94f974f704f4d,0x4f43294f234c94f2,0xf4e94f23213212d9,0x2a4f1a4f10a4ff94,0x47254521943a4f24,0x141414119414110d,0x6163634a4f674164,0xf160404616141965,0xa4f67a4f6a4f05a4,0xa4f4a131e84f1a18,0x1a010105a0b94f19,0xca4fba4f1aa4f1a1,0xf45dfa4f35dda4f0,0x40f3421a55d041b4,0x294f04181802023c,0xc40f023b4f84101,0x2021812410198402,0x135d012e1de1d1a0,0x4f7b4f46b4f5b4f2,0x4bb4fab4f9b4f08b,0x40eb4fdb4f4165d0,0x108b19401fb4f8b6,0xc4f0c4f101ae1d04,0x4f8475d048b45d01,0xf92bf84fb84f1a3c,0xdc94f2b0f9432b34,0x69402b08b069034,0xc4f04c4fe1d1a069,0xf7c4f86c4f8b08b5,0x34f94ac4f9c4f8c4,0xa4f454047a44d404,0x41400bbc4f04c4fa,0x4fec4fdc4fcc4f41,0x4141941414741afc,0x429094f65d75d55d,0xd4f04054d4043479,0x161213494f1404b0,0x331f122d4f1d4f13,0xfa74f1193d4f302f,0x2460d5c4f260dba4,0xfbc4f4d4f60d435d,0x4f6d4ff1df1d10d4,0x4ad4f9d4f8d4f27d,0xd4f12185d60dbd4f,0x445ded4f0401340d,0xe4f840495d0f1d1,0xd101010102021310,0xf12a594f101e4ff1,0x2f431f1e95a4fe94,0xd16c4f6b4f41540,0x8a41413e4f42e4f2,0x4f4e4f20d4141414,0x196e4f170940915e,0xd60d455d7e4f60d4,0xe4f85d9e4f8e4f95,0x310913694f1be4fa,0x176a4ff94f109131,0x14ca4f15502f531f,0x4f6d4f17c4f7b4f4,0x431de4f4ce4f141e,0xe4f4ee4f1409179b,0xf4f2f4f1f4f0f4ff,0x4f434515f4f4f4f3,0x10a4f4b4d1333d79,0x1f8d0f477a4f464d,0x757283f141602f63,0x4f6f4f8c4f8b4f45,0x894ffa092b84087f,0xfa1981d46100993d,0xb2a4f1a4f403910c,0xf4ffa4fa039640c2,0x2f0410199f4f418,0x4040390394042b7,0xf9b4f75d04af4f04,0x5d0cf4fbf4ffa9c4,0xf42e4ffa0fa7d4f9,0x4f40d02d06f4fce4,0x420a3d42402d84ef,0x141424141940104f,0x40def4f005fff4f4,0x205f105f4545ef3f,0x74d40b3d44930d41,0x5f40140f8d4f040,0x1210410591940123,0x5f505f405f041940,0xf2121a4705f65d60,0x30d02d84185d805,0x2c3d830f994f4284,0xf028a4f043a4f240,0x202042802f04830,0xe4f2ac4fab4f0402,0x5f402d7f4fde4f03,0x4a04a0905f4a1330,0xa34ab05f35a3a05f,0xc05f174a0344a324,0xe05f313d05f4a010,0x1034a34a34a34a31,0x15f1516f05f1670f,0xf115f1670f1670f0,0xa515f415f315f215,0x3fb32fe05f0b05f0,0x5f615faa4f2c3f81,0x5f915f815f0a2971,0x5fd15fa5db15f0a1,0xf031c00a1cf15fe1,0xa4f03c3f3913fc32,0x9125f32936815f3b,0x9325f329225f300,0xa13fd32f0115f373,0x25f915f3ca4f4c3f,0x35725f625f525f4,0xd30304a04a5a014a,0xd060f03030eb03b5,0xda4f05c3f67616b5,0xfb5d6b5db15f060f,0x213723825f656425,0x925f03eb3aa335d0,0xa02060eb0104a353,0x7012107203030304,0x5f0505a25f0310eb,0x580febfa4f02ebb2,0x25f356373130525f,0x33aa5d345d0d4d6c,0x3090304a04a04a0,0x3050302a370dd15f,0xa701074a70dda030,0xf7c3fb13ff32f014,0xde15fda70dda1b4,0x5f625f125f70d2a7,0x36a25fd25f06072,0xc93531374014d43,14835542]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_6 : List (List Nat) := decS s13_W 46 [0x3d7d6023a413d7d7,0x413702413dc60241,0x71a023a41370263a,0x3a41377023a4130a,0x1370b9241323e702,0x241333e705adb924,0xd60b9241367d70b9,0xb92431960241367,0x4138b7079b924137,0x707ddb9241370b92,0x138dd60b924138dd,0x41370b92d9136024,0x60b92413573c0b92,0xb92641370b92135,0xb9241370b964136,0x13770b924130a71a,0x1370b9413760b924,0x708c241360b98c24,0x2413687d0b92413,0xd60b92413c2d787d,0x92413b0d702413c2,0xc319702413b0d60b,0x19702417c3602417,0x6b41319702413c1d,0x413ac6026b413602,0x13660d0241319702,0x702413d1e660d024,616174361]
theorem s13_l_8_6 : LevelN true s13_T 8 s13_d_8_6 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1130 [0xa009103070f5a010,0x3f15f0304a04a0d,0x915a60f75150303,0x142f44a3436f25f5,0x373135070fa60f40,0x94d24d03da36035f,0x903791c355de4d,0x5a135f01215f039,0x9335f0b9d13f235f,0x5f0306009303080b,0x35f05a315f020343,0x3089040ba635f015,0x5a01030503735f0,0x49835f0303050493,73641169589985028,0x3a25f030a93935f,0xe13f515f02a35f03,0x87b35f2812808029,0x2442f021b35f282,0x109923e2f020706a,0x28728020c35f2720,0x25b15b1828c35f21,0xff13f15bd35f1516,0x202968e35f18ac3,0x9632d22d012d2e1d,0x3632445f2c042d62,0x5f2323aa2545f329,0x845f745f2123aa64,0x2020060f0320945f,76192009639292960,0x373138aa38281232,0xb4f82a45f3531329,0xe9010e928083aa35,0xd12ddaaa6b4f0212,0x45fb45f02ac9aa12,0x8042c5d0505d45fc,0x55f0c93aaf45f82,0xf3355f03255f155f,0xf83555f030232455,0x701072aa3aa32655,0x22d22d37b4f8212,0x303aa3aa3aa3aa3,0x505955f855f755f,0xd55fc55fb55f3d5d,0x9aaf55f83e55f030,0x13d078023f542f0c,0xc98b4fbc3fe35f87,0xf165f065f032d32d,0x465f02e5d0505265,0x3f642f665f82565f,0xf5d645f023068012,0x1ff5db952d0ea808,0xf965f865f0ac1ff4,0x3f8390398b65fa65,0x5dc65f06b99b4fcc,0x55f0b45ff5d8080f,0x952d0ead65f065f7,0xf65fe65f2050502,0x175f2aa20075f2ba,0x290ba05275f0290,0xaa20475f302375f,0x5f028080420b90b9,0x42d0202950322957,0x292775f675f52d02,0xb952d0295032875f,0x29ab4f0259059229,0x65f855f0c45f242d,0x80205a75f05975f1,0x975f0b90b9808080,0xff50fb906db75f05,0x223f842f0bc1f051,0xb4f0dc3f18701078,0x180f50f745f0b9b,0x5f0d45ff50f38103,0x75f0b950b9265f95,0xfd75f22906d675f2,0x2aa202075f2c8e75,0x2905b75f0290f75f,0xa085f51519574240,0x85f53509515252cb,0x385f302285f05291,0x420b90b90eaaa20,0x85f05a75f80445f8,0x915585f35ea75154,0x4fa0f151f4565ea0,0x45f0445fea40942f,0x75f02775f50fa0f8,0x5f06d0282050ba25,0xd2916d0721012748,0xba26d01230321080,0x22965d0229b906d0,0x996696e5dd5d0c5d,0x9b85fa85f61985f6,0xbf93b992b03b68b9,0xc85f3b6f92b33b32,0x5f99699fb4f810f0,0x5ff85f0e85f8b6d8,0xe74f16199195f609,0x9915295f17199199,0x69595f495f6395f1,0x5f8462695f626691,0x40696f9693696a79,0x6a26a4040690895f,0x5fb95f0a95f2995f,0x3695f985fd95f6c9,0x3693f95fe95f6f96,0x630c4f00d3f60a5f,0x2a5f3633a61a5f3,0xfa42f613733a5f63,0xff74f314f1d3f323,0x3a33a33a4a5f31c4,0x7a5f6a5f6355a5f3,0x1636b9619768a5f1,0x6e3d53d650fb9296,0x650f63cb975d0f4d,0x4a85f56d46d036d,0x551f4290666de95f,0xfea5fda5f069066d,0xa0f90ba2c0b5ffa5,0x402906061b5f0303,0x5740c42f466d651f,0x3b5f0ba2b5f51519,0x4b5f53509515066d,0x35ea57515290ba56,0xf63d45609155b5f,0x95fb85f056ea46fb,0x69060690df95f057,0xec1f851f90dfb4f0,0x30f97b5f02962d0,43385494]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_7 : List (List Nat) := decS s13_W 46 [0x90243196024ba136,0x1319607924131972,0x573c0241319702d9,0x6021319560241319,0xa024131970641319,0x1319760241319771,0xfc72902413a0d704,0x602413fc62902413,0x7924137290243e9,0x913629024138b729,0x562902413572902d,0x2902a4d136290213,0x413f962902413f97,0x13f95290213f9602,0x4137729026413702,0x362902cb41372902,0x29024135c702cb41,0x13e953e7024135c6,0x36024105d3e97024,0x413e96ad7024105d,0xe9702413adde9702,0x27ad4136027ad413,0xe9ac702413e9dc70,0xd1d2413e9702413,0x3e9b0d70d1d24136,0x60241d2d3e970241,0x92413e970241d2d3,7]
theorem s13_l_8_7 : LevelN true s13_T 8 s13_d_8_7 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1324 [0x19b5f701078b5f29,0xd42f0fc1f951f90d,0x5f293c4f3d3f423f,0x5f3090dbb5f80dab,0xddb5f62950610cb,0x5ffb5f0eb5f90d09,0x5f995fd85f06060c,0x3c029f9a5d4a5f1a,0x2c3cbb5f7b5f0b5f,0xfa51ff980d72d62d,0x4d3f523fe42f00d1,0x4c5f3c5f2c5f4c4f,0x5f6c5f05c5ff90f9,0xc5f9c5f08c5ff97c,0xf2cdc5fcc5fbc5fa,0x33a261629fc5fec5,0xf63db5f3b5f6eb36,0xc4f020d5f3692f42,0x3633a33a4c5f3235,0xfe90302d5f31d5f6,0x12d0e9a95f101e85,0x5f050536d02a3aaa,0xf623f052f03adaeb,0x5f12dda3a6c4f5d3,0x14d5f3d5f0c93a5c,0x69035d5f03603040,0xd5f060c933a6d5f0,0xad5f369d5f8d5f37,0x30cd5f329bd5f369,0x7b95f101f85f70f9,0x546d033a33a22d3,0x52f83a33a3fb5f05,0x2d37c4f6d3f723f1,0x5f033a33a306c5f2,0xe5ffd5f3ed5fdd,0xe5f3e5f2e5f31e5f,0x95f703a05e5f3c94,0xc97c95f23d0395f0,0x90c5f050556d032d,0x4f7d3f823f252f0c,0x6e5f07c5f32dc98c,0x656296b963967e5f,0xf61d1fe51f970fb9,0xc5fb96b99c4f08d3,0xfdd5f03d5f970f6b,0xa5f02495f02966e5,0xf8e5f06902429026,0xa0f90ba2cae5f9e5,0x690ba029be5f0303,0xf030f902962d34d0,0x52f02027a5f02595,0x82d1d5f42d923f3,0xe5f0de5fbace5f06,0x60f5f082dfe5f29e,0x2d059d95f0195f59,0x9505082d3a5f0294,0x9d3f2d1ff51f82d2,0x5f82dcc5f29ac4f0,0xf94347e5fed5f84d,0x615f45041401f5f4,0x240370f2f5f02c5f,0xf5f5f5f4f5f3f5f4,0x47672f40434f9426,0xf5f03c5f715f4540,0xf5f8f5f5141400b7,0xcf5f11abf5faf5f9,0x11a5b02f11a741a6,0xf40ff5f4ef5fdf5f,0x429106f3c81c0006,0x2d04021d4090ff0d,0x23f662f0350090f9,0xc4f0ad3f306f343b,0x317f5f201022f5fb,0xd406f3294c5f815f,0xf930a30a30a92d92,0xf30506f320602060,0x904806f35706f606,0x3906f03530a5d32,0x40a4030a30a03102,0x5fda0a15e940762f,0xf5c950a50a57955c,0x3c94c06f3b06fa06,0xa34da53530d06f1c,0x915f315740862f40,0xa30a305356c5fc9,0xf3f06fe06f5350a5,0x216f3116fc94016,0x40962f4da316f50a,0x5c957c5fc9df5f57,0xa62f40a4516f416f,0x58c5fda0a13f5f50,0x616f5c950a50a579,0xf1c3c94816f3716f,0xb62f40a34f950916,0x9a15f38f5f4f5f50,0xa530a305359c5fc,0x6f37313b16fa16f5,0x2f0a30a313c96c1,0xd3f583fc23fc62fc,0x50a30a30a3cc4f5b,0x4f16f3e16f5d16f3,0x40a50126f3026fc9,0xc99f5f5f5f50d62f,0x326f226f5c95ac5f,0x26f626f526f426f3,0xfe62fd02fc90ac97,0xdc4f5cd3f683fd23,0x561f4926f5826fc9,0xf04b26fa26f0a80f,0xc0b9ef5f03904c26,0x90090f903bc5f3,0xd0405029826fd16f,0x4b9030f902972d44,0xf5f02040780f661f,0xfe16f0a902cc5f8f,0x6f076d761f405926,0x5f04f26f04e26fd2,0x3dc5f3c0b9af5f6f,0xa16f616f076d0f90,0x61f76db90529226f,0x1967036f6163d1f8,0xb9ec4f0dd3fe23f6,0x6f5a06f76d61636,0xf04050290b9416fe,0x46030f902972d672,0xf5f02040870f961f,0xb16f716f02fc5f8b,0xf29701210725326f,0x951032301280d136,0xf0f23fe02f229602,0xf0b06f2ec5f29fc4,0x3893f4105516ff06,0xf41a336f236f0790,0x436f404040407436,0x347984536f814741,0x16bed3f133f16b18,0x36f16b546b636f16,0x7a04040094f47087,0x140404040836f414,0x434936f82836f474,0x814379006f484879,0xf348772f41373834,0x8379a36f36379006,0xda0c36f34b36f010,0x307931c936f536f0,0x36f4e36fd36f0290,0x802907903046f0f,0x1f406146f80803c8,0x146f804040650fb6,0x3f872f240404626d,0x3212ba4107212788,0x6f346f0246f23012,0x646f546f026d2944,0x746f8080603050ba,0x6d80808080b98030,0x40f70fc61f4846f2,0x846f06404106f0ba,0x4674160790946f34,0xea4972f6570fd61f,0x6fea560916a46f36,0xc46f0b46f570f610,0x8101820e46f6d46f,0x6020206037992d32,0x72f0056f34f46f30,0xfd3f156f343233fc,0x937937992d30d4f0,12924154631]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_8 : List (List Nat) := decS s13_W 49 [0x913e9602413e98b7,0x9573c02413e9702d,0x970213e95602413e,0xa02413e97026413e,0x3e97702413e90a71,0x70792413b9d70241,0x24132c607924132c,0x2138b60241366d60,0x6413707921356079,0xa71a079241370792,0x7924137707924130,0x24136079c9241370,0x5d7d80f0241360c9,0x241325d607924132,0x56d38b702413da60,0x8b7024156d360241,0x403e13602413e80f,0x138b70241311d602,0x6c3e024136c3e024,0xd4138b702413f80f,0x8b60242d41360242,0x71a024138b702135,0x36021355024138b7,0x61a02d9136026d91,0x2d9137602d9130a,0x352d73c0241363e7,0x60241352d63c0241,0x3c0213560241352e,16108634423]
theorem s13_l_8_8 : LevelN true s13_T 8 s13_d_8_8 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1179 [0x556f456f03356f03,0x4e90790303801034,0x46f36d0795e94101,0x72f479dab46fc5d2,0x40c979da5da7940d,0x79c90c9379470d03,0x6f329c36f34656f3,0x9574101470793075,0xfd5d346f46d07937,0x340e72f479343c46,0x90c903793793035,0x6f3c9956f34856f3,0x733d736f470790a5,0xd46fe5d446f56d05,0x80535c940f72f4c9,0x6f0b9290b9808080,0x6f00c0f071f40654,0x6f04d56f04c56fb5,0xa80404079030b904,0x790790f56fe56f4e,0x166f34ba066f030,0x460290480404079,0x803079029746f54d,0xf4e46f646f808080,0x6f21230401c0f171,0x23233d4f23366f26,0x312321217234466f,0x766f1666f566f232,0x33f866f151610913,0x306f30d5f231e3f3,0x6f2a66f966f1156f,0x35f46f33a31370b6,0xd4f2e3f433f382f0,0x93033a406f545f34,0x30363f1d02c66f30,85340356148123247,0x6f37983f533f482f,0x4f184f324f3e3f96,0x176f076ff66f096d,0x235476f376f3276f,0x676f62576f616280,0x6f23973d2392633f,0x776f609027d4f0a6,0x960908208645f63,0xf60962496f66f090,0x76fa76f4c2009876,0x76fc76f2302420b,0x76fd76f876f23289,0xf76f62616328925e,0x582f280209649363,0x4f0b66f2483d2426,0x490490420849028d,0x186f5c086f6176f,0x2323486f386f86d2,0x1d5f2026a9321209,0x586f086f276f2028,0x886f232786f0686f,0xf2566f466f315c21,0x6f30930939d4f624,0x25c20965c09309d6,0x31fdf0f96d3596d3,0xf733f882f112f098,0x86f1b86f7a86fa83,0xf724f4e3f1d86f7c,0xf309225f3ad4f284,0xff86fe86f2d5f945,0x9256f506ff46f096,0x76f376f196fd66f0,0xe76fd76f095186f4,0x7423686f586f186f,0xb0d35296f313193,0x4932101496f25a9,0x2666f34230996d36,0x20493493493bd4f0,0x3596f5751596d320,0x2f44934360a0d495,0x313786f549034098,0x2309389329696f37,0x24c3a93a9385d15d,0x320232326372386d,0xa31f1632320796f2,0x1716896f13484f16,0x6f806f362315996f,0x632312626a96f155,0x32023b96f2023232,0x63ed4f0237013232,0x3aa456f35313293,0x63a9631973c96f13,0x6320309395d005d,0x15742403893232a9,0xd589589d96f5303,0xa0d373132908956b,0x650c66f325346356,0x20323a93e96f0230,0xe4f021270107230,0xf31a6f0a6ff96f03,0x3a6fa9456f0292a6,0xa9505a6f4a6fc66f,0x937a96fb0d30606,0x96a6f5a6f4a6f353,0xf7e3f833fa82f030,0x6f7a6f2a902021e4,0x6f0289030890208a,0x2020202032a939a,0xc909c6db6d37a6d3,0xd5c0dc920d59ccc7,0xf1fa6fe9009808d0,0xb6fe92b6f1b6f0b6,0xf82f212f0104b6f3,0x2e4f8e3fa33f933f,0x36d02a5b6f02a009,0xd05c0d093d5fb45f,0x424a2d07b6f5a9a2,0x899b6f518b6f5e9,0xb6f589589ab6f52a,0xb6f5e9515a97b6fb,0x945095db6f4952ac,0x6f54904940092f44,0x2a0e901210e92eb,0xfc5d1c6f0c6ffb6f,0x209a2d05a9da2c6,0x93e4f0b33f312f28,0xd0da94d5fc45f0a,0x403c6f43eb6f5a2d,0x24c6f4738a450431,0xc6f3434143741413,0x38c6f17c6f6c6f55,0xfc31f1745169c6f1,0xf16d5ff45f415512,0x3137bc6f4ac6f5c6,0x40292f4379355f36,0x74041d4093037953,0x94dc6fcc6f55c6f3,0xfc6f04ec6f01009d,0xd009009ac6f03904,43456]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_9 : List (List Nat) := decS s13_W 51 [0xa2d41373c0241377,0x3d702a2d41363c02,0x2413e3d63c02413e,0x4169360241693570,0xd13602413db5702,0x1360992413570249,0x360247b135709924,0x57026413570247b1,0x241350a71a02413,0x2135f7d602413577,0x13501d6021693560,0xd13560213db5602,0x511d602135dc6029,0x5da6099213560213,0x1356027b13560213,0x350a61a021356026,0x2641370213576021,0x2641605924136059,0x4135a70592415059,0x415a5026415a6026,0x2413600b26413702,0x413608a26413700b,0x30a6064130a608a2,0x1376026413770241,0x2641370241376264,0x641361a2641361a0,457551784931744]
theorem s13_l_8_9 : LevelN true s13_T 8 s13_d_8_9 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1740 [0x24090a930d6f0104,0xd0a90a9bc6f02040,0xc6f4c6f0404103d0,0x30305a90cc6f3096,0x9e3fd33f6761609,0x55f631d6f034e4f,0x405029056cc6f090,0x7c6f320403603010,0x7012107250dc6f30,0xa93a93355f2d6f03,0xf0e33f612f230260,0xfa97d5f155f035e4,0xd6f3d6f373050dc6,0x1373ae3f143f1314,0x151096d6f5d6f109,0xfc1d7d6f13131313,0x6f13be3f243f18d6,0x315109ad6f167c9d,0x656fc06fad5f455f,0xdd6fcd6fbd6fa6d1,0x3732fd6f3237ed6f,0x709711e6f0e6f7ca,0xca3ca36e4f792f73,0x3701322e6f43ca3,0x7e4fce3f343f892f,0x555f3c9c36fbd5f3,0x23d6f3030a30ac96,0x289389326d6dd6d3,0x38e4fc1d21272127,0x9389389389389389,0x5e6f2d924e6fd938,0x2723101f2125d989,0xf39e4f234f212721,0x55f23cd5f2389325,0x6fd06f7e6f6e6f35,0xdb0d8e6f6a6f8975,0xbe6f2ae6f9e6f3b6,0x6f3125be6f89ce6f,0x9d6d389d6dfd6f4d,0x107ee6f1de6f7034,0x3f443f992f049349,72982509132861406,0xffe6f03493493495,0x3f649676163030f6,0x3631f6f6be4f0ee,0xc6d4964956a0d496,0xd6f7d6f39d92f6f6,0x8d9392e6f93dd9b,0x4e6fd9094c3d9098,0x96fe6f4cae6f9e6f,0x704d1f671f098080,0xf6f5f6f4f6f13f6f,0x12f8108f6f7f6f76,0xe3f643f543fc92f9,0x9f6f0308d90ce4ff,0xf09dd5f755f46d03,0x90f66f0930093af6,0xcf6f5a9b2d050900,0x150fcd6fc1d2b2d0,0x4495495202804a3d,0xf6f57428924771f2,0xf6f530404ef6f51d,0x535895890076f89f,0x57515895a9cf6f53,0x450950915353007f,0x9804b3dd9dd6fc1d,0x71fd944986dbe6fd,0x4904040d92f44948,0x30a9107f5490176f,0xf207f03070121072,0x93507fd5d407f307,0x9b2d05a93c2d230a,0x3d210fed6f8d6f20,0xf0ce6f5e6f28082c,0x971fa98022f6f0f6,0x4f8743fa12f25d1f,0xfa9ed5f855f080de,0x7f5b2d020a90276,0x5c1f807f707f3731,0xf4907f37e9376c1f,0xc07fb07f37373a07,0x943f7f92f1717131,0xf13ee4f1710f3f71,0xf07f3e07fd07f201,0x17f117f8a2f1017f,0x917519b317f193f2,0x6f016f2e5fb55f30,0x7f617f517f417f85,0x71f917f817fa6d71,0x71717173137571f4,0x7fc17fb17fa17f31,0x17fe17f373a6d7d1,0x7f127f73027f7caf,0x4fe4f0a2f79b7522,0x427f327f3e5fc55f,0xf037201f30a527f3,0x30f4f1f3fa43f1a2,0x1e5fe55f956f4e5f,0x27f37627f30090c9,0x27f725f625f827f7,0xf3fb43f2a2f03799,0xa27f303116f1f4f2,0xa6fc6d3c27f7b27f,0xa2f0309d27f5a6f4,0x7f32f4f3f3fc43f3,0x7f927f527fe17fb0,0x6dc6de6df6de6dd2,0xc12ff31f401f389f,0x37f293fd43f4a2f,0x37f237f8a2f137f7,0x84f734f4f3f437f3,0x7f5e5fd55f33f4f6,0x6f737f637fe55f53,0x7f937f837fa56f21,0x7fd37fc37fb37fa3,0x389b37f5a37f9be3,0xb6d3c9047f37f37f,0xf3a9147f476f376f,0xf393fe43f5a2fd12,0xf4f4f784f834f5f3,0x7fc2d447f347f247,0xdf6db6de6df17fc0,0x7030349147ff6de6,0x93f0747f647f547f,0xf4f6f3ff43f6a2f1,0x9031e5f03847f035,0x47f947f09b050500,0x27fa17f417f907fa,0x3247f9bb47f38083,0x247f937f837f0090,0x7fc47f780809947f,0x7f057ff47fe47fd4,0x2fe12fb4d0257f15,0x4f7f3f153f053fba,0x65f56d03357f036f,0x57fd0dd2d056e5f0,0xb17f517f4d2d055,0x657f589347fa37f8,0x57f5740ca2f4db6f,0xa57f530957f857f7,0xfbb6fb57fd0d557f,0xf4c0d53d57f57c57,0x47fb37f80c17f617,0xe57f5040da2f4494,0x7f57f30a99b03c2d,0x30764d167f067f0,0xfe5d467f367f267f,0x7fc0dd2d05c93567,0x8427fd17f717fa0,0xa47fc2dd37fc37f8,0x53fea2ff12f808a9,0x65f7f4f8f3f353f2,0x808e57f5d2d7e5f1,0x7d7d1f1a1ffa07d,0x39a53f63917d6396,0xf60808f4ffa09f3f,0xf60808865f6cb767,0x95a1f2b07d61867,0xf3f6f0fa6f967ffa,0x7f639a67f6396c47,0x1cb10c2b061d3bb6,0x3fb53f453f16141f,0x316cb465f6884faf,0x1b56fa26fcbc67f1,0xfd67f617ac16d47f,0x7f608081500d1a67,0x7f60808965f6cbe6,0xf177f077f07d61f6,0x17d6e47f4f6f00b6,0xf377fa53f277f619,0x1cb135f1577f0477,0xb677f1cb6cb565f6,0x16576f1c56fb26fc,0xf47f5f6fec6f1b6f,0xf6b53f453f1354f6,0x884f1ec2f277f777,0x39609877f3984039,0x4081d39039039616,0x17d6396fb2a1f398,0xf60409f4f4039039,0x2a77f60a65f64977,0x2057f6f6f42b6f26,0x7d6fbb77f3980824,0x808c77f039039bc1,0x60b65f627dd77f60,0x6f03b6ffb6fbe77f,0x9087ff77f6157f7f,0x65f6fb27d235ffb1,0xd56fc26f27d627d6,0x6f4b6ffb6fb676f6,0xf187f6257f8f6ffc,0x88d1f3a1fe0d0f77,0xd77f977fe67f767f,0x87f0606b9080c53f,0xdb906b903808e0d2,0xf3b2f09d1f4a1fe0,0xbf3f18701078553,0x46fb96335fb9af4f,0x30e0d0e0d776f00,0xf9f6f05b6fe0d381,0x8290b90b96b9357,0xa77ff67f867f6098,0x1fd9395cd53fe77f,0xf0cf3f387f5c395a,0xf63287f609009bf4,0x6f0960908d908c65,0x9587f487f6096af,0x73653f4b2f634cd9,0x4f984fb44fdf3f13,0x7f613093093093cf,0x87f6395309487f68,0x4046560f01d45097,0xa0d495ea75156560,0x9056549ea4649456,0x4c0090b9887f0c03,0x7f02277fa67f0205,0x2487f02d0291df7,0x66c05d2db2da2d02,0x962902b87fa87f02,0x802a1d628026c60,0x7d2970121072652d,0x5925922965a980d3,0x5656d0da92940d02,0x87f02777fd67f024,0x39ef4f02047b2f1,0x687ff87fe87fd87f,0xb6f020550f876f02,0xf009009557fcf6f7,0x26c06297f197f097,0x80497f397f26280,0xf797f6697f597f26,0xf4550f9a1f46c897,0x53940087f377fb67,0x7f0a97f50404997f,0x7fb97f6c50550f58,0x24247d45241424c9,0x45924f97fe97f]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_10 : List (List Nat) := decS s13_W 45 [0x2419b51a02419b6,0x4134b61a024134b7,0x414b51a02414b602,0xd61a02413d0d702,0x1a0236d13602413d,0x4135b61a024135b7,0x135b51a02135b602,0x413771a24130a602,0x30a71a0413761a02,0x24162d36024162d,0x130a70241337d0a7,0x702470d13602470d,0xea130a602ea4130a,0x2ea13502ea413602,0x6413602cdd130a60,0x1370a71a02413602,0x370a6241370a6024,0x37702413743d7041,0x24114d36024114d,0x13bad770241370c7,0x9376024091377024,0x935024091360240,0x376024137b0d7024,0x602aad413770246c,0x24137da702aad413,0]
theorem s13_l_8_10 : LevelN true s13_T 8 s13_d_8_10 := stepQ (nl := 1845) (nx := s13_x_7) (decH s13_P_8 1128 [0xe60f0402dc47d524,0x1a7f5d50f520a7f5,0x4a7f397f3a7f2a7f,0xf535fe60f195a7f,0xf58e5fe65fe60fd5,0xf7a6fa76fd50fe56,0xd87f757fdf6f58b6,0x74245a7f4a7f997f,0xa7f212424547d424,0x1610d137a7f15246,0x122f341f1e2d2725,0x9e5f2415ff3fe53f,0xd52424e87f857f14,0x8a7f5e2d04021947,0xba7faa7f9a7f5152,0xe2dda7f1ca7f497f,0xf1ff3f5122fa94f1,0x5ff65fe2d1e2d635,0x8a6fb76f1f56f5ae,0x87f957fef6f59b6f,0xa7f4ba80404ca7ff,0xea7f057d0508a7f0,92072549852117631,0x90ba143034105741,0xf457daa1f4ba5ba2,0x76f05075fba40ab2,0xf6f0ab6f57d057dc,0x5241b7fa97fa57ff,0x899a7f511a7fe97f,0x589589ea7f5490f0,0x2520425a9597fb0d,0xf23040aa7f2a7f21,0x3731352525895fa7,0xf528938931389389,0x7f35893893893ff4,0x97f5248952042509,0x530ba7f6a7f3a7ff,0xb7f32b7f697f0b7f,0x959b3898e6f4b7f3,0x2f222f441f701f38,0xf5004f493ff53fbb,0x66f5be5f175f3005,0x52409562b7f197f0,0xba5b7f0256520402,0x92020ca7f4a7f262,0x6b7f0266c52b7f2a,0x424095296c527b7f,0x1b7f504025a7f559,0x404619b7f8b7f474,0x41f156464649ea1f,0x71716ab7f1345166,0x46c57f146375f415,0xb7fcb7f45451bb7f,0x49fb7f4396eb7f2d,0xc7f030542424046,0x787f02c7f67d1c7f,0x1074ea801f404084,0xb2f467dca1f41470,0x343014506ea540e,0xdf76f02905306ea1,0xf007f0cb6f67d067,0x8b7f53c7f787fd57,0x945649530c7fcb7f,0x4ea1fd94494da1fd,0x60404040464c7f5c,0xc7fdb7f9b7f56565,0x66c7f5c7f4564931,0x7349349356560404,0x5204f063ffb2f613,0x493549349363105f,0xfa01f37c7f563513,0xc2f69c7f8c7f741,0x5f3205f5304f163f,0x4934936166f53647,0xeb7f51ac7f569b35,0x56a0d495590f2c7f,0x9b95654904946494,0x3903961967bc6160,0x56296c0d09b930d0,0x9badc51519574246,0x7f052956b0d58958,0xac7f7c7f02bb7f29,0xeabc7f74d040a92,0x2043c2f0286d049,0xf020b80f086f305f,0x7f656e57f107feb6,0xec7fdc7f02897fcc,0xffc7f52080280252,0xd7f043c7f559c97,0xd7f0b80f2d7f1d7f,0x50404b80f1b1f463,0x2b3f22924d7f0212,0x7f275d7f403f303f,0x23928d7f47d7f6d,0x4f57f20de5f20259,0xd7f9d7f07015d7f2,0xb1d05920663f202a,0x6bd7f13404f263f1,0x67f10158cfcec1,0x3a4f2292cd7f0272,0x7fdd7f219c2f8c2f,0xc20e7fb50ffd7fed,0xf20ee5f20622f200,0xdd7f25910d7f167,0x59202022e7f1e7f,0x29ed7f6d7f059205,0x803e7f8ab02916d0,0xf080763f824e7f02,0x2955e7f02fe5f875,0x7ffd7f9d7f7d7f20,0x7e7f6e7f2ab2291e,0xfa87f5b7f6b7f0ab,0x3f722f28e7f02887,0xe7f9e7f02405f086,0xf207f0fb6f2fe5fa,0xfdc7f6b7fa87f267,0xe7f941fb01f291d7,0xb1fab1ce7f70107b,0x4f363f6c2f0ad1f2,0xb935f16d29505f50,0x46f72d62d575f29a,0x9503010de7f30ab7,0xc6fab0ab386f0602,0x7fee7f367f307f00,0x3b1fab1f7f0f7ffe,0x463f7c2f422fbd1f,0xa84fe44f604f593f,0x7f293f7f2f7f605f,0x72dab5f62d136f4f,0x6f9a6f486fab5f7f,0x7f467f407f0d6f1c,0x23037dbc7f5b7f88,0x2675f0646f237d0,0x7f8d7f202022916d,0x2937d02e7f0e7fad,0x60f03230760f280d,0x9b9b87f0ba7b7f07,0x9705f0963f822f22,0xf567f507f02c6f22,0x22d7fec7f7b7fb87,0x20201032a936e7f0,0x13a93805f0213730,0x2926f7f021203a93,0xe7f686f586fce6f2,0x204c2a923237e7f3,0x3d7fc2d200f5f]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := ((((((((((s13_d_8_0 ++ s13_d_8_1) ++ s13_d_8_2) ++ s13_d_8_3) ++ s13_d_8_4) ++ s13_d_8_5) ++ s13_d_8_6) ++ s13_d_8_7) ++ s13_d_8_8) ++ s13_d_8_9) ++ s13_d_8_10)
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_8_0 s13_l_8_1) s13_l_8_2) s13_l_8_3) s13_l_8_4) s13_l_8_5) s13_l_8_6) s13_l_8_7) s13_l_8_8) s13_l_8_9) s13_l_8_10)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 513 = s13_d_8.length := by decide +kernel
def s13_P_9 : List (List Nat) := [[10,3,8,4,6,25,20,50,54,36,57,26,68,295,78,389],[482,59,530,575,609,653,655,656,49,35,675,676,677,39]]
def s13_d_9 : List (List Nat) := decS s13_W 27 [0x2413ab60241b136,0x2413eb6022a4136,0x60824136024136a6,0x602413fa60241349,0x6aa0241360241389,0x60241339602413bb,0x60b924136023a413,0x6290241360241319,0x60792413602413e9,0x3602d9135024138b,0x35502413563c0241,0x241360264136021,0x241376024130a61a,0]
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := stepQ (nl := 513) (nx := s13_x_8) (decH s13_P_9 1265 [0x13c0f02c0f101508,0x61805c0f1014c0f0,0xf8c0f67c0f6c0f1,0xfcc0fbc0fac0f19c,0xf0d0ffc0fec0fdc0,0xf4d0f3d0f2d0f1d0,0xf8d0f7d0f6d0f5d0,0xfcd0fbd0fad0f9d0,0xfd0f06ed0f080dd0,0xf052e0f1e0f0e0f,0xf5e0f950f84e0f3e,0xf9e0f8e0f7e0f6e0,0xfde0fce0fbe0fae0,0x1010106071013ee0,0xffe0f356c0f15310,0x3f0f2f0f1f0f0f0,0xf16f0f5f0f4f0f7,0xfaf0f9f0f8f0f7f,0xfef0fdf0fcf0fbf,0x1f201f101f001fff,0x7015501f0401f30,0x901f801f701f601f,0xfc01fb01fa01f306,81047338010770689,0xf05311f0211f111f,0x11f611f511f06411,0xfa11f39911f811f7,0xf2250fb11f239250,0xe11f2d11fc11f250,0x21f021ff11f39239,0x1f421f321f2221f1,0xe0f02c0f10621f52,0x49511f491811f013,0xa21f1921f0821f10,0x21fb21fe10f1e10f,0x1fd21fe10fac0f1c,0xf131f1031ff21fe2,0xf331f167f0f16231,0x731f631f531f431,0xb31fa31f931f831f,0x31fe31f1d31fc31f,0x5241f0141f041ff,0x1f541f441f06341f,0xf841f741f3c0f64,0x1f030f330f941f03,0xfd41fc41fb41fa4,0x1f051ff41fe41f33,0x1f451f351f251f15,0x1f851f751f651f55,0x1fa51f5441f49195,0xc51f16159dc0f1b5,0xfe51fd51f106af0f,0x261f161f061ff51,0x61f741f049102101,0x2159561f461f1013,0x61f761f59259661f,0xb61fa61f12961f18,0x61fe61f2d61fc61f,0x1f06171f05071f0f,0x1f4c0f471f371f27,0xf671ff20f571f36,0x1f871f771ff20f53,0x1fb71f530fa71f97,0x1ff71fe71fd71fc7,0x1f381f281f181f08,0x41f0821f10101048,0x69471f691571f018,0x81f540f1540f681f,0xf1540f981f4881f7,0x81f1b81fa81f50d0,0x1ff81f4e81fd81fc,0xf16df0f1191f7109,0x4591f491f391f291,0x991f891f791f691f,0xb91f061fe31fa91f,0x91f0e91fd91fc91f,0xa1f071a1f0a1f05f,0xa1f921f4a1f3a1f2,0x40f850f6a1f840f5,0x1f48a1f7a1f850f8,0x1fba1faa1f840f9a,0xffa1fea1fda1f4ca,0xf1b1f54a1f6910b1,0xf161820f3d0f12b1,0xb1fd51f16001f3b1,0xb1f6b1f141f5b1f4,0x1f014e0f05c0f107,0x1f06910461f10191,0x820f1820f8b1f15a,0xcb1fbb1fab1f9b1f,0xc1ffb1feb1fdb1f1,0xc1f3c1f2c1f1c1f0,0x7c1f786c1f5c1f4,0x1f9c1f8c1f06c0f3,0x1f561f941fa21fa1,0x688b1f6a1f681f67,0x1fcc1fbc1f7ac1f8,0xf0d1ffc1f3ec1fdc,0xf4d1f3d1f2d1f1d1,0xf8d1f7d1f6d1f5d1,0x8cd1fbd1fad1f9d1,0xb11fa01f0f0fe30f,0xdd1f661fa41fb21f,0xe1ffd1fac0fed1f0,0xa1f781f771f1e1f0,0x1fe30f797989b1f7,0x1ffc1f5e1f4e1f3e,0x1f9e1f8e1f7e1f6e,0xfde1fce1f5be1fae,0xf1f1f0f1ffe1fee1,0xf5f1f4f1f3f1f2f1,0x29f1f8f1f7f1f6f1,0x1fdc0f2bf1faf1f0,0xef1fdf1f627980cf,0x2fff1f25892d1f2,0x2f302f202f102f0,0x21f2b01f1f0f8984,0xa1f881f871fb41fc,0x2f2502f798ab1f8,0x2f802f702f892896,0xfc02fb02f2a02f90,0x2f0fb20f8e02fd02,0xc41ff21fc11fc01f,0x2fbb1f4971f761f,0x112f012f00d0f40f,0x20f9999502fac1f8,0x2f4512f412f312fb,0x47812fb20f712f61,0x12fa12f912f65d1f,0x2fe12f4d12fc12fb,0x2f202f5f1f022ff1,0x422f0322f5222f12,0x722f3d0f622f522f,0xf922f822fe20f998,0xfff1fb22f8d1fa22,0xf9f1fe22fd22fc22,0x3f0fe20f8032ff22,0xd41f031fd11fd01f,0x9a1f981fa71f861f,0xf132fe20f998cb1f,0xf532f432f332f232,0xf932f832f732f632,0x11f75e0f4d0f3a32,0x32f961fe41f131fe,0xd32fc32f07f0f30b,0xdb1faa1fc81fb71f,0x5602f3e1f37bc1f3,0xf312fe32f35fc1f3,0x142f042fa9a97132,0x542f442f342f242f,0x42f842f742f3642f,0xf3c42fb42f0a42f9,0xfe42f3530d42faf0,0x52ff42f3a9752d1,0x452f352f252f152f,0x1f231f276e0f5d0f,0x1fba1fd81fc71ff4,0x32f412f324e1f3eb,0x52f652f2552fa972,0x1f77e0f6d0fd30f7,0x1fa61f051f431ff1,0xffb1fca1fe81fd7,0x2f512f702f8e1fd3,0xfa52f952f852f733,0x8e0f7d0f3c52fb52,0x61f151f531f021f7,0x30d52f0c1f4e71fb,0x1f3f52fe52f0df0f,0x1f353432f4802f9e,0x52fb9b97062f355d,0x2f462f362f4262f8,0x2f662f252f742f56,0x1f3962f862f03676,0x1fb62f3530a62f00,0xc62ff42f37b9358d,0xf62fe62fa42fd62f,0xf4f0f79e0f8d0f36,0xf251f631f121fe01,0xfda1ff81ff71fc61,0x1f373920fcc1f1c1,0xf7532f612f902fae,0x72f072fb9552f042,0x72f472f372f272f1,0x72f920f772f672f5,0x72fb72fa72f972f8,0xf9d0f920f7d72fc,0x1f351f731f221fae,0x1fea1f091f081fd6,0x2f712fa02fbe1f2c,0x2f082ff72fe72f63,0x1f6be0fad0f0918,0xf382f282f02f01f1,0xf782f682f582f482,0x831f321fd51f2882,0x591f181f551f451f,0x969d1f093c1ffa1f,0x1fff1f2a82f982f0,0xf09b02f209de1fce,0xc82fb82f6732fd12,0x952f626142ff42f2,0xfc92e72f072f262f,0xf292f192fe9d9e82,0xff9e9d9c9492f392,0x11f201f0ace0fbd0,0x61f651f931f421f0,0xf0592f4c1f4281fe,0x92f0e31f4792f692,0xff9b92fa92f992f8,0x4c02fee1ff90aad1,0xc92f55f1f4f9832f,0x2f652f242f0ad92f,0x92f0af72f172f4a5,0xa2ff92f6742f47e,0x392f292f2a2f1a2f,0x92f2a3a2a1a4492f,0x2f6a2f01ae82f3a1,0x2f5408a2f061f47a,0xf6419202f4aa2f9a,0x4ea2fda2fca2fba2,0x2fc927fa2f29252f,0xfcd0f191b2f1a40b,0x1f2111f301f29de0,0x95c1f4381f751fa3,0x9219fe1f229bd1f1,0x29229342f2932f41,0xc92082f272f4b52f,0xf4b2f3b2f2b2f1a4,0x8b2f7b2f6b2f05b2,0xb2fab2f59b2f141f,0xf1feb2fdb2fcb2fb,0x1c2f0c2f4a8fb2f9,0x1b2f3a2aa42f2c2f,0xe0fdd0f50b2fe9d9,0xf521f211f401f4ae,0xf951f851fb31f621,0xf0b1f691f481ff61,0xf0f1f54a5cd1f6c1,0xfe12fe02fd02f1f1,0x52f752f442f4aa32,0x9d9182f372f362fc,0xb2f3b2f2b2f3a2ae,4]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
def s13_x_9 := toC16 s13_d_9
theorem s13_n_9 : 27 = s13_d_9.length := by decide +kernel
def s13_P_10 : List (List Nat) := [[54,50,194,195,196,197,198,199,200]]
def s13_d_10 : List (List Nat) := decS s13_W 1 [147765]
theorem s13_l_10 : LevelN true s13_T 10 s13_d_10 := stepQ (nl := 27) (nx := s13_x_9) (decH s13_P_10 33 [0xc0f9c0f876541320,0xc0fdc0fcc0fbc0fa,0x1d0f0d0ffc0f010e,0xd0f4d0f3d0f12d0f,0xd0f8d0f7d0f6d0f5,0xcd0fbd0fad0f9]) s13_cfg s13_l_9 s13_n_9 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 11 := lowSearch s13_B s13_l_10 (by decide +kernel)
def stop_T : Nat := 240664395071815170
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,11,[5,0,3,4,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,11,[5,0,3,4,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,11,12,17,18,20,35,36,41,50,52,56],[4,5,8,16,24,26,32,40,43,51,53])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,2048,4096,131072,262144,1048576,34359738368,68719476736,2199023255552,1125899906842624,4503599627370496,72057594037927936]
def stop_QM : List Nat := [16,32,256,65536,16777216,67108864,4294967296,1099511627776,8796093022208,2251799813685248,9007199254740992]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 2047 12 11 2048 (ofL [36046397799139329,1126449931223104,2]) (ofL [1152921504606846975,1152921504606846975,4095]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]]
def stop_P_11 : List (List Nat) := [[0]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [88285446]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := stepQ (nl := 0) (nx := []) (decH stop_P_11 1 [0]) stop_cfg (LevelN_nil true stop_T 10) rfl rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 240664395071815170
def wit : Circuit := ⟨[⟨.and, [0,4]⟩, ⟨.or, [6,3]⟩, ⟨.or, [1,2]⟩, ⟨.or, [0,8]⟩, ⟨.and, [4,5]⟩, ⟨.or, [9,10]⟩, ⟨.or, [4,5]⟩, ⟨.or, [3,12]⟩, ⟨.and, [7,12]⟩, ⟨.not, [13]⟩, ⟨.or, [14,15]⟩, ⟨.and, [16,8]⟩, ⟨.not, [17]⟩, ⟨.and, [18,11]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127811__k14

theorem PEqualNP.Outside.V_meta_127811__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (240664395071815170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (240664395071815170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127811__k14.upper, PEqualNP.Outside.V_meta_127811__k14.lower⟩
