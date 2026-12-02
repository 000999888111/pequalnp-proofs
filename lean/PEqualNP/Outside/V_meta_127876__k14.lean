import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127876__k14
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
def s0_T : Nat := 16782920098433788136
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64,128]
def s0_QM : List Nat := [1,2,4,16]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s0_P_3 : List (List Nat) := []
def s0_d_3 : List (List Nat) := decS s0_W 1 [8451]
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_3 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)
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
def s2_T : Nat := 173954189937476202
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_s_0 : SliceProp true s2_R s2_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
theorem s2_s_1 : SliceProp true s2_R s2_T (240,3,[0,1],false) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
theorem s2_s_2 : SliceProp true s2_R s2_T (204,3,[0,2],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43690,4,[1,2,3],true),(240,3,[0,1],false),(204,3,[0,2],false)]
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
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,5,6,9],[0,2,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64,512]
def s2_QM : List Nat := [1,4,16,128,256,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xff80ff80ff80ff80,0x8080808080808080,0x7070707070707070,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xaa00aa00aa00aa]]
def s2_P_3 : List (List Nat) := []
def s2_d_3 : List (List Nat) := decS s2_W 1 [467204]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := by decide +kernel
def s2_P_4 : List (List Nat) := [[0,3,2,1]]
def s2_d_4 : List (List Nat) := decS s2_W 6 [0x553210095321085,0x3140653210195324,52494997]
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 1) (nx := s2_x_3) (decH s2_P_4 5 [12321]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 6 = s2_d_4.length := by decide +kernel
def s2_P_5 : List (List Nat) := [[1,2,0,3,5,7,4,6,8]]
def s2_d_5 : List (List Nat) := decS s2_W 4 [0x395321065321055,13442765601]
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 6) (nx := s2_x_4) (decH s2_P_5 36 [0x2127031042061320,0x5048231021021015,257]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 4 = s2_d_5.length := by decide +kernel
def s2_P_6 : List (List Nat) := [[2,0,1,3,4,5,6]]
def s2_d_6 : List (List Nat) := decS s2_W 1 [205060]
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 4) (nx := s2_x_5) (decH s2_P_6 13 [35618433286435]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)
def s3_T : Nat := 13757580885734768364
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
theorem s3_s_1 : SliceProp true s3_R s3_T (20560,3,[1,3],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
theorem s3_s_2 : SliceProp true s3_R s3_T (21760,3,[1,2],false) := mkSlice (w := 8) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(13107,4,[0,2,3],false),(20560,3,[1,3],false),(21760,3,[1,2],false)]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536936448]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,6,7,9,10,11,12,13,15],[0,1,4,8,14])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,64,128,512,1024,2048,4096,8192,32768]
def s3_QM : List Nat := [1,2,16,256,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf000f000f000f000,0x3030303030303030,0x3300330033003300,0xbaaabaaabaaabaaa,0x3000300030003000,0xcf00cf00cf00cf00,0xc0f0c0f0c0f0c0f0,0xfcccfcccfcccfccc,0xeeeeeeeeeeeeeeee]]
def s3_P_3 : List (List Nat) := []
def s3_d_3 : List (List Nat) := decS s3_W 1 [135284]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
def s3_P_4 : List (List Nat) := [[0,3,2,1]]
def s3_d_4 : List (List Nat) := decS s3_W 6 [0x3552109035210385,0x1403652101935240,36245557]
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 1) (nx := s3_x_3) (decH s3_P_4 5 [12321]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 6 = s3_d_4.length := by decide +kernel
def s3_P_5 : List (List Nat) := [[2,1,0,3,5,7,4,6,8]]
def s3_d_5 : List (List Nat) := decS s3_W 4 [0x3652103552139035,8925696528]
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 6) (nx := s3_x_4) (decH s3_P_5 36 [0x1216032101010120,0x413825020271304,4117]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 4 = s3_d_5.length := by decide +kernel
def s3_P_6 : List (List Nat) := [[2,0,1,3,4,5,6]]
def s3_d_6 : List (List Nat) := decS s3_W 1 [135220]
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 4) (nx := s3_x_5) (decH s3_P_6 13 [674006031147312]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)
def s4_T : Nat := 258960930004009880
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_s_0 : SliceProp true s4_R s4_T (4369,3,[2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_1 : SliceProp true s4_R s4_T (240,3,[0,1],true) := mkSlice (w := 4) s4_B s1_B s1_L (by decide +kernel)
theorem s4_s_2 : SliceProp true s4_R s4_T (2570,3,[1,3],false) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(4369,3,[2,3],false),(240,3,[0,1],true),(2570,3,[1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [131088]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,7,8,9],[0,1,2,5,6,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128,256,512]
def s4_QM : List Nat := [1,2,4,32,64,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xffccffccffccffcc]]
def s4_P_5 : List (List Nat) := [[0,2,1]]
def s4_d_5 : List (List Nat) := decS s4_W 5 [0x4160341205441204,554591129655]
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_5 22 [0x1202020101012020,1052688]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 5 = s4_d_5.length := by decide +kernel
def s4_P_6 : List (List Nat) := [[2,1,0,3,4,5,6,7]]
def s4_d_6 : List (List Nat) := decS s4_W 1 [73780]
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 5) (nx := s4_x_5) (decH s4_P_6 15 [0x270615214031010]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)
def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (170,3,[1,2],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(170,3,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_3 : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := decS s5_W 1 [8451]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (170,3,[1,2],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(170,3,[1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_3 : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := decS s6_W 1 [8451]
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_3 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (51,3,[0,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(51,3,[0,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := decS s7_W 1 [8451]
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)
def s8_T : Nat := 7485681322072112
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,3,11),(4,1,17)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (858993459,7,[2,0,4,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
theorem s8_s_1 : SliceProp true s8_R s8_T (4042322160,7,[4,1,0,3],true) := mkSlice (w := 4) s8_B s3_B s3_L (by decide +kernel)
theorem s8_s_2 : SliceProp true s8_R s8_T (2863311530,7,[1,3,2,4],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
theorem s8_s_3 : SliceProp true s8_R s8_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
theorem s8_s_4 : SliceProp true s8_R s8_T (808464432,4,[0,3,4],true) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
theorem s8_s_5 : SliceProp true s8_R s8_T (168430090,4,[1,4,3],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
theorem s8_s_6 : SliceProp true s8_R s8_T (2290649224,4,[3,2,4],false) := mkSlice (w := 3) s8_B s7_B s7_L (by decide +kernel)
theorem s8_s_7 : SliceProp true s8_R s8_T (2228258,3,[2,4],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
theorem s8_s_8 : SliceProp true s8_R s8_T (3342336,3,[0,2],false) := mkSlice (w := 16) s8_B s1_B s1_L (by decide +kernel)
theorem s8_s_9 : SliceProp true s8_R s8_T (41120,3,[1,3],true) := mkSlice (w := 5) s8_B s1_B s1_L (by decide +kernel)
theorem s8_s_10 : SliceProp true s8_R s8_T (61440,3,[0,1],true) := mkSlice (w := 12) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(858993459,7,[2,0,4,3],false),(4042322160,7,[4,1,0,3],true),(2863311530,7,[1,3,2,4],false),(202116108,4,[0,3,4],false),(808464432,4,[0,3,4],true),(168430090,4,[1,4,3],false),(2290649224,4,[3,2,4],false),(2228258,3,[2,4],false),(3342336,3,[0,2],false),(41120,3,[1,3],true),(61440,3,[0,1],true)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 26 [0x31100a0010020000,0x2030112021311031,0x1000801001002131,0x302100101110210,0x42231321020010,0x703111204122002,0x50320110030090,5350223899541510,1]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,11,12,15,17,19,20],[0,1,2,3,6,7,8,9,10,13,14,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,2048,4096,32768,131072,524288,1048576]
def s8_QM : List Nat := [1,2,4,8,64,128,256,512,1024,8192,16384,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 26 26 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xaaaaaa00aaaaaa00,0x3030303030303030,0xff000000ff000000,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xaa00aa00aa00aa,0xffffff00ffffff00,0xffccccccffcccccc,0xf0f0f000f0f0f0,0xff000000ff0000],[0xff000000ff00,0xaaaaaa00aaaaaa,0x2222222222222222,0xa0a0a0a0a0a0a0a0,0xf000f000f000f0,0xffffccccffffcccc,0x3300330033003300,0xf0f00000f0f00000,0x50f050f050f050f0,0xeeeecccceeeecccc,0xffaaaaaaffaaaaaa,0xcccccc00cccccc,0xfff0f0f0fff0f0f0,0xffccffccffccffcc,0xf0f00000f0f0,0xeeeeeecceeeeeecc],[0x505050f0505050f0,0x2222220022222200,0xa0a0a000a0a0a000,0xf000f000f000f000,0x3333000033330000,0x2020202020202020,0x8a8a8a8a8a8a8a8a,0xdd00dd00dd00dd00,0xffff2222ffff2222,0xffa0ffa0ffa0ffa0,0x5f5f00005f5f0000,0xffff3300ffff3300,0xff00cc00ff00cc00,0xff0f0000ff0f0000,0xfff0ff00fff0ff00,0xffff0000ffff00],[0xdfdfdf00dfdfdf00,0x2020200020202000,0xbababa30bababa30,0x1010103010101030,0x8a8a8a008a8a8a00,0xe0e0e0c0e0e0e0c0,0xd0d0d0f0d0d0d0f0,0xecececccecececcc,0xdcdcdcfcdcdcdcfc,0xd0f0d0f0d0f0d0f0,0xffff2200ffff2200,0xddff0000ddff0000,0xececccccececcccc,0xffa0ff00ffa0ff00,0x5f00ff005f00ff00,0xaf0f0000af0f0000],[0xeecccccceecccccc,0x50f0f0f050f0f0f0,0xf0f050f0f0f050f0,0xfaf0aa00faf0aa00,0xcceecccccceecccc,0xee00cc00ee00cc00,0xbbaa3300bbaa3300,0xaa20aa20aa20aa20,0xaaaa2020aaaa2020,0xaaaaaa88aaaaaa88,0x88aaaaaa88aaaaaa,0xc0f0f0f0c0f0f0f0,0xaaaa2200aaaa2200,0xf030f000f030f0,0xaa22aa00aa22aa00,0xaaaaaaa0aaaaaaa],[0xfcccccccfccccccc,0xaaaaa000aaaaa000,0xaaaaaa0aaaaaaa0a,0xffcfccccffcfcccc,0xaaa0aa00aaa0aa00,0xd0d0d0d0d0d0d0d0,0x2200220022002200,0xff22ff22ff22ff22,9570295239278626,0x2222000022220000,37529424241186,0xdddd0000dddd0000,0xecececececececec,0xa000a000a000a000,0xa000a000a000a0,0x5f005f005f005f00],[0xa0a00000a0a00000,0xffffa0a0ffffa0a0,0xa0a00000a0a0,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xaa000000aa000000,0xffffaa00ffffaa00,0xaa000000aa00,0x55ff000055ff0000,0xcceecceecceeccee,0xf050f050f050f050,0xaa000000aa0000,0xffff00aaffff00aa,730144440490,0xff550000ff550000,0x4444cccc4444cccc],[0x5050f0f05050f0f0,0xffaaff00ffaaff00,0x5500ff005500ff00,0xcccceeeecccceeee,0xf0f05050f0f05050,0xff00ffaaff00ffaa,0xff005500ff005500,0x3000300030003000,0xff30ff30ff30ff30,0x30003000300030,0xcf00cf00cf00cf00,0x3030000030300000,0xffff3030ffff3030,52982716575792,0xcfcf0000cfcf0000,0xaa88aa88aa88aa88],[0xf0c0f0c0f0c0f0c0,0xffcc0000ffcc0000,0xffffffccffffffcc,0xffcc0000ffcc,0x33000000330000,0x88aa88aa88aa88aa,0xc0f0c0f0c0f0c0f0,0x3300000033000000,56075093029632,0xccff0000ccff0000,0xaaaa8888aaaa8888,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc,0x8888aaaa8888aaaa,0xc0c0f0f0c0c0f0f0,0xff33ff00ff33ff00],[0xcc00ff00cc00ff00,0xaaa0aaa0aaa0aaa,0xfcccfcccfcccfccc,0xf0000000f0000000,0xfffff000fffff000,0xf0000000f000,0xfff00000fff0000,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xf0000000f00000,0xffff00f0ffff00f0,0xf0000000f0,0xa0aaaaa0a0aaaaa,0xfcfcccccfcfccccc,0xf00ff000f00ff00,0xaaaa0a0aaaaa0a0a],[0xccccfcfcccccfcfc,0xff00fff0ff00fff0,0xff000f00ff000f00,0x5555550055555500,0x3333330033333300,0xf0f0f000f0f0f000,0xaaaa00aaaaaa00aa,0xccccffccccccffcc,0xf0f000f0f0f000f0,0xaa00aaaaaa00aaaa,0xccffccccccffcccc,0xf000f0f0f000f0f0]]
def s8_P_5 : List (List Nat) := [[9,3,21,18]]
def s8_d_5 : List (List Nat) := decS s8_W 23 [0x10325ca61037b246,0x36a599610356996,0x25a97a61025a9661,0x2098594493098410,0x2592919449329194,0x103258b610325da6,0x10325ab610329b56,0x103568a610325bb6,0x36a58a610259a66,0x3db256103cb2561,0x259a7a6103eb2561,69788128784]
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_5 25 [0x1010103021010101,269488144]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 23 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[3,9,17,18,19,21,22,23,27,43,47]]
def s8_d_6 : List (List Nat) := decS s8_W 85 [0xc2453910324ca7,0x6032c2451c032451,0x7fa103466103ea46,0x325996391034699,0x1033c4510b024661,0x6613245c514c3245,0x391024a96710241b,0x26c4f9610325a96,0x51037c4510328951,0xc24510325510248c,0xac32467320985109,0x1248595149348510,0x573229195103bc45,0x6124592951493429,0x1032dc461030acc4,0x240959549034095,0x245919549034195,0x324ec63910324da7,0x10346610324fc610,0xb02466103b34662b,0x32689615b0246614,0x325661032456710,0x103200d514903451,0x10220d45103210d5,0x2440d51032430d6,0x3260d51032450d61,0x245951070d34510,0x3290d51032480d61,0x24b0d61a0d034510,0x32a51491a035103,0x259513a1a02511a,0x2a8951490389511a,0x5989513a02895103,0x459513a49045102,0x592a513a042a5149,0x3246b5073255104,0x45713246b5173255,0x71032458a71036a2,0x32457a71032459a,0x6032579513256951,0x6103258a61036a25,72943226511893914]
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 23) (nx := s8_x_5) (decH s8_P_6 311 [0x242128a10f14010,0x4c10f24213132102,0x3c10fd10f2128313,0x3430301343043602,0xf10f30831042e10f,72941688629289231,0x3120f0020f101012,81332124976615985,0x20f02320f0220f21,72691188202795810,0x20f03020f231810f,0xf517320f2220f131,90178856551609376,0x1404105041410614,0xf28747401301415,0xf0e10fc10f10442,0xf1820f720f620f52,0x132013010a20f920,0x152810f621240416,0x305020120301020,0x2323910f53050141,72393095965180195,90301855238721554,0x910101f10f04043,0xf091720f0c20f09,0x920f10921d20f052,0x903019520fe20f10,0x19720f030f1a20f1,400]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 85 = s8_d_6.length := by decide +kernel
def s8_P_7 : List (List Nat) := [[9,3,17,18,19,21,22,10,1,2,16,20,23,42,45,71],[80,6,4,13,26,7,11,12]]
def s8_d_7_0 : List (List Nat) := decS s8_W 66 [0x3c0d24610324ca6,0xd0324610324d0d61,0xa24610324f0d61e0,0x2461032401d6103e,0x461032411d6fa103,0x71034699610321d2,0x2499697391032499,0x41d610331d246103,0x1d610b0324610324,0x61032461d6103245,0x1d1032461032471d,0x3241b61032491d68,0x324a971024a96610,0x9610324a97973910,0x6103a1d246103282,0x3248f9710b1d248,0x324f9610248f961,0x324c1d61024f951,0x24e1d6d1d1032461,0x98610324f1d6103,0x2486103248671032,0x248613248d9614a3,0xb96103248b9713aa,0x86103e9248713248,0x2461324869617324,0x610312d24610302d,0x2d1032461032422d,0xd032461032442d63,0x6297103229196152,0x9614a32429610324,0x9103242971324d92,0x4b929613aa24296c,0x6929617324296132,0x971032091961324,0x1030a40961030a24,72913310708703814]
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 85) (nx := s8_x_6) (decH s8_P_7 581 [0x23b9246140404146,0xb10f40923214024,0x12161242d10fc10f,0x21618940401e10f2,0x204604603040f10f,0x5f10fe10f46500f1,0x23020f2500f4500f,0x2120f020402021b9,0x32320230304020f,0x20c9423140346232,0x1451451412220f30,0x420f17320f432032,0x303045030343520f,0xf456841620f31014,0xf4800f5620f220,0x14131b9303720f28,0x21412720f3820f13,0x4021018123121213,0x1029029020c92920,0x522905020292052,0x4294510429450202,0xf040429450291040,0x917b20f4920c9920,0x1901901902c20f10,0x92019010401590,0x59103103020e20f4,82534865874915344,0x602902052967205,0x9206020528050205,0x2151012350282502,0x1505290135653101,0x30f10152905295,0xf20f308013010351,85621320056910064,0xf431210124242423,0x5919081213171330,0x491012149201910,0x915724212430f101,0x1282151610212610,0x2010616202125216,0x5181212121210120,0x430f383215151651,0x631018630f1530f2,0x7161303173101083,0x7417461613131731,0x1730f48917410474,95252]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := decS s8_W 62 [0x2472d610340962d6,0x92d6182d03246103,0x9710324096710324,0x103240971032409d,0x9ba6c90324096c9,0x5a603e9240960324,0x9607324096032409,0x103a2d2460324097,0x2d03246103b2d246,0x4619710d2d32461c,0x196c903241961032,0x10324b91970324ba,0x245a19603e924196,0x4791960732419603,0x4e2d610324da6032,0x3d61f2d032461032,0x610313d246103240,0x3d1032461032423d,0x53d2461032443d63,0x34661034d966103,0x9246610246b96c91,0x324671073246710e,0x6971032467973910,0x61032463d6103246,0x914a034614a034d9,0xd0324610373d246c,0xa3d693d103246183,0xd610324b3d610324,0x1032d3d4610324c3,0xb10324610324e3d6,0x4d24610324f3d62,0x4ba61032414d6103,0x4610324d246c9103,0x61032434d6103b32,271729741]
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 85) (nx := s8_x_6) (decH s8_P_7 600 [0x1913145131378917,0x2191410119591191,0x5743510353915121,0xf101516153031091,0x2010602021210830,0x1760103032106101,0x8386265617676062,0x5315161383130316,0xf1930ff20f218313,0x3014303621212a30,0x6730303049381034,0x5060503030305093,0x636050606089060,0x3130105051010303,0x5383010536313010,0xf3b30f430f282303,0x1539625202080c30,0x423d30f239560515,0x391413e30f139020,0x1604073921516109,0x7040405f30f03916,0x1390914306046039,0x499040f674614094,0xd94d96d914146099,0xf50945e94140f04,0x4740e94e95040424,0x3009340f4a94a950,0x40f2530404390390,0xf3b9041091704014,0xf03903904040d30,0x3640f540f1720f02,72217303477915728,0x1201204109140721,0x3030091417043010,0x9016121802041010,0x2048840f61692126,0x4201212420616121,0x99450e00f0426202,0x69940f2804994104,0xf02021402a40f109,0x2010404040f02b40,0x434389610304204,0x4306720606467016,0x4d9a90145037103,0x40f04090169140f2,0x30101010102104c,3]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_2 : List (List Nat) := decS s8_W 63 [0x4d03246103254d46,0x484d6103274d4616,0xb961094d32461032,0x6103a4d24610aa24,0x324c4d6b4d10324,0x24e4d610324d4d61,0x5d6103f4d246103,0xd615d10324610324,0x614b032461032425,0x32435d61024b95a,0x9245a61045d32461,0x455d615b0324610e,0x2461032465d61032,0x6185d0324610375d,0x11a073261095d324,0x1073289610324896,0x6149032461032895,0xa614903451490734,0x9613a07246107342,0x9510724596103245,0x7961732479610245,0x6960732469610324,0x2463907324610324,0x5639103245739173,0x2553910325610324,0x5d6391032a5d6103,0x6103c5d24610324b,0x9132469639032479,0xe5d24610324d5d63,0x3246103f5d246103,0x6979639103246107,0x6d61324697960324,0x610316d246103240,271740196]
theorem s8_l_7_2 : LevelN true s8_T 7 s8_d_7_2 := levelStep_fast (nl := 85) (nx := s8_x_6) (decH s8_P_7 435 [0x12012103d40f1045,0xe40f283050914215,0x2150f107917f40f,0x3c95421310312121,0x1242529513154505,0x143143101990e946,0x4250f5810101010,0x710350f141240f31,0x340315107979141,0x46341f00f5313431,0x34013841a94104a9,0x104340f13450f131,0x316131543121214,0xf1650f550f079121,0x232321493850f750,0x1a50f950f2832323,0xf103232c50fb50f,0xf550f3040421044,0xf23070e50fd50f95,0xb30f930f3530f130,0xfa50f650f3690141,0x50f750f20060ff50,0x5145791f50fd50fb,0xf0c50f850f30914,0xf230f2145060fe5,0x30810c30fa30f363,0xf020310320801212,0x60f360f03260f160,0x560f023101910314,0x860f14760f0660f4,0x20f120f190203194,0x540f101010101918,0x60f1019103203210,0xfc60fb60f0a60f9,0xf10101010e60f1d6,0x60f360f160f10640,0x46046159019960fa,0xf038a60f0281450,0x4928314512121296,0x1959019791091769,0x103460f120260f10,0x45040460303030]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := ((s8_d_7_0 ++ s8_d_7_1) ++ s8_d_7_2)
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append (LevelN_append s8_l_7_0 s8_l_7_1) s8_l_7_2)
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 191 = s8_d_7.length := by decide +kernel
def s8_P_8 : List (List Nat) := [[9,3,19,2,1,10,17,18,0,21,5,51,20,87,23,135],[4,149,159,173,192,194,205,206]]
def s8_d_8 : List (List Nat) := decS s8_W 19 [0x10324a9610324996,0x6103242961032486,0x6103241961032409,0x9614a03246103246,0xa6c910324610324d,0x96103aa24610324b,0xa6103e924610324b,0x2461073246103245,0x6961032479639103,66340]
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 191) (nx := s8_x_7) (decH s8_P_8 737 [0xfb10f619a10f245,0xf2f10fe10fd10fc1,0xf6220f2120f6020,0x9262192420f84532,0x523620f520f61921,0x820f245a10f720f2,0xfb20f7a20f2920f7,0x4f20fe20fd20fc20,0x800f2800f030f343,0xf130f732800f272,0xc10f430f05029423,0xf303530f39820f05,0x4930f830f730f630,0x30fc30fb30fa30f0,0xf30f390e30f294d,0xf39240f140f040f,0xf0390540f440f34,0x840f651294740f64,0xf1313a20f15e10f,0xc40fb40fa40f1494,0x40f16e40f294d40f,0xf1250f150f050f6f,0x4650f550f450f350,0xfa50f950f850f549,0xf18c50f5020f1b50,0xfa30fd50f1313c20,0xe30f4f50fa40fe50,0xf160f15060f1549,0x560f460f15360f26,0x494860f760f660f,0xe20f75220f960f05,0x60fc30f0a60f7303,0x49e40f4c60fc40fb,0x7f60fe60f0d60f70,0x370f270f170f070f,0x9424a10f09470f0,0x70f59670f253570f,0x70f2970f59870f27,0xf59c70f2b70f59a,0xf30f030f3420f8d7,0x35d60f060ff40f09,0xf080f3f70fe70f8,0xf480f380f280f18,0xf050f040f612658,0x96986014e10f6468,0x870f13980f1880f6,0xc80fb80fa80f0513,0x80f64046c10fd80f,0xf80f279670f2869e,0xf290f190f090f05,0x150f140f67962639,0x79069e70f860160f,0xf28600f20790202,0x260f250f610f02b0,0x90f610fe60f0360f,0xf70f8600f220f044,0x202b00f08989880f,0xc70f23690f2b00f0,0xf290fb80f790f03,0x990f0414020f7589,0xa90f0313a70f1889,0xc90fd80fb90f090f,0x898f60f460f71078,0xf634d90f64820f61,0xe90f05601350f240,0xf0a0f19930670f25,0xf19933a0f2a0f1a0,0xf254a0f09700fa20,0x6a0f19935870f5a0,0xc00f9a0f8a0f7a0f,0x440f340f700f3092,0xf3070f09109450f1,0x1c00f2121c00f080,0xf72d00f1aa0f399,0x71540f74ba0f74c2,0x25ca0f25170f560f,0x121d00f180f3a70f,0xf0a0f13a91d00f2,0xf71a93fa0f6a0fea,0xf050b0f09404e20,0xf2a0f0a935c70f1b,0x72033b0f8a0f2b0,0xa0f302270f660f71,0x74b0f4a30f760a9a,0xf647b0f6b0f5b0f,0x370f760f7550f64,0xf9b0f8b0f05280f1,0xf090f08bb0f5ab0,0xb0fdb0f1cb0f310a,0xfc91c0fb913fb0fe,0xc9b95c0f4c0f3c0,0x10f1130f520f010f,0xf7c0f6c0f1010100,0x10fc40f049c0f8c0,0xf050380f104ac0f0,0x13cc0f1bc0f05b80,0xd95c0f4c0f038a0f,0xfd91c0fe93c0fe9,0xd0f05fc0f64041c3,0xf13032a0f15290f0,0x63d0fd92d0fb91d0,0x470f0860f161230f,0x4d0fd9b910480f16,0xd0f04140a40f5d0f,0xa0f15d80f7d0f056,0x93d0fe98d0f03136,0x1740f0620f72d0fc,0x9c910580f107650f,24980541694]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
theorem s8_n_8 : 19 = s8_d_8.length := by decide +kernel
def s8_P_9 : List (List Nat) := [[0,2,1,26,27,28,29,30,31]]
def s8_d_9 : List (List Nat) := decS s8_W 1 [1061445]
theorem s8_l_9 : LevelN true s8_T 9 s8_d_9 := levelStep_fast (nl := 19) (nx := s8_x_8) (decH s8_P_9 27 [0x20f108765214320,0x20f320f220f120f0,0xf720f620f1520f4,0xfb20fa20f920f82,194]) s8_cfg s8_l_8 s8_n_8 rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 10 := lowSearch s8_B s8_l_9 (by decide +kernel)
def s9_T : Nat := 10995706271387654296
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_s_0 : SliceProp true s9_R s9_T (240,3,[0,1],true) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(240,3,[0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [1,2,4,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s9_P_3 : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decS s9_W 1 [8451]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)
def s10_T : Nat := 434041037028460038
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (15,3,[0,1],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(15,3,[0,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4]
def s10_QM : List Nat := [1,8,16,32,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P_3 : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [8451]
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)
def s11_T : Nat := 12442509728149187756
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_2 : List (List Nat) := []
def s11_d_2 : List (List Nat) := decS s11_W 1 [8451]
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_2 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)
def s12_T : Nat := 16999096179132787688
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
theorem s12_s_1 : SliceProp true s12_R s12_T (255,4,[0,1,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
theorem s12_s_2 : SliceProp true s12_R s12_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s12_B s10_B s10_L (by decide +kernel)
theorem s12_s_3 : SliceProp true s12_R s12_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
theorem s12_s_4 : SliceProp true s12_R s12_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(65280,4,[1,2,0],true),(13107,3,[0,3,2],false),(3855,3,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [4505799724564480]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5,6,7,8,9,11,13,14,15],[0,1,2,4,10,12])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,128,256,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0x5454545454545454,0xfcfcfcfcfcfcfcfc]]
def s12_P_3 : List (List Nat) := []
def s12_d_3 : List (List Nat) := decS s12_W 1 [135236]
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[0,5,1,3,4]]
def s12_d_4 : List (List Nat) := decS s12_W 1 [2428981]
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decH s12_P_4 5 [274960]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[3,4,0,1,5,2]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [135220]
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decH s12_P_5 8 [269505586]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)
def s13_T : Nat := 9763952978238146432
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,256,512,1024,32768]
def s13_QM : List Nat := [1,2,4,8,16,32,64,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P_4 : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := decS s13_W 1 [205060]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)
def s14_T : Nat := 16999659137676274666
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : SliceProp true s14_R s14_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,8,9,11,13,14,15],[0,2,4,10,12])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,256,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,4,16,1024,4096]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s14_P_4 : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := decS s14_W 1 [205060]
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_4 1 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)
def s15_T : Nat := 16771379212069103752
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (4294901760,7,[3,1,2,0],true) := mkSlice (w := 16) s15_B s2_B s2_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
theorem s15_s_2 : SliceProp true s15_R s15_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
theorem s15_s_3 : SliceProp true s15_R s15_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s15_B s14_B s14_L (by decide +kernel)
theorem s15_s_4 : SliceProp true s15_R s15_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) s15_B s9_B s9_L (by decide +kernel)
theorem s15_s_5 : SliceProp true s15_R s15_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_6 : SliceProp true s15_R s15_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s15_B s9_B s9_L (by decide +kernel)
theorem s15_s_7 : SliceProp true s15_R s15_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
theorem s15_s_8 : SliceProp true s15_R s15_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) s15_B s11_B s11_L (by decide +kernel)
theorem s15_s_9 : SliceProp true s15_R s15_T (15728880,3,[0,4,1],false) := mkSlice (w := 4) s15_B s11_B s11_L (by decide +kernel)
theorem s15_s_10 : SliceProp true s15_R s15_T (808464432,3,[0,4,3],false) := mkSlice (w := 4) s15_B s11_B s11_L (by decide +kernel)
def s15_Z : List SliceD := [(4294901760,7,[3,1,2,0],true),(4042322160,6,[0,1,3,4],false),(1431655765,5,[1,2,3,4],false),(3435973836,5,[0,2,3,4],false),(1145324612,4,[2,3,4],false),(65280,4,[0,1,2],false),(1347440720,4,[1,3,4],false),(61680,4,[0,1,3],false),(572662306,3,[2,4,3],false),(15728880,3,[0,4,1],false),(808464432,3,[0,4,3],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 54 [0x1100310100000010,0x32210032010031,0x1003103022002001,0x311200213160312,0x3321020031310040,0x3122003223122004,0x402320200040302,0xa030210020032220,0x3001004123022000,0x1210200431210200,0x1020040221020040,0x1002002131002002,72374257716298801,0x3120020010010042,0x2002004112002004,0x200422310200412,0x1020032112043010,0x3112000800504023,0x90433102200420,0x7021314030031220,0x2102003003211100,0x313130210100501,0x51120021030006,0x3212105334112003,513]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,7,11,13,14,15,16,17,18,19,20,21,23,27,29,30,31],[0,1,2,4,5,6,8,9,10,12,22,24,25,26,28])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,128,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,134217728,536870912,1073741824,2147483648]
def s15_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,4194304,16777216,33554432,67108864,268435456]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 54 54 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff000000ff0000,0xf000f000f000f000,0xc0c0c0c0c0c0c0c0,0xe0e0e0e0e0e0e0e0,0x4444444444444444,0xfff00000fff0000,0x5050505050505050,0xf000f000f000f0,0xeeeeeeeeeeeeeeee,0xfaaafaaafaaafaaa,0xccc0ccc0ccc0ccc],[0x5500550055005500,0x3f003f003f003f00,0xfcccfcccfcccfccc,0x3f3f00003f3f0000,0x8888888888888888,0xaaffaaaaaaffaaaa,0xcc00cccccc00cccc,0x4040404040404040,0xeaeaeaeaeaeaeaea,0x7700770077007700,0x7070707070707070,0xc0ffc0c0c0ffc0c0,0x5444544454445444,0xcc00cc00cc00cc00,0xe000e000e000e000,0xe000e000e000e0],[0xeee0eee0eee0eee,0xff3fff00ff3fff00,0x88ff888888ff8888,0xee00ee00ee00ee00,0xa0f0a0f0a0f0a0f0,0x88cc88cc88cc88cc,0xffc0ffc0ffc0ffc0,0xeeaaeeaaeeaaeeaa,0x2222222222222222,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaff0000aaff0000,0x3030303030303030,0x33ff000033ff0000,0xf0c0f0c0f0c0f0c0,0x3300330033003300],[0x1fff00001fff0000,0xe0ff0000e0ff0000,0x40ff404040ff4040,0x88ff000088ff0000,0xffe0ffe0ffe0ffe0,0x1f001f001f001f00,0xee00eeeeee00eeee,0x22ff222222ff2222,0x4400444444004444,0xeaaaeaaaeaaaeaaa,0xe0a0e0a0e0a0e0a0,0xa0e0a0e0a0e0a0e0,0x88cc888888cc8888,0xeeaaeeeeeeaaeeee,0xff88ff88ff88ff88,0x7777000077770000],[0xdd00dd00dd00dd00,0x4400440044004400,0x5f005f005f005f00,0x5000500050005000,0x55ff000055ff0000,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a0,0xf050f050f050f050,0xc000c000c000c000,0xcf00cf00cf00cf00,0x30f030f030f030f0,0xaa88aa88aa88aa88,0x5544554455445544,0xaaeeaaeeaaeeaaee,0xf030f030f030f030,0xc0f0c0f0c0f0c0f0],[0xccff0000ccff0000,0xaafaaafaaafaaafa,0xcc0ccc0ccc0ccc0c,0xaa00aaaaaa00aaaa,0xccffccccccffcccc,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0xffccffccffccffcc,0xcc00cc00cc00cc]]
def s15_P_4 : List (List Nat) := [[38,53,45,9]]
def s15_d_4 : List (List Nat) := decS s15_W 23 [0x5280119520c91a55,0x17b5801539568015,96446435370029696,0x528d915528b80158,0x9b5601e9553017a5,0x2955602909552301,0x18956f901555960,0x71195601a98958a3,0x7169559967155299,0x2303a195602a7156,56638037]
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_4 5 [12816]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 23 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[38,42,9,44,45,64,39,15,66,46]]
def s15_d_5 : List (List Nat) := decS s15_W 69 [0xa53010a552011a55,0x6230b97956301ab0,0x5623019a523019a5,0x964268016230c9b9,99703720148893715,0x6a64bb280164285a,0x15542801cb642801,0x3017a63aa0155280,0x9015623490119642,0x9156349015396364,0xb5623db01562349d,0x95642601e962301e,0x564260290962301e,0x4230ba0962302909,74618778339051862,0x953963601095623,0x909562301fb56301,0x29623d910956230c,0x6260129196425960,0x5660129552601295,0x56426f90162301ca,0x7164230c0523f901,0x962301a98964da60,0x968a230716460718,0x964299671626071a,0x5626071196426716,0x2a71660715526071,0x31c0162302a15230,0x3012c623ea015642,0x6015625930119642,0x603a625930156593,96310153390416931,0x9562301196969936,0xc562301695636016,620949550542867]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 23) (nx := s15_x_4) (decH s15_P_5 152 [0xf1320f2220f3630f,0xf02520f0420f1520,0xf730f820f676630,0x930f830f0930f183,0xfb30fa30f820f676,0x820fe30f3d30fc30,0x131920fc30fb30f3,0x830ff30f730ff30f,0xf57010e30f930f10,0x8150b20f88350140,0x20520940092340f3,0x31440f7230f340f8,0x30f40f20f1440f01,0x640f4640f540f00,0xf640f04030f540f,0xf740f330f230f13,0x3009740f04940f84,0xf025440f09a40f4,0x530f14a40f940f84,0xfb40f430f10340f1,0xf20740fb40f2c40,0x940f2010840f1c4,1]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 69 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[38,42,15,39,44,45,50,48,9,19,40,37,77,78,13,46]]
def s15_d_6 : List (List Nat) := decS s15_W 78 [0xa645c301542011a5,0x6c543010a5423010,0x9564230b97962301,0x801542380162301b,0x649017423aa01642,0x1564234901397423,0xa564237c01623490,0x8c642301e962301f,0x9642302909642301,0x4236010974230790,74685711102546839,75248661056570915,0x60129642301ac623,0x301bc52301295642,0x230cc1623011b562,0x42ec015423dc0164,0x42301ba642301ca6,0x2302b152302b1796,0x423f901623017956,0xda2307174230fc16,0x3018964230718974,0x301a9523071a9642,0x6230715642607162,0x23013b5642300d01,0x230110d6423ea016,0x3014b52304a14b64,0x23020d52304a1562,0x235b016423030d54,0x23040d16425b0154,0x60d1642350d0164,0x16b562370d015423,0x3016425936017230,0x6974299360174259,0x9642301696423601,0x1562301195236011,0x80d163601552360,0x5395423090d16423,0xa0d56230c9156301,0x15623b0d01562301,143577]
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 69) (nx := s15_x_5) (decH s15_P_6 693 [0x120202630f220f26,0x12730f2912912017,0x6036302062830f29,0xfa30f4930f700f2,0xf85429c30f4040b3,0x930f84730f140630,0x9e30f6d30f191012,0xf140f040f2f30f1,0x1712440f19340f24,0xf21323540fa00f10,0xf740f191d30f640,0xf4940fe30f12084,0xff30f419b40f40a4,0x40f104540f145440,0xc40f0101713940f8,0x10123841084b00f4,0x49c00f639203c00f,0xf263230961201713,0xf3032050f596f40,0x1321250fe00f3215,0x350f5932f40f3239,0xf40550f2320450f,0x149459850f750f65,0x450f250f050f4014,0x1010f1201712550f,0x171354841084695,0xff40f60606063913,0x50fa50f110f52950,0x80184498595c50fb,0x20c50fb50f54050f,0x9328014140210f10,0x3232360300907320,0xf2093410f2093020,0xf60701236d50f410,0x8404031370313150,0x1d50f410510f1050,0x12636310250f930f,0xf610f6e50f610f10,0x10171092060f3f50,0x5752160f0710f13,0x60f260f810f35752,0x60f7130171526323,0x560f09260f035354,0x202639e50f050530,0x60f910f360f0160f,0x910f5760f660f205,0x60f5a60f960f860f,0x41449f50f87c60fb,0x12a60f960f545101,0x1354101546951017,0xe60fb10f231d60f3,0x13e10f1317010932,0xf40c10f105054040,0xf02020210101e60,0xf60f230d10f020d1,0x7012009323202031,0xf14140e10f102121,0xf01070ff10f2950,0x6270ff10f6316317,0xf020f3660f1370f,0xf760f102570f1047,0x52093770f670f120,0x50870f120f109307,0xf470fa50f1070f8,0x350f740f80860f67,0x50f1270f40691050,72504062449238283,0x70f450f840f85695,0x770f570f1c50f511,72391927496597749,0x30f045550f940f85,0x650f4970f05750fc,0x404505408404505,0xf40404505054054,0x5850fa40f650fa7,1285]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 78 = s15_d_6.length := by decide +kernel
def s15_P_7 : List (List Nat) := [[15,38,50,39,45,42,0,18,48,30,6]]
def s15_d_7 : List (List Nat) := decS s15_W 19 [0x4234901642301b96,0x4230109642301fa6,0x42301296423010b6,0xc0d23016423011b6,0x30179642301d0d64,0x23013b6423071642,0xd2301642304a164,0x16b642301f0d64e,0x3013964236016423,587289922]
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 78) (nx := s15_x_6) (decH s15_P_7 380 [0xf0730f1630f2640,0xa30f10200f930f83,0xc30f200f20b30f20,0xf30f064e30fd30f0,0xf140f2040f300f01,0xf340f0120240f300,0x440fb00f2020b00,0x800f01640f04540f,0xf2940f840f740f0,0xf0120b40f800fa4,0xf400f2020400fc4,0xf21e40f20540f2d4,0xf03030740f2500,0x20050f500ff40f25,0xf2010150f10510f7,0x102317120250f510,0x4014450f10350f10,0x640f310101550f26,0x750f52e40f650f30,0xfb30f0950f850f70,0x7010505371012840,0xf30b50f30a50f75,0xf304830306020254,0xfe50f131d50fc50,0x30306160f060f8f5,0x1080360f8260f680,0x10f6040a10f460f0,0x40f30660f30560fa,0x4c50f51095103506,0xf860f090760f545,0xf09509010310f96,0xf101c60fb60f0a6,0x10f60f1604e60fd6,0xf13030070f14109,0xf09170f04010131,0xc10f5010270f10c1,0x70f940f040f2370f,0x5f40f6e40f5570f4,0xf0670fc50f51951,0x515260f605870f77,0x16a70f970f194119,0xd70f1c70fb70f194,0xf140f216e70f1010,0x80ff70f16161a40,0xf84380f280f180f,0xfb40f440f240fc3,0xa50f1250f050f4d4,0xf1a60f560f4360f,0x4f70fc70fb70f37]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 19 = s15_d_7.length := by decide +kernel
def s15_P_8 : List (List Nat) := [[0,1,54,55,56,57,58,59,60]]
def s15_d_8 : List (List Nat) := decS s15_W 1 [4337685]
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 19) (nx := s15_x_7) (decH s15_P_8 25 [0xe30fd30f87065432,0xf140f0040f1f30f,0xf1540f440f340f24,0x840f1740f0640]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)
def s16_T : Nat := 12459398484453797096
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_s_0 : SliceProp true s16_R s16_T (255,4,[0,1,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
theorem s16_s_1 : SliceProp true s16_R s16_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s16_B s11_B s11_L (by decide +kernel)
theorem s16_s_2 : SliceProp true s16_R s16_T (17476,3,[2,3],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(255,4,[0,1,2],false),(65280,3,[0,1,2],false),(17476,3,[2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [536870928]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,6,7,10,11,13,15],[0,1,2,4,8,9,12,14])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,128,1024,2048,8192,32768]
def s16_QM : List Nat := [1,2,4,16,256,512,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffaaffaaffaaffaa,0xcc00cc00cc00cc,0x5050505050505050,0xc0c0c0c0c0c0c0c,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0a0f0a,0xf0fcf0fcf0fcf0fc,0xf030f030f030f030,0xc4c0c4c0c4c0c4c,0x5054505450545054,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c0],[0x5550555055505550,0xccc0ccc0ccc0ccc0,0xaafaaafaaafaaafa,0xcc0ccc0ccc0ccc0c,0x5500550055005500,0xcc00cc00cc00cc00,0xfff0fff0fff0fff0,0xf000f000f000f0]]
def s16_P_3 : List (List Nat) := [[2]]
def s16_d_3 : List (List Nat) := decS s16_W 8 [0x239441609448164,0x7541927544023943,5793614551138962]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 8 = s16_d_3.length := by decide +kernel
def s16_P_4 : List (List Nat) := [[2,0,1,3,4,7,8,5,6]]
def s16_d_4 : List (List Nat) := decS s16_W 18 [0x1644301653590165,0x5301209530812540,0x9275401209540812,0x2502754302755306,0x1255302912531901,83198956387258768,0x5301992530189253,3152530]
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 8) (nx := s16_x_3) (decH s16_P_4 41 [0x1803201217430202,81504664062923778,72340589452304399]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 18 = s16_d_4.length := by decide +kernel
def s16_P_5 : List (List Nat) := [[1,2,0,3,10,4,5,11,12]]
def s16_d_5 : List (List Nat) := decS s16_W 12 [0x1253012653590125,0x25012b9440124430,0x1c92430127530169,82473427725788496,206475713939]
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 18) (nx := s16_x_4) (decH s16_P_5 94 [0x5653102013020331,0x61700f2600f02010,0x41010900f2800f10,74437006461243424,74060908468433409,0x281010ff00f20102,0x201210f20110f210,0x20410f121310f20,2]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 12 = s16_d_5.length := by decide +kernel
def s16_P_6 : List (List Nat) := [[2,1,3,4,5,6,7,8,9]]
def s16_d_6 : List (List Nat) := decS s16_W 1 [196900]
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 12) (nx := s16_x_5) (decH s16_P_6 18 [0xa00f18076154320,0xfd00f1c00fb00f,14]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)
def s17_T : Nat := 16755898088346413192
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,128,2048,8192,16384,32768]
def s17_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P_4 : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := decS s17_W 1 [205060]
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)
def s18_T : Nat := 12460524401540771052
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 100000 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,256,512,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_3 : List (List Nat) := []
def s18_d_3 : List (List Nat) := decS s18_W 1 [205060]
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)
def s19_T : Nat := 7668058320836127338
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_s_0 : SliceProp true s19_R s19_T (204,3,[0,2],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(204,3,[0,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 100000 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,64]
def s19_QM : List Nat := [1,4,16,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s19_P_3 : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := decS s19_W 1 [8451]
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)
def s20_T : Nat := 12459468543960345760
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_s_0 : SliceProp true s20_R s20_T (3435973836,7,[0,3,2,4],false) := mkSlice (w := 2) s20_B s3_B s3_L (by decide +kernel)
theorem s20_s_1 : SliceProp true s20_R s20_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s20_B s16_B s16_L (by decide +kernel)
theorem s20_s_2 : SliceProp true s20_R s20_T (16711935,5,[0,2,1,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
theorem s20_s_3 : SliceProp true s20_R s20_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
theorem s20_s_4 : SliceProp true s20_R s20_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s20_B s5_B s5_L (by decide +kernel)
theorem s20_s_5 : SliceProp true s20_R s20_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s20_B s5_B s5_L (by decide +kernel)
theorem s20_s_6 : SliceProp true s20_R s20_T (1145324612,4,[3,2,4],false) := mkSlice (w := 2) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(3435973836,7,[0,3,2,4],false),(4294901760,7,[0,1,2,3],false),(16711935,5,[0,2,1,4],false),(4278255360,4,[0,1,2,4],false),(1431633920,4,[1,2,3],false),(1347440720,4,[1,3,4],false),(1145324612,4,[3,2,4],false)]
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := decC 40 [4505807291940864,0x311020111020110,0x303011101011002,72110581318955264,9342551140143137,0x3221103211102111,0x50323110212100,0x1041320120004006,0x4221012004332012,0x1203200433203210,81068096662671376,0x2004203012104201,0x422303210422103,86133611691118624,0x3222104012132004,0x2200401212200401,0x43020120043221]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,7,10,11,13,14,15,19,21,22,23,26,27,29,31],[0,1,2,3,4,6,8,9,12,16,17,18,20,24,25,28,30])
set_option maxRecDepth 100000 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,128,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648]
def s20_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,131072,262144,1048576,16777216,33554432,268435456,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 40 40 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xfafa0000fafa0000,0xffaaffaaffaaffaa,0xfa000000fa000000,0x5050505050505050,0xf0a0f0a0f0a0f0a0,0xccc8cc00ccc8cc00,0xfffaff00fffaff00,0xffa0ffa0ffa0ffa0,0xa0a0a0a0a0a0a0a0,0xf000f000f000f0,0xaafaaafaaafaaafa],[0x5f0a5f0a5f0a5f0a,0xfa000000fa0000,0x500ff000500ff00,0x4c4c4c4c4c4c4c4c,0x5f005f005f005f00,0x5f5f00005f5f0000,0xfa00fa00fa00fa,0xff0aff0aff0aff0a,0x50005000500050,0x55ff000055ff0000,0xa0f0a0f0a0f0a0f0,0xfaaafaaafaaafaaa,0xafaaafaaafaaafaa,0xa0aaa0aaa0aaa0aa,0xf0ff0000f0ff0000,0xfafafafafafafafa],[0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0x5500550055005500,0xf000f000f000f000,0xfff0fff0fff0fff0,0xf000f000f000f00]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := decS s20_W 1 [7346484]
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := by decide +kernel
def s20_P_4 : List (List Nat) := [[40]]
def s20_d_4 : List (List Nat) := decS s20_W 2 [0x25019352970135]
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decH s20_P_4 1 [0]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 2 = s20_d_4.length := by decide +kernel
def s20_P_5 : List (List Nat) := [[40,20,41,39]]
def s20_d_5 : List (List Nat) := decS s20_W 6 [0x6257013646201796,0x6250138962925013,0x462091862501399]
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 2) (nx := s20_x_4) (decH s20_P_5 5 [12801]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 6 = s20_d_5.length := by decide +kernel
def s20_P_6 : List (List Nat) := [[20,2,21,22,9,23,25,45,30]]
def s20_d_6 : List (List Nat) := decS s20_W 21 [0x5439201364203a95,0xc954013b95439013,0x3d96462014962013,0x9201362501354201,0x62018642013f964e,0x6200913720130a54,0x20131a6420091364,0x1693597422a01364,88475639481590816,0x25a013542014a542]
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 6) (nx := s20_x_5) (decH s20_P_6 108 [0x3232121302302302,0x10f05030820f2102,0x20f920f0720f0508,0x4604302c20fb20fa,0xb10f010106a10f0,0xf040710232c10f7,0x1f10f08040804d1,0x20f01f10f10020f,0x40404220f0120f10,0xf0320f420f0320f,4611416208314450]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 21 = s20_d_6.length := by decide +kernel
def s20_P_7 : List (List Nat) := [[20,2,21,22,14,13,9,1,49]]
def s20_d_7 : List (List Nat) := decS s20_W 12 [0x426a013642013496,0x64201386420137a6,0xa64620136420138a,0x3642013aa6420139,0x964ca20136420ba1,0x42013da6420135]
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 21) (nx := s20_x_6) (decH s20_P_7 170 [0xa20f920f0820f242,0xf02c20f353b20f1,0xf010400f03023d2,0x30f02f20f500fe2,0x600f801070302031,0xf07600f230f070,0xf23021330f351026,0x700f3101230f0d20,0xf086530f430f0601,0x3700f02800f0800,0x101a00f700f13021,0xf310102b00f630f,0xf1c00fb00f101a0,0x5141c00f5101073,76284121281785937,0xf014086930f830f0,0xf1014110f1604110,0x210fb30fa30f0110,0xc30f310f0310f10,210706112783]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 12 = s20_d_7.length := by decide +kernel
def s20_P_8 : List (List Nat) := [[0,3,40,41,42,43,44,45,46]]
def s20_d_8 : List (List Nat) := decS s20_W 1 [4325685]
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 12) (nx := s20_x_7) (decH s20_P_8 16 [0xf01f20f87654320,86429461101350659]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)
def s21_T : Nat := 1072436025342693090
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_s_0 : SliceProp true s21_R s21_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
theorem s21_s_1 : SliceProp true s21_R s21_T (255,3,[2,0,1],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
theorem s21_s_2 : SliceProp true s21_R s21_T (34952,3,[2,3],false) := mkSlice (w := 3) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(3855,3,[3,0,1],false),(255,3,[2,0,1],false),(34952,3,[2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := decC 3 [268566528]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,32,64,128,512,1024,2048]
def s21_QM : List Nat := [1,4,8,16,256,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0]]
def s21_P_4 : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := decS s21_W 1 [4399365]
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_4 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := by decide +kernel
def s21_P_5 : List (List Nat) := [[1,0,3,2]]
def s21_d_5 : List (List Nat) := decS s21_W 1 [205060]
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 1) (nx := s21_x_4) (decH s21_P_5 4 [12816]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)
def s22_T : Nat := 13744632839234567870
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
theorem s22_s_0 : SliceProp true s22_R s22_T (85,3,[1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(85,3,[1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 100000 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,128]
def s22_QM : List Nat := [1,64]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 3 6 2 4 1365 4095 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s22_P_3 : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := decS s22_W 1 [8451]
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_3 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)
def s23_T : Nat := 12311995412979187352
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_s_0 : SliceProp true s23_R s23_T (4042322160,7,[4,3,1,0],true) := mkSlice (w := 4) s23_B s4_B s4_L (by decide +kernel)
theorem s23_s_1 : SliceProp true s23_R s23_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
theorem s23_s_2 : SliceProp true s23_R s23_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
theorem s23_s_3 : SliceProp true s23_R s23_T (65535,6,[3,0,1,2],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
theorem s23_s_4 : SliceProp true s23_R s23_T (858980352,4,[0,3,2],false) := mkSlice (w := 16) s23_B s9_B s9_L (by decide +kernel)
theorem s23_s_5 : SliceProp true s23_R s23_T (255,4,[0,1,2],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
theorem s23_s_6 : SliceProp true s23_R s23_T (3233857728,4,[0,3,4],false) := mkSlice (w := 6) s23_B s22_B s22_L (by decide +kernel)
theorem s23_s_7 : SliceProp true s23_R s23_T (5570645,3,[4,2,1],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
theorem s23_s_8 : SliceProp true s23_R s23_T (67372036,3,[3,4],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(4042322160,7,[4,3,1,0],true),(252645135,7,[0,1,3,4],false),(1431655765,6,[2,1,3,4],false),(65535,6,[3,0,1,2],false),(858980352,4,[0,3,2],false),(255,4,[0,1,2],false),(3233857728,4,[0,3,4],false),(5570645,3,[4,2,1],false),(67372036,3,[3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := decC 39 [0x2100201110060010,0x1030110020311031,0x2101003031103011,0x3100211100210110,0x1020310021211021,0x3211101011003121,9062316839547136,0x1121320031110003,0x403231200500703,0x302213200302100,0x3120320043121320,0x4112032002111304,0x1103200421312210,0x321123008000043,0x5034213123104]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,7,9,10,11,12,13,14,15,18,19,20,22,23,25,27,29,31],[0,1,2,5,6,8,16,17,21,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,4,32,64,256,65536,131072,2097152,16777216,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 39 39 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffaaffaaffaaffaa,0xcc00cc00cc00cc,0xffffaaaaffffaaaa,0xcccc0000cccc,0xaaeeaaeeaaeeaaee,0xaaaaeeeeaaaaeeee,0xff00ffccff00ffcc,0xeeeeeeeeeeeeeeee,0xff00aa00ff00aa,0x5555000055550000,0xffccffccffccffcc],[0xffaaffeeffaaffee,0xaa00ee00aa00ee,0x5500554455005544,0xee00ee00ee00ee,0x44004400440044,0xffffffaaffffffaa,0xff00aa00ff00aa00,0xeeaaeeaaeeaaeeaa,0xffcc0000ffcc,0xff00cc00ff00cc,0xaaaaffaaaaaaffaa,0x4444444444444444,0x5500550055005500,0xcc00cc00cc00cc00,0x3300330033003300,0xffffccccffffcccc],[0xffffff00ffffff00,0xff000000ff00]]
def s23_P_5 : List (List Nat) := [[36,26,5,37,38]]
def s23_d_5 : List (List Nat) := decS s23_W 6 [0x4510219645102096,0x4791023645290236,0x4102399641023896]
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_5 8 [1076896001]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 6 = s23_d_5.length := by decide +kernel
def s23_P_6 : List (List Nat) := [[36,26,24,23,22,5,25,39,42]]
def s23_d_6 : List (List Nat) := decS s23_W 18 [0x41023a9641039366,0x51023b9745102367,0x4510237451023874,0xd9023641023496c9,0x2359667102349671,0x910386410e923610,0x10209361023f9546,0x1021936410230a64,0x1021a36429102364,4]
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 6) (nx := s23_x_5) (decH s23_P_6 155 [0x2120100f01204013,0xf3047340407520f0,0x1203183920f04820,0x2132162105012362,0x5016312020525010,0x10c10f1021216210,73517895832899330,0x170101021021100f,0x820f0101010d10f0,75190068857343745,0x20f120f020f1f10f,0x1120f121c20f8029,0x220f1313220f1212,8483]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 18 = s23_d_6.length := by decide +kernel
def s23_P_7 : List (List Nat) := [[26,36,24,20,19,5,2,11,14]]
def s23_d_7 : List (List Nat) := decS s23_W 15 [0x410232a641039236,0x6410233a64510236,0x3595710235741023,0x1023641024a36102,0x235a64102366469,0x1023866a41023641,0x10238a67a4102364,4]
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 18) (nx := s23_x_6) (decH s23_P_7 206 [0x2820f121615720f1,0x6151f10f0f10f10,0x6510f42401010101,0xa20f10710f920f12,0xc20f216b20f1210,0x2400f0212420710f,0x34212400f300f424,0xf534d20f0230350,0x20f0e20f50101060,0xf12700fb10f4353f,0xf01130f0b10f030,0xf800f0202900f80,0x30f121a00f120290,0x30f01330f0131202,0xf7720f01c00f7014,0x7030f02920f1c00,0x30f0210121212702,0x30f08d00f01630f5,0x302b20f18d00f127,76543665962627312,0x1830f2010f020202,0x2210f110f02210f0,8224]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 15 = s23_d_7.length := by decide +kernel
def s23_P_8 : List (List Nat) := [[35,20,19,0,39,40,41,42,43]]
def s23_d_8 : List (List Nat) := decS s23_W 1 [4260405]
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 15) (nx := s23_x_7) (decH s23_P_8 25 [0xf1c20f876230542,0x30ff20fe20f30d2,0xf10330f230f1130f,87094320]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)
def s24_T : Nat := 11022728281475029240
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_s_0 : SliceProp true s24_R s24_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(61680,4,[3,0,1],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,6,7,11,12,15],[0,1,2,8,9,10,13,14])
set_option maxRecDepth 100000 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,64,128,2048,4096,32768]
def s24_QM : List Nat := [1,2,4,256,512,1024,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P_4 : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := decS s24_W 1 [205060]
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)
def s25_T : Nat := 182398568089780872
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_s_0 : SliceProp true s25_R s25_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(43690,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,512]
def s25_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8191 3 13 8192 67117057 549755813887 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s25_P_4 : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := decS s25_W 1 [205060]
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_4 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)
def s26_T : Nat := 12311903346060208860
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_s_0 : SliceProp true s26_R s26_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
def s26_Z : List SliceD := [(13107,4,[0,3,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,64,128,512,2048,8192,32768]
def s26_QM : List Nat := [1,2,32,256,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P_4 : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := decS s26_W 1 [205060]
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_4 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)
def s27_T : Nat := 12311995842475917052
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,5,21)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_s_0 : SliceProp true s27_R s27_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
theorem s27_s_1 : SliceProp true s27_R s27_T (4042322160,5,[4,3,1,0],true) := mkSlice (w := 4) s27_B s25_B s25_L (by decide +kernel)
theorem s27_s_2 : SliceProp true s27_R s27_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
theorem s27_s_3 : SliceProp true s27_R s27_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
def s27_Z : List SliceD := [(858993459,5,[0,3,2,4],false),(4042322160,5,[4,3,1,0],true),(4294901760,5,[0,1,2,3],false),(252645135,4,[0,1,3,4],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [2199828561936]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,22,23,25,27,29,31],[0,1,8,16,17,21,24,26,28,30])
set_option maxRecDepth 100000 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,256,65536,131072,2097152,16777216,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xeecceecceecceecc,0x55ff000055ff0000,0xffaa0000ffaa0000,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0x5500550055005500]]
def s27_P_4 : List (List Nat) := []
def s27_d_4 : List (List Nat) := decS s27_W 3 [0x1305213065421505,114]
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_4 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 3 = s27_d_4.length := by decide +kernel
def s27_P_5 : List (List Nat) := [[4,1,0,2,3,5,6]]
def s27_d_5 : List (List Nat) := decS s27_W 4 [0x6409213064213086,0x421302964213019]
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 3) (nx := s27_x_4) (decH s27_P_5 7 [106181136]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 4 = s27_d_5.length := by decide +kernel
def s27_P_6 : List (List Nat) := [[1,0,3,4,5,6,7]]
def s27_d_6 : List (List Nat) := decS s27_W 1 [4330245]
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 4) (nx := s27_x_5) (decH s27_P_6 10 [141774111504]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)
def s28_T : Nat := 12310777428973234904
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_s_0 : SliceProp true s28_R s28_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
def s28_Z : List SliceD := [(13107,4,[0,3,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxRecDepth 100000 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s28_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P_4 : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := decS s28_W 1 [205060]
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_4 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)
def s29_T : Nat := 17220338886723170042
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 100000 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s29_QM : List Nat := [1,4,256,4096]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 15 12 4 16 18764998447377 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P_3 : List (List Nat) := []
def s29_d_3 : List (List Nat) := decS s29_W 1 [205060]
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_3 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)
def stop_T : Nat := 13757571071734489248
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,17,25),(4,2,18),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,10,[3,1,4,2,0],true) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,0,3,4,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,9,[0,4,2,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,9,[0,4,5,2,1],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,4,5,2,3],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (4278255360,7,[0,4,2,1],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,6,[5,4,1,2],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (3674993371882992384,6,[2,0,4,5],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,4,1,3],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (723401728380766730,5,[4,1,5,3],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (3435973836,4,[0,4,2,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (67555025218437360,4,[0,1,5,4],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (225176545394688,4,[3,0,2],true) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (217020518463700992,4,[4,0,3],true) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (216176080698999552,4,[0,4,5],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (224300372118528,4,[0,2,5],false) := mkSlice (w := 10) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (280375465082880,4,[1,0,2],true) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (144680345676153346,4,[3,4,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (2814792717434890,3,[1,5,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (360293467831665920,3,[1,5,4],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (1407396358717445,3,[1,5,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (1224997790627664128,3,[2,5,4],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,5,4],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_25 : SliceProp true stop_R stop_T (56075093029632,3,[2,5,0],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_26 : SliceProp true stop_R stop_T (5787125521171087360,3,[1,3],false) := mkSlice (w := 52) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_27 : SliceProp true stop_R stop_T (6124895493223874560,3,[1,2],false) := mkSlice (w := 56) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_28 : SliceProp true stop_R stop_T (1426063360,3,[1,2],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_29 : SliceProp true stop_R stop_T (1347420160,3,[1,3],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,10,[3,1,4,2,0],true),(3689348814741910323,9,[2,0,3,4,5],false),(4294967295,9,[0,4,2,1,3],false),(18374966859414961920,9,[0,4,5,2,1],false),(14757395258967641292,7,[0,4,5,2,3],false),(4278255360,7,[0,4,2,1],false),(4294901760,7,[0,1,2,3],false),(6124988953138320640,6,[5,4,1,2],false),(3674993371882992384,6,[2,0,4,5],false),(5787213827046133840,6,[5,4,1,3],false),(723401728380766730,5,[4,1,5,3],false),(3435973836,4,[0,4,2,3],false),(67555025218437360,4,[0,1,5,4],false),(858980352,4,[0,2,3],false),(225176545394688,4,[3,0,2],true),(217020518463700992,4,[4,0,3],true),(216176080698999552,4,[0,4,5],false),(224300372118528,4,[0,2,5],false),(280375465082880,4,[1,0,2],true),(144680345676153346,4,[3,4,5],false),(2814792717434890,3,[1,5,4],false),(360293467831665920,3,[1,5,4],false),(1407396358717445,3,[1,5,4],false),(1224997790627664128,3,[2,5,4],false),(1157442765409226768,3,[3,5,4],false),(56075093029632,3,[2,5,0],false),(5787125521171087360,3,[1,3],false),(6124895493223874560,3,[1,2],false),(1426063360,3,[1,2],false),(1347420160,3,[1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 621 [0x411100401130000,4503737116922640,0x1003111004201004,0x3100102100080313,0x1020010030210021,0x1011604114132000,0x200430100301120,0x3110010111041143,0x4331004314112004,72639253158507008,0x41143220043210,0x1002131104114002,0x2110411402200402,0x42210031111031,0x5304112003114112,0x3401230541311200,0x1120053341120053,0x3001002001105004,0x203110300411200,0x1030111041130220,0x2022003201103021,0x313200322110412,0x1120053141320054,0x2005324132005423,0x3200302120540102,0x43043320030041,0x4304322005124302,0x1430200540300200,0x2220052143020050,0x2004314302005324,0x430402200400430,0x3213010313010113,0x2003131603221204,0x1100411130430102,0x1213043021320021,0x3022003004302004,0x310130300110430,0x3220032310031313,0x2004314332002004,0x431402200431432,0x3131320054132020,0x1022005134312004,0x200431213200431,0x50043120043130,0x5301012105034312,72375374914458112,0x3320020043120032,0x2005403022005114,0x522433200502433,0x3243320054032220,0x4332003134332004,0x3200213433200102,9061088763248707,0x5114322003024332,0x303130513432200,0x2243220050243220,0x1022004004322005,0x210432213200432,0x53140020050121,0x4004022005324002,0x2400200521400200,0x1320040031320052,0x2003004002004002,0x513402200511402,0x3140220053040220,0x4022005334022005,0x2200532213210532,0x31140220052240,0x4022132004023132,0x402200402302200,0x232220031213032,0x3102105114202004,0x200531420200501,0x52231021053242,0x4204222005024202,0x213200542310210,0x1121031043321042,0x2105304212005003,0x533101230503311,85887321354019104,0x4232005223122105,0x2200511422200422,0x1050242220053142,0x5423132105223132,0x300422200321120,0x2232220032142220,0x3112003134332104,0x3200543311200540,0x50031120031131,0x5423132005331022,0x3313200502313200,0x220031330220021,0x2005311022005421,0x213102200532102,0x54221320031113,0x5322132005312132,0x213200502213200,0x2220021330220030,0x1102002132002133,0x200541300200431,0x3051130020054230,0x2005133002004311,0x521300200300302,0x4130220030032220,0x3022005423022005,0x3210522302200511,0x54232020020343,0x5023202005113202,0x1320200320322200,0x43321032210032,0x3012105433112303,0x2200501312230520,0x51230321054132,0x5113222005423222,0x2303210502322200,0x2010054230321052,0x3202103034332103,0x200541200200511,0x51120020054220,0x5322002005312002,0x320433210211130,81401450076508945,0x4113005024302004,0x531100210602430,0x1041121320010311,0x1205204112003101,0x3433210433110200,0x3130010043321010,0x4114313006304114,0x600431411300600,0x2010011010143321,0x6004114323002021,0x1402300501412230,9346068433469505,0x4302006204114213,0x213530411300511,0x3041130053040123,0x3005203012206025,0x1302300622530411,0x53141130063041,0x3006025334113006,0x301220633411300,0x60041130030054,0x5432132005411022,0x411300541213200,0x2020043321065230,0x4113023004203012,0x522302210071653,0x1330060253041330,0x5314133006225304,0x3200502413200600,0x54021320052241,0x4303006513004133,0x1511430300511502,0x100f053120022052,0x5114303005321002,0x511522430300501,0x3030050151243030,0x5124303005025124,0x300532200220521,0x4210021052251243,0x3006115004303005,0x1430300622500430,95178331510874448,0x5024303003121505,0x522502430300521,0x230060243021330,0x3002000c16024301,0x613502430300543,0x3030061152043030,0x5224302006025204,0x213300512200220,0x1352143030062143,0x1004333102131606,0x642532100310632,0x3030005054032020,0x4314303006534314,0x300400430300600,0x3220043040230230,0x3231803031104024,0x3310651430213300,0x3143330065110043,0x6004314323006004,0x230600431402300,0x43221326050131,0x3133006023134313,0x1300301130600431,0x3130006161350043,0x1024313005005134,0x2300301412230652,0x3110230043121310,0x2205201012106004,0x2213431300201433,0x60043121330060,0x4312102004312133,0x1300301312230101,0x30030062230043,0x3012303211706514,0x611500431300541,0x2031064350043130,0x4312003006201013,0x620101322310600,0x2220064150043130,0x6025224313005433,0x1433310203431200,0x1150043330032010,0x3006024334323006,0x1103210602313433,0x62230043330043,0x3202006225004323,0x402432213300543,0x243230040320322,0x4322131023006201,0x3432300203433220,0x43310221060221,0x4322002004322133,0x210531400220203,0x1053021021054221,0x5114002005322102,0x200630511400300,0x3053240022051240,0x5204003003032132,0x631520400300611,9014012448866352,0x6514003133005402,0x200651400213300,0x4130040030040021,0x3106223004003006,0x402300651210433,0x54320020062253,0x3133006433114023,0x2313402300653402,0x1020040332222060,0x6534023223004022,0x3300641322402300,85853236813373473,0x6005314203006205,0x3420300522433220,0x5142030030064121,0x3006223134213006,0x1312230622300421,0x1060042130030010,0x4233006205013123,0x3210200060651422,0x2020054320320054,0x2005332132003004,0x541313200520311,90954008374747682,0x3006005413133005,0x313300641313213,0x2250031330064150,0x2032105423222206,0x641520313300530,0x2231330052231320,0x2205302132006415,0x1102213300420322,0x230050143322064,0x1022133006415321,0x641520102300632,0x2210230052210220,0x3005201022006415,0x311210600541213,0x64121332230052,0x2133006005312133,0x2532213300641532,0x1330053141223060,0x5014202206413002,0x2213300210302200,0x4220021330064232,0x3006312002133006,0x2300300521541300,0x2054130030054152,0x2205225423003006,0x531420220503420,0x2230020053342022,0x3006415203003005,0x2300300642522300,0x53020020064152,0x2002006435113023,0x300542300210533,0x3021020060054132,0x3203005302032005,0x1542322300653321,0x1064351132230061,0x5123202105423202,72092799904907792,0x1054230024007052,0x5422002205221002,90179886425256720,0x21403011400d030,0x5304114002101103,0x201120090700431,0x1070043150041140,0x5402012202104332,0x1411400321190081,0x43140071160043,0x4314000917604115,0x1433310763411500,0x312030314062010,0x4215204114000112,0x640520301320763,0x2032064252030132,0x4203013206403014,0x1400511300240652,0x3040043064350043,0x4304007116004314,0x10010c0713600431,0x30043040021310,0x3004004304007614,0x4314334000e0722,0x43143340071160,0x6004314324007136,0x3600431432400711,0x1340052010321071,0x4333107004315023,0x3500431400620103,0x43131340076231,0x2305123012307116,0x3431400051301213,0x43140071150051,0x5201024007521025,0x2102431300763431,0x6343152210240062,0x4006201024313007,0x2400700431213102,0x3332071160043110,0x5022134006402014,0x3500431400700431,0x5130141233076121,0x4006315201013106,0x1400700431200213,0x1340076221350043,0x2134007136004312,0x1431310720600431,0x2230040003162010,0x3202131317514005,72392971681792513,0x4350043140063052,0x6225004313007226,0x722600431200400,0x330062050043130,0x3204334106004312,0x4314000d1720101,0x2010131061161350,0x6335402013206335,0x711620500431400,0x1062062250043140,0x4007426305201014,0x1410711622500431,0x1030074263252010,0x1024323004024322,0x653403322320622,0x1326064232240332,0x3204223132603203,0x2420320640501322,0x2050143332064232,0x4006411022103006,0x3320741632102213,0x1340002160152243,0x2002107006415322,0x400430213260532,79381721843573296,0x3012400b03201602,0x15304115000a1540,0x3141150081170043,0x5000417117506004,0x711753600431313,0x70043152210240,0x4007004315201024,0x1310722613500431,0x43140063252010,0x1014334107206115,0x1540201420730620,0x1350043140071063,0x2135004314007632,0x5004314000b1760,0x5343321031076321,6]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,13,15,18,19,21,22,23,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,42,44,45,47,50,51,53,54,55,57,58,59,60,61,63],[0,1,2,3,4,6,8,9,10,11,12,14,16,17,20,24,30,41,43,46,48,49,52,56,62])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,8192,32768,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,4398046511104,17592186044416,35184372088832,140737488355328,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,4096,16384,65536,131072,1048576,16777216,1073741824,2199023255552,8796093022208,70368744177664,281474976710656,562949953421312,4503599627370496,72057594037927936,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 621 621 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffffffff00000000,0xffff00000000,0xfa00fa00fa00fa00,0x3333000033330000,0xf000f000f000f000,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0x5050505050505050,0xff000000ff000000,0xeeeeeeeeeeeeeeee,0x5500550055005500],[0xa0a0a0a0a0a0a0a,0x5f005f005f005f00,0x3030303030303030,0xaa00aa00aa00aa00,0x5f5f00005f5f0000,0x5ff000005ff0000,0x5555000055550000,0x3300330033003300,0xf0f00000f0f00000,0xecececececececec,0xf000f000f000f00,0xfeccfeccfeccfecc,0xfecc0000fecc0000,0xfff00000fff0000,0xe0e0e0e0e0e0e0e0,0xffffa0a0ffffa0a0],[0xeecceecceecceecc,0x5000500050005000,0xf0f00000f0f0000,0x3200320032003200,0xfaaafaaafaaafaaa,0xee00ee00ee00ee00,0xccccffff00000000,0xffffaaaaffffaaaa,0xcf00cf00cf00cf00,0xf0f00000f0f0,0xfa000000fa000000,0xcfcf0000cfcf0000,0xaaaa0000aaaa0000,0xcc00ff00cc00ff00,0xfb33fa00fb33fa00,0xeeee0000eeee0000],[0xbabababababababa,0xffffff00000000,0xffa0ffa0ffa0ffa0,0x3232323232323232,0xfcfcfcfcfcfcfcfc,0xfffff0f0fffff0f0,0xffffccccffffcccc,0x3300000033000000,0xf0f0f000f0f0f0,0x4c4c4c4c4c4c4c4c,0xa0a0f0f0a0a0f0f0,0xff000000ff00,0xf0000000f0000000,0xfafaaaaafafaaaaa,0xa0a0ffffa0a0a0a0,0xb3b3a0a0b3b3a0a0],[0xff00aa00ff00aa00,0x5f5f5f5f00000000,0x2222222222222222,0xbbbbaaaabbbbaaaa,0x1313000013130000,0xfafa0000fafa0000,0xc0c0f0f0c0c0f0f0,0xf0fffff00000000,0x5050000050500000,0xfeccccccfecccccc,0xfffffa00fffffa00,0xaaaaffff00000000,0xffaaaaaaffaaaaaa,0xcdff0000cdff0000,0xba00ba00ba00ba00,0x55ff55ff00000000],[0xaaaa0000aaaa,0x5500000055000000,86412817870290944,0xcdffcccccdffcccc,0xf333f000f333f000,0xe0e0e0e0e0e0e0e,0xafff0000afff0000,0x3000300030003000,0x3333303033333030,0xffff55ffffff0000,0xfafa0000fafa,0xeecc0000eecc0000,0xafafaaaaafafaaaa,0xc0f0c0f0c0f0c0f0,0xfffff000fffff000,0xf5f5f0f0f5f5f0f0],[0xaaaaaa00aaaaaa,0xfff0f0f0fff0f0f0,0xea00ea00ea00ea00,0xca00ca00ca00ca00,0xccff0000ccff0000,0xc8c8fafac8c8fafa,0xa0a0ffff00000000,0x5fff00005fff0000,0xff00cc00ff00cc00,0xfa00fa00fa00fa,0xffccccccffcccccc,0x55ff000055ff0000,0xfafaf0f0fafaf0f0,0xcccceeeecccceeee,0xa000a000a000a000,0xaaa0aaa0aaa0aaa],[0xaa00ff00aa00ff00,0xf3f3f0f0f3f3f0f0,0xf00ff000f00ff00,0xfaf0f0f0faf0f0f0,0xff000f00ff000f00,0xccccffccccccffcc,0x5a5a5a5a5a5a5a5a,0xf0f0a0a0f0f0a0a0,0xfa00aa00fa00aa00,0xfa00ff00fa00ff00,0x44cc44cc44cc44cc,0x8888aaaa8888aaaa,0xfcccfcccfcccfccc,0xa0aaaaa0a0aaaaa,0xf000ff00f000ff00,0xf0000000f000000],[0xafffaaaaafffaaaa,0xc8fac8fac8fac8fa,0x3333320033333200,0xfa00ffff00000000,0x1133000011330000,0xbb33aa00bb33aa00,0xff00f000ff00f000,0x3333202033332020,0x5f5f00000000,0xfa000000fa00,0xfaaa0000faaa0000,0xffffaa00ffffaa00,0xfaf0faf0faf0faf0,0xbbaabbaabbaabbaa,0xbb00aa00bb00aa00,0x1111000011110000],[0xfcfc0000fcfc0000,0x1100110011001100,0xcfcfcccccfcfcccc,0x5050f0f05050f0f0,0xcfcccfcccfcccfcc,0x8a8a8a8a8a8a8a8a,0x11ff000011ff0000,0xc800fa00c800fa00,0x1f001f001f001f00,0xffff5f5fffff0000,0xf500f500f500f500,0xe0c0e0c0e0c0e0c0,0x50f0f0f050f0f0f0,0xefefaaaaefefaaaa,0x5454545454545454,0x3333300033333000],[0xf000ffff00000000,0xdddd0000dddd0000,0x1010101010101010,0xa0a0aaaaa0a0aaaa,0xa0a00000a0a00000,0x500050005000500,0x505000005050000,0xcececececececece,0xaa000000aa000000,0x3030000030300000,0xeeeecccceeeecccc,0x5fffa0005fffa00,0xb0a0b0a0b0a0b0a0,0xeafaeafaeafaeafa,0xea00fa00ea00fa00,0xe000e000e000e000],[0xe0eee0eee0eee0ee,0x1010f0f01010f0f0,0xdfdf0000dfdf0000,0xeccceccceccceccc,0xececccccececcccc,0x5f00ff005f00ff00,0xaa00ffffaa00aa00,0xeecccccceecccccc,0xba30ba30ba30ba30,0x4500450045004500,0xfaaaf000faaaf000,0xbbaaaaaabbaaaaaa,0xc0f0f0f0c0f0f0f0,0xb0b0a0a0b0b0a0a0,0xf300f000f300f000,0xeaeafafaeaeafafa],[0x3f000f003f000f00,0xfaaaaaaafaaaaaaa,0xf0ff0f00f0ff0f0,0xf0a0a0a0f0a0a0a0,0xf0c0c0c0f0c0c0c0,0xaaaafafaaaaafafa,0xf5f50000f5f50000,0x50f050f050f050f0,0x5500ff005500ff00,0xddddccccddddcccc,0xf0ff0000f0ff0000,0xfcfcccccfcfccccc,0xfefcf0f0fefcf0f0,0xfe00fe00fe00fe00,0x1300130013001300,0x5ff04cc05ff04cc],[0xccccfefeccccfefe,0xfafafa00fafafa,0x5000550050005500,0x5555aaaa5555aaaa,0xf000fa00f000fa00,0xff005500ff005500,0xbaaabaaabaaabaaa,0xf000faaaf000faaa,0xa000aaaaa000aaaa,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0x5f0000005f000000,0xf0f0c0c0f0f0c0c0,0xa000a000a000a00,0xaf00af00af00af00,0x3333222233332222],[0xf5f0f5f0f5f0f5f0,0xa0f0a0f0a0f0a0f0,0x5555505055555050,0xf0f0a0a0f0f0a0a,0xfc00fc00fc00fc00,0xafaaafaaafaaafaa,0xa0aaa0aaa0aaa0aa,0xf0f0ffff00000000,0xfeeca0a0feeca0a0,0xfeccfffffecc0000,0x30f0f00030f0f0,0x4ee04ee04ee04ee,0xf000f0f0f000f0f0,0xc8fafafac8fafafa,0x3200fafa3200fafa,0x3200000032000000],[0xfecc0000fecc,0x5ffffff00000000,0x5aaa5aaa5aaa5aaa,0x3f330f003f330f00,0xfefe0000fefe0000,0xf100f100f100f100,0xe0f0e0f0e0f0e0f0,0x1111ffff00000000,0xe0e0f0f0e0e0f0f0,0xeee0eee0eee0eee,0xdf00df00df00df00,0xf200f200f200f200,0xd000d000d000d000,0xf222f222f222f222,0xa000ffff00000000,0xa000ffffa000a000],[0x4c005f004c005f00,0xafffa0a0afffa0a0,0x3232000032320000,0xfa00c800fa00c800,0xfa000a00fa000a00,0xff000500ff000500,0xccccfeccccccfecc,0x555000005550000,0xcecccecccecccecc,0xeecc0e0ceecc0e0c,0xeac0faf0eac0faf0,0xd0c0d0c0d0c0d0c0,0x5000f0f05000f0f0,0x5400540054005400,0xe0e0c0c0e0e0c0c0,0xfa00f000fa00f000],[0x5000f0005000f000,0xbabaaaaababaaaaa,0x3030ffff00000000,0xeeffaaaaeeffaaaa,0x3000f0f03000f0f0,0xfa00ea00fa00ea00,0xafffa000afffa000,0x5444544454445444,0xffff0000ffff000,0x4544454445444544,0xbb00ba00bb00ba00,0xececeeeeececeeee,0x4545444445454444,0xff0f0f00ff0f0f0,0xeeee0000eeee,0x1f1f00001f1f0000],[0xfefefefefefefefe,0xefef0000efef0000,0xeeff0000eeff0000,0xeeeee0e0eeeee0e0,0x2020202020202020,0x202020202020202,0x2200220022002200,0xdd00dd00dd00dd00,0x2222000022220000,0xec00ec00ec00ec00,0xecec0000ecec0000,0xa000ff00a000ff00,0xfaff0000faff0000,0xcece0000cece0000,0xa0a00000a0a0000,0xdcdcdcdcdcdcdcdc],[0xafaf0000afaf0000,0xccccfcfcccccfcfc,0xddccddccddccddcc,0xaaff0000aaff0000,0x5555ffff00000000,0xf000a000f000a000,0xc0c0e0e0c0c0e0e0,0xcc00ee00cc00ee00,0xf0f0fafaf0f0fafa,0x3030baba3030baba,0xa8a8a8a8a8a8a8a8,0x300030003000300,0x303000003030000,0xffff3030ffff3030,0xbaba0000baba0000,0xcfff0000cfff0000],[0x88aa88aa88aa88aa,0xf3f0f3f0f3f0f3f0,0xf000c000f000c000,0xfff0ccc0fff0ccc,0xf0000000f000,0xcfcc0000cfcc0000,0xbbbbbababbbbbaba,0xcc00cf00cc00cf00,0xea00ffffea00ea00,0xca00ffffca00ca00,0xfeeefa00feeefa00,0x15ff000015ff0000,0xfaa0a0a0faa0a0a0,0x35ff000035ff0000,0xcc00cd00cc00cd00,86694288531914752],[0x3200ffff00000000,0xfa00fffffa000000,0x5ffffff05ff0000,0xbb33ba00bb33ba00,0xc333c000c333c000,0x1010fafa1010fafa,0x1111aaaa1111aaaa,0x1fff00001fff0000,0xefefe0e0efefe0e0,0xffffe000ffffe000,0xee00e000ee00e000,0xee000e00ee000e00,0xeeffe0f0eeffe0f0,0xfeeef000feeef000,0x11001f0011001f00,0x2020ffff00000000],[0x2020ffff20202020,0x2200ffff22002200,0x1300000013000000,0xccccdfccccccdfcc,0x5f5fffff5f5f0000,0xefefa0a0efefa0a0,0xb3a0a0a0b3a0a0a0,0xb300a000b300a000,0x5ff00aa05ff00aa,0x3700050037000500,0xfa00fafafa00fafa,0xffff3200ffff3200,0xfac8c8c8fac8c8c8,0xa00ffff0a000a00,0x3b000a003b000a00,0x3333100033331000],[0x5000ffff00000000,0xafff8cccafff8ccc,0x1030f0f01030f0f0,0xba30aa00ba30aa00,0xefcfaa00efcfaa00,0xeee0ccc0eee0ccc,0x1111222211112222,0xeafac0f0eafac0f0,0xeaeaf0f0eaeaf0f0,0xcf008a00cf008a00,0x3030aaaa3030aaaa,0xf000aaaaf000aaaa,0xcfcc8a88cfcc8a88,0x3f001f003f001f00,0xccc0eee0ccc0eee,0xfcccfeccfcccfecc],[0xcf004500cf004500,0x3000ba003000ba00,0x3000baaa3000baaa,0xc0f0eafac0f0eafa,0xfcccfeeefcccfeee,0xa5a5f0f0a5a5f0f0,0xfe00aa00fe00aa00,0xffffba00ffffba00,0xcfffc0f0cfffc0f0,0xba00aa00ba00aa00,0xef00aa00ef00aa00,0xcfcff0f0cfcff0f0,0xbbaab0a0bbaab0a0,0xb0a0bbaab0a0bbaa,0x5f004f005f004f00,0xfaaac888faaac888],[0xf0a0e0a0f0a0e0a0,0x44ff55ff00000000,0xb0b0aaaab0b0aaaa,0xf800fa00f800fa00,0xf888faaaf888faaa,0xffff0f00ffff0f0,0xf333f030f333f030,0x5a5aaaaa5a5aaaaa,0x5ff55ff00000000,0xcfcffcfccfcffcfc,0xf0000f00f0000f00,0xba00bb00ba00bb00,0xf0a0aaaaf0a0aaaa,0x55aaaaaa55aaaaaa,0xf0aaaaaaf0aaaaaa,0xe0e00000e0e00000],[0xffffe0e0ffffe0e0,0xf1f10000f1f10000,0xef00ef00ef00ef00,0xe000e000e000e00,0x10f010f010f010f0,0xee000000ee000000,0xfefef0f0fefef0f0,0x1100ff001100ff00,0xee00ff00ee00ff00,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xe0e0eeeee0e0eeee,0xeeeeee00eeeeee,0xeeee00eeeeee00ee,0xf2f20000f2f20000,0xfdfd0000fdfd0000],[0xd0d00000d0d00000,0xddff0000ddff0000,0xdd000000dd000000,0x2020f0f02020f0f0,0x2200ff002200ff00,0x2222ffff00000000,0xf2f22222f2f22222,0x2222f2f22222f2f2,0xff222222ff222222,0x2222ff222222ff22,0xecec0000ecec,0x5f0000005f00,0xdfdfccccdfdfcccc,0x5f5f0a0a5f5f0a0a,0xf5f5a0a0f5f5a0a0,0x5f5f4c4c5f5f4c4c],[0xffa0a0a0ffa0a0a0,0xa0a0ffa0a0a0ffa0,0xcd00cd00cd00cd00,0xcdcd0000cdcd0000,0xfafac8c8fafac8c8,0xa0afafa0a0afafa,0xfafa0a0afafa0a0a,0x500ff000500ff00,0x505ffff00000000,0xfafa00fafafa00fa,0xce00ce00ce00ce00,0xf5ff0000f5ff0000,0xf5000000f5000000,0xa00ff000a00ff00,0xa0affff00000000,0xf5f5c4c4f5f5c4c4],[0x3b3b0a0a3b3b0a0a,0xff0a0a0aff0a0a0a,0xa0aff0a0a0aff0a,0xdc00dc00dc00dc00,0xdcdc0000dcdc0000,0x5000000050000000,0xffff5000ffff5000,0x50ff000050ff0000,0xaf00ff00af00ff00,0xafafffff00000000,0x5000ff005000ff00,0x5050404050504040,0x4040505040405050,0x50505000505050,0x5050005050500050,0xeecc0000eecc],[0xfaf00000faf00000,0x50f0000050f00000,0x3333220033332200,0xa000f0f0a000f0f0,0xaa00ffff00000000,0x55ff44cc55ff44cc,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0xddcc0000ddcc0000,0xf5f00000f5f00000,0x5f0f00005f0f0000,0xa0f0f0f0a0f0f0f0,0xaaffffff00000000,0x5500440055004400,0x4400550044005500,0x500550005005500],[0x5500500055005000,0x5500050055000500,0xee00cc00ee00cc00,0xbaba3030baba3030,0xaaaaffffaaaa0000,0xfcfca8a8fcfca8a8,0xcfcf8a8acfcf8a8a,0xc0c0d0d0c0c0d0d0,0xcc00dd00cc00dd00,0xfff0aaa0fff0aaa,0xf0ffa0aaf0ffa0aa,0xf005f000f005f00,0xf000f500f000f500,0x3300220033002200,0xf050f000f050f0,0xf000a000f000a00],[0xf0005000f0005000,0xd0d0c0c0d0d0c0c0,0xdd00cc00dd00cc00,0xf500f000f500f000,0xa000f000a000f000,0x5f000f005f000f00,0x50f000f050f000f0,0x5454000054540000,0xa8a8fcfca8a8fcfc,0x7575303075753030,0x4545000045450000,0xf555f000f555f000,0x5f550f005f550f00,0x5055000050550000,0xaaaaf0f0aaaaf0f0,0x5555ffff55550000],[0x5757000057570000,0xfeaafeaafeaafeaa,0xfc000000fc000000,0x3ff000003ff0000,0xfcff0000fcff0000,0xfefeaaaafefeaaaa,0x300ff000300ff00,0x303ffff00000000,0xfc00ff00fc00ff00,0xfcfcfc00fcfcfc,0xfcfc00fcfcfc00fc,0xbaba0000baba,0x7575000075750000,0x8a008a008a008a00,0xefaaefaaefaaefaa,0xcf000000cf000000],[0x30ff000030ff0000,0xcf00ff00cf00ff00,0x2020aaaa2020aaaa,0x3000ff003000ff00,0xff303030ff303030,0x3030ff303030ff30,0xbbaa0000bbaa0000,0x7755000077550000,0xf3f00000f3f00000,0x3f0f00003f0f0000,0xa0a0b0b0a0a0b0b0,0xaa00bb00aa00bb00,0xf0ffc0ccf0ffc0cc,0xfafaeaeafafaeaea,0xf003f000f003f00,0xf000f300f000f300],[0xffaaeeaaffaaeeaa,0xf030f000f030f0,0xf000c000f000c00,0xb0b0a0a0b0b0a0a,0xf8f8fafaf8f8fafa,0x7070505070705050,0x7700550077005500,0xa2a2a0a0a2a2a0a0,0x5151505051515050,0x2a2a0a0a2a2a0a0a,0xc000f000c000f000,0xeeaaffaaeeaaffaa,0x30f000f030f000f0,0x333000003330000,0xffffa000ffffa000,0xfaaa0000faaa],[0xf5550000f5550000,0xfccc0000fccc0000,0xfffffff00000000,0xcfffcccccfffcccc,0x5f5500005f550000,0xfaffaaaafaffaaaa,0xf00ffff00000000,0x5454444454544444,0xfc00cc00fc00cc00,0xafaaffaaafaaffaa,0xf0f0fffff0f00000,0xffaafaaaffaafaaa,0x3300300033003000,0xaa00fa00aa00fa00,0x4444545444445454,0xcc00fc00cc00fc00],[0xffaaafaaffaaafaa,0xcf00cc00cf00cc00,0xfaaaffaafaaaffaa,0xf0fffff0f0f0000,0xf0a0a0a0f0a0a0a,0xf0fafafaf0fafafa,0xf0505050f0505050,0xf0c0c0c0f0c0c0c,0x5544444455444444,0xf3f0f0f0f3f0f0f0,0xaafafafaaafafafa,0xafaaaaaaafaaaaaa,0xa0a0f0a0a0a0f0a0,0x4444554444445544,0xc0c0f0c0c0c0f0c0,0xfafaaafafafaaafa],[0xffff2222ffff2222,0xffff0a0affff0a0a,88304527626320,93458488382720,0xf0f05050f0f05050,0xfcfc0000fcfc,0xaaaa8888aaaa8888,0x5555444455554444,0xf0f0c0c0f0f0c0c,0xffff0f00ffff0f00,0xaaaaa0a0aaaaa0a0,0xaaaa0a0aaaaa0a0a,0xaaaaffaaaaaaffaa,0xaaaa00aaaaaa00aa,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0]]
def stop_P_4 : List (List Nat) := []
def stop_d_4 : List (List Nat) := decS stop_W 5 [0xa191d0653a75a065,0x1a1d065f9d730653,62468914349370]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_4 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 5 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[622,624,623,625,621]]
def stop_d_5 : List (List Nat) := decS stop_W 22 [0x3a75a06525b75a06,0x91d0622a75a06652,0x622a191d066523a1,0x71ffd3063a715906,0x30196652f9d73062,0x79663a71319663a7,0x63a71339663a730,0xa1a1d066523a1a1d,0x9966271300e0622,0x9663a710ab663a71,0x63a710aa663a710e,0x301ad6638d3a7306,0xad3a713063a7]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (decH stop_P_5 11 [3509275721732]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 22 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[574,618,603,563,517,565,614,604,343,631,632,639,615]]
def stop_d_6 : List (List Nat) := decS stop_W 149 [0x275a08652475a087,0x7159075271ca0875,0x67527191d087525b,0x522a75a062475a30,0x5a30665275a30c97,0x3067527130d4d727,0x65210e71307271ca,0xa715907522a191d0,0xe722a7159067523,0x191d30c975271302,0xad6727191d306752,0x72ba138966271302,0x1990d7525b73019,0x975270198aa75273,0x3198a665273198ac,0x1967523a73019727,0x2740d3019722a730,0xe7306273019aa675,0x75200d7301975230,0x30197527373d19c9,0x525b713197527a0d,0x98aa7527131990d7,0x52709319c9752711,0xa713197270931966,0x19722a7131967523,0x1319aa67527140d3,0x1975200d71319727,0xad319c975271a0d3,0x1a52093a95c55273,0x525b730797235c69,0xaa797527307990d7,0x7523a73079752708,0xd3079722a730796,0x972730aa79675274,0xd307975200d7307,0xd7525b713397527a,0x1398aa7527133990,0x967523a713397527,0x7140d339722a7133,0x3397271339aa6752,0x71a0d33975200d71,0xa30675271fa08752,0x975271a1d087271f,0x713040e7525b7109,0xc97522a1a1d0652,0x713a1d0675213a1d,0x9967523a7109972,0x75245b10ab722a71,0xa710ab7525b710ab,0x8722a710ab67523,0x71383d067527183d,0xeb6724134ad0672,0x67241305ad672713,0x5b710e97271b1d30,0x10e9727108e96752,0x722a710e967523a7,0x134b067271da34b0,0x4d0725b71da30727,0x245b10aa7271da3e,0x10aa7271306ad675,0x525b71093d7525b7,0x130c97525b1b1307,0xd6725b713067525b,0x13e4d0c972713090,0xaa672713e4d06752,0x743a291306727108,0x43a13073a2971306,0x6d643a713067510d,0x7150e093d7541302,0xc975413026dc9752,0x130c96749a3d7130,0xa67523a710aa7497,0xd3a7130722a710a,0x306753a7130c9751,0x238d3a73072a3a71,0x60e7523a7301ad75,0x23a71306723a7130,0x13067ad73a713066,0x727140d3070e72a7,0xa2d730727140d306,0x5200d730fb75200d,0x3067200d71308ad7,0x71b130c967200d71,0x26d6a3d71b130c97,0x280e71b130757130,0xd3075713026dc97,0x71a0d30672a3d71a,0xc972a3d713090d72,0xd417a0862713090e,0x3d601d4130b3d601,0xe50d0701d417a0b,0x724136d08675241a,0x6dda30724146d086,0x724156d30672415,0x39ad66524b0d1b0e,577]
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 22) (nx := stop_x_5) (decH stop_P_6 221 [0x2d62f40202d62f02,0x62fd52f2e62f3240,0x40105f62f072303f,0xf172fe52f2072f83,0xf62f272f0072fe62,0x372f0201272f172f,0x2f1501013031172f,0x801572f5572f047,0x72f0101010301808,0x301050101672f016,0x9190730701090901,0xf2972f8301024071,0x72fb72f02a72f062,0x72fa72fc72f972fa,0x505162fd72fd72fc,0x72fe72f0232f262f,0x462f505362f462fe,0x1946460232f562f0,0xe72f646409d72f6,0x2f07129392292901,0x1f061182f731f108,0x2f282f3910862f73,0xf1909672f572f627,0x2f1182f082f29c72,0xf039b62f07103996,0x52f010352f010a52,0x421f0421f010a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 149 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[574,563,517,618,343,565,528,603,498,292,604,529,311,532,612,514],[595,567,557,607,509,508,331,658,602,360,566,512,640,669,678,703],[735,751,642,655,657,670,672,674,679,681,683,542,700,701,95,707],[715,721,761]]
def stop_d_7_0 : List (List Nat) := decS stop_W 125 [0xb308975215908987,0x721593089675216,0x159c1d075241596c,0x88524295a087524,0x47159088524291ca,0x5a30752715908752,0x30675275a3065247,0x429130d4d824295a,0xa30685271ca30752,0x524130c0e724291c,0x16b307524716b308,0x9072471593068527,0x27191d307522a715,0x30c985271302ad75,0x7271593067527159,0xca039885245a0398,0xd8245a3039675241,0x30396852413039d4,0x524159c3d07241ca,0x306967521ca06987,0xe7527c1ca30721ca,0x166d0875416b30d0,0x87524108f4d7524,0x245a081a7524095a,0x9ca0872415a08675,0x7524b0d159075210,0x76d0875241590aad,0x7521ca30f4d75241,0x130e0e62410a5a06,0x4d6724166d306754,0x24095a306724130f,0xe5a307245a301a67,0x66248d13066524f0,0x4cad130674bad130,0xa307240930c0d672,0xb4130d4d7501e41c,0xe3072109ca30675c,0x2d3d1ca307524111,0xca307524121e3075,0x241dad306752b2d1,0xad86d7524131e307,0x2413086d6724130e,0xad306752441e1307,0x67241300bd67241f,0x413051e724176d30,0xd3066211bd306652,0x64196d3061e64196,0x2bd130672413071e,0x81e62413bd306724,0x7244bd1306724130,0x3089bc75210a0898,0x87210a308967521,0x6a4130bc756a410a,0xe3d76a410a30675,0x10a30f3d756a410a,0xbc72410a08c876a4,0x2410a6c07241308c,0x89bc729b10a0665,0xc7210a089665210a,0x410a06656a410a0b,0x9666a410a0f3d66a,0x10a0d1db96410a0b,0x8cbc705d2410a064,0x72410a05c62410a0,0xb100c66241090a06,0xc66210890c6629,0x66a4100cf3d66a41,0xd1db90c6410b90c6,0xc605d24100c6410,0x6241a6d06624105c,0x5bde1d64130e1d6,0x3087241306bd6413,0x76a9b1306656a9b1,0xf3d656a9b130e3d,0x69b130b9666a9b13,0x36c0889b130d1db9,0x6529b136c07529b1,0xa130898729b1305c,0x5213089e3d756]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 149) (nx := stop_x_6) (decH stop_P_7 597 [0x9310131013931013,0x1021013082308053,0xe62fd62f13f1f120,0x2f3280f62f2a00f0,0x72f0f62f1a00fd6,0x2410172fe62f1707,0x72f6f1f6042d62f1,0x472f04e62f372f12,0x272f5020572f6f1f,0xf1672f393402572f,0x72f04f62f1242ce1,0xd90772f9f1f2036,0x10343462040772f2,0x2f382019a96872f4,0x7153772f292d9027,0x72f1b9972f372fa9,0xf41041b72fef1f7a,0x1fc72f04172f1972,0x72fff1fd72f404ff,0xf2aa91102fa9061e,0x9c9167101f72f102,0x2f502ad72f472f01,0x2f5e72f0572f50b7,0x90106060091010f7,0x2303402029502920,0x1020303080505028,0x3452532352531212,0x21212602f1234012,0x261212120120101,0x1212020200920206,0x1f02120620281212,0x2120920242c92181,0x9252702f49094909,0x229502802f202920,0x9250949790920925,0x27f1f20290492920,0x3421302050502020,0x5252902ff02f2434,0x2042393204325202,0x3254920123134320,0x2f25792125795492,0x30230343020252a0,0x9313909302302902,0x3603636036031390,0x603029360363029,0x3130363013060313,0x2936036031390932,85674154661130899,0x2930830302293493,0x3630230230d41f30,0x232936036329360,0x9313036303203102,0x31390931390932]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 120 [0x89e3d76a1308966,0x6a13089f3d656a13,0xb989665130b98987,0x965130b989bc7130,0x2130896130d1db98,0x98821308c898705d,0x136c089752136c08,0x89eb721305c89652,0x75210898e9752130,0x4b08988213089e96,0x9652134b08975213,0x2130894a752ba138,0x3089721093089675,0x21308991e7521c2d,0x8d67521089858d75,0x13d0d08972130895,0x8972130898a6752,0x212b30897521a1e3,0x9996752108989975,0x2130897bd8821308,0x898752130897bd75,0x621308986721da30,0x130c6d66241b6d06,0x130b966a41305c62,0x8841308cb98705d4,0x36c0b9754136c0b9,0x754136c0b9bc8541,0x30b96741308cb9bc,0xb96544c13b964109,0x930d1db974130b1e,0xd6652430d2d87410,0x65273019872430d2,0x2a7301975273198a,0x1975273019aa752,0x5273019c975271b3,0x413d2d8727301966,0xd665244913d2d752,0x65271319872413d2,0x9093196752709319,0x9752471319c98242,0x4713196752497131,0x19aa7522a7131972,0x75271b1319752713,0x71319665271319c9,0x94a752093a919872,0x93a9196652093a91,0x981a72413a95c620,0x2319691a66523196,0x17b198724135c696,0x30724137b1967524,0x2416c09975241c1e,0xc0e9752413d1e075,0x752413e1e0752416,0x8bd04a824ba13196,0x7524138bd0752413,0x93196724109305c,0x1a62409305c624ba,0x752730879724305c,0x30aa797522a73079,0xc975271b30797527,0x7273079665273079,0x71339c9852713398,0x9675249713397524,0x522a713397247133,0xb133975271339aa7,0x665271339c975271,0x2713069c98271339,0xe2d3072713069675,0x307527e2d3065247,0x527f2d1307527c71,0x7301c6527130f1e7,0x307524291fa08852,0x4291fa30685271fa,0x2b307524712b3082,0x52471089985271]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 149) (nx := stop_x_6) (decH stop_P_7 688 [0x1391960313909303,0x303030139196030,0x3100939310310106,0x3931836313936430,0x2432393232932938,0x9390903a09161363,0x363139364033a500,0x329329309393de1f,0x9160303a5009009,0x9052900910101610,0x94363de1f3934300,0x3090de1f03909033,0x932930300903090,0x363010320360130,0x2930130090320313,85589296844804866,0x382f10319a182f4,0x82fc02f482f04101,0xa0682f141b91b915,0xf0414782fd02f039,0xfe02f382f1403882,0x41b82f40a82f4982,0xad82f101c82f0403,0x5582f04482f03409,0x60600960982f782f,0xae82f41029030093,0x101010092f10191a,0xe93030e9212fba04,0x29029019464ba030,0x392f1b91b91410e9,0x414492fd02f03aa0,0x2f4092f1403592f0,0x1941792f4692fe0,0x1992f0aa892f104,0x92f492f504ba0194,0x101010101031e906,0xf0312f0101010310,0x29305e90441fa92,0x92f01393130a92f3,0x910b92f303293b,0x6102902925049061,0x6393646400906009,0x103a353936438360,0x9009603610903203,0x29a92fe935053032,0x4ac92f4b92f30303,0xa0f92f1410ca1031,0xa2f0414da512f034,94195242699407409,0xa4a2f1040343a2f1,0x2f40eada50403404,0x40190fa101915a5a,0xa2f1410290194146,0x2f04140b712f5a08,0x41b812ffa14019aa,0x104019414041ca2f,0xb504019405ada2f,0x101053030539301b,0xf010101019101910,0xea2f1241ea2f2912,0xfa2fa12f2a12f604,0x343434fa2f20b12f,0x12f201942b341c90,2028613401]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 217 [0x1309968527108997,0x99752713a1d07247,0x713099c98522a710,0xd30827130996752,0x29130aa685242914,0x8ab85271309bd724,0x8527108ab7524710,0xa710ab7247130ab6,0x67527130abc98522,0x29183d08827130ab,0x685271383d07524,0x134ad0724291383d,0xeb68527130eb7524,0x241305ad72429130,0x307522971b1d3085,0x91b1d30685271b1d,0x9752297108e98242,0x29108e968527108e,0xe972297130e96824,0xd27130e98522a710,0x67527130e9c98510,0x24abd130727130e9,0x68d7524713068d85,0x52f1d71307524130,0x3068d7527abd1307,0x852713c1d0885271,0x1d075213c1d0802d,0x13c1d002d752713c,0x4b0852413002e752,0x7134b08824291da3,0x4b068527134b0752,0x2471da3088242913,0xb291308271da3087,0x8525b29713085245,0x8aa85229713090d,0x5245b71308522971,0x8aa8524713090d8,0x8524971308852471,0x71306ad724713086,0x1307525b71308852,0x852713090d7525b7,0x3e4d0752713e4d08,0x88527108aa75271,0x271308c985271b13,0x71304a7271308675,0x6752710930c9852,0x524bbd1307271093,0xbd130752b2d71307,0x5242a13011d8527b,0x130685243a291308,0x4130c911d7242a29,0x13075247178d3085,0x12d297130852cbd7,0x130852713088d752,0xa713011d8522acc7,0x68523a2971308522,0x140d30822a297130,0x2297130aa6852297,0xd3085200d2971308,0xe7130c98522971a0,0xd75cc7130c975212,0x178d30757130c911,0x98524713d0d08527,0x1308a685241308ac,0x8510d242a1308247,0x713085242a13004d,0x52492a713085243a,0x13068522a71302c8,0x5247140d308242a7,0xaa68510d24130aa8,0x2400d71308247130,0x3068510d41b13075,0x24713093d82471b1,0x7130752471093d75,0x2471dbd308510d49,0xd30854130c904d75,0x3d7130c9852471a0,0x824a3d7130c98520,0x130c9752497130c9,0x6857130c92c75497,0x12d71307247130c9,0x1308b752730fb652,0x3072497130672497,0xba7130c985271c2d,0x30675214d7130752,0x852713d0d072ba71,0x308a675271308ac9,0x308522a710aa7271,0x22a71308522a71b1,0x522a713004d8510d,0x71308522a7130c98,0x8523a71307522a3a,0x13067522a71307ad,0x522e27130aa822a7,0xd307527140d30aa8,0xd27130aa8527140,0xa67527130aac9851,0xd71b130827130a,0xb3075200d7130752,0x271b30fb752a2d71,0xc975271b130c985,0x71b1308ad7571b13,0x3067510d71b13072,0x652713093d7271b1,0x71dbd3075271093d,0xc9857130c904d752,0xc9ebd85271373d0,0x271a0d30c9852713,0x990d85271a0d3075,0x13ad30c98527130c,0x672a3d7130c97527,0x203d1306627130c9,0xfbd06652432e1307,0x39672413042e6241,0x41fa087982415d13,0x2e7241fa30796852,0x2417b39875241305,0x3396724137b39675,0x724ba138a6724ba1,0x72e8a8524108a62e,0xd0d08a682413d0d0,0x885241382e072413,0x308a868241da308a,0x8241da3693988241,0x39eb682413693986,0x2410398e96824130,0x3968241da34b0398,0xd4121d30724134b0,0x8701d2417a307524,0xd3060d72417a060d,0x413060db3d724121,0x1d0752417ac3d072,0x2417a06524d417a2,0x2417a21d060d701d,0x6d62417a060db3d7,0x4125d30672417a0d,0x25d0752410cd3072,0x17a25d067524121d,0xd0752417a092e724,0x241013d652417a0c,0x882410d6d13d601d,0xd3dc0752434d3dc0,0x66241e6d06652434,0x243035d6624a2d30]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 149) (nx := stop_x_6) (decH stop_P_7 1485 [0x701b2f70100b2f10,0x482fa2f35b12f320,0x4104c12f2b2f0410,0x2f4b2f40b2f13b2f,0xb91b93b2f45b2fc1,0x917b2fd12f76b2f1,0x504b2f2b0191071c,0x207b2f505b2ff12f,0x9402692942590340,0x51f078b2f1d51f01,0x983207079b2f010d,0x122f7ab2f1452536,0x536901971413bb2f,0xa904163b205bb2f0,0x24b222f3b14222f,0x2f204043f1f4294b,0x414070414eb2f32,0xf6a262f404262f64,0x626aeb2f02505422,0xc2f522f4522f202,0x2f4063601305b406,0x622f1c2f162f0616,0x3b70321c2f0c2f02,0x706d51f13a51f36,0xb722f6363712c2f7,0xb06906bd920261f6,0x22f74c2f14143294,0x51f716760105c2f8,0x50c51f922f0922fc,0x291c2f36a5695053,0x192a46b695c2f293,0x19890a61f0730590,0x404019019070590,0xa22f236c2f208484,0xf104041042016c2f,0xf2087c2fa22f2a22,0x86c2f397828237c2,0xc2f8c2f701907692,0x990838b2f8076909,0x9b2f995a2f0c22f,0xb4030304c22fc92f,0xafa3b024a7595a05,0x22c2f990ac2f82c,0x1075925903030803,0x193931a51f82ac2f,0x36a8282232fe22f0,0x704146b69287c2f,0x962f404962f59414,0xf0178c2fb22f477b,0x92fe82f182f99072,0xf1b2f9910105a2fc,0xc2f701010dc2fcc2,0xd2fb22f101fc2fe,0x862f897997107010,0x5975a4aaa9a59707,0xff22f74998b862f7,0xf22f1041047019c2,0x73d2ff22f2d2f47,0x82f71cc2f7070717,0xd2f032ffaca092f3,0x10170194ec2f5944,0xf01917459132f019,0xb0232f0192d2ffc2,0xf69053d2f8b0d2f7,0x32f04101910104d2,0x341305e9ba01904,0x9089201941410141,0x5d2f032890303028,0xa95d2f0269023269,0x403434348240303,0x3040401a97103436,0xb2f8a2f89701a0a0,0xf05b0304210f92fa,0x692dabb2f690b6d2,0x5b404aa2f6d2f03,0xa2f2ea1b4b421a2f,0x4da2f030423a2f4c,0x19404019024a2f40,0x46740401904a9040,0x92903930832f4030,0x8948912017d2f029,0x27d2f81304c2f892,0xa0301b98d2f03089,0x2f692694891021a0,0x9403101088d2f05c,0xf340892469258125,0x13128203932f09d2,0xd2f3782873992828,0xd2fbd2f41414340a,0x4019010105920309,0xf019393cd2f02019,0xd2fa32f40dd2fa32,0x32f01904022f404c,0x3134363dd2f020b,0x2f34034341931313,0x2f030d32f6a350c3,0xb0190104140403dd,76300562191356930,0x30190832f0410191,0x4105582f0350482f,0xf1b97af32f7ed2f1,0x100e2f7991a0a042,0x2f1a0a5901748970,0x71a0a01b9ed2f01e,0x2f682f89a72f2e2f,0x8910108a2ff92f39,0xf13e2f01ed2f6b2f,0x71e2f0e2f10104e2,0xe2f562f05e2f562f,0xf0a1a8e2f707e2f6,0xbda492f782f69b72,0x57a7a7b2f6950500,0x7e2f6e2f2e2f5030,0x1407175948b8e2f0,0x82f1010142f651f7,0x159aa2f1a2f592f8,0x2f409e2f362f4010,0x651f799759ae2f36,0x5697a050651f142f,0x92f982fae2f07b50,0x2f44d2f7a691bea6,0x9de2f242f1ce2fbe,0xa2f3a2f792fb82fa,0x9010101789a9010c,0x9be2f4ee2f242f78,0x41ce2f404019414c,0x342f019301934393,0x19040f2f342f08a,0x4043904442fde2f4,0x32f2f2f041f2f040,0x8a307bee2f662f09,0x7997990599918a0,0x2f089404099dc2f7,0x1901019041f2f3f,0x901019402b03c82f,0x104f2f542f175901,0x2f4a2f892fd82f10,0x42f45901017597da,0x191e2ffc2f15f2f5,0x19036f2f862f5970,0xf2f4f2f642f992f0,0xf2f0f2f00f2f1906,0x8a08b5f2f50b32f7,0x5201030232a428a,0x61302f131393435,0x2500902905029505,0x3828206020090128,0x2f03202828092028,0x200900902842f074,0xf9303202302828d9,0x1f309b19f938f2f0,0xc93019f938f2f038,0x303039b07901979,0x19af2f302303202,0xf2f0c9303c930f93,0x490202302030f93a,0x8043020202020490,0x3023040420192030]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 162 [0xa98701d413022d6,0x5241f6d08701d413,0x3a2e072413f6d067,0x975241b2e3075241,0xc3d0997524145d3a,0x752411cd30885241,0x93a96752411cd30,0x672412cd30672ba1,0x1304cd67241303cd,0xd8724136955d6724,0x413007d675241007,0x6967521fa069872,0x72413098d6721fa3,0xcd3067241331d696,0x7524130c2e72415,0xd1306752432d341d,0xe7241307cd67246c,0xe2e30754130a8dd2,0x685241f2e3075241,0xd130672417d10930,0x7524103e3072417,0x2b3013e7527c1fa3,0x754123e304a7541,0x42d043e7524133e3,0x410942d053e85241,0x308521b8d30e9752,0x73e30752463e1b8d,0x752c8d1fa3075241,0x13093e752413083e,0x752413d8d70d7524,0x1e8d30852413a3e0,0x652430c3e6524b3e,0x1320d065203d301c,0x7524d3e1307203d,0xb50d088521fa350d,0x4137b50d06852417,0xd085242a150d072,0x150d0875e3e24135,0x867241350d067524,0x2413d8d0672417b0,0x9fa0875241f3e307,0x72109fa30675210,0x1304e0752d3d1fa3,0xcd724138cd067524,0x114e30724145d309,0x30724145d3067524,0xb0d1099754124e2b,0x67524136d087524,0x4144d0867241336d,0x44e075241334e072,0x7524146d08752413,0x41d086724146d306,0x67241327d067241,0x41acd3067241337d,0x54e624130bcd672,0x752464e13075213,0x2ccd1306524ccd13,0x347d0752474e3065,0x241da354d07241da,0xd084e7241347d067,0x241354d067241354,0xe130885241394e07,0x524b4e13088524a4,0xa307524ba1323d88,0x457d130672457d1d,0x77d724167dda3072,0x4156d3088241da30,0x3067524156d30752,0x2413077d6724167d,0x8824b0d109da308,0xd10e0d724ba1da3,0x4b0d109065d8524b,0x6824b0d109306852,0x4108e0d724ba1308,0x724109a6d067551d,0xbde1d7410930e1d6,0x524139ad64109305,0xd04a824ba1352d67,0x2413dcd0752413dc,0x65d724109306bd75,0xd414d1307524ba10,0x524ba13f8d4a8551,0xa6824ba175d304a8,0x14d1306824ba1304,0x724138a62d6724ba,0x8a4a8524108a65d,0x1308a4a6824175d3,0xfcd624130ecd6724,0x72487d1306754130,0x373d0754130fcd4a,0x241373d06724175d,0xf0d854130c4e4a7,0x300dd67524d4e109,0xec6241b6d0ec6241,0x52413e4e62130c6d,0xf4e724f2d130ec7,0x4f2d1306724f2d13,0x7d754105e3097d72,0x131dd0754115e309,0x652411dd0f0d7524,0x41325e072412dd06,0xe307241303dd6752,0x241e6d08b6524135,0x35d8b624a2d308b6,0x3075241345e62430,0x1a7d308b7524155e,0x8b7241a7d306724,0x41b7d3067241b7d3,2]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 149) (nx := stop_x_6) (decH stop_P_7 713 [0x62f9b079808039b0,0x303030808f2ff90c,0x1079019140202020,0xf504019080280a90,0x2029050202023441,0x2125252942f21021,0x502295252a42f21,0x202120302120202,0x2079149212305329,0x4240121210434210,0x4811f01219421212,0x4b42f48a1f421248,0x251f42b914b42f41,0x2f4652f2402042c9,0x2f41494214921265,0x12401912049014c4,0x2124021452120212,0x2d42f2101620bf2f,0x1f20525009692529,0x9212520949202026,0x9252e42f2612120,0x7914202042c92292,0x479120790579104,0x2128120960120791,0x90611f1f11f1f018,0x9509f42fcf2f0960,0xf23cf2f292029d92,0x42363d9cf2f23052,0xf0a00f13f1f10496,0x2f509252fdf2f152,0xdf2f49094902d9df,0x52532579525492d9,0x191019101032579,0x2980902981903623,0x490905250098339,0x7948439329809029,0x3428494025250093,0x802032121031710,0x79295052ef2f0502,0x2f452f6408009858,0xf64452f2021701ef,0x852ff2f08ff2f452,0x2828230528522950,0x212612552f003f10,0x2f21028282050928,0x2902290209552f65,0x103f5103f0931290,0x3610903203103a3,72928484609556630,0x90305752f2031031,0x852f020350902020,0x901282103f290203,0x9310961229490900,0x49791952f0921020,0x3902049179121020,0x22f48f9401910791,0x3060402010207900,0x142313f02f231284,0x901302049212a302,0x4029319232302304,0x232309029349093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 5 [0xd08b7241327d08b7,0x487d1308b7241337,0x4dd65241304dd72,21059]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 149) (nx := stop_x_6) (decH stop_P_7 17 [0x202a90244942449,12850]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 629 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[574,517,563,618,528,343,498,503,292,532,595,565,426,492,601,95],[311,604,529,237,10,349,324,320,607,499,543,331,17,346,316,249],[317,509,497,247,508,542,527,73,277,253,293,507,571,494,515,597],[514,394,434,291,337,454,468,257,261,239,495,360,386,588,390,312],[612,338,435,383,342,569,500,432,704,544,359,506,39,496,806,341],[348,603,937,460,244,252,259,263,264,344,886,352,1046,471,1052,1055],[388,389,501,419,440,462,248,645,647,651,652,655,280,265,667,279],[697,701,709,299,304,305,758,763,765,790,807,816,818,820,821,329],[330,333,837,842,843,845,846,851,853,340,873,874,885,893,351,935],[567,999,1018,1019,1043,1044,1045,1051,1054,1056,382,1063,393,1096,1098,1099],[1102,1108,433,598,1144,1145,208,459,474,477,482]]
def stop_d_8_0 : List (List Nat) := decS stop_W 55 [0x9c6752415985d07,0x7521593089724159,0x5930b9756a415930,0x9852415901988541,0x930196852416b301,0x7524291590882415,0x91ca308524295a30,0x85242916b3085242,0x7159307524715930,0x7982429159306852,0x16b3079852415908,0x8824159307968524,0x5a30397524159039,0x985241ca30398524,0x930396852416b303,0x5ea241593a982415,0x30a985241590a988,0x4130a964d852416b,0x9882415930a96852,0x1ca3069752415906,0x96852416b3069852,0x241ca30824159306,0x3085ea416b3075ea,0x16b30d975247c159,0x6752474d1590754,0x52415a08724bb159,0x9590885241ca087,0x7524159081a85241,0x5930f4d824159086,0x85241ca5a3085241,0x305dd852416b5a30,0x4595a301a852415a,0xa07241595a306852,0x24166d30752410a5,0x5e307524130f4d75,0x75e2415a30852416,0x52415a306dd85]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 923 [0x2724930130391012,0xf00f0f20e62fd62f,0x23a492492f62f0f0,0x1209121213a23a49,0xf0f203409a072f06,0x90103ad62f3102,0x3a0b0d213230323a,0x90103ae62f31010,0xa0097932323023a0,0x310d1d290aa60103,0x23030329103af62f,0x72f20a23172f00a0,0x472f0372f0a510f2,0xf672f272f201572f,0x872faf0f40521772,0x152b95372f252492,0x49a72f5793972f05,0x2fbf0f495bf0f131,0xfba0101212b0d2b7,0x72fd72f089f93c72,0xf472f24921f9201e,0xa72ff942b9527672,0x1012c0d20d72f249,0x2f72fc0d490f9c0d,0x2f27772f572f082f,0x2c0d20e72f282f18,0x90482fc0d382f0f9,0xb0872f2903100b2,0xff72f0293b72f101,0x230ef0f20201482,0x232020232320323,0x6a2902979323201,0x2608940201303293,0x682fe1d202020121,0xf1d84e1d27274720,0x4001f13149205212,0x82f05682f2492525,0x2982f001f495038,0x89f9352020201202,0x2901290ac0601290,0x982f0f1d29030290,0xb901f910f920293,0x930b9101a82f013,0xb0d10101030103a0,0x3a0193a3010b910,0x12eb01031ba30b91,0xa0090f93a0192103,0x302a302aaa10103,0x2321b91031310101,0x492100f21002d123,0x2201f102d2492492,0x23232123212d201f,0x9d0d2a3130793123,0x32012d3291012932,0xf32312b92121b921,0x1fe82f3a12349d82,0x13b9323132323a40,0x212713a09323d82f,0x9101fb1010101219,0x62aa2a92a90a90a,0xf22d41021e1d272f,0x2f192f4601f10092,0x1392f601f1010129,0x1302d1682f372f36,0x179379492f1022d,0x122d2101592f2171,0x3a2079492f1192f2,73908007699809025,0xf0101010102792f1,0x10093c0f09101292,0x5212392f10610139,0xff91212f0d12e0d0,0x4a921212f0d14892,0x9321892f5105e0d1,0x2d12121205101757,0x27093a210712a913,0x21201270142d0181,0x132d174171090101,0x1010129091b01f10,0x8474a98104212910,0x2f123922d472992f,0x552d843926932a9,0xd152124f0d104142,0x72c92ff0d092f4f0,0x9020201939169314,0x1a9120841204014a,0x18121242d0184120,6162]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 51 [0x95a3075241306dd7,0x75245a301a75240,0x45a309a7524f95a3,0x2c85244915a30852,0x415a306752415a30,0xd130652448d13072,0x67524bad13075248,0xca30c0d8247dd130,0x52416b30c0d85241,0x13072415930c0d68,0x52485e1307524cad,0xc0d75240930c0d7,0x449130c0d8524f93,0xe30724130c0d6752,0x52418dd307524195,0x66d3082413095d67,0x41ca30a5e85241ca,0xe307524130b5e752,0x524130d4d75241c5,0x1ca30852109ca307,0x5241ca300b85cb24,0xca306752491ca307,0x3075241dad307241,0x2413084d852419dd,0x3082413084d675cb,0xb3086d8524d5e16b,0x752413086d752416,0xb30ead7524130e5e,0x85241096b3082416,0x6b306752416b301a,0x3075241fad307241,0x13064d1a85241f5e,0xbd72413064d67524,86250240]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 662 [0x12391a01f1201021,0x2a921a01f1921092,0x47d92f841449192f,0xe92fb01f292f4747,0x7f92f17109239212,0x8150914351415091,0x12014a9009142d01,0x6a06a842d101010,0x92f6a0291f1d872f,0xd991392f6a06afb9,0x2f99101c92f99152,0x1f1717101e92fd9,0xc01f17a971c01f1c,0xf039069010100a2f,0xa2f0d90a2f1011a2,0x2379121230d20391,0x12081010f91a91a9,0x1089120209210202,0x20210102916a1010,0xa2fd01f30dd01f10,0x1202720390690122,0x10103a2fe01f30d2,72216512392335408,88434824736342278,0x4310141252512121,0x9169312009212021,0x1ac1016a1ec09213,0x92f5051e0d1b9212,0xf792920f324a2f18,0x1515151515121f01,0x5130d579351252b9,0x3214128121505101,0x3916931210170951,0x3916931210131219,0x95a2f1882f972f31,0x71492f2a92100f21,0xf011f212011f1212,0xa2f10da1b93136a2,0x8a2f3132317a2f35,0xf319a2f512b92131,0x1391092512351aa2,0x61ee0f1f01f09209,0xe0f12d1982fb72f3,0x4a926a2f1052d1e,0x12321ba2f8414812,0x2193916931210092,0x93da123ca2fda31,0x90f0129ba2f1012a,0x8121902190891212,0xf841281042da2f09,0x1351190121213ea2,0x1013a1013a096919,0x18121fa2f212da2f,0xb0d101010192d90,0x1f190891ba021041,0x2f1013a1013a0921,0x2f84148104213aea,0x219012132121010b,0x42020f9212041019,0x1016095f0f190891,0x1f202130d2100b2f,7651781113860673]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 48 [0x6d30824109593068,0x24176d3075241597,0x6e724159301a685,0x4159add308524130,0x93085241add30752,0x4116e307524d3d15,0xd7524b2d15930852,0x593a5d7524159331,0xe7524126e3075241,0x4146e30752413036,0x6d3075211bd30652,0x6754196d30652419,0x42bd130724130bdd,0x130852456e130752,0x9d130675244909d,0xdd6752466e130724,0x52413bd30724130c,0x19d308524176e307,0x24119d3067524491,0xddd67524186e307,0x67524196e3072413,0x130fdd67241edd30,0xb6e7524130a6e724,0x185d30c6e7524130,0x130724185d306724,0x4109309c685244bd,0xe6e7524d6e13072,0x752f6e4130752413,0x319879852413007e,0x724131979675241,0x10a30897529b10a3,82]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 404 [0x2d2910fa1291611f,0xfd92f2911b2f2915,0x20101d96a2f13a2,0xf471262d1462d171,0x2b2f62d462d10792,0x102b2f1010aa1010,81348369296984464,0x3170912091710201,0xf32d17a2f32d73a1,0x91310f933a73a3b2,0xf23738a2f137a2ff,0xf931323a23a219a2,0x272323aa2f139a2f,0x9171717aa1709121,0x3131313170917170,0x1921013af913a131,0x4b2fa11f049a949,0xb11f30390b11f301,0x2fb11f30a975b2f0,0x10fb10397b2f376b,0x735b2f0394b2f1d9,0x1f3049c11f1017c9,0x39069010108b2fc1,0xf00b030893131310,0x30103906932018b2,0x6901272d83810421,0xac03081301310390,0x30390693010172d0,0x9321305c1039ab2f,0x11f301072d133936,0x130103073213010e,0x13010f11f0320690,0x2f021f3021f20172,0x72d290bb2f2910bb,0x3232323201201293,0x303932303430102,0xf802491481814493,0xeb2f82d80cb2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 51 [0xa30756a2410a308,0x75410a30b9756a41,0xa019882410a308c,0x852413019bc85241,0xb10a062410a30196,0xa075210a0896529,0x756a410a0656a241,0x10a0b9652410a0b9,0x19bc82410a08c654,0x410a0196752410a0,0xed30752410ed3072,0x72410a306752411,0x410a0d975ea2410a,0xd0752410a0ed0752,0x10a017e752410a1e,0xa075241090a07524,0x2410a00b75241f90,0xa02c75244910a075,0xc62410a06652410,0x75210890c6529b10,0xa4100c656a24100c,0x90c652410b90c756,0x6724108c0c65410b,0x301939882410190c,0xd062430193967524,0x524130e1d75241a6,0x3052d8854130e1d6,0x72413052d675241,0x6a9b130656a29b13,0x30b96529b130b975,0x7529b130198859b1,11191648662]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 576 [0x4010102fb2f02043,0x8431011f0ffc020,0xc2f80449ab081c2f,0x84213c2f84fc8042,0x2d404c2f4042ab84,0x6203409a6c2f09a9,0x901fb2fcb2f310,0x210340609a344c2f,0xd00901fc82d3101b,0x2f3106a0ab093492,0x14493099011c2feb,0x2497c2f621f30498,0x39c2f121f088c2f0,0x221f303102ac2f04,0x449ab0221fbc2f0,0xc2f221f30498ac2f,0x3010ab0721f3010c,0x721f301dc2f0721f,0x7fc2fab37817ec2f,0xc2f09a370d2f0249,0x2f8c2f3101b20346,0xd2f340d2f00901ac,0x9c2f7c2f306a0ab1,0x14939930dc2fbc2f,0x169314094a921814,0x6a10616a10091939,0xab0fb3232316a10,0xb01fb31214181232,0x481042013214094a,0xab0fb0122d2f8383,0x3ab3fb3131303040,0xf306a10fbab31301,0x49b9302d2f10992,0x1f0494b3d2f821f3,0x2f0a21f3064d2f92,0x371f0fa2d0a21f5d,0xc21f301b6d2fa21f,0xb7d2f0c21f30a2d0,0x21f378d2fc21f301,0x2dad2f379d2fa2dd,0xf3d2f306afb06a0a,0x340307d2f5d2f4d2,0xf37a973039023210,0xf21f3010bd2fe21,0x1cd2f0f21f301039,0x637817dd2ff21f30,0x4b30621034010160,0xf023239009010390,0xaa60bd2f1039ed2,0x2f043cd2f03900c3,0xe2f0b2d303102fd,0x981e2f0449d90b2d,0x2d30102e2fb2d304,0x3e2f0c2d3013d90c,0x4984494e2fc2d301,72460218737298477,0xfd2f04b30b921034,0x7e2f340231f01901,0x3d2f2a07c2f10d9,0x39933e2f0e2f00c3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 48 [0x13089656a2130897,0x89652130b989756a,0x821308c8965130b9,0x1989675213019898,0x9752413029d72130,0x413089885213089e,0x897521093089752,0x52130892c7524913,0x8958d7241308967,0xd752130898a75213,0x8927e7521308929,0x975ea21308975213,0x130899975213089d,0x89875db213089752,0x7521f93089752130,0x130896652130890b,0x30c6d65241b6d062,0xb9724130b5d67521,0xa4130198856a4130,0x6752413019e3d856,0x3019e3d86a413019,0xa413019f3d756a41,0x30e9756a41309976,0x756a410930756a41,0x19b988241308cb9,0xc8413019b9675413,0xd19b975413019b9b,0x741308cb964130d1,0xd1db975241302ed,0x975ea4130b972413,1410534301]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 611 [0x31f9e2f028e2f023,0x2491c0331fae2f03,0x3ce2f331f08be2f0,0xf0201c0431f82d02,0x249ee2f3431fde2,0x49870f2f431ffe2f,0x2f32f2f0271f2f1c,0x9882d0de1f4f2f3f,0xf8e2f04bcb2f2317,0x2f022f2f0531fde2,0x9c2feb2f3d931c5f,0xee2fae2f04d2f40d,0x9249313393693013,0x2f434631f40d2d44,0x3631318f2f631f7f,0xf9f2fd2d4de1f436,0xf34b434136793af2,0x80e2d244934327f2,0x2d2d34349f2dcf2f,0xef2f34931c30c303,0xd99306c313630304,0x449230f2d8f2f340,0x3003f4343040ff2f,0xf80e2d27103f931f,0xf323303f82449203,0x3f3431c30c302ff2,0xc0232023030440,0x3f24503f8024031c,0x1f04b04b3703f860,0x2903f803f3ff2fde,0xb31ca03f531f2020,0xb04bd62f234003f4,0x3f531f04b0603f4,0x1c032301c00c024b,0x303f103f340d30c,0x3f040d040df62f3,0x1f37a97b03f040d7,0xb31f009249c03fa3,0xaac03f105a0d03f,0xfc02305ad03f1d91,0xa30310430390b2d3,0x4fc0b02f60607a05,0xe2ffd2f46fb2f203,0x6340390e31f0108,0xe2f31062103409a6,0x3f34039009010399,0x2f6bc2f1c2f039e0,0x305aae2f0e2f305d,0x34fc0b02f606399,0xbe2f1e2f462c2f2,0xe03f340390f31f01,0xf306d2f6cc2f3c2f,0x42399307ace2f2e2,0x449ea449e94e92e9,0x5a592495942ea4ea,0x7af03f392d020390,0x3f113f23013f0230,0x1b2102390301b21,0xa34013f009de2f31,0x41f0dc2f103907a5,0xee2f3e2f307d2f1,0x30213f313f23993,0x9fe2f3101b2102fc,0x7a05a03934413f00,0x8d2f241f0ec2f10,0x5a399300f2f4e2f3,0x4977a3413f0207a0,0x105a301069304901,0x307a05a323232030]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 53 [0x30b9875db4130b97,0x9752410930b98541,0x130b90b7541f930b,0x92c75449130b9754,0x624130b96754130b,0x137e30b974130b96,0x9fc754130b9bc754,0x541301cb9754130b,0xedb9754130b929d7,0x4130d1db96541302,0xb9e9754130b9997,0x975410930b975413,0x198c8805d241301,0x98852430d2d62413,0x5273019652429301,0x13d2d62429301967,0x9752429131988524,0x4713197524290931,0x9131985271319652,0x2429131967524492,0xa919652413a91988,0x82413a9196752093,0x9691a65241319698,0xe724131969675231,0x457e130752413047,0x198524137b19752,0x41019899852412b3,0xeb82413019996852,0x10198e9852413019,0xe72413019e968524,0x39d3019752413067,0x8524136c01989524,0x136c07524136c019,0x524134b01989524]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 701 [0xa312010217130101,0x21911b301b17a015,0x19719012d9083010,0x5a0403d07513f08,0x35a193134930407a,0x5a0341f0130137a,0x3010713f7a301301,0x13f10141f30141f1,0xa312010213010105,0x21911b301b17a015,0x3040807a05a0103d,85589367295681281,0x30241f107a30105a,0x91210813f10241f,0x3701024490944912,0xfc2f8084802813f8,0xf0391f2f3d939d2f,0x606038305a039f03,0x2f20090492d0a52f,0x392f2f3231f3064c,0x913f0249734013f0,0x32302a13f541f793,0xf7b13f30232913f0,0x13f0e13fd13f2c13,0xf641f023ff13f03b,0x23f30303a13f0123,0x90323f78223f0471,0x3f08420423f541f4,0x92420523f4020422,0xd474713d83050d4,0x923f793823f0575,0xb23f27a23f641f49,0x50d7089523f0c23f,0x23f641fe23f0d23f,0x3089923f54323f5f,0xfa23f13d099423f0,0x23d3043041034f23,0x20323d0250d7d97,0x3f033d741f03133f,0x433d30993030d933,0x49743d3034120793,0xf353d841f0343d02,0x3993d9363d30633,0x90490203049253d3,0x84733f24a9203906,0x33fba073d212833f,0x9010e9503f410109,0x9aaa20408420e900,0x9aa33f06804733f2,0x9010e9603f41082,0x1aa80e9009020e90,0x6010990833f29010,0x9010e9703f9910aa,0x793531b33f539902,0x313ead2d315b9631,0x34329ab9435ea309,0x147939a39ac33f36,0x3ea309313ea7f2f3,0x31312a993d930934,0x8f2f3199aa631399,0xb301b01b399313ea,0x3209a32039201b01,0x13f3f2f5e2f69a10,0xc2f29a03206c41f1,0x13f064f2f6e2f466,0x63230343060c41f2,0x33f60276306072f2,0x33f6396c41f6761d,0x17935316164c33fa,0x9a3609169f2f1616]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 55 [0x1988524134b0198,0x2409301988241da3,0x9868524301981a85,0x524ba13197241301,0x1968524130194a8,0x24ba093197241093,0x9675240930194a85,0x430191a672409301,0x7d1975244c131972,0x5277e4130752413c,0xd3019852413087e7,0x241305c1975241c2,0x29308798241305c6,0x796752730796524,0x5242913398824293,0x2713396524713397,0x9675244929133985,0x5271306972429133,0x6968524cc130698,0x2429e2d307242913,0x713075ea24713085,0x85ea4cc13075ea2,0x29301c75247c2913,0xd975247130d98524,0x54cc130d97527130,0x2b308524291fa308,0x2429108998524291,0x3099752471309985,0x8242913099685271,0x309bd852429130aa,0x2429108ab8524291,0x30ab75247130ab85,0x852130ab02d75271,0xab68524130ab11d,0x524197e307242913,353288839943]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 765 [0x6af2f31563136313,0x679535456319313,0x9060108790309a6,73071360797115280,0x2317934799a79079,0x3d310323034323d4,99184989741023268,0x9b03f31060108301,0x72e2d42383030103,0x1043ff33fe33f832,0xf2f3106b21083210,0x830205900901059c,0xfa2d2f80d9143f0,0xf059f2d3d906c0d9,0x90313d0e33f29513,0x3f83250d49242039,0x4133f32317983224,0x3d243f3d9343f383,0xd3d930443f303993,0x343020390403d053,0x3936934934903231,0x9a06013137149013,0x901039ef2f31060,0xd2f0903930530390,0xf7e2f30ad2f83d01,0x9399305ae03f5f2,0x3333f083d0905a30,0x9383d09083d633f,0x3443f03343f143f,0xf2793d3023032301,0x43f0393d0743f643,0x90a3de41f03943f8,0x4210840a3d30303,0x89c43f05040b3d4,0xf27d3df41f40c3d4,0xf7089b3d0053ff43,0x3e3df41f253f0153,0x903905089c3d5404,0x90274972e3dd3d09,0x453f052724924924,0x3125302f3d051f03,0x63d031a6c0302979,0x753f653f2f3d3293,0x1f90bb0507653f20,0x7753f20490853f3,0x3bb3202a53f953f,0x72b53f32069853f3,0x202b069049232023,0x2b069020b53f2720,0x12f5c53f20207020,0x1d53f5351f405429,0x3f351f45351f1525,0x35e90e901012bae5,72345940781893781,0x20c53f22f0f20e9,82823007931768842,0x3f52492912f52492,0x63f215203f53f0d5,0x3f04d40504d10571,0x63f20463f260d236,0x527263f563f204d0,0xd290763f04d663f0,0x63f0290e53f329d1,0x63f05452501763f3,0xc152515c950a2038,0x24d52089565014db,0xa00a0100a20a6201,0x4c9201c63fb63f00,0x15201d2052492c95,0xd0501d101b63f2,0x4d2492c92d63f01d,0x5c63fe63f201d202,0x2121073f01df63f0,0x505210152010121,0x3f029029314d7b02,0x1212121201073fd6,27732982567442]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 61 [0x1383d0824130ab67,0x52429130eb852429,0x8e98524291b1d308,0x297130e985242910,0xe968527130e9752,0x5db2471308242913,0xb7e13075db271307,0x9524f1d291308524,0x1d085242913c1d08,0x413c1d075242913c,0x852429134b08952,0x1da308852429134b,0x8524297130892429,0x4713088522971308,0x802d85271308752,0x241308c5d8522913,0x8685244929130895,0x4291304a82429130,0x930852710930752,0x4291093068524cc1,0xf9308524130c7e72,0x75271f930752471,0x2d291308524d7e13,0xb752471300b8524b,0x2a29713095271300,0x85242a291308524,0x7130c99524291b13,0x52429130c9852429,0x3011d8524cc71308,0x5249297130852471,0x9713082429713068,0x52297130aa8522a2,0x30c98522971b1308,0x752cc71307522971,0x971306752713011d,0x130852471308a822,0x5247130aa85242a7,0x1b130752471b1308,0xd8510d2471308524,0x7130c98524713004,1316]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 1231 [0xb100b1610101ec09,0x3f2030f905215210,0xf25252525273f417,0x2500a0525373f951,0x5622f4473f50a00a,0x622f135134d50a50,0x773f54043402011d,0x3f4873f304422f54,0x3f422f5422f13197,0x42b9173f0a234aa7,0x43430a20a30a00a0,0x36131c73f4ab73f3,0xf52c952544db51f6,0xf2542069873f0273,0xe73f70d252549b73,0xd52c920505249249,0x9270d973f4050434,0xc970d25254249244,0xdda2da5c73ff73f,0x83f70d183f083f57,0x9029329070de51f2,0x373f2a0109914d12,0xb99399a73f311d29,0xf1ae73f344d0b1a0,0xf350c90c90131283,0x683f583f483f383,0x3f783f0c90c90493,0x60f01383f0160f88,0x50683f30383f303,0xa83f983f0a61089,0x20c83fb83f520515,0x83f6162065172f60,0x83f54d0a5161365d,0x51f83f0a1610602e,0x54d2051505056520,0x4d1351093f50a615,0xa0890193f54d4a55,0x29e83f790a60600,0x93f293f00a0b100b,0x5495050a493f5013,0x73fb63fc90a24069,0xd693f593f504a03b,0x89b83f983f24d280,0xc63f2793fc9b3d0,0xf61512020204a93d,0x4a80d656993f1893,0xf21d2093ff83f34d,0xa4343c9472f2b293,0xa93f163fc9202024,0x4a0c902c73f4ac91,0xb93f21d10102020,0xd202020c93f21d4a,0x3ff93fe93fd93f80,0x3f21d22a3f1a3f0a,0xb13f0c9572f22b39,0xc90202b3d93d523f,0x2020c903a3f263f,0xa6a3f21d5a3f4a3f,0x83fa83f21010c904,0x121060212b92089c,0x24a208924a0c9062,0x1313160353235010,0x261f0161f089b93f,0x193f311d60601010,0x93f044d0b100b029,0x204959032016a3fc,0x5901064d361f2089,0x202050d20461f050,0x898a3f052708964d,0x519010290d561f0,0x2903032913d0d908,0x2023020232090d1a,0x2b069020202b0690,0x3aa3f53201aa3f20,0xaa3f50492ba3f30,0xd202032ba3f3049,0x661f540202ca3f06,0xd2520ac9210d23c9,0x22cda3f2110dc910,0xa5fa3f2c0a0ea3f,95619065572249682,0xca053c43f0690503,0x8950ca3020a2050,0xb3f010cacc0107c,0x301500d50521205,0x2b06904903b5015,0x3049015049021b3f,0x505352da3f52b3f,0x523b3f505c3d0b3f,0x3f503b5050152303,0xa3f7bd3d0894904b,0x73f1a29d63f014df,0x95f43f201a30303e,0xc910d643f2e63f5c,0xc6b3f5b3f24980d2,0x8b3f2c693f07b3f2,0x50699b3f0273f525,0x515743f793f2053f,0x3f153f5ab3fbc252,0x3f843f52505052bb,0xfcb3f2050150894b,0x9560ddb3f0ca0693,0x43ff63f07c253f08,0x3f2fb3feb3f05ca9,0x3f04903b24d0255b,0xd020c3f02b069eb,0xfb3f056b3f203b06,0x3f0ab3f8b3f7be3d,0xc3f0203201aa3d07,0x32c3f05245249031,0xff93c3f961f49050,0x2021214661f4661,0xdc9515c9528a28a2,0x28a202028af73f10,0xc92c5c3f4c3f128a,0x7c3f03993f06c3f2,0xc959c3f2c8c3f10d,0xc9151503ac3f0525,0xd5bc1bc3f5a93f,0x2dc3f5cc3fbc00d5,0xa50537500d574d15,0xb15ec3f052b053bc,0x2101fc3f3b00d053,0x93913b1937101190,0x3d22fbc3f4c3f600,0xd3f0d3f0c902083f,0x2d3f310caec3f051,0x31523d3f04930730,0x5053565c3f52b3f,0x993f5d3f2024d3f,0x7d3fcc576d3fca02,0xc3fcac43f823f32b,0x7c17c17c453fca02,0x150ca8a3f0183fca,0x3f8d3f5034d3f050,0xd3fcccaad3f0509d,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 50 [0x4971307524130c97,0x130675271302c752,0x8a752ba71307247,0xa7522a7130752713,0x5271b1307527130a,0x3004d7510d271307,0x66527130c975271,0x752cc13002d72713,0x2d675213002d11d,0x5243ed1307229130,0x30e7e724130c5d67,0x724cc130f7e75241,0x9178d30824cc1306,0x524cbd2913085242,0x3d130652403d1307,0x30824130d5d67520,0x2930fb75212d4291,0x75242913088d8524,0x91308b852413088d,0x2449291306824492,0x1307524291c2d308,0x41e5d0879852408e,0x6852414ed3079852,0x18e307241e5d3079,0x6752414ed3075241,0x241fbd06241e5d30,0x849d852428e13075,0x2413049d67524130,0x1308852415d13397,0x52438e130752415d,0x5ed672415d13067,0x52413048e72413]
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 813 [0x391cc171ca010121,0x23f3f90f90191301,0x50230230c3d5309,0xcd3f325a61f7c3f5,0x3b93f0a61f34d52,0x3b50dd3f32373025,0xf8d3f2d3f0503973,0xbed3fb61f49039d3,0x20e3f0fd3fb61f2,0x5c61f8c3f503b07,0x37bf72f0692bad3f,0x3c3f1ad3d030a23f,0x363f07b0f3d1a06c,0x7b1cc3f7b19c3f7b,0x1ac93f07b283f1a,0xbd3f01fc3f090d1a,0x60d271a30fd3f1a1,0x2e3f20891e3f057,0xf2024923e3fd61f2,0x527c13f2961f4e3,0x82f26e3f961f5e3f,0x643fb23fd13f2c90,0x28a28a28a28af43f,0x4d563fc92c28a28a,0x8a28a28a28a284d8,0xe3f8e3f22c8a28a2,0xfce3f2cbe3fae3f9,0x3f80dee3f080dde3,0xdc905205fe3f2c0a,0xf3fd93f520505284,0xf2bc2f3f1f3f0500,0x5053f743fc23fe13,0xa53a3f84dc9bc252,0xc4f3f3f3f5bcda2d,0xff13ff90f905f3fb,0x50250153f843fd23,0xf3f6f3f74d505052,0x4d574d8e3fd93f57,0x8f3f0250894a3f07,0x4d050dd3f9f3f257,0xf02bcf3f3bcca4d9,0xef3f3ba4d94ddf3,0x90203f3f9e3fd22f,0xccdf3f004fff3f0c,0xfae3f503b02104f0,0x4f2304f204f05042,0x4f604f504f7c040,0x4d02804f0ca0a3f7,0xf02b904fcc3ba4d9,0x3fe23f023f07c382,0x7c5e3f1e3f253f94,0x4f3fbe3f7c663f0,0x4d0ca8a3f0895a3f,0x2ba04fcc204fa4d9,0x3f123f07b482f069,0x6e3f3e3fe3da3df2,0xf3ffe3f7b763f07b,0xef3f01a90d6a3f05,0xd90060f0101a04f,0x2a06901a0302013,0x6010139069010101,0x69190190101a0690,0x6201010e61f19010,0x3f05350a06060512,0x15353505010c3f1b,0x917197172b3f303,0x260f0b04ff61f197,0x34310b04f1d91010,0xcd3f33b3f032350a,0xdd3f323030c04f35,0x4b3f50501502f90a,0x9350537313032313,0xd3f3031535350508,0xf11d3291060071fe,0x60fd3f3031030171,0xa04a0a0606050a60,0x62020710100e3f4,0x2320202323032303,0x3030629793232010,0x3212130101214930,0x6931200921202179,0x1d10610100919391,0x4f271f37a971061d,73803139231256784,0x3032303900930601,0x60d04f1039e04f02,0x4f371f49203030aa,0x31262793232323f0,0xf04f339369323232,0x60f30303d9313629,1305939738888]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 59 [0x306724d7d13058e7,0x243039879824d7d1,0x9879824303979675,0x4491339798524133,0x798241339796752,0x412b307985241fa3,0x9685241089979852,0x130eb79824130997,0x85241b1d30798524,0xe97968524108e979,0x752468e130724130,0x3078e752439d3079,0x524134b087995241,0x8798524134b0798,0x2409308798241da3,0x79685243081a7985,0x241304a798241308,0xa798241093079685,0x930796752409304,0x130724301a796724,0x52413098e75288e4,0xe3075241c2d30798,0x5241b8e3075241a8,0x37b3972416ed3067,0x52418dd303985241,0x5d685241039895d8,0x4ba1339724130399,0x6852413d0d039852,0xba138a724130398a,0x8a8524130c8e7524,0xd0d08a85d8e24130,0x852413d0d0752413,0x308a885db241308a,0x8e7241308a675241,0x41359d088524130e,0x3397241359d06752,0x524301c3975244c1,0x1cfc75244c13fc7,0xc752413f8e075243,9683639823]
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 639 [0xf03010960f320690,0x3a13f0230323913,0x4323f0408402223f,0x99f04f423f03083,0xf252515212424052,0x1f45243040505014,0x2021020202114f47,0x10f2020895352010,0x2020014f20210dc5,0x2910290b2902089,0x530290290114f329,0x579353253f913132,0xb979343431324243,0x4793dc343230a3dc,0x902931a3613132a3,0x4f23023023299932,0x5361210161626121,0x5353f916313dc793,0x379060101067953,0x2323279dc7902979,0x3230313203232793,0x60101060571f0279,0x2320232930293030,0x671f30203232010,0x3232032930301a29,0x31a3671f32027932,0x23232303d9030329,0x303060dc0601013,73060799632998691,0xc4d84b4d242721ac,0xd262084202040202,0x2040820804e1db4,0x908099f1dc4d2968,0x2d4d842747202909,0x9308408420204020,0x492909903803d4d2,0x23916931231d8424,0x83714f0201020421,0x41d814f842804020,0x2009212021914f84,0x1771f19213916931,0x202a14f02021202,0xde4d840212162623,0x8042812394126241,0x681a31d29841d51d,0x1914f01803681818,0xb51d099303030329,0x404039069040308,0x601040206010894,0x30270420709906c,0x469040403027017,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 56 [0x3c7d39724130fc67,0x7524e2d303975241,0x37ed06752413019e,0x6752413a93988241,0x306939682413a939,0x85db241369398241,0x6939675241369398,0x85247c1303982413,0x39899852412b3039,0x2413039996852410,0x98e9852413039eb8,0x413039e968524103,0x3039852413029e72,0x2413039e7524f1d1,0x398524134b039895,0xda303988524134b0,0x8524491303989241,0x30394a8241303986,0x7241093039685241,0x413039852413049e,0x85243039fb75212d,0x39682449130398b,0x52413059e7244913,0xa3085241c2d30398,0x7a3060d7524d2417,0x9852417a0a988241,0xa9b3d8524121d30a,0x417a30a968524130,0x22d7524d2417a072,0x417a060d652417a0,0xd852417a21d0a982,0xa96752417a0a9b3,0x5ea2417a3082417a,0x21d307524125d307,0x752417a300b85241,0xa2417a072417a306,0x5d0752417a0d975e,0x417a21d0752417a2,82]
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 770 [0x2070101010570f0,0x1901719717020472,0x201089401010871f,0x908b099063d01040,0x3240303293029032,0xd14f971f40230202,0x971f02042412a71f,0x32908b63da71ff4d,0xf4d099303032908b,0x920230232032308b,0xb084020204020208,0x82020804b4d2605,0xc4d296060ac0204,0x515029099018099,0x585452505352505,0x461db71f56351345,0x25b35b04042b925b,0xf43436361340a45b,0x991818d71f05dc71,0x61d992902a99010,0x5d99399313991a99,0x6420403034020420,0x124f15d453516162,0x346405255b021612,0xd45415d2054515d1,0xb08060605b224f15,0x1e4d05b60124f995,0x3540105bacd14f0,0x10108081f0830316,0x60224f9961d06060,0x5dacf4d0151d010,0x8085202040842030,0x80990d4d2908b38b,0x3534303034343432,0x5303101508932734,0x310160181f35353,0x1923039961d38303,0x40540401045b6020,72942636491313168,0x7424f3c0093010b9,0x7524fa52f0381f49,0x25da52f0624fba49,0x6103101824f0137,0x71d10103524f0093,0x1624f019324f3010,0x310eb103101030b9,0x325d019081d1010,0x10303020d03c0903,0xc301091d924f3010,73113521143954437,0xf0b24f497a24f3c3,0xf3071d091d137c24,0x91d1b24f00901924,0x31824f0101031030,0x3c24f0093081d10,0x303020d03cd24f01,0xb9012090b901030,0x4f848104a9273009,0x71da91901071d1e2,0x193916931210091,0x230f24f1010b921,0x1020d106120d1009,0x3009091d3010e24f,0xe0d170303c05c301,0xd7034fa970090101,0x91d1134f781f0e0,0x5c3234f1013071d1,0x9109034f13c01]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 55 [0x97a0752417a069e7,0x652417a00b75241f,0xd241013d72417a06,0x65241022d13d7524,0x913d67241060d13d,0x52434d130882410a,0xe130752434d300b7,0x72434d1306752479,0x30e7d8852413089e,0x752430e7d0b75241,0xa9698824130e7d6,0x62130a969675213,0x524a2d3065241e6d,0x30f5d675243035d6,0x7524130a999e8241,0xa9e72413060d22d,0x4130b9e22d752413,0x30a972413022d672,0x130a960d8801d241,0x98524130a969d824,0x3f6d0752413f6d09,0x524130a906d85241,0x9899852412b30a98,0x4130a9996852410a,0x30a97524130c9e72,0x13c3d0a98952f1d1,0x752413c3d0a98524,0xac0a98952413c3d0,0x52413ac0a9852413,0xa9852413dc0a989,0x1da30a98852413dc,0x8685210930a98824,0xba1093a9724130a9,0x675210930a94a852,0x4d9e1307210930a9,0xa98524130e9e752,0x30d6da9752418ed3,577]
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 671 [0x3c05c0101013010,0x105c3c0303334f01,0xee0f10134f3020d,0x81d35d0881f3063,0xd381f3035d0881f3,0x35d534f37434f35,0x4f0303020d5c020d,0x24a6060101734f63,0x24a10970f04a089,0x1071030304ac904a,0x1a10601a0390690,0x2390690401a6901a,0x2040412608402020,0x9908b0106030370,0x3d9320217932308b,0x17834fb81f37a970,0x917934fc81f3709,0x10e70f0a34fd81f3,0x3a34f934f0aa834f,0x9009306010301601,0x60390e70f030303,0x20743030b34f325d,0x10e81f3013010690,0x4f6a24f424f30130,0x5c039b34f0393043,0x19606089c34f3030,0xfc34f0090ba325d0,0xba303030524f381,0x302390090213012,0x121ba8017ba89157,0xf970f708901019b7,0x1e34ff81f09b7d34,0x1921089501f34f5,0x44f1073d1015e9,0x44fbae9019e90101,0x1d34f01031ba101,72340324470554881,76156612058714121,75049369488974671,0x1081d301081d0101,0x6103103030390390,0x3060824f10103619,0x616030303060091f,0xf6eb60267630a82f,0xeb6eb244f6396091,0x1016092103101606,99132131781913232,0x8634f212344f0891,0x2a9020444f50106,72625311539426127,0x7903901960103016,0xd20c920892010790,0x231f19191f102023,0x7010303060101601,0x544f291f0260d272,0x33f2064d20892020,0x44f06990d0391f01,0xbb01020302933d5,0x2103030201039069,0x90d9043023908021,0x30534f491f0d24f0,12336]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 54 [0x12cd30724130d6d6,0x675241f9e307524,0x19dd306982419ed3,0x85241069884d8524,0xd0698241306984d6,0x130698a6852413d0,0x30752479d1308824,0x479d130675240ae1,0xd685243ed1306982,0x1301ae72413069c5,0x6752413089d88524,0x3072d6972413089d,0x75230d41380d7521,0x72d80d75241302ae,0x4133ae080d752130,0x306972413080d672,0x75241303cd7527c1,0x1304cd72413aed06,0x68524136955d7524,0x13007d724bb13069,0x698521fa30697524,0x1069899852412b30,0xe724130699968524,0x41305ae75241304a,0x852482d130698952,0x6981a8241da30698,0x7241306986852130,0x1306ae72130691a6,0x68521306992d7524,0x1307ae7241f93069,0xd85241399d697524,0x69f0d752413069f0,0x75241308ae752410,0x3098d752b2d13069,0x85241331d6975241,0x99a68524194d3069,2364166]
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 580 [0x491f090e70f30090,0xd909d9090491f30,0x3212644f83813423,0x12310644f1339369,0x2b93279312323212,0x2a321232131002d1,0x229129329312d129,0x3279312323212123,0x2930291a2903591f,0x3232020329303293,0x9069323023126210,85606888986695939,0x3298b06c30793123,0x3693013029329f3d,0x7934312162631339,0xc3631303434b4621,0x2640f3039930c36,0x9309327343432493,0xf213013980f31326,0x1428104232323540,0xf1013691f3744f84,0x4745d8428104744,0x5d290944f791f042,0x291944f293030304,0x55d2891f1202c921,0x121271265d891f9b,0xf991f2991f1c44f2,0x1231219212312d44,0x155d21312d901312,81205608393524303,0xf1365d29131a91f1,0x3232010129129d44,0x89202161626cb230,0x6291791212302160,0x4d791d0d12901379,0x4b201d0dd14f790e,0x1f13043d20892020,0xd129013631319b9,0x301d0df4d3051d1d,0xbb253d03029d900c,72392468076720160,0x2313273273232031,0x3763103723731637,0x3233923232303737,0xc91f320321020232,0x91f327212027275d,0x20801731212f44fd,0x30e80f010301217,0x301313f44f075d3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 53 [0xd30724116d30bed7,0x52419ae30752415c,0x306752410916d308,0x2432d3099724116d,0x8852432d130e985,0x32df930752432d13,0x3085246cd1307524,0x2d130675244932d1,0x9975241307cd7243,0x130a4d8852430a4d,0xd8524f930a4d7524,0xa4d6752449130a4,0x752130f7de972413,0xf7d675249130f7d,0x9741303bd9672413,0x30a8d641320d03bd,0x3b852413aae07541,0x3ac03b85241341d0,0xb852413ac3b75241,0xd10930852413dc03,0x852417d130752417,0xc133b724109303b6,0x75230d4133b75244,0xae13072413bae03b,0x85247cbb1308524c,0x12b3075ea241fa30,0x985241dae3075ea4,0x30e99a85247c1309,0x24130e9a9d85ea41,0xfae0752413eae075,0x2413069d1a852413,0xed3075ea41304a75,0x75241300be75241c,0x30a9d7524e2d0930,0x8527c10930752409,6503186255152]
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 514 [0x848104a927171709,0x351301012149054f,0x4f21212b0d217179,0x910103010130115,0x54f1a90f1063a10,0xf505490917171710,0x915793145101254,0x1290f10891201010,0xf125719010e91f19,0x9301010490301f91,0x354f0a1f0490307,0x1060103089193131,0x428104201354f010,0x8101201212785d8,0x1019315107191016,72486197783627795,0x3490949101314901,0x393013085d131931,0x4973554f02303910,0x2091290f09173739,0x1812254f521654f5,0x23a20109121a1f09,0x12a1f63009326cb3,0x68120754f5019616,0xd25a1d1010121190,0x49a1d12127854fa1,0x954fa1d3a1d1017,0xd8954f854f109a0f,0x1393130101013085,0x892121202042130,0xc1a54f2121421212,0xe9128c1b54ff9128,0x4f2e92e94a1fc54f,0x54f5132e92e921a5,0x985151203b54f13a,0x242120921212131e,0xa232ea20f932eada,0x21261264642eadae,0x5912101010102101,0x96a1f2595a1fd54f,0x9459693259259425,0x459259259e90f25,0x2025925902725948,0x14010597a1f30320,1102167994386]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 51 [0xd301a75241be1307,0x75241302be7524e2,0x1304be852413be30,0x247c1ced3085247c,0x6be85241305be75,0x2413ded075247c13,0x2d30852413eed075,0x142dded075241094,0x7524142deed07524,0x130e9852410942d0,0x5241b8d307524fed,0x13099852417be307,0x4130a8dd97524c8d,0xfd75241300fd9985,0x30e0d70d85241300,0x5241fa3070d85241,0x3085241341d070d8,0x1e8d3075241e8d09,0x52433d13070d8524,0xe30724108d320d07,0x52419be30752418b,0x3acd9724108d3067,0x241320d064d75241,0xd30fc75244c13d97,0x241320d0fc752461,0xe982461d1320d07,0x61d1308852461d13,0x752461d09307524,0xabe130752461df93,0xd972461d13067524,0x3d130d975241331d,0xd7524301cd5d7520,0xd01c7241320d0d5,0x54301cd99a724132,0x30cbe7524130bbe7,21057]
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 420 [0x2590204040404040,0xa093523179325359,0x8357936a1f12302e,0x3279325210343259,0x6496262647089325,0x9121621627616161,0x1015912591262125,0x6496767f54f61617,0x16064f1627616161,0x4959049590495917,0xa0f5ea545050515,0x257ea49164f5ea49,0x4f497158a1f1264f,0x9459425975975916,0x64f13364f5131575,0x1f32e9511a0f5034,0x12e912095730399a,0xf7e9364f51564f57,0x10664f51e97e90a0,0x1209120764f20952,0x64f51364f5105415,0x864f52158c5158c4,0xc24c5254c52a9520,0x7595595590324c54,0x97594921521964f2,0x528a092121215975,0x3212040232100912,0x1f09162617210130,0x1a64f017012192ba,0x3232020192e61f02,0x2191620312023132,0x202703106032023,0x4f0f61f01b64f272,0xf02b64f1a64f02c6,75546282651887729,0x4343070430307a32,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 49 [0x9301c75241301c88,0xc7524301c1a75240,0x4301c9a7524f9301,0x13d97241301c6752,0x1320d080d75230d4,0xe7241320d072d724,0x93072d7524130db,0x67524913072d7521,0xd0d99a72413072d,0xe7524130ebe74132,0x41300ce7524130fb,0xd975241301ce752,0xb4130d9e985412b3,0x3075241323dd975c,0x24130ebd75242ce1,0xd96854130d94a75,0x5241303ce7241093,0xd943d75241304ce7,0x54135ce0d9752413,0x99a6752413a5dd97,0x52413d971d74130d,0x7ce7241306ced97,0x8241301fd6752413,0x55d675244913055d,0x52474d1099724130,0x9306824bb109967,0x75248ce130724bb1,0x130ace75249ce130,0x30724b9d13067524,0x41302fd67524bce1,0xdce7524cce13072,0x474d130ece752413,2]
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 311 [0x3092090103101601,0x3010107303434920,0xf324930305a30601,0x1904013010132ca1,0x1301313640f02070,0x4023906901207a0,0x2391693120913204,0x1325323192127121,0x91693171ca232306,0xa1f32db121217123,72340181461565709,0x3023906904720404,0x39013105a0130130,73060800420385537,0x406a306a306afb1,0xac0090814f90913,0xa0201944f010145d,0x10d21210102a801a,0x2139169312131017,0x9119239169312010,0x45d1029810910101,0x906904010101fa10,0x1d64f2010101013,1080624132]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 53 [0xce13072474d13067,0xe7241303fd67524f,0x41de13075241300d,0xb085241fa37b0852,0x2b37b0854fd24137,0x5241350d09985241,0x50d0824137b09968,0x241350d07524137b,0xd07524137b5fd085,0x137b02de8524135f,0x7b0852417b087524,0x4137b02c85244913,0xc4d824137b06752,0x12b30c4d85241fa3,0x724130c4d9968524,0x30c4d675241303de,0x30752413d8d07241,0x24130e0d852416fd,0xde824130e0d675cb,0x15de3075241fa304,0x75241fa3007d8524,0x416de3075241fa08,0xa3075241307de752,0xcb241fa30852109f,0xa306752491fa3075,0x7524138cd07241f,0x13006d6752418de3,0x7524145d2b30824,0x2b309de8524145d3,0xd7524130ade75241,0x92b3082412b309c,0x752412b301a85241,0x2b300b7541f92b30,0x89982412b3067541,0x4108991a85241090,82]
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 772 [0x1f197171010ea1f0,0x21921432101010fa,0x25251e64f59b0121,0x9010121014510151,0x27120910702a920,0xa910209e90212712,0x59b21295d01ec12,0xc12159ce64f19b12,0x1012912900912129,0x212529c1012a9512,0xb074f9cf64f29c15,0xc99c152129b42429,0x274f1205052174f,0xa5212374fc99c105,0x202474f9c9b9c12d,0x2120925295d01ec1,0x1391693120092120,0xa90252052a901509,0x21b4d733f0a92a90,0x21374ff64f62aa20,0x1f10124b1f10155d,0x2515175251574f4b,0x1ec151360f09135,0x521a9101009195d,0x3f00b1ec95d10101,0x4f7b00b0291c4d83,0x910165d291474f07,0x10510129574f0b02,0x4301512125251212,72921818920460321,0x6932029101010ec,0x29b230130d1d0239,0x5b1f20219b28764f,0x21674f5b1f9b2a92,0x16b1f12100921201,0xa5d1216b1f192139,0xf09a5dda1212774f,0x1252412912a10674,0x151ba17b1f5991f5,0x1431017212121430,0x12400d821e64f505,0xfc53f455d1451515,0xb98c098cc44f1014,0x101218c094b5d101,0x2193916931210095,0x2140943916931401,0xc5d814740fb5d4a9,0x1b1dda40da141ba,0x518c1a74fda148c1,0x7b1f092091391092,0x114fe53f9965d101,0x12c5d1d5d2ad44f1,0x9b1f20121b74f212,0x12101c74f9b1f192,0xf09ab1f194194192,0x1f12021210160c74,0x21209212d74f01bb,0xf20121e74f21144f,0x1f74fbb1f192bb1,0x3101010092102e91,0x1195119012121010,0xe91010d74f096919,0x184121312e91e91,0x4040ba1812194d9,0x1712010894ba19e9,0xf098e981084f2814,0x1e91010f74f09cb1,0x5d1a20f1271e91e9,0xe9212121184f210b,90089703138722177,257]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 52 [0x930998241089967,0x241093099685cb24,0x3099824130991a68,0x2bde41307524d3d1,0x36d07524130cde75,0x752413dde0752413,0x1344d08524144d08,0x241344d09a85cb24,0xede7241344d0675,0x7241307fd6752413,0xfd13067524fde130,0xee7524146d307248,0x24141d0875241300,0x9a85cb241341d085,0x341d0675241341d0,0xd075241327d07241,0x24130eb675241337,0x30bcd75241acd307,0x67241b1d30675241,0x44c130e9824108e9,0x9852413099de9852,0x1d0e9852413c7d0e,0x2153d30e97524133,0x2ee75241301ee75,0x5db24ba130852413,0x4a75db4109304a8,0x52419fd3075db413,0xafd752410930afd8,0x5243ee1307524130,0xe130752f1d1301a7,0x75241305ee75244e,0xee4130752416ee30,0x524f1d19fd308527,0x309ee85241308ee7,86307281]
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 614 [0x16574f1e93c0f09,0x2172162713132101,0x912ad91291db1f81,0x101018fa129c5d1d,0x7109909909902a10,0x3a74f131b1d5134,0x1210309313e95145,0xb9242e9119ba19e9,0x1384f84284f81204,0x9169312100921232,0xb93b92a9b9a90913,0xb1f134eb1f10284f,0x323431484feb1f3e,0x212312a93232584f,0x91111f14684f002f,0xb1f12109121fb1f0,0xf2a32a292a1111ff,0x31484f2a312a0384,0x2a0303906930101,0x39069010102a313,0xb9784f202a02a02a,0xc1fb920c1f20212,0x693121010121884f,0x92a9192109212391,0x14c21b92b9784f2a,0x4c1b90b90b911c1f,0x1042984f1c1fb981,0x2f24cda4a9da24c8,0x121a1f8184774f00,0x884f2a81a1f12109,0x12a14c2912a292a0,0x14c1984f2a12a02a,0x322c1f231eb21eb2,0x14812042a84f2c1f,0x4f093c1f09b84f84,0x1d11d3b84f1013a8,0x324c1f231b921216,0x12812042c84f4c1f,0x4f095c1f09d84f84,0xf190199a73f310c8,0x4f484f1ea3c0fd84,0x942142105d44d398,0xf932323232095150,0x1213234343234236,74864782793117714,0x4907209109510171,0xf306a0f307e84f3,0xf84f02032023206a,0x1011945941210132,0x5945920910921092,0x8412594596932592,0x5916b0205945902,0x90106b3010303259,0x2010103901040405,0x4049194f094f0390,0x135975970e0f7040,0x93130133937294f2,0x5952513413394357,4112]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 56 [0x47d088241da3ac07,0x5241308aee852413,0x81a95241354d088,0x241347d0752413ac,0xd0752413ac54d085,0x413ac01a85241354,0xc0852413ac09a852,0x413ac0675244913a,0x3088241da3023d72,0x4130cee88524bee1,0xd89524130dee8852,0x23d675241093023,0x82482d1da3072413,0xfee88524130eee8,0x482d109308952413,0x30752457d1308852,0x457d130752482df9,0x675244982d130852,0x1da3dc072482d130,0xfe8524167d308824,0x13077d8852413080,0xe07524167d307524,0x2413077d7524131f,0xc09a8524f93dc075,0x5243dc09a752413d,0xdc0675244913dc08,0x7241da34b072413,0x41303fe752412fe3,0xb0675249134b0752,0x24109da308824134,0x93089241da3081a8,0xd109308524b0d10,0xe8524b0d1307524b,0xa13088524109304f,0x8524130862d8524b,0x81a852410908e0d,0x1d41093088521093,0x541093084a855]
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 869 [0x94f60394f67906a9,0x6846206210129614,0x609212394612394f,0x9202106126064264,0x1020dc260896dc6f,0x19cb61651613eb62,0x161920261261494f,0x8901214201612616,0x2693212747204010,0x6cb62312594f8439,0xc1f32eb2eb626f92,0x694fcb1312050527,0xb3cb1352127c1f39,0xf92a9042020794fc,0x4f602010f9042020,72216001404141961,0x3f931931f9318c1f,0x60594f63061636cb,0x6a979012961794f,0x8963560260790679,0x201994f00a61060,0x3631640412608402,99925912278414593,0x20a94f2103216121,0x30639010160b94f1,0x1c94f0a96a90306,0x2393061036306026,0x6f90202630306090,0xb2020125b608965b,0x1012160820216105,0x1f61616a0d601016,0x160202061c94f69c,0x9d0f706019601916,0xf9c1f1019c1f1017,0x891940101610d94,0x61d94f0139601009,0xf61616291060e94f,0x6465262062699f94,0xa2062e94f6ac1f,0x230612606210a4f2,0xd646216416303630,0x616461420f94f6e5,81375195514148418,0xa4fac1f4052ac1f2,0xd161420568aa6422,0x4fe5d4e5d16124e5,0x126816e92016723a,0x3515619216181010,0x602a4f6096814196,0x6993a4f616162910,0x1616124fe83f7961,0x5119219219219219,0x193f3616096e40f6,0xa4f180291616224f,0xa4f79fa180168164,0x590191fa1fa0e4d5,0x1089010601010601,0x1612164a4f821010,0x414597a4f6a4f262,0x62592f68a4f84816,0xd639184f6a0d260,0xd126a0d641a0d6a,0x1219416b2d90184a,0xa6262121207b94f2,0x4a2c1d5a4fdc1f24,0xc924a02024a21262,0x209a4fdc1f1014a,0x232032302306212,0xa4f210b5d1b92591,0x101218aa4f121216,0x5984162020202080,0x921481459aa4f462,0x1941416b21841213,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 57 [0x9308685413084a7,0x88524130aad7241,0x130d9d8852413c9d,0x85241b4d081a8524,0x4c130882413081a6,0x88524130843d8524,0x30a5d885241331d0,0x85230d4130885241,0x413088524130871d,0x75241308fb85281d,0x109307524109a6d0,0x2410930e1d855fe4,0x52d75410930e1d75,0x13052d4a8524ba13,0x8241093052d68524,0x304a8551d24ba130,0x414d109308524ba1,0x30824ba109306852,0x14d1307524ba14d1,0x7524ba1306fe8524,0x138a62d724ba1306,0x85241304a62d8524,0xe1307241093062d6,0x82413062d675247f,0x308a85241093d0d0,0x41308a4a8551d241,0x30824109308a6852,0x93068551d2433d1,0x524130ecd72433d1,0x13075cb2433d1308,0x2433d130675248fe,0xe0d85241096fd308,0x30e0d68551d24130,0x2109304a1a824109,0x92d72109301a675,0x51d413c307521093,0xc30685413c304a75,0x52487d1307241093,0x3092d75243c30fb7,336188]
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 789 [0xb1926b1db121216b,0x68a4f10291981916,0x1d9a4f3fa1801681,0x426015901fa1fa05,0x8940206464692f6,0x1016060404106212,0x1010404b46010340,0xc1f1010101010b90,72340194312914447,0x9010108916010101,0x1201031030621021,0x9219062101089102,0x930601031010120,0x62121230d1f01030,0x6010232093127931,0x101d1f0107931030,0xd1f1909ae1f10340,0x4234793431312632,0x5945942ba4f84810,0x8419012d9084102,0x802da4f84102ca4f,0xa4f832e2d4ea4f24,0xb2103421b4f0b4ff,0x5900901059cf2f46,0xba4f80d92b4f0832,0xf059f2d38b06c0fa,0x3203990fa4f29ca4,0x24b4f0203b4f327,0x275b4f203d1f3207,0xc1d6b4fdb5375920,0x264d361f212361f2,0x27b4fdb5db159021,0x9018154b4f192071,0xf31dfa4f298c1d1d,0xf029029544f1a243,0x90d1a2901a31a7b4,0xd05db52505125101,0xd1f0301522e3f5c1,0x930092102128b4f5,0x2032531521391691,0x30e33f329dbc1d0,0x2901a031d6c29d4d,0xf0291a1296291296,0x93e3f1a01a31a9a4,0x4f23129018b4f1a6,0x102320209b4f84ea,0x906d1f3203202020,0x9b4f2930303031a2,73060800453093635,0xd901841023030306,0xb4f0204218419204,0xb4f842084ab4f321,0xb4f85281204241db,0x1d291010329841dc,0x4203cb4f0809b4f3,0x1f81818121210141,0x991996991fa2918d,0x142db4f842812041,0x931420921098a212,0xdb4f1029fa093916,0x1841012101fa1fa,0x10121218419214d9,0x8412aa4f1286ba5d,0xc5d12a2919d1fa5d,0x80201081991fa129,0x50f0d9080d908020,0x32eb4f5945920202,0xd19db12171043d1f,0xb2015901032919f5,0xd1f3bd1f201bb21b,0x92071272fb4fb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 52 [0xc30672413c309fe7,0x5241093065d82413,0x9307524109065d7,0x41304abfd752b2d1,0x852410930f8d4a95,0x304a8524109afe30,0x9304a6824175d09,0x75241373d04a8241,0xf8d4a85241373d0,0x24175d304a752413,0x4a0b7541f9304a7,0x68241304a675413,0x930f0d8241f9093,0x85241090f0d75241,0x9a6852410994d30,0x2413c9d067241093,0xd9d67524130bfe7,0x5241cfd301a82413,0xdd7241b4d301a68,0x5241cfd307524130,0x63d67241b4d3067,0xe7524cfe13072413,0xd130672418d130df,0x75241f9b6d072418,0x13b5d7521f930c6d,0x24130b5dec75244c,0x1f9308244c130ec7,0x44cf2d1308524f2d,0x1308524f2d130752,0x244c13067524494c,0xc43d752413fc43d7,0x2413043d6724130e,0x130ec724130fcec7,0x7524130efe72428d,0x8d13067524ffe130,578]
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 593 [0xb4f09f5d19209698,0x628416212131010f,0x1021015945941621,0xf203120162167a4f,0x3010303ab4f203b4,0x9350f25908d0f590,0x842eb4f0c4f59485,0x2592103123259812,0x216b12cd1f205b4f,0x80102912181846b1,0x290bb4f6b4f79180,0x198101f5d5910191,0x4f31803102908598,97126538889875323,0x1c4f0906d3120181,0xf212106df909212,0xc4f06d3206d201ad,0x2306b10103101022,0x101c4f1cd1f31009,0x1f5d0959101591db,0x3c4f8db121417159,0x9ed1f19259812842,0x910159102c4f1db0,0x101010bc0f195915,0x6284162170801099,0xf171015945941621,0x59017031762164c4,0x2121273d21759017,0x310801871818473d,0x8b060108b010101,0x193039069301099,0xb1d099300c30601,0x2a01089401019404,0x102c921210991010,0xffd1f09b2a920092,79095577012147652,0x5d09193916931b1d,0xd2a1d5d105c4f10d,0x20101010fc0f01d5,72306021724754107,0x216c4f0a31f0121,0x3d8c4f7c4f0b31f,0x1e1f6c4f10871f02,0x4f2027a7c4f1d910,0x8916d0101302019c,0x4042050891209c4f,0xd1212121202bb1bb,0xf16d1010bb230216,0xbc4f16d30139ac4,0x1060308919315301,0x920198c4f01bc4f0,0x341f030306017907,0x1412020404104040,1052696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 51 [0x30fb72413006dec7,0x72413c30ec7524f9,0xf0724130ec92d,0x524913092d752413,0x309a672413092d67,0x741f930ec9a741f9,0x3097d6541f93097d,0x75281d4f9307541,0x3dfd0724100f1f93,0xd752413efd075241,0xd0f0d75241dfd0f0,0x2200f413075241ef,0x7524d3d130300f85,0x500f7524130400f,0x52413600f0752413,0x31d0852700f41307,0x41331d0675244913,0xa5d6752412dd062,0x24e9d194d3072413,0xf3075241303dd7,0x724194d306752418,0xf130724e9d153d30,0x153d3098d8524900,0x675249153d307524,0xd41309a824153d30,0x75241309afb85230,0xa00f9a7524309afb,0x524491e6d0724130,0xd30752449a2d1308,0x4913035d852449a2,0xd7524493035d7524,0xf5d8b75230d413f5,0x230d4130eb824130,0x85230d413063d85,0xb00f8524491a7d3,86264083]
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 433 [0xf81374212093e1f8,0x97204040192094e1,0x101019010250f141,0x1f40203901039010,0xdc4f402cc4f0395e,0x1939101039739470,0x16263261ec4f2720,0x67a96161616a9656,0x616761fc4f6716a9,0x492361616163ba61,0x3030201353136537,87577304051639328,0xf010308913119301,0x970175d010601f44,0xd4f100d4f6e1f37a,0x73030105a30aa600,0x1d4f21217109709,0x4f7e1f12a927e1f1,0x121f90951521012d,0x10091da095131010,0x71e9613e0f102d4f,0x197ca21925901971,72428769760319857,79218720240627977,0xa1f32101591075d1,0x9030327933d4f206,0x913131793410325,0x1931301019391039,0x19319314d4f3b81f,0xd4f3c81f19313089,0x9313081931519315,0xd4f6d4f3d81f3131,0xe1f4d4f10691f317,0x1f53136d4f5d4f08,0x38d4f5135179319e,0x7931530303430179,0x30f9109d4f383535,0x308935353205315]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 40 [0x7d307230d41308b7,0x8230d4130675241a,0xf30852449c00f130,0x80d71d7524491d00,0x24130eb71d852413,0x1d752413c3071d85,0x13071d67241308b7,0x3082413080d8b724,0x30e00f8524491b7d,0x12d41308b7524491,0xd307524130f00f72,0x212d4130675241b7,0x1308524491327d08,0x1337d0852449010f,0x281d4130eb852449,0xb8b7524130ebfb85,0x44987d130824130e,0x75281d413c30852,0x3c308b75281d43c3,0x67281d41308b7241,0x3063dfb8281d4130,0x75243063dfb75241,0x3110f07241308bfb,0xf0824130fb675241,0x63d8b75244913210,0x524130310f724130,0x10f07524130410f7,0x24610f1307524135,5]
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 629) (nx := stop_x_7) (decH stop_P_8 336 [0x2309d4f313631053,0x3439269321274724,0x31363293ad4f8792,0x31535350530ad4f,0x9530303430893593,0x3535121317d4f308,0x601035138d4f5179,0x3e81f30306013030,0x4f38135313151301,0x4f130891310131bd,0x38134a92323230bd,0xe0f10cd4f13cd4f8,0x531934e0f513151b,0x401010dd4f32c1f3,0x1419405150908919,0x131793453ed4f198,0xe1f097935313ae1f,0x5ed4f1013dd4f09b,0x3bd1f19313513151,0x3197930e4f54fd4f,0x4f090e1f191e4f31,0x30310630131510fd,0x1010e4f530310630,0x313131e4f1317935,0x1631323732399316,0x8913119301013993,0x372101010ed1f090,0x4642626cb2120437,47910]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1210 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[503,574,517,563,618,492,426,237,528,247,498,324,532,292,10,601],[341,320,73,343,17,595,78,70,82,254,376,143,115,1,501,244],[95,316,81,242,330,69,42,390,47,236,71,21,329,26,49,34],[261,432,239,83,312,171,48,194,604,186,33,45,75,349,607,30],[246,293,18,311,72,199,273,41,51,65,255,516,89,504,98,104],[112,474,91,101,1136,179,196,206,2,37,131,494,110,406,478,597],[223,622,40,245,274,57,771,772,813,814,64,873,249,946,948,949],[952,953,92,527,1009,253,543,248,383,394,1224,1225,145,151,1338,168],[1459,178,442,453,275,190,1628,1680,1747,222,488,29,647,243,687,699],[712,713,724,725,745,751,757,760,3,818,819,323,854,855,241,918],[984,1005,134,1060,1068,1085,1086,103,1091,108,1104,1135,1140,1141,1142,1148],[1149,1152,1167,119,398,1229,126,1240,506,1281,1283,1285,140,144,259,150],[429,1391,165,8,1466,1472,1496,1497,444,1510,1548,451,331,257,189,191],[197,1683,1686,1687,1689,480,1718,208,211,212,229,235]]
def stop_d_9_0 : List (List Nat) := decS stop_W 33 [0x93019852415909c7,0x5242915930852415,0x3039852415930798,0x2415930a98524159,0x3b8524159306985,0xa241593085241593,0x985241593070d85e,0xbb1590752415930d,0xa308524159087524,0x52415a3075241595,0x30c0d85247dd1307,0x524130c0d7524159,0x9ca30852413095d7,0xd75241ca30752415,0x1596b30852413084,0x5dd852416b307524,0x413064d752415930,0x1a85241095930852,0x1f95930852415930,0xb85cb24159308524,0x59309a8524159300,0x524491593085241]
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 1008 [0x10f40707d62f5009,0x4a23aa30937381d0,0x72f23072fb9f62f5,0x5303539cb93410f1,0x10f31372f35272f3,0x32b3472f410f4154,0x32b0672f572f3537,0xf31872f35772f37,0x234a2a72f972f371,0x710f515c710f3b93,0xf303500a3030b72f,0xd72f35c72f353910,0x72f910f415910f31,0xf03030534b04b03e,0x2ff72f3530303c10,0x31282f35182f3008,0x82fc10f515c3c10f,0x4d20b950595a7203,0xd482f505909cb902,0x82f250582f5a5024,0x2f24d4024d34d216,0xf5353534a6c5388,0x5982f35353535302,0x3020f34b82f3a82f,0x1c2020c82f020f4,0xa3906a09c392f0d2,0x3b9482f320392026,0x934d82f3736bb934,0x2fb93b9736be82fb,0x6a00930720b92f8,0x50b950b950190b95,0xd230b620b72b90b9,0x2f23233939c392f0,0x77b7070702339609,0x292f420f2192f050,0xf097097570726707,0xff72fc72f572f272,0xf744d2b9982f2582,0x592f44d26492f392,0xf44d244d2b9692f2,0xf323073737073792,0x92f73701d23b9892,0xf301db92fa92f389,0xad92f01d232c92,0x30303082f672f00a,0xa7be92f0a01d30,0x701ff92f37392f0a,0x6362a2f1a2f0a2f8,0x5a2f801d4a2f3a2f,0x98a2f0307a2f6a2f,0xa2f01daa2f89a2f4,0x295da2fca2f070b,0xd620f2620f06ea2f,0x1d30303200a37054,0x720f0b2f70737039,0xd2030391d311b2f3,0x3b2f050aa02b2f91,0xb2f0aa091d4b2f06,0x1d720f17b2f6b2f5,0xf7570a78b738b2f9,0x203270fab2f769b2,0x30874b7270f20323,0x4a25a64d270f2492,0x4a5a24aec2325c59,0xb2f992f7ec202352,0x5595a2ec23ec2720,0xf5a82f4a182f772f,0x92f5a55a4aec2d82,0x2db2f02f92fcb2f4,0x2f2626fb2f27eb2f,0xf2c2f21c2f4aec0c,0xc2fec4c2f4aec3c2,0xf7674a6c2f707595,0xc711d2535311d7c2,0x1d4a11d274d34a76,0x93236a02326a84d1,0xd2320262726a76a3,0x1b2fa92f29c392a1,0xf092b96a39239727,0xf282fd72f872f372,0xf2e82fb9b82f2682,0xc2f1a2f26aa1d092,0xb2f2cc2fbc2f020a,0xc2fa1d7dc2f2525f,0x1d2b90d2f2fc2f6e,0x92721c1d2fa1dc9a,0x2119213920236a20,0x9721b92f721c39b9,0x52d2f7076b733923,0x34d367b1d6a3d2f7,0x94d237b1d2b93232,0x73a4db1dc9b1d2b9,0xf37f92f592f353da,0xf4a5b2f5a2f376d2,0x3c20f369fc2f31c2,0xf4a34ac20f23b930,0x2009307207d2fc20,0x20b9039d2f8d2f07,0x692f2c4a080e20f,0x10d2f24a6a2fc92f,0x20f4a120e20f94d2,0x71a2f239a73ad2fe,0x26b2f7a2f37bd2f2,0x3939c392f0d2339,0x1970fab9fa42019,0xcd2fb974d242c2f2,0xfb90b90b9702dd2f,0x972b909373b92ed2,0x3430e2fb92fd2f3b,0xf0b93b9343c2f3b9,0xf207202022e2f1e2,0xba09c392f0d203e2,0x9243903928a2f020,0x25b725b3925325c5,0x2f27fb2f7b2f9a2f,0x2320394a4c2f274e,0x3929c392f0d239]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 40 [0x93067524159302c8,0x7524130bdd72415,0x4130cdd752409d13,0xddd7524119d30752,0x5241edd307524130,0x1309c8524130fdd7,0x185d309c85710f24,0x9c8524185d307524,0x130d99c85ea24130,0xc8524109309c8524,0x309c0b85241f9309,0x8524491309c85241,0x309c675241309c2c,0x1985241319797241,0x410a019752410a30,0x10a0652410a30752,0x39752410190c7524,0x2413052d75243019,0x19897529b1301975,0x9652413089752130,0x524130b5d7521308,0x3019756a24130198,0xb9856a4130656a41,0x13019b9752413019,0x30b96524130b9754,1345]
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 937 [0xf2b972b909272325,0x15c1921b920235e2,0x2b92b921aa2f2fc2,0x2f472f81d09f0d9c,0xf2882f382fe72fb7,0xf292f81d092b9c82,0xa2fd92f792f09ee0,0x64d8b2f2b2f54d2b,0x1d2f84d2ee0f5c2f,0xb9ad2f7d2fa4d2b9,0xf066e2f529507b02,0x7060430f8e2f7e2,0xae2f02b0b4d430f4,0xce2f530f06be2f05,0x65070de2f530f51,0x630f4070630fee2f,0xf2f050f2f04b0c4d,0xf512f2f0730f061,0xf2f0650ea03f2f73,0xd830f407060830f4,0x6f2f500f2f56c5d4,0x4d11f24205d11f56,0x1f0b50707f2fd11f,0x3e4df11f407060f1,0x1516d62f24310b15,0xf0b1c1d1e11f4310,0x10b1015161061d62,0x156f2f9f2f401f2f,0x236bf2fe11f0af2f,0x43cf2fe11f410101,0xf4d43436b434310b,0xdf2f3031393c1d1,0x313a30f30350f2f3,0xf2fa30f415a30f21,0x121f2f10ff2f103e,0x3f101c1d1f4d123,0x2fce2f2434343060,0x426f2f45103f252f,0x3f154c1d4f4d4242,0xc1d4124124125620,0xde2fb4d181d09f4d,0x291292d4d3f2fc4d,0xcf2f1616e4d7f2f2,0x412ef2f094181d09,0x41549d1d13505060,0xf503f80a0e1db30f,0x903f2803f703f603,0x3f491830a03f497b,0x3f498c03f4918b0,0x3ff03fe03f500a0d,0x7b313f213f113f01,0x9513f1850413f7b0,0xa00a70613f7b4154,0x50a700a07b203500,0x713f70a7b70a70a7,0x4923087b76813f75,0x13f500a70913f7b2,0x13f70e92f7bb13fa,0x13f7be13fd13f75c,0x23f7b123f023f05f,0xa3423f7b323f52,0x3f623f523f500a7b,0xfa23f923f823f72,0xf4150b23fc30f0c3,0xd13505060c23fc30,0x3f7002dd30fac4f1,0x33f0609b50090f2,0x5d135060e30f133f,0x3f015de30f40490,0x9b50523f59e03f5,0x733f633f533f433f,0x9833f1850290f30f,0x5295933ff30f4154,0x623f21df03f603f,0xd33fc33fb33fa33f,0xf33f130e33f9b09b,0xb575095043f9b149,0x21d859b56143f50b,0x3f59b343f48243f5,0x43f543f59b048044,0x843f521d5743f9b6,0x9bb43fa43f50943f,0x43fc43f021df62f0,0x3f21de43f021d9bd,0x53f0153f9b053ff4,0x90453f70353f9b2,0x6025d8a553f52950,0x3f135d25d404920,0x33f51723f19013f7,0x6112d8a45d1a33f4,0x41953f43853f1841,0xf07c112da53f112d,0x50823f55d113f803,0x12d8a45db33f533f,0xd41549b53f185060,0x5055d072f0c53f12,0x53f555dd53f055d6,0x3f13161605f53f6e,0xc1213f217c18a4c0,0x1c33f633f51923f8,0x3f484063f18a045d,0x6045d263f18a4116,0xf0463f8a4363f131,0xf50a23f8c313f903,0x563f8a08ad33f733,0x920616108a549850,0xd101a109172710,0x3f8a0663f15143f2,0x10863f1518c21676,0x8ca63f18c218c22d,0xd63f12c63fb63f39,0xf25f63f210e63f10,0xf0273f173f8a5073,0x473f373f8c22d863,0x3f5773f673f0573f,0x8c172f0973f8a87,0x73f58ca73f08c8a5,9484838893739]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 32 [0x93019724130198c7,0x9752429131975242,0x4131969752413a91,0xd985ea2413019852,0x1301999852413019,0x9852413019e98524,0x13019885db241301,0x9752410930198524,0x430191a752409301,0xb85241f93019852,0x4913019852413019,0x67524130192c8524,0x2429307972413019,0x3069852429133975,0xea24291308524291,0x99852429130d985,0x429130ab85242913,0x30e98524130ab752,0xdb24291308524291,0x930852429130885,0x24291f9308524291,5]
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 988 [0x13fa03f0d73f7c8a,0x3f52950b23fd21f4,0xf185563f063f06e3,0x13535f73f0515e73,0xf41183f5014083f,0x83f18383f0283f24,0x783f683f583f0494,0x90983f240f51883f,0xf5014a83f1850502,0x505c83f340f41b83,0x440fd83f4852953b,0xf4440f043e83f505,0x416ba13f3f83f440,0x93f863f16c43f4ca,0x193f4134361f90f0,0x210bb13f37c18a43,0x61cb22d16d43f4e9,0x80293f30730a1341,0x1b2309373393f491,0x73f23d53f89e43f8,0x8493f30bc4938b3a,0x5d85785985593f49,0x52980a725a40f816,0xb73f25e53f99243f,0xf793f8485295a40f,0x3c210a721893fa40,99372091147502580,0x10a4161c40f993f1,0xb93f0240a93f140a,0x3f1f1fd93fc93f19,0xf1f31313101917c0,0x40ff93fe93f865d1,0xf0aaad1d17c0a3fd,0x5d44bf1d10a7b03,0x3ff33f421d92833f,0x1616853f12053f34,0x73fd40fb63f2163f,0x3f083f10a272f36e,0x83f4a83ff1dd1d48,0x810a1793f493f0ad,0x3fd40f412a3f1a3f,0xb302930daf13f33a,0xf53f69443f52953b,0x293f40fc73fc63f3,0x918305583f04a3f3,0xf49449043055a3f4,0x8b83f7a3f52956a3,0x498a3f430491a3f4,0x52950509a3ff40f4,0x50fac42a3f18e83f,0x10609a023f3aa3f0,0x63f16153f8f9211a,0x8a1830ba3f1611ad,0x3f106100d10187c1,0xab41db123f3180ca,0x1450fe63f16253f4,0x45b594223f241316,0x29143f45da3f453a,0x464ebf63f46543f4,0x48a414365d48883f,0xfa3f156ea3f1547c,0x921fc191323f2418,0x230f073f16643f42,0x1b3f0b3f7c484161,0xd03f09110de1d18a,0xb4d1423f913f613f,0x20d02d109c23f32d,0x3f429129933f15d4,0x53f35d353f743f04,0x73f173f263f1616a,0x83f283f132d472f2,0xf83f4c83f02de1d9,0x893f432d593f132d,0x9a3f6a3f3a3f432d,0x442d1350604aa3f1,0x52d650f413b3f501,0xf6b3f04962d18060,0x382d750f8172d7b3,0x5850f513579bb350,0x4bb3f3ab3f5353b3,0x31cb3f850f4850f3,0xca4fb3feb3f0db3f,0x3f106030d160c3f1,0x6101a2c3f103151c,0xf3c3f3140d17a153,0xaa3165c3f1e924c3,0x50f7c3f316c3f353,0xac3f9c3f308c3f3a,0x1a9a50f3893231b2,0xc3f3093bc3fa50f8,0xf30390d31dc3f35c,0x1d3f20d3ffc3fec3,0x22f1a990d2d3f323,0x7078b303d3f90d0,0x5d3f764d3f757093,0x90d20323202b790d,0xd290d230202372b7,0x1a91a935356d3f90,0x90230837cc3f2a93,0x91875da937d3f59a,0x98585392d9d3f81a,0x3f2b792b92d3a93a,0x992da2d3a2da95ad,0x99932a9cd3fbd3f7,0xd3f92d7992d2399a,0xfd3fed3f12b12b1d,0x3f1016100e3f13c2,0xc3f3f1f31313151e,0xf192e3f02101917d,0x1f75d3f1f4e3f3e3,0xfd50f36e3f5e3fa5,0x3f12b572f340d7e3,0x2d4b62d42d483f08,0xec3f8c3f2b131316,0x42daa12b1ad3f2b7,0xae3f9e3f8e3f1313,0xd1d9ce3fa51fbe3f,0xe3fd50f216161285,0xf3fe3fd50fa51f1e,0xe50f0f3f31315583,0x692f3f3b2d793795,0x33f3fe50f79e50f3,0x3f140d17a1314f3f,135600750431]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 37 [0x71308524291300b8,0x752297130752429,0x2d75271306524713,0x4130c5d752291300,0x30752429cc130852,0x42913011d8524cc1,0x1308524130d5d752,0x4291302c85244929,0x3079824291306752,0x241e5d3075241e5d,0xd130752413049d75,0x85241305ed752415,0x7985810f2413079,0x4d7d1307524d7d13,0x9797524303979752,0xea24130798524133,0x9798524130d97985,0x4130e97985241309,0x7985db2413079852,0x4109307985241308,0xa797524093079752,0x241f930798524301,0x798524130790b85,0x4130792c85244913,82]
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 1027 [0x3f1438f3f157f3f3,0x36b3f01ab4af3f9f,0x4ccc3fa9cf3fbf3f,0x3f13bd3f793fc3f0,0x1df3fa9150507a8e,0x4f0797aff3fef3f,0x791204f797a104f0,0x404f37b3f0304f7a,0xe3f130d3f04c504f,0xf1604f793b3f07a9,0x7a904f804f07a704,0x683f54c972f0a04f,0xbbb04f796b3f050,0xa3c3feb3f0ab3f79,0xc7c04f4c9c3f04c7,0x4ccd3f794c7d04f4,0xd790797aae3fed3f,0x4f07a9f3f5f3f0b2,0xf114f6014ff04fe0,0xf414f797a314f214,0x4ca72f0614f7a514,0xb3f3b3f783f183f0,0xc3ffb3f814f714f7,0x914f4cac3f04c7a4,0x2d7abe3ffd3fa14f,0xf7aaf3f6f3f0790b,0xfe14fd14fc14fb14,0x3f0590797a079f14,0x24f01fbce3f131d,0x9070224f060f124f,0x9095d324f0607a00,0xd95d7901fb85d137,0x321160fdc3f131a5,0xd15df3f161a9022f,0x2804f004f140d150,0xd10160f21010024f,0xc3f1bb3f211a1030,0x1710921160f5c3f0,0x2f3f061063927209,0xf1525f04f2101012,0xdc96624f50d0524,0x150d13824f1724f5,0x9432d3f119924f15,0x1124f4904f104f1a,0xa24f029500907010,0x92060e61f50db24f,0xc15c1b5de61fc903,0x172d3a72d1883f45,0x12159a91a9434134,0xa93d24f43a92a959,0x4ee3f1360fa9475d,0x1e24f4340413a9ac,0x41f04f2df3fa91a9,0xf79021034ff24f40,0x460f21421414f204,0x17940d134f460f51,0x13334f1234f460f5,0x119179434f101016,0xd1791514f791792,0x283f1c2db72f17a4,0x82d20d82d52d983f,0xc3f1c2d1cb3fd2d1,0x3f3d3f0954d1c2db,0x1c2ddd3fd2dc2d6d,0xd13f3f52d10dfe3f,0xf614fa04f304f1d2,0xa5d129224fd2df14,0xd234fb5d1616724f,0x53a0d303500930d2,0xa0d31634f35534f3,0xaa7aa734fa0d415,0xa5aa7a0d20350093,0x934f75834f70097a,0x2a0d2302023a0d76,0x90b34f70a34fa0d,0x5060660fc34f0650,0x660f4014c5d1912f,0x43575093f34f5d5d,0x430505293e5d044f,0xd4e5d56144f5e5d0,0x60d5009070244fe5,0x960f40392060960f,0x563413160d153f5d,0x3110d160d413101,0x9171093101561061,0x1012306106392720,0xd0444f15144f210,0xf0644f60d46544f6,0xfac4744f13505f73,0xf34f383f0844fa60,0xf51a44f049944f18,0x193f10153b44fa60,0xd4310153093f413,0x303032b314110d17,0x1c44f343b60f3030,0x90e44f3b60fd44f3,0x25595f44fb60f81a,0x506d25995795aa57,0xf8416da931a91a93,0x54faa5348506d154,0x4f06d406da2d4352,0x54f10161041aa135,0x240554f14aa1aa4,0xd17230191654f193,0x2d1aa7534faa0ad1,0x2044f4212c5d42b4,0x313131d60f216161,0x854f754f416d4f1f,0x72f310d954fd60f3,0x4f744f42dd1d1aac,0xaa1254fe44faa494,0x60f4b54f14a54f31,0xd3035050793c54fd,0x514d54f31313531,0x95e54f31d431d043,0x43031da54f435357,0x64f31d431df54f,0xb54f1f60f5050529,0x17f3f3164f70dac4,0x1310d170d1431313,0x4594241343434f3f,0x4f144f45264f4579,0x414316d43a91a9a4,0x56364f15410d470d,0x41411912413464f1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 36 [0x16ed307241307967,0x85241303995d8524,0x1308a7524130398a,0xfc85241359d07524,0x24130fc752413039,0x752413039910f85,0x413a9397524137ed,0x3975241306939852,0xa241303985241369,0x998524130d93985e,0x13039e9852413039,0x885db24130398524,0x1093039852413039,0xb85241f930398524,0x9130398524130390,0x7524130392c85244,0x17a30a9824130396,0x30752417a0a97524,0xd752417a0652417a,0x34d130752410a913,0x697524130e7d7524,0x24130f5d752130a9,0x2d8524d24130a985,22080064146]
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 1032 [0xf0917ce1d170d10d,0xd1e2dc4d1a34f734,0xf429129d5d440d52,0x2f644f1616f5d244,0x844f52de1d1e2de7,0xe2df44f1e2d4b44f,0x54fc54f4e2d354f4,0x4b0704164f1064fe,0x70f06664f05564f0,0xf3093764f170f201,0x3964f4918082f864,0x498a64f304903080,0xf49185c64f35b64f,0x3049030303a53d64,0x937926d3e64f498,0x74fb0d3050937373,0x53bb374f274f6361,0xd36d8bb30303a053,0xb3a49030303a4946,0xf060bb00907056db,0x1fb874f18470f774,0x4f361974f470f3a0,0x8320d13b18b74fa7,0x109230d66d131010,0xd200d76d1091727,0xf74f1a0e74f1525b,0xc910108398132136,0x84f184f31a186d1a,0x500907013108182,0x392060570f1a384f,0x3b050484f570fc90,0x70f3a01fb584f180,0x3b04305303a684f6,0xb30350533b513503,0x3a5303a784f3b433,0x5353050533b03030,0x3a3b984f884f83b,0x43a84f3b3a3b0303,0x3131310601a10101,0x601a15b84f10284f,0x5b74f30310101430,0x304b1313120d13b1,0xc84f49180864f309,0xd84f304903080303,0x80808732e84f4980,0x983a6d8196d83559,0x93a9858a6d289987,0x94fa6d094f8a6d3a,0x10294f1236d14b11,0x4f14b14b884f1016,0x3021019173231539,0x2f313131494f319,0x70f694f594f896d3,0x4b2b62d120d794f8,0xd30af1d11917a64f,0x61612874f1232146,0x1d14bf72f3870f21,0x584f944f744f62df,0x4fd84f4b1984f313,0x70f8894f1814b109,0x30303a53a3994f8,0x94f491830c64f349,0x80601a3b94f498a,0xd13b1830a74f101,0x8180184f11a10612,0x59a97972d1831010,0xb0d23a945912a921,0x13a021c94f434041,0xd14815c1550f2142,0x813a34134a44f572,0x94f1896da93d94f4,0xe94f4340413a9148,0x20df94f550f51a91,99372002624622906,0x13a182a4f1a4f101,0x13a1813a13a12119,0x1f2d40d82d13b20d,0x2d10964db64f764f,0x4f103d56de64f7c0,0x82f484f161686d97,0xf844f82d02d1f2d3,0x4f784f03d684fb44,0x3df2de84f1f2d1a8,0x94f994f1f2d194f0,0x5a003d0a4f103db,0x4a4fea0ea23a4f5,0x50ea5a4f5a15a505,0xa40ea7a4f216a4f2,0x4f9a4f505a08a4fe,0xf5050ba4fea0eaaa,0x4fea4014da4f1ca4,0xa2fa4f50595a70ea,0xea75a75a4a705a0e,0x761b4f74a700b4f7,0xea4aea2b4f024aea,0x4f4b4f505a4a3b4f,0x7b4f4a706b4fea5b,0x4f09b4f4aea8b4f7,0x5a0bb4fea4aeaab,0x1fdb4fcb4f505aea,0xf4050eb4f881f088,0x970090790fb4f881,0x7901fb0c4f1970f7,0x62c4f0797a1c4f0,0x903c4fa70f79a70f,0x70f064c4f03a0700,0xc4f03a495c4f180b,0x503297c4fb70f3a6,0x23dc70f1413d130,0xc4fbc4f0090ac4f7,0xd40392060b6de95c,0x199a4f3a4f1c6db6,0x161d70fe9151cb4f,0x1d70f4ec4f159414,0xd6d47a4f15916129,0x4f581f1aa4f21291,0x14fc4f1d6d0151db,1044]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 33 [0xa960d752413022d7,0x5ea24130a9824130,0xa9998524130a9d98,0xdb24130a98524130,0x30a97524130a9885,0x5241f930a9852109,0xa967524130a90b8,0xd852419ed3072413,0x698a85241306984,0x852479d130752413,0x89d752413069c5d,0x241306980d852413,0xa10f852413080d75,0x413aed0752413069,0x6985ea2413069852,0xbb130698524130d9,0x9852413069998524,0x13069885db241306,0x69852130691a7524,0x241306985241f930,0xa8524130690b85cb,0x1306967524130699,36]
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 985 [0x10917271092e9610,0xd6d0e90d4f404c4f,0x10151581f2161d4f,0x910101e93921581f,0xf03d4f292d4fd6de,0xeb4f381fba4f4a4,0xf1381f505fc4f065,0x6b34b4ffa4f404d4,0x482f161f90f1e941,0x591ca45d4f159434,0x5b4f21291ea434d1,90988305755212593,0x1b5907027d4f6d4f,0x20f70f9d4f21e6d2,0x90f70f20890305a7,0xad4f5a05a020bc8,0x15a721bd4ff70f1b,0x1c40fcd4f1016104,0x3cdd4f41d915a416,0xe4ffd4f19ed4f021,0x1e4f1019177a4f20,0x4f1e6d2134d22e4f,0x4f080f59d94e4f3e,0xd15a75a4f259295e,0x3d45c4fc5d0c4f05,0xd4f080f261612d91,0x84fa83f1582f5a64,0xad9ad4f5a113dd95,0x80f416e4fd915a15,0x8e4f07ab2d07e4f0,0x1329fb6e4f13b83f,0x1ae4f180f1fb9e4f,0xbe4f109a319b4f2,0x59121611a134c4f1,83631749100398289,0x4159de4f106ce4f1,0x1c4f1db3ab4f2b4f,0x9184161450f46c4f,0x9129eafe4fee4f2,0xbb4f3b4fea4f8a4f,0x5d109fb4ff6dd4d1,0x23d47c4fd5d3c4f1,0x2f2d4f1616c6d129,0x29684fc83f1f6d88,0x6d29bd4f1f6d123d,0x7541ae4f297e4f1f,0xf561f4f500f4f75,0xf280f4280f242528,0x4f343a82f53592f4,0x11d53535353ac43f,0xf4f11d44f4f35353,0xc46f4f3430379305,0x35480f535305353a,0x902907f4f480f435,0x5050148f4f135700,0xf580f4580f069f4f,0x3ab3f533a3bb3af4,0x5d51353ac4bf4f34,0x575cf4f95d430359,0xfdf4f5659b5bb509,0x350549ef4f485780,0x363ff4f780f44904,0x4532943b005f43ca,0x72092ca07d434345,0x5f4020b0d309272,0x36405f41d5e917d2,0x1d441d242e939234,0x605f43e93e9327d4,0x5050957543434543,0x880f65980fe9705f,0x980f2425392880f2,0x9354543805f980f5,0xe945605f43434cae,0x5f453454543563,0x30905f343432943b,0xa05f353a80f21315,0xfcca80f0303cc30,0x5f3535373b05fa8,0x5f343d05f1b31bc,0xb80f2389303b80fe,0x15fb80f1bf05f323,0x46115f4136d46c40,0x314d946c884f4546,0x3193525194732404,0x3020315f3434215f,0xf6c229415f37d3d9,0xd8f4f46d319374f4,0x3642d913d4ef4f85,0x83f36c982f337d26,0x5f6c413dd9984fd,0x2515fd9ac6c43d9f,0xb50615f37d437d24,0xd80f51305032909,0x80f1fb515f13e83f,0x5815f35b0d3715fd,0x91f9323e80f21313,0x343293e80f0915ff,0x74d4194a15fe80f4,0x5f05404540b15f40,0xe15fd15f46c434c1,0xabf15f3635364040,0xf3050434343025f4,0x3325f05225f0125,0xa32ba3229047d32a,0x47d202a047d2120b,0x93b29425f47d4140,0x84d5f4f2f4f457d2,0x4faf4f456d7f4f09,0xd42923dff4fa5dcf,0x7dc82f805f464627,0x4f784fcb3ff83f45,0xfb05f57d42923da8,0x29615f457d294015,0x425f4a15f715f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 37 [0xd307524116d303b8,0x52432d1307524116,0x30f7d7524130a4d7,0x75241303bd985241,0x3bbed7541303bd9,0x985ea41303b72413,0x303be985241303b9,0xb85241303b885241,0xf9303b8524109303,0x7524491303b85241,0x24bb1308241303b6,0x985ea241309985ea,0x13069d75ea24130e,0xa85ea24109308524,0x41309a75ea241301,0x9d75241e2d3075ea,0x5247c1307524130a,0x142d06524142d307,0x307524fed1307524,0x4c8d13075241b10f,0xd854130d970d752,0xe970d8524130997,0x241093070d852413,0x307524108d30d985,86249613]
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 900 [0x525f3933d200920,0x6a76a20392026a39,0xa56a733d2b9506a0,0x6a75725f70625f76,0xd2b90202825f33d7,0x9a25f0925f33d233,0x290fb25f5290f700,0xfd25f0501fbc25f1,0xf390f06050d05e25,0x90035f390f51f25,0xf0601a05135f070,0x549335f18235f049,0xf490f51535f435f0,0x950135f575095635,0xf520590f567d565e,0x567d2420567d2735,0xd4126935f67d835f,0xd41261643d412643,0xb35f43d4353d643,0x90f525f0643d0392,0xc35f605020606508,0x207d35f204065360,0x2235fa25f0203920,0x53926a390bc3928b,0x539e35f212572592,0xdc735f22928b25f2,0x26a726a392395292,0x145f2120045ff35f,0xfc25f2092726990f,0x396216a26990f335,0x3825f02990fc926a,0x50135f3345f245f0,0x326a3069029077d3,0x77d2121577d2326a,0xd1021445f77d415,0x12435fd25f11a105,0xf121390545f161a,0x25535ff25f241670,0xeb835f4292e92529,0x700fc94395645f46,0x20916320f745f646,0x35f35d109e4d925f,0x91292c6d635ff5d0,0xa90f21653d935f22,0x445f21a90f53d641,0xf1060845f1313121,0x9389a45f34312945,0x89c45f38973b45f8,0x45f893736b893893,0x9931215c3434892d,0x9539959998997992,0xc197996b99ca3429,0xcaf45f998e45f995,0x75055f707076b799,0x6325d4f36b76155f,0x936255f23676b76b,0x55f3355f69369136,0x55f3ca69555f3694,0x9ca855f3ca4755f6,0x5f10601313955f16,0x55f14255f181caa5,0x5f6a1f360601ca0b,0x11a1030d103606e4,0x10931313284fdb3f,0xb90f1b90f3730917,0xc55f15351455f368,0xb55f655f86c90f06,0x6d55f05009070606,0x6f45fe90f30d90f0,0x57c1ff82f46755f0,0xfcae94cab84f1c3f,0xd45f945f7c1f4605,0x7c1fca7e55f09474,0x5f404455ff55f6ca,0xf6855fca0165f06,0x9650091901c706f9,0x265f76751c701c1,0x602465f675365f7,0x665f70565f6501c7,0xf70090605765f675,0x965f0606865f50a0,0x5a65f06870090605,0x95b65f01a0f56060,0x5f6050a65f565750,0x62a0f4360c35fc6,0x72e65fd65f04065,0x90b65f8920093072,0x89075f242487d21,0x5595890891c01989,0x958865f509572572,0x175fa912187da959,0x99a99951c9959919,0x75f0da3765f465f0,0x906950a65f3375f2,0x587d319475f31936,0x1720b36915691569,0x432575f13a0f4309,0x675f70b741670b71,0x33a0f70b75775f70,9302691607570]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 34 [0x9fc8524130d964d8,0x61d130d98524130d,0x5d852461d1307524,0x301cd98524130d9d,0xd85241301c75241,0x72dd98524130d98,0x752413072d752413,0x130d98241320d0d9,0x524130d9998524bb,0xd988524130d9e98,0x52410930d9852413,0x30d98524130d91a8,0x5cb4130d975241f9,0xd99a7524130d99a8,0x52449130d9854130,0x1301fd724130d967,0x99752413055d7524,0x4bb109308524bb10,0xb8524bb1f930852,0xbb9d1308524bb130,0xd7524b9d1307524b,0xb74d13085241302f,0x52474d1307524b]
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 780 [0xcb4092f2975f3092,0x39b1d39230b27362,0x2b75f3023393a75f,0x1276dc75f361cb10,0x10c75f313d75f11a,89638721784070157,0xf75f437009010104,0x85f185f014085f13,0xa0f06060d05385f2,0x5f31a1485f4a0f44,0xb15c3f685f2e9258,0xe61f12785f30361c,0x785f76d3013885f1,0x22d1043985f100d4,0x3091061610a85f14,0x85f41a76d1093717,0x73f1610c85f4515b,0x4b74f2c3f300d8a6,0x85f8e85f49d85f18,0xd41195f010095ff,0xcb452395f35295f0,0x95f441d17d4e9364,0x7d1e917d21215234,0x561e912412595f19,0xb85f10927172091,0xde95e917d695f201,0x1005fe916a0f2197,0x1795fe997d216a0f,0xcb6995f97d895fe9,0xfa75f575f27a0f2,0xf885fe75fd75f37a,0x5f1292291495f985,0x236b35f436b35f59,0xf20b95f3a95f6123,0x3923163d1a7d1c95,0x3962e95f37d95f27,0x393bc3928b23f95f,0x4325927259272323,0xc28f75f299393212,0x390a5f239523292d,0xf12975f32092020b,0x92726cb423121a5,0xb26eb6d85f085f2,0xfb0d3396c920b621,0xf185fb85f3a5f2a5,0xa0f0795fe91e9e85,0xa5f2363136932939,0xa5f9a0f43e99a0f4,0x1327a5f106a5f105,0x1e9f85f1094d1813,0xd11a21212129170d,0x1a12095f285f3060,0xcb10238a5fb75f16,0x6aa0f69a5f403616,0x108a104060a5f430,0xcb212aa5f585f11a,0x62616cb2195f1026,0x608a22d0ba5f1cb2,0x920a95fcb2a85f02,0xf4e95e942424c903,0x2ca5f395f46eb895,0xfda5f646cbc9424,0x9a4d875f2092670,0x2295fb5d485f86d1,0x53d995f12922927d,0xa0f653d41ca0f216,0x7b0ba5f615a5f21c,0xa0da0fea5f06500a,0xfa5fda0f400a500,0xf06b95f05905f04b,0xb5f04ba05f04bea0,0x70901b5fea0f810,0x859373dfa0f22b5f,0x9849030849084921,0x3d1a7d12db34b5f4,0x2531818189a31216,0x5b5f203249202049,0xf20323020905f30,0x4923020cc59da0b,0xb0f7b5f26266b5f2,0xda0708b5f0b0fcc0,0xcc0701b0f9b5f060,0x1f262b5f3b7d1b0f,0x192f31010263d1fa,0x32b95f10bb5f109a,0x2101080612b5f9a1,0xa1f0cb5f15256b5f,0xeb5ffa1fc96db5ff]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 36 [0xfd7524bb130c10f8,0x449bb13085241303,0x67524bb1302c852,0x24137b099824bb13,0xc4d998524137b075,0x524130c4d7524130,0xa30998524130e0d7,0xd75241fa3075241f,0x2413099852413006,0x752412b3099854fd,0x2410899752412b30,0x91a8524109309985,0x41f9309985241309,0xb85cb2413099852,0x130999a852413099,0xc852449130998524,0x1309967524130992,0x7fd75241344d0724,0x5248fd1307524130,0x130eb75241341d07,0xe975241b1d307524,0x241f930e98524108,0x90b85cb24130e985,86250254]
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 993 [0x5f050701023129a3,0xfc907060ea1f9afb,0xb5f2415b2c7dea1,0x9232125925b39213,0x239201c5f206b5f3,0x12139263d12a7d49,0x212fc12c5f201016,0xf1292f09a7d63d21,0x5f21b5fc4d54dfa5,0x24b5f73d73d091b0,0xfb7d1292298b5f21,0xb1f307c7d2616eb5,0x8b5c5f4c5f3c5f32,0x738b38932326c5f3,0x293f02b77c5f8b23,0x2b8b3030303864f,0x32b1f9c5f8c5f093,0xc5f6bc5fac5fc05f,0xdc5f2b038be95f3c,0x1fec5f8b03030303,0x8b30d5f8bfc5f2b,0x3d2d5f311d5f3437,0x237383d303032038,0x5f0650aa03d5f83d,0xf83d40aa0aa83d4d,0x1b7259706d5f75d5,0x321b38c0f7d5f767,0x92d7d87da8c0f87d,0xf3c5f2e7d8c0f1b4,0x3202c0d2727591d5,0xc28c0d2828c0d232,0xcd5f0bd5f20ad5f2,0xf1bc44f6c3f8c05f,0xcc0d075fa45f2d05,0x626ed5f271bdd5f2,0xf20e5f1bc0dfd5f2,0xd2e5f1bc0d281e5,0x57db704e5f73e5fc,0xe6d367f7dba5e5f7,0x928987f7d2893232,0x914c5f208df7dc94,0x9892892139ba2721,0x9239fa8927fa7fa3,0x272ba262d5f5c5f3,0xba7ba39323023397,0x32bc39293d232027,0x5f8e5f7e5f02ba39,0xf7c3f393fe95f29e,0x9e05f9d4fc84fd44,0x9ba93df95f2b45f8,0xae5f2525ed5f2ba8,0x5f2ce5f6be5f93d7,0x93d2fe5f89ee5fde,0xdc5f7670f5f93dc9,0x97076789dd5f709,0x84fe44f8c3f493f7,0xb0f289f05f2ad4fd,0xb0f2892f5f21f5f4,0xbda1b33f5f4b0f24,0x73ce5f49690e5f81,0x5f84923891f5f8da,0x80595f5f498494f,0xfde5f81805b0f208,0xb0f80802f5f805b0,0x39629a629a36f5f5,0x928b28239a73ee5f,0x424d7d2190393bc4,0x9089ba0ba891e5f2,0xf5f01970fa89fa01,0x3db8927f5f890894,0x8938983898093737,0x20fa2898893fe5f,0x392020bc3928b202,0x5924ec5f3932ba20,0x21bed5f278f5f272,0xb3920232a9392e5f,0xbc3928b239232025,0x8972899f5f289392,0xf289202890927232,0xfc21a92892191fc5,0x7c5fb4d28bbc2892,0xd5d5f3d5f64d0d5f,0x5f229229e7d20973,0x3f090f5f28908d3e,0x4fe84ff44fbc3f59,0xf73d09289015f2bd,0x72896f5f25f5f3f5,0xf5f59dc353559359,0xf59dc596bf5f590a,0x59dcef5fdf5f3cf5,0x6f0650590ff5fdc,0x6b0f41595596b0f0,0x6f590590590106f,0x6f7b0f597b0f062,0x35f593590406f593,0x6597598b0f175f3e,0x606f598b0f506f59,0x8b0f59806f706f49,0x6f7070a06f7906f,0x5d65d767a3d59d9b,0xa3d2992d996d16d7,0xda3dc9a3d2992d97,0xd3f85920d06f5918,0x5928d299259154f9,0x9865928d7e06f590,0xd9f06f28d5928d29,0x79972d9606fcf5f7,0xad3f793f7097d976,0xf2992d9094f254f,0xfc99b0f2992d99b,0x2725927832016f9b,0x2823985116f39859,0x2df5f813982292dc,0x6f81218d7d2474d,0x5999899799299197,0xa5f9948a2d4fa99,0xfa99fa4fa216f995,0x9990c99299819799,0x98785316f872995,0x9989984899834998]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 34 [0xe967524130e99a8,0x7524130d10f72413,0x109308524130e10f,0x5db241301a85db24,0xf10f7524139d307,0x8524f1d130752413,0x413ac0752413ac08,0x3d752413023d8852,0x482d130885241302,0xc08852482d130752,0x852413dc0752413d,0x4134b07524134b08,0x93088241da308752,0x852413081a852410,0x13089a85241f9308,0x8675244913088524,0x241093052d824130,0x1307524ba1093085,0x241093062d8524ba,0x308a852413062d75,0x433d109308524109,90448740943698]
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 1138 [0x25416f2720259202,0xf2292dc516f22a99,0x2d839806f2121ef5,0xc29398239e45f28a,0x84d2ff5f38dd4d2d,0x38de7d229106f38d,0x9906f38db7d2306f,0x3f09f06f29918d20,0x29194f354fdd3f89,0x29016f0929092992,0x6a606a6506a02992,0x16f4010294f10b60,0xb6716f1535115f6,0x16f313614360b641,0x690412141436d318,0x6f691269d969da13,0x16fb16f693a16f91,0x3c69069313cd16fc,0x1016101691592169,0xf13c121d912ce16f,0xf10026f10313cf16,0xa1313554fa93f294,0x126f15351b16f369,0xa06226f050ba0686,0x20394f1e3f45b60b,0x3cdd4f115f40326f,0xf202b16f426f65b4,0x76f16f3c0626f526,0xd197197197197019,0x1e4f3197726f19b3,0xf826f19091971932,0x197197192a26f926,0x2e4f36b719b26f23,0xf319045ff35f348d,0x30c26f36bb3d975,0x8d5e26fd26f494f3,0xd0930196b215f194,0xf193f26f48d36bb3,0xd48d19136fb3d036,0x9171976b19236fb3,0x7336f19bb0f19471,0x92536f436f190919,0x71971941197636f1,0x90601912736f19,0xa5f01c0bb0f09065,0x191836fbb0f401c1,0xf197197db197197,0xa36f1197936f19cb,0xa719315f21b36f19,0xf191c36f2197197f,0xfa60fa070192d36,0xf061fa05f36fe36f,0xcb0fcc1f1046fcb0,0x719719701937146f,0xf346f246f1958d19,0xb19323e4f3197446,0x97197546f192197d,0x494f30646f301981,0x58d319145f384e4f,0x46f85358746f37db,0x6f8db58ddb019098,0x6f49b46fa46f1994,0x2192d46f58d819c4,0x3d19727192192519,0x93f192192e46f19c,0x9c9594f754f5e3fe,0x9c97219c9192197d,0x92215f190f46f201,0x94f854f6e3ff93f1,0x6f19fcc3d2192d96,0x9597056f20190274,0x9c3d2192d9fcc3dd,0x26f7256fc3d156fd,0x46f936f77a6336f7,0x609709e46f2231f2,0x794f954f7e3f0a3f,0x7097096415f25e4f,0x6f3026456f2356f6,0x6f19556f73269073,0x31937856f2756f65,0xd3d93020c36f746f,0x3da592f329356f68,0x3f46da56f956f05d,0x69326e4fd9a54f1a,0xf5fda7b56fda68d2,0x3dd9231fda693d91,0xe56f2636d56f692d,0x2692d3dd968df56f,0x98021066f68dc949,0x5d172820191166f1,0xf219366f85d266fc,0x61612d3dd92c7466,0xd2f26fb26f10c0f2,0x6f0c0f8d98182194,0xf2a3f1692f2c2945,0x2f5f2c1515fd9b54,0xc91d3dd912c182d9,0xa029a132566f0c0f,0xa62946f32e36f129,0x91766f666f29a261,0x39626eb62629a72c,0x927966f866f272ba,0x21036f261c0f260,0xa261c0fb46fa46f2,0xc0f26c92ba39621b,0xc46f046f24136f21,0xb26eb156f2d95bd9,0xa66fc9894fee3f45,0xc66f395b725bb66f,0xf6eb396ebc9d66f,0x4d2236f19e4d263c,0x6f1908d26836f19a,0x18d2d46f19c7d214,0xf792f09256f2231f,0xf994fc54ffe3f3a3,0xf3f5f096615f27e4,0xf36566f2066f6016,0x443f53a3bb3dae66,0xf176f076f3f66f69,0x49180276f3293e30,0x276f3476f498376f,0x3038e4f797a3f26d,0x79579d0d676f576f,0xd369776f3b2d793,0x4a3f53876fd0d79d,0x79026dbbc64f353,0x7309373093d0d303,0xf4d1f956f816f379,0xd0d0303079579ec1,0x6f976f797a714f79,0xd0d3a5f3b76f63a7,0x535793c76fd0d79,0x5d76f3078d303505,0xd41514e76f313130,0xf065009070f76f78,0xa56f13535078d086,0x93053186f78d4014,0xd76f26d3286f496,0x86f498486f386f49,0x92686f809873da35,0x86f498856f496984,0xf32cc886f703da77,0xacc7da7da6c0f475,0xa86f7cc492986f8d,0xb86f6c0fcc6c0f76]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 35 [0x1a752410930e0d8,0x241093c308521093,0x10930852413c3075,0x410930bfd8551d24,0x4a7524109304a852,0x241f909308524130,0xb85cb241093085,0x4109309a85241093,0xc9d0724109306752,0x8524130d9d752413,0x4d3075241b4d301a,0x852413063d75241b,0x1a85020f241301a,0x418d130752418d13,0xb85241f9301a852,0x41301a675241301a,0x3085241f930b5d82,0x244c13075244c1f9,0x3d75241f93043d85,0x41f930fc85241304,0x752428d1f930852,0xf93006d852428d13,0x85241f93c3085241,5652706691373]
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 918 [0xc86f49690e5f8593,0x492d86f8b56fda73,0xd3d130290e86f498,0xc0f149f86f132949,0x2a196f8ab363e3d9,0xd23296f698293bb3,0x6f303496f4984988,0x1d26932f9b0d3059,0xd339872092720925,0x2a88d2f9a8d2ab98,0xc94926986896f51d,0xf31576f313b8d51d,0x9013694141414386,0x6f819686f3193136,0xf69da693d56f69d8,0x296f69314b96fa96,0xc69310c692a692a,0xf9369ac0f690c101,0x69368369c96f8f93,0x30e96f302698d96f,0xa693693856ff96f2,0x376f3290a6f80d32,0x8a3f486fe76f676f,0xd369329e4f2af54f,0x6f28261d3261d380,0x23f86f2a49e56f91,0xa80dd96f6936988d,0xd2a4923693f86f2,0x23a6f2a6f021a6f8,0x727209204a6f3a5f,0xdf988d22a6952092,0x3f61d261d65a6f80,0x2aa94fd54f0f3f5a,0xd80d4a5f2355f692,0x9f56fa16f261d261,0xd27a6f696a6f22a3,0x63f938a6f80d2a80,0xf8f9496a6f2368f9,0x949698293bb30196,0x986f319309a6f49c,0x36984f5f0d7d319,0x6914ba6faa6f69da,0x90c069040692a02a,0x9c96f8ab3f93ab36,0x93ab7a6f69369836,0xf32a00c03ca6f06,0x282ba32ba30290bc,0x6902abc0f2121249,0x29da6fbc0fc91c90,0x6fef2f7d2f511fbb,0x76fc76f876f15d47,0x6a3f56d586f186ff,0x64fe54f3f3f9a3f,0x69445fae4f29b94f,0xb86f786f511f5a5f,0x95f5f4b5fe7de86f,0xe3d29066f69511f2,0xa6f1a6f69b8d496f,0xda6f699a6fe3d298,0x603a0090703a029,0xfb266f18cc0f7a5f,0x9070ea6fcc0f3a01,0xdc0ffa6f0609b500,0xdc0f4014366f1850,0xe0d208085900b6f,0xd8e0d811b6f466f8,0x3b6f702c72b6fe0,0x72c7e0d2955f01b2,0xd764b6f71b5972c,0xb6fe0d1be0d2808e,0xc8df902a0090705,0x81d8dc8dc9039206,0x181010868181f910,0xb6f108218291fc0f,0x710981f927a5f107,0x10f961f939272091,0xf968b6ffc0f0f910,0x1818ab819b6ffc0f,0x818181f91829170d,0x5dea6fd5d170d291,0x15b6f2b6f090b6fa,0x6d8d1e3d29e8db7d,0xf1e8dad2f9b6f161,0x8d1715f29164faa3,0x566f1e8d296f5f1e,0x19aab6f3291e3d29,0xfbb6f2f92435f11a,0x180cb6f16125dd63,0x366dcb6fdb6f125d,0x6feb6f130d013130,0xd1aa74fba3f312fb,0x3b75f545f1313166,0x6f151f3730917109,0x61061fb666f1311,0x1c6f0c6f10101313,0x6150d815f1151f5,0xf30d151f12c6f30d,0xc6f10132130d33c6,0x705c6f11d0f1434,0x5f01d0f60d065009,0xd0f4014766f1358a,0x11a0095f8036c6f1,0x6f11a024c6f66d36,0x12d0f20913719a7c,0x9c6f7019a7128c6f,0x18079a79a79a1321,0xf22d0f79a75ac6f7,0x2946f8093bc6f2d0,0x49289a73621aee5f,0x6f85339cc6f49f7d,0xd2f93621a6a6f2dc,0x1c9ec6f4951d49a8,0xf1f8d1f9a8d81852,4038]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := decS stop_W 39 [0x9309a852413092d7,0x7541f9309a75241f,0x41f9307241f930ec,0x67524491f93085cb,0x4130120f7241f930,0xf0d752413099d752,0x752410f0d6524130,0x13c7d07524d3d130,0x7524130220f7524,0x4b2d130752418ed3,0x1d07541309a0b752,0x524130a5d7524133,0xd307524194d309a8,0x4153d309a8524194,0x9a7524153d30752,0x4491309a824e9d13,0xf5d8241309a6752,0xd44913085244913,0x1d85230d41307523,0x13071d7524491307,0x85244913080d8524,0x413075212d449130,0x52449130eb85212d,0x913085244913c308,0x281d413075281d44,90454447160197]
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 989 [0x20910815f0d6f101,0x901a8df961092717,0x81915ff91821f8df,0xd6ff91196ff9f8d2,0x609d26212d6ff8d1,0xd109d260609d2621,0xd6f09d26498060f3,0xb6fdb6f361a6c904,0x1f213217c6f5c6fe,0xcc6f81e1f8c6f11e,0xfc6f129229ec6f26,0x686804d6f6864d6f,0x26065d0f6d6f5d6f,0xf942c91321242c6f,0x2126eb41d6f2f902,0x61ac96dc6f237d6f,0xf2166d0f8d6f639,0x6d6c6f3c6f35d17d,0x9bc6f10921a15f28,0xb8d26217d0f08d20,0x6f6f3d2d6f129229,0x65009070f3d6129a,0x6506065067a6060,0xf0605b15f0700936,0x6f7606216f436c15,0xad6f75709190709d,0xfa196d15f20fa706,0x602aa6f67fa7fa70,0x8d0f7fa0707bd6f0,0xf6e15f8d0f06cd6f,0xfed2f4608d0f0ba6,0xb15f40dd6f409d0,0x9d0f7f5f09d0f404,0xc60c7ed6f09474,0x164184fca3f3600c,0xa1000d1093717309,0x36f15f4515fd6f41,0x90706061436316f4,0x3db760653606500,0x7db632de4f30e6f7,0x686751e6f7db67db,0xf404848f3f80e2f4,0x4025fabf15f402e6,0x4911f87809474098,0x6f06c96fabf986ab,0xf1e2f0606806066d,0x5f0500907585f225,0xfad0f3bd0f1a0612,0xe6f01fb866f13416,0x704e6fbd0fad0f13,0xd0f8a06500905e6f,0xd0f50aa5f52e2f0d,0x6fdd0f4014966f1c,0xe6f3904d2009206e,0xe6f7073903920207,0xba704d289325f208,0x4d7ba759e6f70097,0xd204d890202ca6f0,0x71d2020520ae6f04,0xc90c9020be6f692,0xde6f0ce6f200e0f2,0x9271d26922a125f,0xf2a200e0f7209272,0xf9202a02a71d2516,0xa71d690202a71d2a,0xe6f0fe6f71dee6f2,0xe6f02907a601e0f7,0xa4243e6f2602606b,0x26eb4ee6f22af922,0xf2021396210f6f21,0x6396cb6262f6f1f6,0xe6ff5d162e0f3f6f,0xdae6f2096e6fb5d4,0xf229129d8d2609c7,0xf213e0f216f3dfe6,0x6f213e0fba5f6425,0x25b4f6f246f3d1da,0x8f6f7f6f6f6f5f6f,0xf464b6de9835f2e9,0xaf6f4b6dc94259f6,0x324e0f2a907d9f6f,0xcf6f4339459bf6f4,0xf6f419d5ef6fdf6f,0xf645f407de93ca3f,0x309373093ca43395,0x7f3ca19da66f437,0x9d0f6f430c94f300,0x59424107f19d5ca1,0x7f454ca307f207f4,0xf507f49e1f21a940,0x70707f46e0f41607,0x5f56e0f290650090,93281405217231050,0x2042424807f6e0f4,0x7f07d46441d5895f,0x5b907f441dc94240,0x594b07fa07f24272,0x24f45b7c07f47e0f,0xb75b4d07f70d94fd,0xe0f2420e07f73c75,0x7f2f07f7e0f593c7,0xf209217f117f2401,0xc9a9262eb4259156,0x7fc95b72507fbf6f,0x2517fc9a3d417f31,0x607fc932a924617f,0x6251d2a1d6f20242,0xd98dc93817f717f2,0xe1f21a94917fc951,0xf717f39459317f4a,0xe0f4ab4240214817,0x1f700900c0a17f48,0x7d6f00c14c66f1ae,0x424b17f8e0f0610c,0x8d43417f48404259,0x7f49e0fd17fc17f9,225]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := decS stop_W 9 [0x13063d8524130fb7,0x724491308b752449,0x13320f0724491306,0x7524130420f7524,0x520f13075241c2d3,0x5241620f307524]
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 1210) (nx := stop_x_8) (decH stop_P_9 237 [0x30930c94ff17f303,0x4abf998d3093737,0x4e94fe24f39e0fab,0x4dc6f3ab49d66f48,0xf9e0f4492f6f1f6f,0xf2f92424127f2027,0xf6f21262c8df9ee6,0x7fc17fc90212c91c,0x46eb6227fc9c8dd1,0xf6ff94f134f414d2,0x14d907f707fff6fa,0x14dc07f214d214d2,0x7fa17f4917f517f2,0xf29629629227f2e1,0x4f234f429d246ae0,0x27d807f107fc6d0a,0x9f07f209229d229d,0x7f4b8d2629d18d20,0x629629d8d2027fb1,0x9271720916e93629,0xe91a4f1010327f10,0x5650090706e96236,0x27f7019fc7606206,0xa4f464f334ffa3f4,0x527f76d97fc6d92,0x2a62700906d96d97,0xa4f10627f10362a6,0x6872091710921321,7313145]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 435 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[503,426,492,4,324,15,247,237,5,7,171,10,1,2,24,254],[27,19,21,341,22,242,26,115,244,70,194,82,330,143,621,3],[674,680,713,714,112,329,501,795,30,837,838,35,236,199,8,894],[71,9,11,78,43,974,45,1009,1010,214,226,83]]
def stop_d_10 : List (List Nat) := decS stop_W 26 [0x41309c7524159307,0x9130752413019752,0x3975241307975242,0x7524130a97524130,0x241303b752413069,0x3070d75ea2413075,0x307524130d975241,0x7524130997524bb1,0xdb241307524130e9,0x4109307524130875,0xf93075241301a752,0xb75cb2413075241,0x75241309a7524130,0x241302c752449130,605226597]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 435) (nx := stop_x_9) (decH stop_P_10 1310 [0xf072ff62fe62f5a5,0x72f372f39272f172,0x549772f672f572f4,0x72f972f539872f5a,0x2fd72fc72f7b72fa,0x39182f082ff72fe7,0x2f1482f382f282f7,0xf39782f49682f758,0xfb82fa82f982f882,0x9e82f39d82f49c82,0x92f092f05a5f82f4,0x42492f392f292f1,0x1792f692f592f24,0x205a56a992f892f1,0x2c92f56ab92fa92f,0x2f92f6ae92fd92f0,0x597a01a2f6a0a2f,0xa2f5a2f4a2f3a2f6,0x8a057a2f69092f06,0xf2403aa2f9a2f279,0xfea2fda2fca2fba2,0x2f101b2f10b2ffa2,0x895b2f4b2f3b2f2b,0xb2f069e62f086b2f,0x2f29b2f8a7a8b2f7,0xfc31fcb2fbb2fab,0xeb2f269db2f0696f,0xfc31f0c2ffb2f69,0x3c2f022c2f1c2f6f,0xf26c2f895c2f4c2f,0x99f62f08c2f897c2,0xa79aa9a8b2f7b2f0,0xc2fcc2f0bc2fa90a,0xec2f0998f1ff50fd,0xd2ffc2f6c72f099,0x2f2d2f991d2fa999,0xf9a5908f1ff50f3d,0x96d2f5d2f0a904d2,0xd2f9d2f8d2f7d2fb,0xd2fcd2f03bd2fa9a,0x90e2f0fd2f1ed2fd,0xe2fb92e2fa91e2fb,0x5e2f4e2f60897a03,0xe2f2b99a0c9292f0,0xe2f8e2f7e2f24046,0xf059be2fae2f1019,0x2fce2f9a7a0c9072,0xf0fbafe2fee2f2de,0x91f2f2c90f2f0c9f,0xfff0fba3f2f2f2fc,0xf2f6f2f025f2f4f2,0xaf2f29f2f598f2f7,0x2f0d9b9aa0bf2f59,0x898a06f72fdf2fcf,0xf003f0e9ff2fef2f,0x3f0303f1203f103,0xfaa8a0d9172f0794,0x3fe9503fde2fce2,0xca903f803f0703f6,0xfe9d9a03f0d9402f,0xfcad03fc03fd9b03,0xff03f0e90e03f402,0x9213fe9113f79013,0x513f413f604313f7,0xfda492f0713f613f,0xe2f913f9a2f05813,0x3fc13f03ea2a13f6,0xff13fe13f101d1,0x2f0da272f08023f6,0x3f123f0ea3503f9b,0xa3323f0da4681f22,0xf34681f523f423fd,0x600f823f0723f623,0x23f2fa4923f600f3,0x2fc23f6282fb23fa,0xfcd2fe23fd23f2ff,0x12133f033f3eaf23,0x2f2f10f333f2233f,0x3fbc2fab2f2fa37,0x33f433f23ea703f6,0x32733f633ffa4ca5,0x3f34ca933f833ffa,0x3fd33fc33fb33fa3,0x1f33ff10f3f10fe3,0x9692f0143f043f60,0x3f8e2f243fea2f0f,0xb443f24042c13f34,0x72f08743f092b1b0,0x91b0b843f120f94,0xf9a43f2f9943f0f9,0x43f02c43f09b43f1,0x43f0921e43f0901d,0xb2fa92f572f220ff,0x23f803fee2fcc2fb,0x2b843f1433f540f1,0x40f153f053f220f1,0x453f353f161253f5,0x53f653f1553f540f,0x3f10914953f853f7,0xd53fc53f15b53fa5,81335766820929300,0xf063f0120ff53f12,0x102263f1163f2120,0x2f563f463f363f3b,0x3f763f203f663f68,0x3fa63f0e2f963f86,0xd63f0a133fc63fb6,0xf63f2b091b0be63f,0xfcb2fb92f772f3b8,0xa223f903ffe2fdc2,0x19f53f11b0b533f0,0x73f0a173f073f3b1,0xa473f119373f13b2,0x3f773f1673f573f0,0xb0aa73f119973f87,0xfc73f0872f5b73f2,0x33f4bd73f292fc72,0xb6b55b073f053f06,0x83f083f04b0f73f6,0x3f04b383f283f5b1,0x783f1683f583f48,0xa83f4b983f5b883f,0xfc83f092f7b83f5b,0xbf83fe83ff72fd83,0x93f193f7b093f756,0x93f171493f393f72,0xec2fdb2f58b693f5,0x3f7b323fa03f0f2f,0x3f063f153f943f73,0xb893f793f6b58b17,0x93fb93fa93f993f7,0x93f7be93f8bd93fc,0x3f29492f70a3f8bf,0xf742a3f29282f71a,0x29483f73a3f29093,0x9171295a3f764a3f,0x1d2feb2f59b6a3f2,0x53fa43f3b03f1f2f,0x3f5359b273f163f2,0xfaa3f9a3f8a3f37a,0xb2f5ca3f9b39bba3,0x23fc03f2f2f2d2ff,0x3fda3f1833fb40f4,0x3fb40ffa3f1515ea,0x43b3f2b3f1b3f10b,0x2f5b3f4b3f692f71,0x393f717b3f6b3f68,0xab3f883f9b3f8b3f,0x3fcb3fab5a3fbb3f,0x72f58eb3fc00f6db,0x3f3f2f3d2f0c2f9,0x1b43f933fab523fd,0x7a3f793f511a373f,0xc3f0c3fabfb3f151,0xfab3c3f11a2c3f11,0xf782fa20f4c3fc00,0xf6c3f9a2f5c3fc92,0xfac3f9c3f8c3f7c3,0xf4d2f2c2f1c2fff2,0x623f3e03f5f2f4f2,0x473f263f453fc43f,0x3fcc3fbc3fa20fbb,0xf3893ff73f093fdc,0x4831ffb3ffa3fa20,0x11d3f0d3ffc3fcb3,0xb3bb4d3f3d3f2d3f,0xd3f7d3f6d3f5d3fc,0xf6e2f09d3fbb3bb8,0xcd3f6bd3fcd2fad3,0xf0cb3db483f0dd3f,0x3f0e3f101fd3fed3,0x2f0db882f0d00f1e,0x553f0a33f36f2f3c,0xb3993f0db4ba573f,0xfcb34ba0c3f0b3fd,0xf3d00f3e3f02e3,0x92f982f150f4e3fd,0xe3f6e3fea2f5e3fd,0x3fae3f9e3f8e3f7,0x3f7f2f5d2f4c2f2,0x1d43fb33f2a723ff,0xe3f150f1871f673f,0x83f393fde3fce3fb,0x1150f8a3f2aa93f0,0xd3fee3f1871f1c3f,0xcfbeb0f3ffe3f2a0,0x3f2a5d3f83f3f1c0,0x1871ffbeb4f3f12e,0x82f06f3f1c2a5f3f,0xf1c33fab0f0f20fa,0xf20f8f3f7f3f773,0x9a3fab0ff20fb93f,0xd3faf3f9f3f15161,0xf10c4f3f10ab0f06,0xf3fdf3fcf3f14bf3,0x30fff3f12c11c16e,0xd2f5c2fe92fb82f0,0xf2c823f013f8f2f6,0xc93f183f030f1d33,0xe3f2c7d3f1aa3f2c,0xf104f8e2f0004f13,0x404f304f6204f0e2,0xf4aed3f013a883f0,0xf0c1cfbeb604f504,0x3f4a03ac82f08704,0x973f873f653f10e3,0x3f4a3ad93f03a119,0x8d3f1192c3f13aba,0x190004f1fbeb04a0,0x30f904f0c4a804f1,0xe2f6c2ff92fd82f1,0x13fa04f113f9f2f1,0x4fd04fc04fb04fc,0xf1e43f3133ff04fe,0x3f983f130f11aa73,0x3f214f114f014fe9,0xf11a3c3f1130f35a,0xf514f414f0d3f314,0x3ed3f814f714f614,0xf411a804f15f3f,0x14fe00f4138914fe,0x16d14fc14fb14f1a,0x2f330f13f14fe14f,0x2f2e2f7c2f0a2fe8,0xa83f330f13213faf,0x2f6498131313f93f,0x2f3e2f8c2f1a2ff8,0xff33f4923f313fbf,0xa3fb83f6b73f1f43,0x9d3f4c3f16ca3f40,0x4f904f16f3f4e3f4,1185]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 26 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[4,15,0,621,622,623,624,625,626]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [86250246]
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 26) (nx := stop_x_10) (decH stop_P_11 38 [0x472f0372f8765431,0x872f772f672f572f,0x1b72f0a72f972f12,0x500f200fd72fc72f,0x82f082ff72f0e72f,0xf0482f2382f282f1,1747920258]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)
def T_raw : Nat := 13757571071734489248
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [0,2]⟩, ⟨.and, [7,3]⟩, ⟨.or, [1,8]⟩, ⟨.and, [6,8]⟩, ⟨.and, [9,4]⟩, ⟨.or, [2,11]⟩, ⟨.and, [0,12]⟩, ⟨.not, [4]⟩, ⟨.and, [14,5]⟩, ⟨.or, [15,11]⟩, ⟨.not, [10]⟩, ⟨.and, [17,16]⟩, ⟨.or, [18,13]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 32) (p1 := 48) (p2 := 50) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127876__k14

theorem PEqualNP.Outside.V_meta_127876__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13757571071734489248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13757571071734489248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127876__k14.upper, PEqualNP.Outside.V_meta_127876__k14.lower⟩
