import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127476__k13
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
def w3 : Nat := 2459565876494606882
def w4 : Nat := 18384537154654240546
def w5 : Nat := 723401728380766730
def w6 : Nat := 18374966859414961920
def w7 : Nat := 11574427654092267680
def w8 : Nat := 6076574518398440532
def w9 : Nat := 18229723555195321596
def w10 : Nat := 18432388630850633676
def w11 : Nat := 3674993371882992384
def w12 : Nat := 66992066674950382
def w13 : Nat := 18397485201154441040
def w14 : Nat := 18446462603027742720
def w15 : Nat := 48977393283367086
def w16 : Nat := 278159262022908
def w17 : Nat := 5787213827046133840
def w18 : Nat := 868346163006078012
def w19 : Nat := 18446463479201071308
def w20 : Nat := 71776995251257548
def w21 : Nat := 18162168736135314492
def w22 : Nat := 12587011806912711820
def w23 : Nat := 913681570050477196
def w24 : Nat := 17216961135462248174
def w25 : Nat := 18446475848706886668
def w26 : Nat := 19140590478557252
def w27 : Nat := 18446687779573189836
def w28 : Nat := 18446463625229959406
def w29 : Nat := 71776393955835968
def w30 : Nat := 71776411135705156
def w31 : Nat := 18446462895085518916
def w32 : Nat := 868082074056920076
def w33 : Nat := 23925665083752516
def w34 : Nat := 70369817935872250
def w35 : Nat := 10127624197330734220
def w36 : Nat := 71776462675312720
def w37 : Nat := 6148909172203540560
def w38 : Nat := 23925716623360080
def w39 : Nat := 71776943711649984
def w40 : Nat := 18422818335611355050
def w41 : Nat := 18374967735588290508
def w42 : Nat := 71777201409687804
def w43 : Nat := 18374967941746720764
def w44 : Nat := 71776119077928960
def w45 : Nat := 18423944252698329006
def w46 : Nat := 18446727516610621680
def w47 : Nat := 71776170617536524
def w48 : Nat := 71776325236359216
def w49 : Nat := 281449206972410
def w50 : Nat := 18374967933156786170
def w51 : Nat := 71777149870080240
def w52 : Nat := 18398823238086279232
def w53 : Nat := 47851476196393130
def w54 : Nat := 4340410370284600380
def w55 : Nat := 57421771435671756
def w56 : Nat := 18389041707765399552
def w57 : Nat := 225176545447116
def w58 : Nat := 70932776479359228
def w59 : Nat := 913681716079365294
def w60 : Nat := 264913582878960
def w61 : Nat := 18388477864458649392
def w62 : Nat := 18398836449405684804
def w63 : Nat := 17365019232399323388
def w64 : Nat := 17307597460963651632
def w65 : Nat := 18398612149033566276
def w66 : Nat := 1085099281151364108
def w67 : Nat := 17361654726817545468
def w68 : Nat := 18398876083363901520
def w69 : Nat := 18389305796714557488
def w70 : Nat := 18442521059999678256
def w71 : Nat := 12297642285107642496
def w72 : Nat := 18446463427661463744
def w73 : Nat := 18398892507318845248
def w74 : Nat := 47851295807766656
def w75 : Nat := 23925647903883328
def w76 : Nat := 12587190073825341102
def w77 : Nat := 12297642319467380872
def w78 : Nat := 6148821159733690436
def w79 : Nat := 17361377392189243584
def w80 : Nat := 1085086087011827724
def w81 : Nat := 67555025218437360
def w82 : Nat := 67554819060007104
def w83 : Nat := 23925733803229268
def w84 : Nat := 868346987639799036
def w85 : Nat := 18374967606739271598
def w86 : Nat := 18446742978492890880
def w87 : Nat := 18446515585744318512
def w88 : Nat := 18446727568150229244
def w89 : Nat := 264088949157936
def w90 : Nat := 18398892524498714436
def w91 : Nat := 47851330167505032
def w92 : Nat := 17294086662078394416
def w93 : Nat := 14757448241684217084
def w94 : Nat := 18374967065573392176
def w95 : Nat := 12297791853048793224
def w96 : Nat := 6148895926524396612
def w97 : Nat := 17198946462070664878
def w98 : Nat := 14703351238792891404
def w99 : Nat := 14757183328101338124
def w100 : Nat := 18422537230001766400
def w101 : Nat := 18062524936499165882
def w102 : Nat := 17361429550272098352
def w103 : Nat := 6148821211273298000
def w104 : Nat := 18398892576038322000
def w105 : Nat := 47851433246720160
def w106 : Nat := 57421719896064192
def w107 : Nat := 14699973539071577100
def w108 : Nat := 17197820562163560110
def w109 : Nat := 4919131752989213764
def w110 : Nat := 262705969688302
def w111 : Nat := 1012762419733073422
def w112 : Nat := 71495735022846206
def w113 : Nat := 280366875213566
def w114 : Nat := 18379470527762857744
def w115 : Nat := 18446480263933267984
def w116 : Nat := 1022202216686
def w117 : Nat := 71777141280145646
def w118 : Nat := 18446533246649843776
def w119 : Nat := 4629771061636907072
def w120 : Nat := 17651002172490708212
def w121 : Nat := 18446467018254124036
def w122 : Nat := 18424507211241815984
def w123 : Nat := 18446656872988520624
def w124 : Nat := 12731870419501494448
def w125 : Nat := 18442521884633399280
def w126 : Nat := 18394107449893519172
def w127 : Nat := 18446537661876225092
def w128 : Nat := 18085043209519168250
def w129 : Nat := 3472328296227680304
def w130 : Nat := 14468034567615334600
def w131 : Nat := 22518341739479120
def w132 : Nat := 71777192819753210
def w133 : Nat := 18446617135951088780
def w134 : Nat := 18445336677350834170
def w135 : Nat := 18446550907555369040
def w136 : Nat := 12659491613432581260
def w137 : Nat := 18446674533894045888
def w138 : Nat := 13889313184910721216
def w139 : Nat := 18446740762289765628
def w140 : Nat := 3689345503322124336
def w141 : Nat := 18374967890207113200
def w142 : Nat := 17361588498421825728
def w143 : Nat := 9838338564826909900
def w144 : Nat := 12153241756550888700
def w145 : Nat := 65866149587976426
def w146 : Nat := 258290743306986
def w147 : Nat := 18429010879589711808
def w148 : Nat := 54044020174749888
def w149 : Nat := 6148891511298015296
def w150 : Nat := 281251638476748
def w151 : Nat := 18172301783759649840
def w152 : Nat := 876173328588
def w153 : Nat := 3472553472773127420
def w154 : Nat := 18229498378649874480
def w155 : Nat := 18445899635894321148
def w156 : Nat := 868294004923223244
def w157 : Nat := 18229458641612442636
def w158 : Nat := 281457796907004
def w159 : Nat := 18446463685359501564
def w160 : Nat := 1082331758844
def w161 : Nat := 6148913587429921876
def w162 : Nat := 14699974363705298124
def w163 : Nat := 18158791861047721212
def w164 : Nat := 17578393774649966592
def w165 : Nat := 192062347587246
def w166 : Nat := 12586998011477753856
def w167 : Nat := 11719107999768421026
def w168 : Nat := 18378344610675883788
def w169 : Nat := 18446743030032498444
def w170 : Nat := 12298955299560008366
def w171 : Nat := 18446462654567350284
def w172 : Nat := 3377751260921868
def w173 : Nat := 12297833797699415726
def w174 : Nat := 18374966910954569484
def w175 : Nat := 936480493413534732
def w176 : Nat := 17294087486712115440
def w177 : Nat := 18446743184651321136
def w178 : Nat := 280581623578416
def w179 : Nat := 18446462809186172976
def w180 : Nat := 12297847043378559674
def w181 : Nat := 3530593616420352048
def w182 : Nat := 12659248767391674286
def w183 : Nat := 18446479147241770764
def w184 : Nat := 1084258154755919628
def w185 : Nat := 6148914618222073156
def w186 : Nat := 264965122486524
def w187 : Nat := 18446726691976900656
def w188 : Nat := 57685860384829692
def w189 : Nat := 3689517697150995660
def w190 : Nat := 18374910784321932288
def w191 : Nat := 18446463633819894000
def w192 : Nat := 18379132960513182732
def w193 : Nat := 18379189035606212364
def w194 : Nat := 12321755047556786926
def w195 : Nat := 67555076758044924
def w196 : Nat := 18442296759627559728
def w197 : Nat := 67779377130163452
def w198 : Nat := 14770906264011328764
def w199 : Nat := 5859552896077615184
def w200 : Nat := 17578658688232845552
def w201 : Nat := 14754017507706719424
def w202 : Nat := 18446518884279202608
def w203 : Nat := 6148914669761680720
def w204 : Nat := 225382703877372
def w205 : Nat := 18446686954939468812
def w206 : Nat := 1085350949055099120
def w207 : Nat := 12297818344407081120
def w208 : Nat := 18374950366740541440
def w209 : Nat := 18389322289388977968
def w210 : Nat := 12321755099096394490
def w211 : Nat := 1030792151280
def w212 : Nat := 57421977594102012
def w213 : Nat := 4923916827594409028
def w214 : Nat := 5788621201930014800
def w215 : Nat := 16204198715729174752
def w216 : Nat := 18374403900871474942
def w217 : Nat := 1157442765409226768
def w218 : Nat := 17149969068787297792
def w219 : Nat := 18441958926089912302
def w220 : Nat := 18446725308997431022
def w221 : Nat := 289360691352306692
def w222 : Nat := 75058848482372
def w223 : Nat := 6148820867675914240
def w224 : Nat := 3617008641903833650
def w225 : Nat := 18446738554676574970
def w226 : Nat := 275951648832250
def w227 : Nat := 15914838024376868060
def w228 : Nat := 88304527626320
def w229 : Nat := 18446650250148948650
def w230 : Nat := 15987159432502824140
def w231 : Nat := 17723336826295808240
def w232 : Nat := 11574515958619894000
def w233 : Nat := 16927600444109941482
def w234 : Nat := 211930866303168
def w235 : Nat := 14757170082422194176
def w236 : Nat := 17361376567555522560
def w237 : Nat := 18229445395933298688
def w238 : Nat := 13245679143948
def w239 : Nat := 13455272147882261178
def w240 : Nat := 13511005043687472
def w241 : Nat := 52982716575792
def w242 : Nat := 14974187289516638208
def w243 : Nat := 6144129543616877892
def w244 : Nat := 17348130476094714048
def w245 : Nat := 18446743854666219468
def w246 : Nat := 12316969972951591662
def w247 : Nat := 18229710309516177648
def w248 : Nat := 3472540227093983472
def w249 : Nat := 12297904441321516782
def w250 : Nat := 3689292520605548544
def w251 : Nat := 13889366167627297008
def w252 : Nat := 6147507294877799760
def w253 : Nat := 3688504376926679856
def w254 : Nat := 18446744009285042160
def w255 : Nat := 281406257299440
def w256 : Nat := 12320347724212513530
def w257 : Nat := 18229670572478745804
def w258 : Nat := 14757382013288497344
def w259 : Nat := 12297917687000660730
def w260 : Nat := 1085086035472220160
def w261 : Nat := 14974412466062085324
def w262 : Nat := 13889326430589865164
def w263 : Nat := 14771750482783227084
def w264 : Nat := 17365863605790044400
def w265 : Nat := 17294086455919964160
def w266 : Nat := 1080880403494997760
def w267 : Nat := 9838263505978427528
def w268 : Nat := 8606510212828919664
def w269 : Nat := 12295014589755599520
def w270 : Nat := 18442520853841248000
def w271 : Nat := 8102099357864587376
def w272 : Nat := 12249977906276641280
def w273 : Nat := 18374742559042843392
def w274 : Nat := 922126094231669964
def w275 : Nat := 187647121205930
def w276 : Nat := 14699973487531969536
def w277 : Nat := 1085102528146640640
def w278 : Nat := 12297829381900372104
def w279 : Nat := 18446744073709538508
def w280 : Nat := 15407049418724145136
def w281 : Nat := 17721934949003622384
def w282 : Nat := 18446744072850558156
def w283 : Nat := 18442521884633386176
def w284 : Nat := 18374966859414948864
def w285 : Nat := 18379188984066604800
def w286 : Nat := 18446462603027755776
def w287 : Nat := 3689348813882916864
def w288 : Nat := 14699973488387620608
def w289 : Nat := 17577817561837401072
def w290 : Nat := 18446518678120772352
def w291 : Nat := 3689348814738567936
def w292 : Nat := 12297829379744598026
def w293 : Nat := 18446462603027805168
def w294 : Nat := 12259548201513691648
def w295 : Nat := 18389041707762057216
def w296 : Nat := 14754017508565516272
def w297 : Nat := 3544386989827568432
def w298 : Nat := 18446744069414584320
def w299 : Nat := 1085097073538172936
def w300 : Nat := 14974414673675275468
def w301 : Nat := 4278255360
def w302 : Nat := 6147507295450330992
def w303 : Nat := 18446744073709486080
def w304 : Nat := 18446462603027808000
def w305 : Nat := 18442521884633333760
def w306 : Nat := 18374966859414896640
def w307 : Nat := 18446742978492825600
def w308 : Nat := 3689348814741897216
def w309 : Nat := 14757395259826621644
def w310 : Nat := 2459565875921944576
def w311 : Nat := 855651072
def w312 : Nat := 18446742978492877824
def w313 : Nat := 18374966858559323904
def w314 : Nat := 858796848
def w315 : Nat := 12295014589183068288
def w316 : Nat := 18446744009285029056
def w317 : Nat := 12297829381900503178
def w318 : Nat := 18446462603027755824
def w319 : Nat := 280375465148160
def w320 : Nat := 14974415777431342284
def w321 : Nat := 18374686483949813760
def w322 : Nat := 1085102592520621068
def w323 : Nat := 858980352
def w324 : Nat := 14974415777481674700
def w325 : Nat := 1085102592570953484
def w326 : Nat := 281470681808844
def w327 : Nat := 3472328296278012720
def w328 : Nat := 17361641481188733936
def w329 : Nat := 14974415777481870540
def w330 : Nat := 1085102592571149324
def w331 : Nat := 3472328296278208560
def w332 : Nat := 17361641481188929776
def w333 : Nat := 13889313185769518064
def w334 : Nat := 14757395259826438140
def w335 : Nat := 13902880265047438320
def w336 : Nat := 17577761486744371440
def w337 : Nat := 56075093029632
def w338 : Nat := 13902824190810059760
def w339 : Nat := 18446518678120759296
def w340 : Nat := 14771525307093417984
def w341 : Nat := 12297829381902600362
def w342 : Nat := 3688504376067883008
def w343 : Nat := 18389322302270537472
def w344 : Nat := 4092654576
def w345 : Nat := 17577817557744746496
def w346 : Nat := 3689348801857008432
def w347 : Nat := 18446730810850541568
def w348 : Nat := 4294964208
def w349 : Nat := 14758239683897969868
def w350 : Nat := 18446744069616893952
def w351 : Nat := 17577830816308789248
def w352 : Nat := 18446730815145443328
def w353 : Nat := 868913257400696832
def w354 : Nat := 18442521884617670400
def w355 : Nat := 864704326872923904
def w356 : Nat := 3689348814741713712
def w357 : Nat := 14758239696782675148
def w358 : Nat := 71776123356119040
def w359 : Nat := 12297829382461893120
def w360 : Nat := 281470681808640
def w361 : Nat := 13902824189954408688
def w362 : Nat := 17577814263302516976
def w363 : Nat := 14771581381330809600
def w364 : Nat := 71832194170958592
def w365 : Nat := 17361644779673285616
def w366 : Nat := 14771525306237779968
def w367 : Nat := 14771750699242894080
def w368 : Nat := 71777215133528832
def w369 : Nat := 280594508480256
def w370 : Nat := 14771749606609846272
def w371 : Nat := 17361644779723617264
def w372 : Nat := 17577817561837400304
def w373 : Nat := 17577817561787069424
def w374 : Nat := 17577814263302517744
def w375 : Nat := 18442521880339415040
def w376 : Nat := 4294954188
def w377 : Nat := 71776999529499852
def w378 : Nat := 71776123356184320
def w379 : Nat := 14700029562624999168
def w380 : Nat := 18446744070273564672
def w381 : Nat := 18389322079807930368
def w382 : Nat := 3684563667120042752
def w383 : Nat := 15987159433075477708
def w384 : Nat := 4293984240
def w385 : Nat := 18442505391958978800
def w386 : Nat := 18374966855136706560
def w387 : Nat := 17361657973812822000
def w388 : Nat := 18374686483949879040
def w389 : Nat := 14757395259823292364
def w390 : Nat := 4294901760
def w391 : Nat := 18374966855136771840
def w392 : Nat := 18374966858559310848
def w393 : Nat := 6124988953708754688
def w394 : Nat := 15982393050165739468
def w395 : Nat := 3689330050029780992
def w396 : Nat := 14973571339666640844
def w397 : Nat := 18374686483949826816
def w398 : Nat := 18442521883774602432
def w399 : Nat := 18442241509168251120
def w400 : Nat := 14757398557502525388
def w401 : Nat := 3688501078391795760
def w402 : Nat := 72056494543077120
def w403 : Nat := 14974415764596969420
def w404 : Nat := 3472331594762564400
def w405 : Nat := 3473172721158008880
def w406 : Nat := 71777215146898380
def w407 : Nat := 3689348814741910272
def w408 : Nat := 1085102592571150080
def w409 : Nat := 14757395259809922816
def w410 : Nat := 18446462603011031040
def w411 : Nat := 3689292520605561600
def w412 : Nat := 14771750701826559180
def w413 : Nat := 3674993371886334720
def w414 : Nat := 1085102541031542528
def w415 : Nat := 3689348595698578176
def w416 : Nat := 18446518897164091392
def w417 : Nat := 14757170083281174528
def w418 : Nat := 14757395208287027184
def w419 : Nat := 14771750688941657340
def w420 : Nat := 3675837796813320960
def w421 : Nat := 18442240478376099840
def w422 : Nat := 1085097030588500480
def w423 : Nat := 15987722382456376524
def w424 : Nat := 18446744070846873600
def w425 : Nat := 18445899635035524300
def w426 : Nat := 4294914864
def w427 : Nat := 18446744072850702336
def w428 : Nat := 17361641480329937088
def w429 : Nat := 17578661999652434928
def w430 : Nat := 3689348800998014976
def w431 : Nat := 858993456
def w432 : Nat := 14757395259826634748
def w433 : Nat := 17365615184881585920
def w434 : Nat := 12297829379777497600
def w435 : Nat := 14757395258954271744
def w436 : Nat := 18374966855136710400
def w437 : Nat := 3688504376923534080
def w438 : Nat := 3472328296274866944
def w439 : Nat := 281264523378636
def w440 : Nat := 14916202344738782976
def w441 : Nat := 71776119077994240
def w442 : Nat := 3689348594839597824
def w443 : Nat := 3472328296278209328
def w444 : Nat := 1085102592571146240
def w445 : Nat := 14974415777431538892
def w446 : Nat := 3689348595698565120
def w447 : Nat := 18432388629994982604
def w448 : Nat := 14355443711226624
def w449 : Nat := 14771750702678867916
def w450 : Nat := 1085097073538173440
def w451 : Nat := 15987159432505052364
def w452 : Nat := 12297829382470806152
def w453 : Nat := 14771750701823216844
def w454 : Nat := 868926511872150540
def w455 : Nat := 12297266423929547432
def w456 : Nat := 4294770684
def w457 : Nat := 216176080698999552
def w458 : Nat := 18374963560880077824
def w459 : Nat := 12297829382439348392
def w460 : Nat := 18445896337359437052
def w461 : Nat := 217020505629328128
def w462 : Nat := 18229726853730205692
def w463 : Nat := 18230567980125650172
def w464 : Nat := 217020518514033408
def w465 : Nat := 18229723555245654012
def w466 : Nat := 217020518514229248
def w467 : Nat := 18229723555245849852
def w468 : Nat := 12258985242972432928
def w469 : Nat := 4281401136
def w470 : Nat := 14916149568230969088
def w471 : Nat := 18374739260507959296
def w472 : Nat := 18446744073706209228
def w473 : Nat := 18388250265551646768
def w474 : Nat := 14974414888423640832
def w475 : Nat := 3472555895134682928
def w476 : Nat := 4291624908
def w477 : Nat := 18432372086636605632
def w478 : Nat := 17348147020308742092
def w479 : Nat := 17348130476347162572
def w480 : Nat := 1085102592318504960
def w481 : Nat := 1085102579686248204
def w482 : Nat := 17361658025352429564
def w483 : Nat := 17361641481390850044
def w484 : Nat := 281255930036172
def w485 : Nat := 18432388630850568192
def w486 : Nat := 18432388626559074252
def w487 : Nat := 18432107379212222412
def w488 : Nat := 3674937296789962752
def w489 : Nat := 3674993371027341312
def w490 : Nat := 18446744070270235392
def w491 : Nat := 14771750698387243008
def w492 : Nat := 18446744073456906480
def w493 : Nat := 17577549349719638016
def w494 : Nat := 18446730815145505776
def w495 : Nat := 268212117763056
def w496 : Nat := 868913253308104704
def w497 : Nat := 18446744073507238896
def w498 : Nat := 868926511669837824
def w499 : Nat := 18446744073692839680
def w500 : Nat := 71777214277877760
def w501 : Nat := 18446462598732840960
def w502 : Nat := 281470681743360
def w503 : Nat := 18432332555757604044
def w504 : Nat := 1085089334007104256
def w505 : Nat := 14757451334060670924
def w506 : Nat := 17577817561787068656
def w507 : Nat := 1085102592368837376
def w508 : Nat := 3674990073348108288
def w509 : Nat := 14771737443262513392
def w510 : Nat := 4543906625191097088
def w511 : Nat := 3458820589718876928
def w512 : Nat := 4543919883552830208
def w513 : Nat := 3458817291234325248
def w514 : Nat := 18446518674681508608
def w515 : Nat := 56075948667648
def w516 : Nat := 3674993371882979328
def w517 : Nat := 14771750701826506752
def w518 : Nat := 3674993375322256128
def w519 : Nat := 3674993371027354368
def w520 : Nat := 3675218767471719168
def w521 : Nat := 3674937296789975808
def w522 : Nat := 18442465603381939392
def w523 : Nat := 1080877104960113664
def w524 : Nat := 17365810674613076172
def w525 : Nat := 17294089754454848256
def w526 : Nat := 17361588498674470092
def w527 : Nat := 18442518586098515184
def w528 : Nat := 17365863657329651964
def w529 : Nat := 18446687779556477952
def w530 : Nat := 18446687775294947532
def w531 : Nat := 18374910784338644172
def w532 : Nat := 12297829382473025672
def w533 : Nat := 17361641481391045884
def w534 : Nat := 18374966855136719616
def w535 : Nat := 17510259238084079616
def w536 : Nat := 864707621330882304
def w537 : Nat := 18389322083230547712
def w538 : Nat := 1081724828425326336
def w539 : Nat := 18226349102469283824
def w540 : Nat := 1085102592369033216
def w541 : Nat := 18374966855992344576
def w542 : Nat := 14754073788958179312
def w543 : Nat := 4554000141936430848
def w544 : Nat := 18446479095702163200
def w545 : Nat := 4557377905880137728
def w546 : Nat := 14757450457887342336
def w547 : Nat := 18446742974197923840
def w548 : Nat := 4294967040
def w549 : Nat := 14757451553090633472
def w550 : Nat := 3689292524028165888
def w551 : Nat := 3746714511071182848
def w552 : Nat := 18422818335609126792
def w553 : Nat := 18446650250148939912
def w554 : Nat := 6148820868248567808
def w555 : Nat := 18379189048490131200
def w556 : Nat := 17294086456171626240
def w557 : Nat := 18446479160126668800
def w558 : Nat := 17294086455970296576
def w559 : Nat := 1085102592570167040
def w560 : Nat := 17361641481390063600
def w561 : Nat := 18446463698244403200
def w562 : Nat := 18446742978476179200
def w563 : Nat := 280379743338240
def w564 : Nat := 71777214294589440
def w565 : Nat := 17361641481391042800
def w566 : Nat := 18374966859431673600
def w567 : Nat := 18374967954631622400
def w568 : Nat := 281470681795788
def w569 : Nat := 16492674420480
def w570 : Nat := 17294102948594384640
def w571 : Nat := 18379189048490917644
def w572 : Nat := 18446479160126671884
def w573 : Nat := 71776119933566976
def w574 : Nat := 71777214291247308
def w575 : Nat := 18446463698244403404
def w576 : Nat := 18446742978489548544
def w577 : Nat := 280376320786176
def w578 : Nat := 71777214294589644
def w579 : Nat := 12297829381900380842
def w580 : Nat := 18374966859418304256
def w581 : Nat := 18374967954631622604
def w582 : Nat := 18374742559042830336
def w583 : Nat := 18389098001898405888
def w584 : Nat := 18446744073692774400
def w585 : Nat := 14757394383653306112
def w586 : Nat := 18446744073709551360
def w587 : Nat := 3689573114255048448
def w588 : Nat := 18446744069414649600
def w589 : Nat := 65280
def w590 : Nat := 3746769709148602368
def w591 : Nat := 18446744069431296000
def w592 : Nat := 3689348818161172224
def w593 : Nat := 14757395259826569216
def w594 : Nat := 18446743197536222976
def w595 : Nat := 18446686903399874304
def w596 : Nat := 224300372131584
def w597 : Nat := 71776338121261056
def w598 : Nat := 18432387754680647424
def w599 : Nat := 3675217671399472896
def w600 : Nat := 18446726485818470400
def w601 : Nat := 1148435428713435120
def w602 : Nat := 1152656522572926720
def w603 : Nat := 17365862574997893120
def w604 : Nat := 720586935663331840
def w605 : Nat := 18446650207199275680
def w606 : Nat := 6151635617443676160
def w607 : Nat := 3688448095675219968
def w608 : Nat := 56281251459888
def w609 : Nat := 14758014507352522752
def w610 : Nat := 18446744070273381168
def w611 : Nat := 67835400683585520
def w612 : Nat := 12297829339523361440
def w613 : Nat := 4294967280
def w614 : Nat := 14757451540219101180
def w615 : Nat := 12297829382472379040
def w616 : Nat := 18446462603027808240
def w617 : Nat := 18446462598733824000
def w618 : Nat := 18442521880339480560
def w619 : Nat := 1080863910820577280
def w620 : Nat := 3689295819140432640
def w621 : Nat := 17365598692207165440
def w622 : Nat := 18446744069666246400
def w623 : Nat := 281470681747200
def w624 : Nat := 3689348813933249280
def w625 : Nat := 14757395259017973708
def w626 : Nat := 17361377598347673840
def w627 : Nat := 1080880403494993920
def w628 : Nat := 17365863670214492160
def w629 : Nat := 1080880407538241280
def w630 : Nat := 1080880403243339520
def w631 : Nat := 14699976786066853632
def w632 : Nat := 72041032660807920
def w633 : Nat := 4294963440
def w634 : Nat := 18432385332315749580
def w635 : Nat := 18446727516593909760
def w636 : Nat := 18446727512332370160
def w637 : Nat := 3689348814741909552
def w638 : Nat := 18374966859414958080
def w639 : Nat := 14757395259826633980
def w640 : Nat := 14916146269696084992
def w641 : Nat := 18216215848686518220
def w642 : Nat := 3689348813933445120
def w643 : Nat := 18374966855388364800
def w644 : Nat := 1085366410937368320
def w645 : Nat := 17361658038221602560
def w646 : Nat := 1085086039498817280
def w647 : Nat := 12295014589745113600
def w648 : Nat := 18442240478360371200
def w649 : Nat := 281406257299200
def w650 : Nat := 1080880407521591040
def w651 : Nat := 1080863914847109120
def w652 : Nat := 18446479095702224640
def w653 : Nat := 16492674481920
def w654 : Nat := 17365598688180633600
def w655 : Nat := 18446727516610560000
def w656 : Nat := 18374950366740480000
def w657 : Nat := 71777149870080000
def w658 : Nat := 18442505391943188480
def w659 : Nat := 17361641477096079360
def w660 : Nat := 1085102532188962560
def w661 : Nat := 17361657969770561280
def w662 : Nat := 17365863601763450880
def w663 : Nat := 17361641481374334720
def w664 : Nat := 12297829379778152970
def w665 : Nat := 18374966859430690800
def w666 : Nat := 18374966855388368640
def w667 : Nat := 18446462603027804400
def w668 : Nat := 18374686483949875200
def w669 : Nat := 18374686483965604080
def w670 : Nat := 18446742974450568960
def w671 : Nat := 280379507408880
def w672 : Nat := 71776123104522480
def w673 : Nat := 18433233068665667532
def w674 : Nat := 18446691090992975052
def w675 : Nat := 3472275313561632768
def w676 : Nat := 3675837809698026240
def w677 : Nat := 18216212550201966540
def w678 : Nat := 3689295832025333760
def w679 : Nat := 18374702976624230400
def w680 : Nat := 18378925165699399680
def w681 : Nat := 17361640450598895360
def w682 : Nat := 1085366475109236480
def w683 : Nat := 1152656586745774080
def w684 : Nat := 1084254856221035532
def w685 : Nat := 4293980400
def w686 : Nat := 3689348814738554880
def w687 : Nat := 1085102592570163200
def w688 : Nat := 72057589743025920
def w689 : Nat := 18446463698227691520
def w690 : Nat := 17578661986767729648
def w691 : Nat := 18446742974214635520
def w692 : Nat := 18446742974197989120
def w693 : Nat := 12297829382473034240
def w694 : Nat := 14757395259826634700
def w695 : Nat := 17361641481391046640
def w696 : Nat := 868085372591804172
def w697 : Nat := 4042326000
def w698 : Nat := 1085102592318508800
def w699 : Nat := 3689348813882929920
def w700 : Nat := 14757395258967654348
def w701 : Nat := 17361641481138405360
def w702 : Nat := 868926498987248652
def w703 : Nat := 3689348813886259200
def w704 : Nat := 1085102592319488000
def w705 : Nat := 18374967954631557120
def w706 : Nat := 71777218556133120
def w707 : Nat := 18446650250148948480
def w708 : Nat := 6148820867687055360
def w709 : Nat := 3689292520602206208
def w710 : Nat := 18446518897164104448
def w711 : Nat := 56294136361728
def w712 : Nat := 14757170082425536512
def w713 : Nat := 14757451553104003020
def w714 : Nat := 17361658038237331440
def w715 : Nat := 868082074107252492
def w716 : Nat := 13889313185112050880
def w717 : Nat := 1085086035472224000
def w718 : Nat := 3689292739648880640
def w719 : Nat := 3689348595695235840
def w720 : Nat := 14757451334916308940
def w721 : Nat := 17578661999652630768
def w722 : Nat := 14699973487531982592
def w723 : Nat := 17294086455919968000
def w724 : Nat := 18432388630850620620
def w725 : Nat := 18442521884633395440
def w726 : Nat := 17365863670214553840
def w727 : Nat := 868082074107448332
def w728 : Nat := 14699973488387607552
def w729 : Nat := 17294086456171622400
def w730 : Nat := 1080880403495980800
def w731 : Nat := 18432388629994995660
def w732 : Nat := 18442521884381741040
def w733 : Nat := 3674993590926324480
def w734 : Nat := 18432332555757617100
def w735 : Nat := 18446744073659022588
def w736 : Nat := 18432107379212156928
def w737 : Nat := 18432388626559008768
def w738 : Nat := 18446687775278235648
def w739 : Nat := 18446462602168762368
def w740 : Nat := 18446744073708568560
def w741 : Nat := 18378908608601456640
def w742 : Nat := 251662080
def w743 : Nat := 1081144286285725440
def w744 : Nat := 18446744073709547760
def w745 : Nat := 18374702976624234240
def w746 : Nat := 18446744069667225600
def w747 : Nat := 1085086039514480640
def w748 : Nat := 4042322160
def w749 : Nat := 17361640450346250240
def w750 : Nat := 18446463693949501440
def w751 : Nat := 18446462598749552640
def w752 : Nat := 18446687778714209484
def w753 : Nat := 14757451553103989964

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

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(51,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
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

def s2_T : Nat := 13599952493558414524
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (85,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(85,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,128]
def s2_QM : List Nat := [1,2,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 205479868372746970
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (255,4,[1,0,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(13107,4,[0,3,2],false),(255,4,[1,0,2],false),(43690,3,[3,2,1],true)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(3,0,1)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,6,7,9],[0,2,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,64,128,512]
def s4_QM : List Nat := [1,4,32,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,0,5,4,3,1,6]]
def s4_d_3 : List (List Nat) := [[w3,w0,w2,w4],[w5,w3,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w3,w0,w2,w6],[w7,w0,w1,w2,w6],[w5,w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 9 [9682633472]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 14 [6187979222877745632,30]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12388465707974437868
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(1,0,1)]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,6,7,8,9,11,13,15],[0,1,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,64,128,256,512,2048,8192,32768]
def s5_QM : List Nat := [1,2,16,1024,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[3,1,5,4,2,0,6]]
def s5_d_3 : List (List Nat) := [[w8,w1,w9,w6],[w0,w9,w6,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w1,w9,w6],[w0,w1,w2,w6,w10],[w11,w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 8 [8891936996]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 14 [16168240481300418129,1]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 49254530343173308
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1431655765,6,[1,3,2,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (168430090,3,[1,4,3],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (572662306,3,[2,4,3],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (1145324612,3,[4,2,3],true) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (85,3,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1431655765,6,[1,3,2,4],false),(16711935,6,[0,1,4,2],false),(3233857728,3,[0,3,4],false),(168430090,3,[1,4,3],false),(572662306,3,[2,4,3],false),(1145324612,3,[4,2,3],true),(3342387,3,[0,2,4],false),(85,3,[1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,1,3)]),(6,[]),(1,[(1,1,2)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(2,[]),(3,[]),(4,[]),(7,[]),(0,[(2,0,1),(2,0,2)]),(5,[]),(1,[(1,1,3),(1,1,2)]),(1,[(3,1,3)]),(0,[(2,0,1),(1,3,4)]),(1,[(1,1,2),(3,0,4)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7,10,11,12,13,14,15,17,18,19,21,23],[0,1,6,8,9,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608]
def s7_QM : List Nat := [1,2,64,256,512,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 18 18 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[11,8,10,9,3,13,2,1,4,0,15,17,14,5,18,7],[51,19,49,172,20,21,204,22,43,47,77,231,24,65,119,132],[26,30,32,38,54,56,62,103,106,108,109,110,117,133,142,171],[174,23,28,35,40,42,44,50,55,60,63,64,67,68,69,72],[91,95,96,100,101,102,105,107,118,126,127,131,140,141,143,144],[6,294,311,25,27,29,33,34,37,41,45,46,57,58,61,73],[74,75,78,81,83,85,86,88,90,92,94,98,99,111,113,115],[116,120,121,122,124,128,129,130,134,135,139,146,164,178,179,196],[201,218,221,230,261,293,388,31,36,39,53,66,76,80,82,87],[89,104,112,114,123,125,136,137,138,145,150,153,154,165,173,183],[186,188,189,190,199,202,216,217,264,268,275,277,284,321,396,48],[52,59,70,16,71,79,84,93,97,152,155,159,160,162,167,175],[187,191,192,193,194,197,198,203,207,213,219,220,222,223,224,225],[229,251,252,262,263,265,276,278,279,280,281,282,285,287,288,305],[12,147,148,149,151,157,158,161,166,168,169,170,176,177,184,185],[200,205,206,208,209,210,211,212,215,226,232,233,236,237,238,240],[241,242,245,246,247,248,249,250,253,254,255]]
def s7_d_3 : List (List Nat) := [[w12,w9,w13,w14],[w15,w12,w9,w14],[w16,w12,w17,w14],[w18,w0,w6,w19],[w20,w0,w21,w14],[w22,w2,w6,w19],[w20,w23,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 7 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w24,w9,w6,w13,w14],[w12,w1,w2,w13,w14],[w12,w17,w9,w6,w14],[w12,w17,w9,w14],[w16,w17,w24,w6,w14],[w15,w12,w1,w2,w14],[w16,w12,w0,w2,w14],[w12,w0,w2,w14,w25],[w26,w12,w2,w14,w27],[w12,w0,w2,w28,w27],[w29,w0,w1,w2,w14],[w30,w0,w1,w2,w31],[w30,w32,w0,w2,w14],[w33,w30,w1,w2,w14],[w34,w1,w2,w13,w14],[w20,w35,w0,w2,w14],[w36,w37,w1,w2,w14],[w38,w36,w1,w2,w14],[w39,w1,w2,w40,w14],[w20,w2,w9,w40,w14],[w2,w9,w41,w40,w14],[w42,w1,w2,w40,w14],[w1,w2,w43,w40,w14],[w16,w44,w1,w2,w40],[w2,w6,w45,w14,w27],[w1,w6,w45,w14,w46],[w44,w1,w2,w45,w14],[w47,w1,w2,w40,w14],[w20,w32,w2,w40,w14],[w48,w1,w2,w40,w14],[w30,w1,w2,w40,w31],[w33,w20,w1,w2,w14],[w49,w1,w2,w50,w40],[w38,w51,w1,w2,w14],[w1,w2,w6,w52,w14],[w53,w39,w1,w2,w14],[w53,w54,w2,w6,w14],[w53,w55,w2,w9,w19],[w53,w55,w2,w9,w56],[w16,w53,w55,w2,w14],[w57,w53,w58,w2,w14],[w59,w2,w6,w14,w27],[w59,w1,w6,w14,w46],[w60,w59,w1,w6,w14],[w53,w55,w2,w14,w25],[w53,w32,w2,w61,w14],[w53,w55,w32,w14,w46],[w60,w53,w55,w32,w14],[w32,w2,w6,w62,w14],[w53,w20,w32,w2,w14],[w53,w1,w2,w63,w19],[w53,w1,w64,w2,w56],[w55,w1,w2,w65,w14],[w55,w1,w2,w65,w19],[w55,w2,w62,w14],[w53,w55,w66,w2,w14],[w53,w55,w2,w67,w14],[w55,w1,w2,w68,w14],[w53,w1,w2,w69,w14],[w53,w1,w2,w70,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 7) (nx := s7_x_3) (decHints s7_P 25 [13382922460373061179,792827177853782454,11]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w51,w1,w2,w68,w14],[w38,w1,w2,w68,w14],[w71,w1,w2,w6,w72],[w39,w0,w1,w2,w72],[w1,w2,w6,w73,w14],[w74,w39,w1,w2,w14],[w75,w39,w1,w2,w14],[w16,w76,w1,w6,w14],[w77,w2,w9,w6,w19],[w78,w2,w9,w6,w19],[w0,w79,w9,w6,w19],[w80,w0,w9,w6,w19],[w20,w0,w2,w9,w19],[w16,w55,w44,w0,w2],[w81,w20,w0,w9,w14],[w33,w20,w2,w9,w14],[w82,w20,w0,w9,w14],[w81,w0,w9,w41,w14],[w16,w81,w44,w0,w1],[w83,w42,w1,w2,w14],[w84,w76,w1,w6,w14],[w0,w1,w2,w85,w14],[w15,w2,w6,w14,w27],[w15,w1,w6,w14,w46],[w60,w15,w1,w6,w14],[w15,w1,w2,w14,w86],[w76,w1,w2,w85,w14],[w76,w1,w6,w14,w87],[w60,w76,w6,w14,w27],[w57,w76,w6,w14,w46],[w57,w60,w76,w6,w14],[w32,w0,w6,w19,w46],[w60,w32,w0,w6,w19],[w32,w77,w2,w6,w19],[w32,w0,w6,w19,w88],[w89,w32,w0,w6,w19],[w20,w32,w0,w2,w19],[w32,w2,w6,w90,w14],[w60,w20,w32,w0,w14],[w91,w20,w32,w2,w14],[w33,w20,w32,w2,w14],[w20,w32,w0,w92,w14],[w20,w78,w1,w2,w14],[w0,w93,w2,w6,w19],[w20,w77,w1,w2,w19],[w20,w78,w1,w2,w19],[w42,w0,w1,w2,w19],[w0,w1,w2,w94,w19],[w91,w20,w1,w2,w19],[w33,w20,w1,w2,w19],[w20,w95,w1,w2,w19],[w20,w96,w1,w2,w19],[w97,w2,w6,w14,w27],[w20,w0,w98,w2,w14],[w20,w0,w99,w2,w14],[w20,w0,w1,w2,w31],[w33,w20,w1,w2,w31],[w33,w20,w1,w2,w100],[w20,w0,w1,w2,w72],[w20,w1,w2,w101,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 7) (nx := s7_x_3) (decHints s7_P 12 [13596871636552563377,1024]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2 : List (List Nat) := [[w51,w0,w1,w102,w14],[w1,w97,w6,w14,w46],[w44,w1,w97,w2,w14],[w51,w103,w1,w2,w14],[w51,w1,w2,w104,w14],[w105,w106,w1,w2,w14],[w105,w107,w1,w2,w14],[w51,w0,w1,w2,w72],[w51,w1,w108,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 7) (nx := s7_x_3) (decHints s7_P 0 []) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := ((s7_d_4_0 ++ s7_d_4_1) ++ s7_d_4_2)
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append s7_l_4_0 s7_l_4_1) s7_l_4_2)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 129 = s7_d_4.length := rfl
def s7_d_5_0 : List (List Nat) := [[w12,w109,w1,w2,w14],[w76,w1,w2,w6,w14],[w1,w24,w2,w6,w13,w14],[w17,w24,w9,w6,w14],[w12,w17,w1,w2,w6,w14],[w12,w17,w1,w2,w14],[w12,w1,w2,w40,w14],[w12,w0,w2,w9,w6,w14],[w12,w0,w2,w9,w14],[w110,w0,w2,w9,w6,w14],[w16,w0,w24,w2,w6,w14],[w0,w24,w2,w6,w14,w25],[w12,w32,w0,w2,w6,w14],[w12,w32,w0,w2,w14],[w110,w32,w0,w2,w6,w14],[w12,w0,w2,w14,w27],[w57,w111,w0,w2,w6,w14],[w57,w12,w0,w2,w14],[w112,w0,w1,w2,w6,w14],[w112,w0,w1,w2,w14],[w113,w0,w1,w2,w6,w14],[w113,w0,w1,w2,w6],[w0,w1,w2,w6,w114,w14],[w0,w1,w2,w114,w14],[w0,w1,w2,w6,w14,w115],[w110,w12,w0,w1,w2,w14],[w26,w12,w1,w2,w14],[w12,w0,w1,w2,w14,w28],[w116,w12,w0,w1,w2,w14],[w96,w1,w2,w6,w14],[w117,w0,w1,w2,w14],[w0,w1,w2,w6,w14,w118],[w119,w0,w1,w6,w14,w46],[w57,w0,w2,w120,w6,w14],[w0,w1,w2,w6,w14,w121],[w0,w1,w2,w6,w122,w14],[w0,w1,w2,w6,w14,w123],[w0,w124,w1,w6,w125,w14],[w1,w2,w126,w40,w14],[w0,w1,w2,w6,w31],[w32,w0,w2,w6,w14,w127],[w30,w0,w1,w2,w14],[w109,w0,w9,w6,w125,w14],[w16,w109,w0,w2,w6,w14],[w109,w0,w2,w6,w14,w25],[w32,w109,w0,w6,w14,w46],[w66,w109,w0,w2,w6,w14],[w109,w0,w2,w67,w6,w14],[w51,w109,w0,w1,w2,w14],[w1,w2,w128,w6,w13,w14],[w34,w17,w1,w2,w6,w14],[w34,w1,w2,w40,w14],[w34,w0,w1,w9,w6,w14],[w16,w0,w1,w128,w6,w14],[w0,w1,w128,w6,w14,w87],[w34,w129,w0,w1,w6,w14],[w60,w0,w130,w1,w6,w14],[w49,w0,w1,w2,w6],[w131,w34,w1,w2,w6,w14],[w37,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 180 [4265226804670828036,12365545524892419179,1360770063273774257,8526923678460686,5986754720855876147,14635623581257621811,1288692454633512732,16181985141959039007,2314885521972801041,2689305545467290453,6643653936251276882,14996476658772472322,2234035476776488535,14199297806710107162,2170981687970219350,136399589270016]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w132,w0,w1,w2,w14],[w0,w1,w2,w6,w14,w133],[w35,w0,w2,w6,w14,w27],[w35,w0,w1,w6,w14,w46],[w60,w35,w0,w1,w6,w14],[w1,w2,w13,w40,w14],[w1,w2,w6,w13,w134,w14],[w0,w1,w9,w6,w13,w14],[w129,w0,w1,w6,w13,w14],[w36,w17,w0,w1,w2,w14],[w37,w1,w2,w6,w14,w135],[w36,w0,w1,w2,w14,w135],[w36,w0,w1,w2,w14],[w16,w17,w0,w1,w6,w14],[w17,w0,w1,w6,w14,w87],[w0,w136,w1,w2,w6,w14],[w20,w17,w0,w1,w2,w14],[w51,w17,w0,w1,w2,w14],[w17,w37,w1,w6,w14,w46],[w51,w17,w0,w1,w14,w46],[w1,w2,w6,w40,w14,w137],[w138,w1,w6,w40,w14,w46],[w44,w138,w1,w2,w40,w14],[w2,w9,w6,w40,w14,w27],[w57,w2,w9,w6,w40,w14],[w1,w2,w6,w40,w14,w139],[w16,w1,w2,w6,w40,w14],[w44,w1,w2,w9,w40,w14],[w1,w2,w6,w45,w14],[w1,w2,w6,w40,w14,w25],[w32,w2,w6,w40,w14,w27],[w32,w1,w6,w40,w14,w46],[w60,w32,w1,w6,w40,w14],[w44,w32,w1,w2,w40,w14],[w1,w2,w6,w40,w14,w87],[w44,w129,w1,w2,w40,w14],[w1,w2,w6,w40,w31],[w66,w1,w2,w6,w40,w14],[w20,w1,w2,w40,w14,w27],[w20,w1,w2,w40,w14],[w33,w1,w2,w6,w14,w27],[w33,w1,w2,w6,w14],[w1,w2,w67,w6,w40,w14],[w1,w2,w41,w40,w14],[w49,w1,w2,w6,w40],[w140,w1,w2,w6,w40,w14],[w51,w1,w2,w40,w14,w46],[w51,w1,w2,w40,w14],[w38,w1,w2,w6,w14,w46],[w38,w1,w2,w6,w14],[w1,w93,w2,w6,w40,w14],[w1,w2,w141,w40,w14],[w53,w1,w2,w6,w14,w137],[w53,w138,w2,w9,w6,w14],[w53,w138,w1,w6,w14,w46],[w60,w53,w138,w1,w6,w14],[w53,w55,w2,w9,w14],[w57,w53,w2,w9,w6,w14],[w53,w58,w1,w2,w14],[w16,w53,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 152 [16149383803984548128,54588614024103875,12822563749127588895,17415669405345648133,2236549648863511505,4774901006904205070,15789672292178412733,5183889684694089008,1044843566174625824,6318744550919830815,923238896622378549,16151512315303320382,11309928824761753136,17663870755200454224,5332835109056274]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2 : List (List Nat) := [[w59,w1,w2,w6,w14],[w53,w1,w2,w6,w14,w25],[w53,w32,w129,w2,w6,w14],[w53,w55,w32,w2,w14],[w53,w32,w2,w6,w14,w27],[w53,w32,w1,w6,w14,w46],[w60,w53,w32,w1,w6,w14],[w53,w1,w2,w61,w14],[w53,w1,w2,w6,w14,w87],[w53,w55,w1,w2,w63,w14],[w53,w55,w1,w64,w2,w14],[w53,w55,w1,w2,w14,w19],[w53,w55,w1,w2,w19],[w53,w55,w1,w2,w56],[w53,w55,w2,w14,w27],[w57,w53,w55,w2,w14],[w53,w55,w1,w2,w14,w46],[w60,w53,w55,w1,w2,w14],[w1,w2,w6,w62,w14],[w53,w1,w142,w2,w6,w14],[w53,w66,w1,w2,w6,w14],[w53,w20,w1,w2,w14],[w53,w1,w2,w67,w6,w14],[w53,w1,w102,w2,w6,w14],[w1,w2,w6,w68,w14,w46],[w1,w2,w6,w68,w14],[w60,w53,w1,w2,w6,w46],[w53,w51,w1,w2,w14,w46],[w53,w51,w1,w2,w14],[w143,w0,w2,w9,w6,w14],[w144,w0,w1,w2,w6,w14],[w145,w0,w1,w2,w6,w14],[w146,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w25],[w60,w32,w0,w1,w6,w14],[w0,w138,w1,w6,w14,w87],[w0,w1,w2,w6,w14,w87],[w60,w0,w1,w6,w147,w14],[w0,w1,w2,w6,w14,w72],[w0,w1,w2,w6,w72],[w148,w0,w1,w6,w14,w46],[w148,w44,w0,w1,w2,w14],[w149,w1,w2,w6,w14],[w39,w0,w1,w2,w6,w14],[w39,w0,w1,w2,w14],[w54,w0,w1,w6,w14],[w16,w0,w138,w1,w6,w14],[w54,w0,w2,w6,w14],[w0,w138,w93,w6,w14],[w76,w1,w9,w6,w14],[w16,w32,w0,w1,w6,w14],[w0,w2,w9,w6,w61,w14],[w0,w2,w9,w6,w14,w87],[w16,w0,w2,w6,w10,w14],[w150,w0,w2,w9,w6,w14],[w0,w1,w2,w9,w6,w19],[w0,w1,w2,w9,w6,w56],[w0,w2,w151,w9,w6,w14],[w55,w0,w2,w9,w6,w19],[w0,w2,w9,w6,w14,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 204 [11293958035605026276,1093184480075952125,17720838733351613120,1105067658988171008,9257131606744720930,2374005579795918850,2526277363242487842,5827803119267883712,1009410150781559855,5931257296182243362,16159179407273972418,9504137890107428432,8282136964714532696,8282131256083623680,2311244790085562848,1189781593391055892,5715020588541424479,3694096596086552879,1217113402398270364,2464975531699151137,4751351077]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_3 : List (List Nat) := [[w0,w2,w9,w6,w19],[w152,w0,w2,w9,w6,w14],[w55,w0,w2,w9,w6,w56],[w55,w0,w2,w6,w14,w139],[w16,w55,w0,w2,w6,w14],[w55,w44,w0,w2,w9,w14],[w57,w0,w2,w9,w6,w14],[w153,w0,w1,w2,w6,w14],[w96,w2,w9,w6,w14],[w81,w0,w9,w6,w14,w27],[w0,w142,w9,w6,w14],[w58,w0,w2,w6,w14,w27],[w20,w0,w2,w9,w6,w14],[w20,w0,w2,w9,w14],[w0,w1,w2,w154,w6,w14],[w57,w0,w2,w154,w6,w14],[w0,w2,w154,w9,w6,w14],[w0,w2,w9,w6,w41,w14],[w57,w0,w9,w6,w125,w14],[w57,w81,w0,w9,w6,w14],[w57,w0,w2,w6,w155,w14],[w57,w58,w0,w2,w6,w14],[w16,w0,w1,w6,w125,w14],[w81,w0,w1,w6,w14,w139],[w16,w81,w0,w1,w6,w14],[w81,w44,w0,w1,w9,w14],[w156,w0,w2,w9,w6,w14],[w84,w0,w1,w2,w6,w14],[w0,w1,w2,w157,w6,w14],[w158,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w159],[w160,w0,w1,w2,w6,w14],[w58,w44,w0,w1,w2,w14],[w16,w0,w1,w2,w6,w14],[w161,w1,w2,w6,w14],[w42,w0,w1,w2,w6,w14],[w42,w0,w1,w2,w14],[w0,w1,w2,w6,w43,w14],[w16,w0,w1,w2,w6,w86],[w16,w44,w0,w1,w2,w6],[w0,w162,w2,w9,w6,w14],[w0,w1,w2,w163,w6,w14],[w76,w1,w2,w6,w14,w25],[w76,w1,w2,w164,w6,w14],[w60,w32,w76,w1,w6,w14],[w15,w0,w1,w2,w6,w14],[w165,w0,w1,w2,w6,w14],[w0,w76,w2,w6,w14,w27],[w0,w76,w1,w6,w14,w46],[w15,w76,w1,w2,w6,w14],[w15,w1,w2,w6,w14],[w166,w76,w1,w2,w6,w14],[w165,w76,w1,w2,w6,w14],[w129,w76,w1,w6,w14],[w76,w2,w6,w14,w27],[w57,w76,w2,w6,w14],[w76,w1,w6,w14,w46],[w60,w76,w1,w6,w14],[w76,w1,w2,w6,w14,w86],[w44,w76,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 170 [1955202133361629986,2431151168303148827,5833657889134586907,4480829902023766245,15128069663580099854,17434274731267075861,1108159019925969874,2320205995926627062,11373829169350713573,1373055212751675893,16285367143950971666,11599319032491089472,17380312761645536460,13898531739796783536,13903809615978840349,2169625673710164972,14901781396169285939,198382108]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_4 : List (List Nat) := [[w167,w1,w2,w6,w14,w25],[w60,w32,w167,w1,w6,w14],[w0,w2,w6,w168,w14,w27],[w0,w1,w6,w168,w14,w46],[w60,w0,w1,w6,w168,w14],[w44,w0,w1,w2,w168,w14],[w0,w1,w2,w6,w14,w169],[w170,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w171],[w0,w1,w2,w6,w171],[w60,w172,w0,w1,w6,w14],[w0,w2,w6,w10,w14,w25],[w55,w0,w2,w6,w14,w25],[w47,w0,w1,w2,w6,w14],[w173,w1,w2,w6,w14],[w0,w1,w2,w174,w14],[w32,w0,w1,w6,w14,w87],[w32,w0,w2,w6,w61,w14],[w32,w0,w2,w6,w14,w87],[w60,w32,w0,w6,w10,w14],[w32,w0,w2,w6,w14,w19],[w32,w0,w2,w6,w19],[w55,w32,w0,w6,w14,w46],[w60,w55,w32,w0,w6,w14],[w55,w44,w32,w0,w2,w14],[w32,w96,w2,w6,w14],[w60,w32,w0,w6,w14,w27],[w20,w32,w0,w2,w6,w14],[w20,w32,w0,w2,w14],[w57,w32,w0,w6,w14,w46],[w57,w60,w32,w0,w6,w14],[w60,w84,w0,w1,w6,w14],[w32,w84,w0,w1,w6,w14],[w175,w0,w1,w2,w6,w14],[w32,w0,w1,w176,w6,w14],[w44,w0,w1,w2,w61,w14],[w0,w1,w2,w6,w14,w177],[w178,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w179],[w0,w1,w6,w125,w14,w87],[w81,w0,w1,w6,w14,w87],[w48,w0,w1,w2,w6,w14],[w180,w1,w2,w6,w14],[w0,w1,w2,w6,w94,w14],[w0,w1,w2,w94,w14],[w129,w0,w1,w2,w6,w19],[w129,w0,w1,w2,w6,w56],[w81,w44,w129,w0,w1,w14],[w181,w0,w1,w2,w6,w14],[w182,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w183],[w60,w184,w0,w1,w6,w14],[w185,w1,w2,w6,w14],[w20,w0,w1,w2,w14],[w0,w1,w2,w63,w6,w19],[w0,w1,w2,w63,w6,w56],[w57,w0,w2,w63,w6,w14],[w186,w0,w1,w2,w6,w14],[w0,w1,w64,w2,w6,w19],[w0,w1,w64,w2,w6,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 125 [1302073268825180883,17430322488302122051,1018166320560066992,17596680157035185179,3319173544705784965,17597040653518390258,6862391882958311170,17005804331384103240,6138037221777751859,1289157254484862259,17372784752850907922,73732792103456]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_5 : List (List Nat) := [[w0,w1,w2,w6,w14,w187],[w44,w0,w1,w64,w2,w14],[w55,w44,w0,w1,w2,w19],[w55,w20,w0,w1,w2,w14],[w55,w77,w1,w2,w6,w19],[w55,w20,w0,w1,w2,w19],[w78,w1,w2,w6,w14,w19],[w78,w1,w2,w6,w14],[w0,w1,w2,w6,w19,w46],[w60,w0,w1,w2,w6,w19],[w20,w0,w1,w2,w14,w19],[w77,w1,w2,w6,w19],[w78,w1,w2,w6,w19],[w0,w1,w79,w2,w6,w19],[w0,w1,w2,w6,w19,w88],[w89,w0,w1,w2,w6,w19],[w80,w0,w1,w2,w6,w19],[w20,w0,w1,w2,w19],[w55,w96,w2,w6,w14,w27],[w55,w66,w0,w2,w6,w14],[w55,w20,w0,w2,w14,w27],[w55,w0,w2,w67,w6,w14],[w0,w1,w2,w6,w69,w14],[w55,w51,w0,w1,w2,w14],[w188,w0,w1,w2,w6,w14],[w55,w0,w93,w2,w6,w14],[w55,w0,w1,w2,w141,w14],[w189,w0,w1,w2,w6],[w20,w95,w1,w2,w14],[w96,w1,w2,w190,w14],[w20,w96,w1,w2,w6,w14],[w20,w96,w1,w2,w14],[w1,w2,w6,w90,w14],[w57,w20,w0,w1,w2,w14],[w0,w98,w2,w6,w14,w27],[w0,w1,w2,w6,w191,w27],[w0,w1,w2,w6,w192,w14],[w81,w20,w0,w1,w2,w14],[w0,w99,w2,w6,w14,w27],[w60,w66,w0,w1,w6,w14],[w60,w20,w0,w1,w2,w14],[w0,w1,w2,w6,w193,w14],[w33,w20,w1,w2,w6,w14],[w33,w20,w1,w2,w14,w27],[w20,w0,w1,w2,w19,w27],[w91,w20,w1,w2,w14],[w20,w0,w194,w1,w2,w14],[w33,w20,w0,w1,w2,w14],[w33,w20,w1,w2,w14],[w82,w20,w0,w1,w2,w14],[w20,w0,w1,w92,w2,w14],[w152,w20,w0,w1,w2,w14],[w81,w0,w1,w67,w6,w14],[w60,w0,w1,w67,w6,w14],[w195,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w70,w14],[w0,w1,w102,w6,w125,w14],[w0,w1,w102,w6,w14,w46],[w81,w0,w1,w2,w41,w14],[w0,w1,w2,w6,w196,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 179 [9189578031325253252,135964557300510904,4670484000254444046,17303950373188297712,6848607648788188035,2972102384240751113,17680907770749023216,15202287037438693344,17667372866515306591,384845776608682005,16212977547971885838,12965998616443497984,3188304810809299211,3386741065055928820,50196364931714094,6775578451446271499,4548075799115533839,18194273165514957821,14267173870418129104,17498156014959312912,608]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_6 : List (List Nat) := [[w197,w0,w1,w2,w6,w14],[w57,w0,w198,w2,w6,w14],[w57,w140,w0,w2,w6,w14],[w57,w51,w0,w1,w2,w14],[w57,w0,w93,w2,w6,w14],[w199,w1,w2,w6,w14],[w199,w1,w200,w6,w14],[w60,w0,w201,w1,w6,w14],[w0,w1,w2,w6,w14,w202],[w203,w1,w2,w6,w14],[w51,w0,w1,w2,w14],[w204,w0,w1,w2,w6,w14],[w1,w97,w2,w6,w14],[w0,w1,w2,w6,w14,w205],[w0,w98,w1,w6,w14,w46],[w60,w0,w98,w1,w6,w14],[w44,w0,w98,w1,w2,w14],[w81,w44,w0,w1,w2,w191],[w81,w51,w0,w1,w2,w14],[w103,w1,w2,w6,w14,w191],[w103,w1,w2,w6,w14],[w51,w0,w1,w2,w14,w191],[w81,w37,w1,w6,w14,w46],[w81,w140,w0,w1,w6,w14],[w81,w51,w0,w1,w14,w46],[w81,w0,w1,w93,w6,w14],[w206,w0,w1,w2,w6],[w51,w207,w1,w2,w14],[w51,w37,w0,w1,w2,w14],[w1,w2,w6,w104,w14,w46],[w37,w1,w2,w208,w14],[w51,w37,w1,w2,w6,w14],[w51,w37,w1,w2,w14],[w37,w1,w2,w6,w104,w14],[w1,w2,w6,w104,w14],[w0,w1,w2,w6,w209,w14],[w60,w51,w0,w1,w2,w14],[w38,w51,w1,w2,w6,w14],[w105,w51,w1,w2,w14,w46],[w38,w51,w1,w2,w14,w46],[w105,w51,w1,w2,w14],[w51,w0,w210,w1,w2,w14],[w38,w51,w0,w1,w2,w14],[w38,w51,w1,w2,w14],[w106,w51,w0,w1,w2,w14],[w51,w0,w107,w1,w2,w14],[w211,w51,w0,w1,w2,w14],[w212,w0,w1,w2,w6,w14],[w213,w1,w2,w6,w14],[w214,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 129) (nx := s7_x_4) (decHints s7_P 87 [1504217741184032528,14119389223363665934,17578694986264691170,2246735596506652464,275529208673017346,14989437651279101310,17518789269674554099,2247842559447554881,3999271146751220]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := ((((((s7_d_5_0 ++ s7_d_5_1) ++ s7_d_5_2) ++ s7_d_5_3) ++ s7_d_5_4) ++ s7_d_5_5) ++ s7_d_5_6)
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 s7_l_5_1) s7_l_5_2) s7_l_5_3) s7_l_5_4) s7_l_5_5) s7_l_5_6)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 410 = s7_d_5.length := rfl
def s7_d_6_0 : List (List Nat) := [[w109,w1,w24,w2,w6,w14],[w17,w1,w24,w2,w6,w14],[w1,w24,w2,w6,w40,w14],[w0,w24,w2,w9,w6,w14],[w32,w0,w24,w2,w6,w14],[w0,w24,w2,w6,w14,w27],[w57,w0,w24,w2,w6,w14],[w0,w1,w215,w2,w6,w14],[w0,w1,w2,w216,w6,w14],[w111,w0,w1,w2,w6,w14],[w217,w0,w1,w2,w6,w14],[w0,w1,w218,w24,w2,w14],[w0,w1,w2,w6,w219,w14],[w12,w0,w1,w24,w2,w6,w14],[w12,w0,w1,w24,w2,w14],[w12,w0,w1,w2,w6,w14],[w12,w0,w1,w2,w14],[w0,w1,w2,w6,w14,w220],[w110,w0,w1,w24,w2,w6,w14],[w110,w0,w1,w2,w6,w14],[w119,w0,w1,w2,w6,w14],[w0,w1,w2,w120,w6,w14],[w221,w0,w1,w2,w6,w14],[w0,w124,w1,w2,w6,w14],[w0,w1,w2,w6,w126,w14],[w26,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w127],[w222,w0,w1,w2,w6,w14],[w109,w1,w2,w6,w40,w14],[w109,w223,w1,w2,w6,w14],[w109,w0,w2,w9,w6,w14],[w32,w109,w0,w2,w6,w14],[w109,w0,w2,w6,w14,w27],[w57,w109,w0,w2,w6,w14],[w109,w0,w1,w2,w6,w125,w14],[w109,w0,w1,w2,w6,w14,w46],[w17,w1,w2,w128,w6,w14],[w1,w2,w128,w6,w40,w14],[w0,w1,w128,w9,w6,w14],[w129,w0,w1,w128,w6,w14],[w0,w130,w1,w2,w6,w14],[w224,w0,w1,w2,w6,w14],[w0,w1,w128,w6,w14,w46],[w60,w0,w1,w128,w6,w14],[w0,w1,w2,w6,w134,w14],[w34,w0,w1,w2,w128,w6,w14],[w34,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w225],[w226,w0,w1,w2,w128,w6,w14],[w226,w0,w1,w2,w6,w14],[w0,w1,w227,w2,w6,w14],[w35,w0,w1,w2,w6,w14],[w17,w0,w1,w2,w6,w13,w14],[w0,w1,w2,w6,w13,w14],[w131,w0,w1,w2,w6,w14],[w17,w0,w1,w2,w6,w14,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 410) (nx := s7_x_5) (decHints s7_P 939 [12978848426618852064,2167246486547341315,494465639535141291,208010137228542736,157064008439021600,16236937775464833822,1810189524485935106,2242247260446200590,2039968101360132890,17311294771224195452,1215990651248771249,13975234930718675938,16509983138610217186,4481384063702167058,2293723161274950117,12818340721504289053,4481415885950619190,15195459816780783915,6133932176893403641,16234086890634892258,16213487653849607681,16502632573965742337,1314511485163135008,1009338609038987294,1012377817524875539,2379809489844633628,5457534039768633824,843458613948446,2182958489989226059,15182180808744066065,16167393458368221192,16562833154667478803,2162028950708243968,16443524246247295263,1022920880948266929,1382852868143702989,4688496161836961795,4481399518021386014,1022350448173330661,15938490884929109839,2161979738329976403,2368926687090986565,2440971820275458862,6824587313554541358,9175486198032781871,1023126485925580326,16388039275213677346,144171138264759809,6116732938445971998,17671793105763710261,3738757571693914930,16230923763942829892,2172157788696198657,2716268856397930976,16056758934940025572,429044818062152220,1095234608646124256,1081477454754619394,1014121759481409027,17370385008614577490,16375355556662604151,16153924652001005137,5860014213412307216,1228956169660391742,1216040150179517778,3994602567753758,1153521701377732659,27848502986997886,6176919123005186,148387894856261906,1234059928654590192,8282469376108205280,148937508872258352,6116451317522108766,148634258731229454,3103347546339148304,3117302401719264270,3888910240347075042,76290370778046735,3404171008931344142,4467820497104581370,63663936043630082,1009703656043323950,1119]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w0,w1,w2,w6,w14,w135],[w228,w0,w1,w2,w6,w14],[w17,w1,w2,w6,w40,w14],[w17,w223,w1,w2,w6,w14],[w17,w0,w1,w2,w9,w6,w14],[w17,w0,w1,w9,w6,w14],[w129,w17,w0,w1,w6,w14],[w17,w0,w1,w2,w6,w10,w14],[w17,w0,w1,w2,w6,w14,w27],[w17,w0,w1,w2,w6,w125,w14],[w17,w0,w1,w2,w6,w14,w46],[w17,w0,w1,w6,w14,w46],[w60,w17,w0,w1,w6,w14],[w0,w1,w2,w9,w6,w40,w14],[w138,w1,w2,w6,w40,w14],[w1,w2,w9,w6,w40,w14],[w32,w1,w2,w6,w40,w14],[w129,w1,w2,w6,w40,w14],[w1,w2,w6,w40,w219,w14],[w26,w1,w2,w6,w40,w14],[w1,w2,w6,w40,w14,w27],[w57,w1,w2,w6,w40,w14],[w1,w2,w6,w40,w134,w14],[w131,w1,w2,w6,w40,w14],[w1,w2,w6,w40,w14,w46],[w60,w1,w2,w6,w40,w14],[w44,w1,w2,w40,w14],[w53,w138,w1,w2,w6,w14],[w53,w1,w2,w9,w6,w14],[w53,w32,w1,w2,w6,w14],[w53,w129,w1,w2,w6,w14],[w53,w55,w1,w2,w14],[w53,w1,w2,w6,w14,w27],[w57,w53,w1,w2,w6,w14],[w53,w1,w2,w6,w14,w46],[w60,w53,w1,w2,w6,w14],[w0,w1,w2,w9,w6,w14,w229],[w0,w1,w230,w2,w6,w14],[w143,w0,w1,w2,w6,w14],[w0,w1,w2,w231,w6,w14],[w232,w0,w1,w2,w6,w14],[w223,w0,w1,w2,w9,w6,w14],[w0,w1,w233,w2,w6,w14],[w32,w0,w138,w2,w6,w14],[w32,w0,w1,w2,w6,w14],[w129,w0,w138,w1,w6,w14],[w129,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w147,w14],[w148,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w137],[w234,w0,w1,w2,w6,w14],[w0,w138,w1,w9,w6,w14],[w0,w138,w2,w9,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 410) (nx := s7_x_5) (decHints s7_P 893 [63914692455889120,2513112087143997294,2164312776786191072,18096164807872742114,1022565665204994786,3687905705676906976,1360838114744947938,383075508215227730,3111774199978714382,17676932076794959134,17297853386379563557,1252264798259843314,8139658266201829325,1022844941943435349,229930103275193173,2545976486732705283,2171267403300741634,4774681955266469951,10444751750557812751,153155794230192655,1020926668344523968,13902613024048604262,16123709247856894466,3524645284304863808,5920724031660056366,3328406682109951909,3329250981360443616,16365527300040706756,16207488527524118017,9358554740057759779,14776132264391560712,8354428213848564227,16289038330567196900,1090680617540136450,2342980255152737795,16288957875373486894,10804922961492934147,4470490669292467168,16367105735687994895,3314881337160843009,2592683056945946675,2180275616031310655,16429681216928736426,5643044789173802177,17749783739953959926,15416995071789434549,5710316140167974443,4887002760452443712,6071104313042793247,1031412616274830842,1008858975961436447,3413599816619551474,5787722750320876272,1116636452666420863,17297855396442928558,841985848032690407,1798112732588340574,3336673840777710324,11592029023840911471,16164637420035372227,5696401685579044081,16146798708591435265,1508953230661513938,5919396281744110336,1237328942380093726,5634531029404327427,1018115666850415611,17370446371009735136,1031870648166654954,1228340314195953633,1301855031288455475,4819134048721838866,1301855031305456926,4676204215332342546,3464905349093713214,1459466326506595598,3738550920083181534,16429206396177681987,17311613716056182320,16234084611080065219,16074948917078330955,3694097266163721904,2383003741409133282,1022351329948594450,5401983056956401]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_2 : List (List Nat) := [[w0,w138,w1,w6,w14,w46],[w60,w0,w138,w1,w6,w14],[w0,w138,w1,w2,w6,w14,w86],[w44,w0,w138,w1,w2,w6,w14],[w8,w0,w1,w2,w6,w14],[w32,w0,w1,w9,w6,w14],[w129,w0,w2,w9,w6,w14],[w0,w2,w9,w6,w10,w14],[w55,w0,w1,w2,w9,w6,w14],[w55,w0,w2,w9,w6,w14],[w0,w235,w1,w2,w9,w6,w14],[w0,w2,w9,w6,w14,w27],[w57,w0,w1,w2,w9,w6,w14],[w57,w0,w2,w9,w6,w14],[w0,w1,w9,w6,w125,w14],[w81,w0,w1,w2,w9,w6,w14],[w81,w0,w1,w9,w6,w14],[w0,w1,w236,w2,w9,w6,w14],[w60,w0,w1,w2,w9,w6,w14],[w0,w1,w2,w6,w155,w14],[w58,w0,w1,w2,w9,w6,w14],[w58,w0,w1,w2,w6,w14],[w0,w1,w2,w237,w9,w6,w14],[w0,w1,w2,w6,w14,w139],[w16,w0,w1,w2,w9,w6,w14],[w16,w0,w1,w2,w6,w14],[w0,w1,w2,w9,w6,w14,w86],[w44,w0,w1,w2,w9,w6,w14],[w32,w76,w1,w2,w6,w14],[w0,w76,w1,w2,w6,w14],[w76,w1,w2,w6,w14],[w32,w167,w1,w2,w6,w14],[w0,w138,w1,w2,w6,w14],[w0,w1,w2,w9,w6,w14],[w0,w1,w2,w6,w168,w14],[w172,w0,w1,w2,w6,w14],[w32,w0,w1,w2,w6,w14,w25],[w0,w1,w2,w6,w14,w25],[w238,w0,w1,w2,w6,w14],[w32,w0,w1,w2,w164,w6,w14],[w32,w129,w0,w1,w6,w14],[w32,w129,w0,w2,w6,w14],[w32,w0,w2,w6,w10,w14],[w55,w32,w0,w2,w6,w14],[w32,w0,w2,w6,w14,w27],[w57,w32,w0,w2,w6,w14],[w81,w32,w0,w1,w2,w6,w14],[w32,w0,w1,w236,w2,w6,w14],[w32,w0,w1,w6,w14,w46],[w60,w32,w0,w1,w2,w6,w14],[w60,w32,w0,w1,w6,w14],[w32,w0,w1,w2,w6,w14,w86],[w44,w32,w0,w1,w2,w6,w14],[w0,w239,w1,w2,w6,w14],[w129,w0,w1,w2,w6,w61,w14],[w0,w1,w2,w6,w61,w14],[w240,w0,w1,w2,w6,w14],[w129,w0,w1,w2,w6,w14,w87],[w0,w1,w2,w6,w14,w87],[w241,w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_2 : LevelN true s7_T 6 s7_d_6_2 := levelStep_fast (nl := 410) (nx := s7_x_5) (decHints s7_P 1029 [10400148619525329,3555293999094707169,2176522347942568723,17330118625041850624,16511603768244363828,16310050905356832304,17663436481192281698,9724246793823249766,16227426398424355299,7561791172541342048,6453527398946763030,1423383374011248930,6627451166920754417,5701102124774286882,16512095897051899637,15632242229075349745,2166259729131159313,13542794606352118032,16134411622630027707,1089344553004824272,17748623439694062586,1589227674785612024,11461115823009787694,16443260307658453344,8059462439154168080,11462399243247220332,16530053327823871795,1432389941686527220,1153519699419743766,11479127824946957921,10348129668680738309,4490306236919537951,17358557355117176268,17370401429930464596,5772402015423295756,1224997790913812079,17858268244815699712,6180616952876728114,11481266402949002175,10876523992149203440,1170075078374726896,189090690003504625,6409151144015104079,16433113662464400961,3594454612194697489,3666540474651059230,17356626827646279710,3594497914972343844,13615134812428575774,5088805177652333810,3544669206747935022,4612212967913811185,16433932074613801439,1233494687422094833,3595049130438627858,7198175195404770883,1165975876158246422,7944421057426768140,17964648795480523231,2307205255163602057,16072857654281808370,1289155688347335169,77126202199797522,18162943226056610322,16149342023300686067,17358016524934316258,1287785285616006358,16433949450102115872,15014140120026894848,1472411102387245316,2386328446883228146,2175767811279950913,16226770668767625071,1288889642264759874,16444016632890794111,17358111212849580528,18347420739338297373,2168377104570971385,1242408630000812511,4908379881493094162,2314337912806813457,12745992827906704206,16385132468325330507,10156051612505748992,16212991752584175311,16857221010109223168,1023617943765854961,1378697357421384496,134896673054723603,17353266627747640115,16085434551063576385,2157823463248625665,134899210211364914,2514428002512248577,5908812879169987922,6530803644822384867,1294493999568053754,11887833150207467750,1242518538764116464,9723582345371574042,17825215388007338863,1287896398550802436,17951874849757575666,17321389533239157277,64108253598167581,80539088525849569,863246833900848]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_3 : List (List Nat) := [[w129,w0,w1,w242,w2,w6,w14],[w55,w129,w0,w1,w2,w6,w14],[w129,w0,w235,w1,w2,w6,w14],[w57,w129,w0,w1,w2,w6,w14],[w129,w0,w1,w6,w125,w14],[w81,w129,w0,w1,w6,w14],[w129,w0,w1,w2,w6,w14,w86],[w44,w129,w0,w1,w2,w6,w14],[w243,w0,w1,w2,w6,w14],[w55,w0,w1,w2,w10,w14],[w0,w2,w6,w10,w14,w27],[w57,w0,w2,w6,w10,w14],[w0,w1,w244,w2,w6,w14],[w184,w0,w1,w2,w6,w14],[w60,w0,w1,w2,w6,w10,w14],[w0,w1,w2,w6,w14,w245],[w150,w0,w1,w2,w6,w14],[w0,w246,w1,w2,w6,w14],[w55,w0,w1,w2,w63,w6,w14],[w0,w1,w2,w63,w6,w14],[w55,w0,w1,w64,w2,w6,w14],[w0,w1,w64,w2,w6,w14],[w55,w0,w1,w2,w6,w14,w19],[w55,w0,w1,w2,w6,w19],[w0,w1,w2,w6,w14,w19],[w0,w1,w2,w6,w19],[w152,w0,w1,w2,w6,w14],[w55,w0,w1,w2,w6,w56],[w0,w1,w2,w6,w56],[w55,w0,w1,w2,w6,w14,w27],[w55,w0,w2,w6,w14,w27],[w57,w55,w0,w2,w6,w14],[w55,w0,w1,w2,w6,w14,w46],[w60,w55,w0,w1,w2,w6,w14],[w55,w44,w0,w1,w2,w14],[w57,w0,w1,w2,w6,w14],[w0,w1,w2,w247,w6,w14],[w248,w0,w1,w2,w6,w14],[w0,w235,w1,w2,w6,w27],[w95,w1,w2,w6,w14,w27],[w96,w0,w1,w2,w6,w14],[w96,w1,w2,w6,w14,w27],[w96,w1,w2,w6,w14],[w57,w0,w1,w2,w6,w14,w27],[w57,w0,w1,w2,w6,w27],[w81,w0,w1,w2,w6,w14,w27],[w60,w0,w1,w2,w6,w14,w27],[w0,w1,w142,w2,w6,w14],[w66,w0,w1,w2,w6,w14],[w0,w1,w2,w190,w14,w27],[w20,w0,w1,w2,w6,w14,w27],[w20,w0,w1,w2,w6,w14],[w20,w0,w1,w2,w14,w27],[w20,w0,w1,w2,w14],[w0,w249,w1,w2,w6,w14],[w57,w0,w1,w2,w67,w6,w14],[w0,w1,w2,w67,w6,w14],[w57,w0,w1,w102,w2,w6,w14],[w0,w1,w102,w2,w6,w14],[w0,w1,w2,w6,w41,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_3 : LevelN true s7_T 6 s7_d_6_3 := levelStep_fast (nl := 410) (nx := s7_x_5) (decHints s7_P 916 [3593857238095508317,4675065952089142624,2175769315190628110,2157280735513431600,6226623194608546,12624698771658387935,3459297012487507492,1432219646163045891,2162256690842439726,136344883033948385,3543847889000472112,81964052625167121,16430331136445795856,1244142701001106449,16075001092558227444,1028825197221647921,8714711768260228320,5404370348888962788,2158106158738563102,154919448777711491,1016179501083025937,16078433080665244390,16367883900583541809,16869976449315183268,3593607109065957168,17359168883934626351,9447976845463520285,17586028797600407026,16725845988396359669,4908351712633560561,16152173943438262751,1374450290780282355,2337922643383944168,2972902436913553454,17490002446666293024,1044839409308000217,18249113198491550175,1505033634961744925,16160207338844775473,1030534724813184836,16153925602665160832,3332718559335759983,17358018676485267424,1044674619243560999,6773785334186529247,5899449433833230815,280528425794420291,7214187319065079598,11466189889886687520,5899510254818972926,3784463997648892982,18419713613080952431,3593649249712205863,10308177781972016639,16153922654353492732,2296921670117378994,2657161773461016864,1010466120030027806,1576363296151183025,6187996692722897375,15055785563082777374,6777935383013232725,5899453506467728907,16091892868478787356,8930937287156182609,9288815993757169,16072786477535264817,1289188726077787985,1238514215369695006,9815401706085835231,5553259818297549279,7052361459400015664,17501270810922443526,220994141423788427,5548460450046152738,17357359997054415105,17396843879959958813,16213769058747790621,58810971915881985,16076814788114772200,9664146320068084305,137378691107652544,1944076198283844926,16722817452032032528,5931768020064345600,11897931756944908767,17717443602333692389,14275842791611430173,6136143386010018271,16068968673350917616,6341474957001619521,1999335580377223470,1161737247374840287,3810060892164743647,13919415001727492126,1018252650188177938,2818673791853261281,1158676207004753393,14624563628286808332,2157755426874262291,17539020195107963735,15849258302199527197,16144915469615101412,3]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_4 : List (List Nat) := [[w0,w1,w2,w6,w14,w27],[w57,w250,w0,w1,w2,w6],[w57,w0,w1,w2,w6,w125,w14],[w57,w81,w0,w1,w2,w6,w14],[w57,w0,w1,w2,w6,w14,w46],[w57,w60,w0,w1,w2,w6,w14],[w0,w1,w2,w200,w6,w14],[w0,w1,w200,w6,w14],[w0,w251,w1,w2,w6,w14],[w0,w251,w1,w6,w14],[w252,w0,w1,w2,w6,w125,w14],[w252,w0,w1,w2,w6,w14],[w0,w201,w1,w2,w6,w14],[w253,w0,w1,w2,w6,w14],[w81,w0,w1,w2,w125,w14],[w0,w1,w6,w125,w14,w46],[w60,w0,w1,w2,w6,w125,w14],[w60,w0,w1,w6,w125,w14],[w0,w1,w2,w6,w14,w254],[w255,w0,w1,w2,w6,w125,w14],[w255,w0,w1,w2,w6,w14],[w0,w256,w1,w2,w6,w14],[w81,w0,w1,w198,w2,w6,w14],[w0,w1,w198,w2,w6,w14],[w81,w0,w98,w1,w2,w6,w14],[w0,w98,w1,w2,w6,w14],[w81,w0,w1,w2,w6,w14,w191],[w0,w1,w2,w6,w14,w191],[w211,w0,w1,w2,w6,w14],[w81,w0,w1,w2,w6,w14,w46],[w81,w0,w1,w6,w14,w46],[w60,w81,w0,w1,w6,w14],[w81,w44,w0,w1,w2,w14],[w0,w1,w2,w257,w6,w14],[w0,w2,w257,w6,w14],[w156,w0,w1,w2,w6,w14],[w156,w0,w2,w6,w14],[w60,w0,w1,w2,w6,w14],[w0,w1,w236,w2,w6,w46],[w207,w1,w2,w6,w14,w46],[w37,w0,w1,w2,w6,w14,w46],[w37,w0,w1,w2,w6,w14],[w37,w1,w2,w6,w14,w46],[w37,w1,w2,w6,w14],[w0,w258,w1,w2,w6,w14],[w140,w0,w1,w2,w6,w14],[w60,w0,w1,w2,w6,w14,w46],[w60,w0,w1,w2,w6,w46],[w0,w1,w2,w208,w14,w46],[w51,w0,w1,w2,w6,w14,w46],[w51,w0,w1,w2,w6,w14],[w51,w0,w1,w2,w14,w46],[w51,w0,w1,w2,w14],[w0,w259,w1,w2,w6,w14],[w60,w0,w1,w93,w2,w6,w14],[w0,w1,w93,w2,w6,w14],[w60,w0,w99,w1,w2,w6,w14],[w0,w99,w1,w2,w6,w14],[w60,w0,w1,w2,w6,w141,w14],[w0,w1,w2,w6,w141,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_4 : LevelN true s7_T 6 s7_d_6_4 := levelStep_fast (nl := 410) (nx := s7_x_5) (decHints s7_P 789 [423635236902606816,671563014347026782,1235800350619918638,2157829295277961695,608512832423539367,2842298153064690143,5508429159310843153,3706989382940324319,2157644250776236511,9358210636852560119,279521135989718528,18303157789347930462,16149372664922890499,1216022759890354721,1737810167638076993,2890731580989455953,16155222472434756097,135390635788086804,2162028950121021726,16075563895559913951,1009100225710527361,78215001191350497,135673013478744350,4491886681160426142,7053119830670631270,6921523645757984798,2170772850966848054,9358231814686184164,17583774730048905287,4215896233000011805,4030924105216897027,2161307669587949536,2160003847859281942,63931189010583544,2661631223823289859,17334881966844576223,185174517106204532,3467265464727372003,16155256535300124896,16083746116657494002,77089750022883969,16158380964172701454,10367319398689021461,16155038528064131360,2382992433062584107,1228929313714279392,207527450786017760,16149363869366595902,8138301399186398995,3017497677901267216,10511127817889112846,1193980902613508343,2157532711278878224,16365554258077938073,1085152632440954353,2377936895205360368,16437615135750631680,6796527850630680081,6701388757877002464,8205295868138444033,16072787624851529500,3666234596492447377,1015722103319567891,814887778895539728,17304792667431767809,2162027064896624925,16150209594613797343,61625472262209809,2162070804363550193,185174362963354079,17371951524897878302,16214332674908711197,2157965150645722609,2157323306215268154,4846611316281706,6850257101416006111,17366409157184262400,2171272810176042781,3617408656633364707,17374423640117033139,16653732482401755478,1160136358444797969,4085014535216238860,4958995353649956066,3675839196619359024,1334505802164335072,68183109198610]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_5 : List (List Nat) := [[w0,w1,w2,w6,w14,w46],[w60,w260,w0,w1,w2,w6],[w0,w1,w261,w2,w6,w14],[w0,w262,w1,w2,w6,w14],[w0,w1,w263,w2,w6,w14],[w0,w162,w1,w2,w6,w14],[w0,w1,w2,w264,w6,w14],[w0,w1,w176,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_5 : LevelN true s7_T 6 s7_d_6_5 := levelStep_fast (nl := 410) (nx := s7_x_5) (decHints s7_P 91 [135404877931812832,329289442688037182,2166477771916718862,16144865766491033568,1009616785628061466,1238173727536972513,16075282340536868355,13037942776414604193,1023480257839180512,2272]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := (((((s7_d_6_0 ++ s7_d_6_1) ++ s7_d_6_2) ++ s7_d_6_3) ++ s7_d_6_4) ++ s7_d_6_5)
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_6_0 s7_l_6_1) s7_l_6_2) s7_l_6_3) s7_l_6_4) s7_l_6_5)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 297 = s7_d_6.length := rfl
def s7_d_7_0 : List (List Nat) := [[w0,w1,w24,w2,w6,w14],[w109,w0,w1,w2,w6,w14],[w0,w1,w2,w128,w6,w14],[w17,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w40,w14],[w1,w2,w6,w40,w14],[w53,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w229],[w223,w0,w1,w2,w6,w14],[w0,w138,w1,w2,w6,w14],[w0,w1,w2,w9,w6,w14],[w32,w0,w1,w2,w6,w14],[w129,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w10,w14],[w55,w0,w1,w2,w6,w14],[w0,w235,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w27],[w57,w0,w1,w2,w6,w14],[w250,w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7_0 : LevelN true s7_T 7 s7_d_7_0 := levelStep_fast (nl := 297) (nx := s7_x_6) (decHints s7_P 1023 [7723272836243122432,129226362222910361,1738126793796288545,1660173531080683868,16148817213070790508,220678383150796048,4090146506398368528,5391938922859019855,2165984218907018459,5974973304001172409,6569860351104066687,10655586326897065728,1506979202159189102,1567572564101896897,3315229876749332893,13911059800446271537,428617180444164059,17477390006373847311,17834023640084501024,2679433909925638807,16833398324274791983,12103194405543417330,2548756086704463666,17555870820326780672,1008858053869953202,11387795723433074909,16202551527040239090,18171749610011167690,16352586122540166997,1040338179492678783,89794847124189424,8568430378198399376,8099157449670455776,16645516418849902350,3606574885079149568,17306398848046389472,8498538941809418338,13682082937551712480,226375334671101454,2936911367036338942,10445289832904254238,4399767394205192690,5205958031249391420,6850002792298254368,1302354188911632634,17589440834717291283,6088679415594874035,1567540364266379969,11598270923422048080,2166132401434332502,15272096483710783820,4599848426894917183,2445846904522740223,7358423381195300669,625720500864091377,501590504336520689,18199292350214248182,10312426878197682858,10325820735361076240,8003265123574616130,1348742518457555698,12838404377658991649,5669813064897253922,10026368760622152436,2014392257208578369,17510335049389839039,1265279567993719565,12745005585902112572,1494979503735467798,3680271225757169007,6004254832514519647,1939630385357995059,10309610837394789999,18052954066146266934,1154020479113291160,1228925503809061228,16664710496148987199,1217943018605703426,414072157988919663,1153457262978749681,15792912360434256495,17616945669802827266,17295868711051038504,1049106440204763035,144363736743203039,17446390463124418162,17830427058898690019,7274095131360290628,16645315215981864704,17356901485419459825,5503197397551996969,5769076255850645359,3386766229351781741,111774066970516495,1250299618227260917,18117885578997210463,4467791072057033158,16203688731583052785,10079301249206804250,1904766580468776968,17640597601311993072,2244427725672652676,17356711306671022127,4622891480962461475,14919445833216641231,17294387742542774793,1296824774177124448,5066351184517200052,13614393557728644868,14973914192312011983,18226596475420220937,7926864260771086815,13503183]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_1 : List (List Nat) := [[w0,w1,w2,w6,w125,w14],[w81,w0,w1,w2,w6,w14],[w0,w1,w236,w2,w6,w14],[w0,w1,w2,w6,w14,w46],[w60,w0,w1,w2,w6,w14],[w260,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w86],[w44,w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7_1 : LevelN true s7_T 7 s7_d_7_1 := levelStep_fast (nl := 297) (nx := s7_x_6) (decHints s7_P 354 [281355065792917776,2314270773876997136,2195099172136358368,17377404165737684465,10732613493624684573,8203018234911326951,2160213862377821431,4498868291850330016,16127423217662964751,1288012029896900097,1233405788323637040,16357933730992624095,3959542845079043698,16198603155580614899,3494716289433816944,864143155563334815,1287748770332610207,1727095503916576779,1221866483770654176,13836166406753219053,17299102003332337166,1306570635819069226,142128376083193615,2260546574160587249,11495984523890332271,7060042234506315771,17301315841544812768,16114475372537414173,17510103041073019681,16110487487904989725,2440765128528756001,2158542664851725823,16096421760424407843,3401118153777021745,11813836892704862219,11481065450819550815,8041722525170593792,17321400859288706877,17356964352164381469,864131691231339293,1008247978834395617,17933484290478635839,17793909022721110182,9447972440068100064,11753815449838416096,8053550903253274592,7928392659437040881,10358175]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7 : List (List Nat) := (s7_d_7_0 ++ s7_d_7_1)
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := (LevelN_append s7_l_7_0 s7_l_7_1)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 27 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 27) (nx := s7_x_7) (decHints s7_P 42 [15904932235764798393,15645325438943173782,12823855649367302647,17837863086467898399,853391975169105380]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 10083713430938749936
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (8738,3,[2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(21845,4,[2,1,3],false),(65280,3,[2,1,0],true),(8738,3,[2,3],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(3,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s8_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,2,3,0,4,5,6]]
def s8_d_4 : List (List Nat) := [[w11,w0,w2,w6],[w0,w1,w265,w2,w6],[w266,w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 6 [1114144]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 11 [27326471187871968]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 163820936154710598
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,4,[0,3,1],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(3855,4,[0,3,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,64,512]
def s9_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1504]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9840286779172698288
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1431655765,5,[2,4,1,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (15728880,3,[4,1,0],true) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (65280,3,[0,2,1],false) := mkSlice (w := 8) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(16711935,6,[0,1,4,2],false),(2863311530,6,[1,2,3,4],false),(1431655765,5,[2,4,1,3],false),(572662306,4,[2,3,4],false),(286331153,4,[2,3,4],false),(15728880,3,[4,1,0],true),(65280,3,[0,2,1],false),(202116108,3,[0,4,3],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(3,1,3)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(1,[(1,1,3)]),(0,[(3,2,3)]),(1,[(3,1,3)]),(0,[(3,1,3),(0,0,1)]),(0,[(0,0,1),(1,1,2)]),(4,[(1,0,1)]),(0,[(0,1,3)]),(5,[]),(6,[]),(1,[(1,1,2),(1,1,3)]),(0,[(0,0,1),(0,1,3)]),(3,[(1,0,1)]),(7,[]),(0,[(0,1,3),(0,0,1),(2,3,5)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,2,3,6,8,9,10,14,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,128,2048,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s10_QM : List Nat := [1,2,4,8,64,256,512,1024,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 22 22 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[20,3,16,13,15,22,23,4,25,26,27,9,24,2,5,0],[31,7,11,19,28,29,30,36,37,10,1,21,18,12,14,17],[6,32,33,34,35,38,8,39]]
def s10_d_3 : List (List Nat) := [[w267,w125,w14,w87],[w129,w268,w125,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [12]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w267,w2,w6,w14,w87],[w129,w267,w125,w14],[w268,w1,w2,w125,w14],[w267,w1,w125,w14,w46],[w16,w0,w1,w125,w14],[w0,w1,w125,w14,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 14 [360347769105023749]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 6 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w129,w267,w2,w6,w14],[w267,w2,w6,w14,w27],[w267,w1,w2,w125,w14],[w267,w1,w2,w6,w14,w46],[w260,w267,w1,w2,w6,w14],[w0,w1,w9,w125,w14],[w16,w0,w1,w2,w6,w14],[w0,w1,w2,w61,w14],[w0,w1,w2,w6,w14,w87],[w129,w0,w1,w125,w14],[w20,w0,w1,w2,w14],[w269,w1,w2,w125,w14],[w0,w201,w2,w125,w14],[w253,w0,w2,w125,w14],[w0,w1,w125,w14,w46],[w60,w0,w1,w125,w14],[w0,w1,w2,w270,w14],[w0,w1,w2,w141,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 6) (nx := s10_x_4) (decHints s10_P 118 [8897819494496341520,16364759639284010497,576742809030112768,1025011898158165505,3905476555447095520,3694093206029044494,3675474617332277732,5512474400849273060,306840722347000290,32994507111968]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 18 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w267,w1,w2,w6,w14],[w0,w1,w2,w9,w6,w14],[w129,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w27],[w250,w0,w1,w2,w6,w14],[w0,w1,w2,w125,w14],[w0,w1,w236,w2,w6,w14],[w0,w1,w2,w6,w14,w46],[w60,w0,w1,w2,w6,w14],[w260,w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 18) (nx := s10_x_5) (decHints s10_P 204 [13218312725430546401,12686096886608694897,11169558514519531026,4268852463274954976,16235777973056060331,1419678090912861696,6669274562829541729,5621251755205902430,13164620807775584994,45042484757587633,16646151516765864795,3534765930893325312,2306091983680841440,12988456160895682606,229983611812712012,12745261841296132942,12731871919787261360,66305285299380718,8932]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 10 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 10) (nx := s10_x_6) (decHints s10_P 26 [16478982293330834939,11172950896331528208,130113321899]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 9870352142957185274
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s11_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 38470314137005196
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3435973836,4,[4,3,2,0],true) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3435973836,4,[4,3,2,0],true),(2694881440,3,[1,3,4],false),(65280,3,[0,1,2],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,7,10,11,13,15,19,23],[0,1,4,5,6,8,9,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,128,1024,2048,8192,32768,524288,8388608]
def s12_QM : List Nat := [1,2,16,32,64,256,512,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,2,0,4,5,7,3,6,8,9,10,11,12,13,14]]
def s12_d_4 : List (List Nat) := [[w271,w0,w1,w6,w14],[w267,w272,w1,w2,w14],[w60,w272,w0,w1,w14],[w0,w1,w2,w273,w14],[w57,w60,w0,w1,w6],[w274,w0,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 6 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w267,w0,w1,w2,w6,w14],[w272,w0,w1,w2,w6,w14],[w272,w0,w1,w2,w14],[w53,w0,w1,w2,w14],[w275,w0,w1,w2,w6,w14],[w0,w138,w1,w2,w6,w14],[w0,w276,w1,w2,w6,w14],[w57,w0,w1,w2,w6,w14],[w0,w1,w265,w2,w6,w14],[w0,w1,w6,w14,w46],[w60,w0,w1,w2,w6,w14],[w60,w0,w1,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 6) (nx := s12_x_4) (decHints s12_P 37 [1013311290599150432,1432287991947989216,5571677786113]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 12 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 12) (nx := s12_x_5) (decHints s12_P 39 [360577211594310182,1228121645167222792,528880975851536]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 623758066183571624
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,2048]
def s13_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 48414434739880108
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128]
def s14_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 48040600786349228
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3435973836,4,[4,3,2,0],true) := mkSlice (w := 2) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (858993459,4,[0,2,4,3],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (255,3,[0,1,2],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(3435973836,4,[4,3,2,0],true),(858993459,4,[0,2,4,3],false),(4278255360,4,[0,1,2,4],false),(255,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7,10,11,13,15,17,19,21,23],[0,1,4,6,8,9,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,131072,524288,2097152,8388608]
def s15_QM : List Nat := [1,2,16,64,256,512,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,0,1,2]]
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 6 [65024528]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9852337469565601978
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,128,2048,32768]
def s16_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9852463088769104634
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,17,25),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (4042322160,4,[4,3,1,0],true) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(4042322160,4,[4,3,1,0],true),(4294901760,4,[0,1,2,3],false),(4278255360,4,[0,1,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,23,27,31],[0,2,8,10,16,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s17_QM : List Nat := [1,4,256,1024,65536,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,1,4,2]]
def s17_d_4 : List (List Nat) := [[w17,w0,w1,w6,w14],[w11,w0,w1,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 2 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 2) (nx := s17_x_4) (decHints s17_P 6 [31732240]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 215613122155512574
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512]
def s18_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 9851905644963627004
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1431655765,4,[2,1,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (4042322160,4,[4,3,1,0],true) := mkSlice (w := 4) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (252645135,4,[1,0,3,4],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(1431655765,4,[2,1,3,4],false),(4042322160,4,[4,3,1,0],true),(252645135,4,[1,0,3,4],false),(572662306,3,[2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s19_QM : List Nat := [1,2,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,0,1,2]]
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 7 [841875712]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def stop_T : Nat := 3039694590560910080
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,11,15),(3,0,8),(4,0,16),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[5,3,4,1,2],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,5,3,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,7,[0,3,5,2,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,4,3,1,2],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,1,3,5,0],true) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,6,[2,1,4,5,0],true) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (252645135,6,[0,1,4,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (217020518514230019,6,[0,5,4,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374686483949813760,4,[0,5,1,2],false) := mkSlice (w := 24) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (280375465148160,4,[1,2,5,0],true) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,1,3,0],true) := mkSlice (w := 48) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (187647121162240,3,[3,2,1],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (216176080698999552,3,[4,5,0],true) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3458817291183992832,3,[4,5,0],true) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (868082073854803968,3,[0,4,3],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (217020518463700992,3,[0,4,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (47851476185251840,3,[4,2,1],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14355442855575552,3,[0,4,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (251662080,3,[4,1,0],true) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (33686018,3,[3,4],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16843009,3,[3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[5,3,4,1,2],false),(3689348814741910323,8,[0,5,3,2,4],false),(281470681808895,7,[0,3,5,2,1],false),(18446744069414584320,6,[0,4,3,1,2],false),(18446462603027742720,6,[2,1,3,5,0],true),(18374966859414961920,6,[2,1,4,5,0],true),(252645135,6,[0,1,4,3],false),(217020518514230019,6,[0,5,4,3],false),(18374686483949813760,4,[0,5,1,2],false),(280375465148160,4,[1,2,5,0],true),(18446462598732840960,4,[2,1,3,0],true),(187647121162240,3,[3,2,1],false),(216176080698999552,3,[4,5,0],true),(3458817291183992832,3,[4,5,0],true),(868082073854803968,3,[0,4,3],false),(217020518463700992,3,[0,4,3],false),(202116108,3,[0,4,3],false),(47851476185251840,3,[4,2,1],false),(14355442855575552,3,[0,4,2],false),(251662080,3,[4,1,0],true),(52982716575792,3,[0,3,5],false),(33686018,3,[3,4],false),(16843009,3,[3,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,3,4)]),(0,[(3,3,4)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(2,0,3)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(2,2,4)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(0,[(2,0,4)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(1,[(1,1,4)]),(0,[(3,0,2)]),(0,[(2,0,2)]),(2,[]),(6,[(3,1,3)]),(10,[]),(0,[(2,1,2),(1,3,4)]),(6,[]),(0,[(2,1,3),(3,3,4)]),(0,[(2,1,2),(3,3,4)]),(0,[(2,1,3),(1,1,3)]),(0,[(1,1,3),(1,1,4)]),(1,[(3,1,2)]),(0,[(1,1,3),(3,2,5)]),(1,[(1,1,2)]),(0,[(1,0,1),(3,3,5)]),(0,[(1,1,3),(3,0,5)]),(0,[(1,1,3),(1,0,2)]),(0,[(2,1,3),(2,4,5)]),(0,[(2,1,3),(1,2,5)]),(0,[(2,1,3),(3,2,5)]),(0,[(2,1,3),(2,2,5)]),(0,[(2,1,3),(1,0,5)]),(0,[(2,1,3),(2,0,3)]),(0,[(2,1,3),(1,1,4)]),(0,[(2,1,4),(2,1,3)]),(0,[(2,1,3),(1,2,4)]),(0,[(2,2,4),(2,1,3)]),(0,[(2,1,3),(1,1,2)]),(0,[(3,1,2),(2,1,3)]),(0,[(1,1,4),(1,2,3)]),(0,[(2,1,4),(1,2,3)]),(0,[(1,2,3),(1,2,4)]),(0,[(2,2,4),(1,2,3)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,2,3),(1,1,2)]),(0,[(3,1,2),(1,2,3)]),(0,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(3,0,1),(1,2,3)]),(0,[(1,2,3),(3,0,5)]),(1,[(3,1,4)]),(0,[(2,2,3),(1,1,5)]),(0,[(2,2,3),(2,1,5)]),(0,[(2,2,3),(1,0,5)]),(0,[(2,2,3),(1,1,2)]),(0,[(1,0,3)]),(1,[(0,0,1)]),(0,[(2,0,3),(1,0,3)]),(0,[(0,1,2),(1,0,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(3,1,2),(1,0,3)]),(0,[(1,0,3),(1,0,1)]),(0,[(3,0,1),(1,0,3)]),(0,[(1,0,3),(1,0,2)]),(0,[(3,0,2),(1,0,3)]),(0,[(1,1,4),(1,0,3)]),(0,[(2,1,4),(1,0,3)]),(0,[(1,2,4),(1,0,3)]),(0,[(2,2,4),(1,0,3)]),(0,[(1,0,3),(2,1,5)]),(0,[(1,0,3),(1,2,5)]),(0,[(2,0,3),(2,1,5)]),(0,[(2,0,3),(1,2,5)]),(0,[(2,0,3),(0,1,2)]),(0,[(2,0,3),(1,1,2)]),(0,[(3,1,2),(2,0,3)]),(0,[(2,0,3),(1,0,1)]),(0,[(3,0,1),(2,0,3)]),(0,[(2,0,3),(1,0,2)]),(0,[(2,0,3),(1,1,5)]),(0,[(2,0,3),(1,1,4)]),(0,[(2,2,4),(2,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(1,2,4),(0,1,5)]),(0,[(0,1,4),(1,1,4)]),(0,[(2,1,4),(1,1,2)]),(0,[(2,1,2),(2,1,4)]),(0,[(1,1,4)]),(0,[(1,1,4),(0,3,5)]),(0,[(2,1,4),(1,1,4)]),(0,[(0,1,2),(1,1,4)]),(0,[(1,1,4),(1,1,2)]),(0,[(1,1,4),(1,0,1)]),(0,[(3,0,1),(1,1,4)]),(0,[(1,1,2),(1,4,5)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,1,4),(3,2,5)]),(0,[(1,1,4),(0,0,5)]),(1,[(1,2,3),(3,1,5)]),(0,[(1,1,4),(1,0,2)]),(0,[(3,1,4),(2,2,5)]),(0,[(3,1,4),(0,1,2)]),(0,[(2,1,2),(3,1,4)]),(0,[(2,1,4),(1,2,5)]),(0,[(2,1,4),(3,2,5)]),(0,[(2,1,4),(1,0,1)]),(0,[(3,0,1),(2,1,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(2,1,2),(1,2,4)]),(0,[(1,2,4),(3,1,5)]),(0,[(1,2,4),(1,0,2)]),(0,[(2,2,4),(1,3,5)]),(0,[(2,2,4),(1,1,5)]),(0,[(2,2,4),(2,1,5)]),(0,[(2,2,4),(1,0,2)]),(0,[(0,0,4),(1,1,5)]),(0,[(0,0,4),(0,1,2)]),(0,[(0,0,4),(1,1,2)]),(0,[(2,1,2),(0,0,4)]),(0,[(3,1,2),(0,0,4)]),(0,[(3,0,1),(0,0,4)]),(0,[(3,0,4),(1,1,2)]),(0,[(3,0,1),(3,0,4)]),(0,[(2,0,4),(0,1,2)]),(0,[(2,0,4),(1,1,2)]),(0,[(2,1,2),(2,0,4)]),(0,[(3,1,2),(2,0,4)]),(0,[(0,1,2),(1,3,5)]),(0,[(0,1,2),(1,0,5)]),(0,[(1,0,2),(0,1,5)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2),(3,3,5)]),(0,[(2,1,2),(1,1,2)]),(0,[(0,0,1),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(3,0,2),(1,1,2)]),(0,[(1,1,2),(3,0,5)]),(0,[(2,1,2),(1,3,5)]),(0,[(2,1,2),(2,4,5)]),(0,[(2,1,2),(1,0,5)]),(0,[(3,0,1),(3,2,5)]),(0,[(2,1,2),(3,1,2)]),(0,[(3,1,2),(1,3,5)]),(0,[(3,1,2),(1,4,5)]),(0,[(3,1,2),(1,0,5)]),(0,[(0,0,1),(3,1,2)]),(0,[(3,1,2),(1,0,2)]),(0,[(0,0,1),(1,2,5)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(3,4,5)]),(0,[(3,0,1),(1,0,1)]),(0,[(1,0,1),(0,2,5)]),(0,[(1,0,1),(3,2,5)]),(0,[(3,0,1),(1,3,5)]),(0,[(3,0,1),(1,4,5)]),(0,[(3,0,1),(1,2,5)]),(0,[(3,0,1),(2,0,1)]),(0,[(1,0,2),(3,3,5)]),(0,[(1,0,2),(3,4,5)]),(0,[(1,0,2),(3,1,5)]),(0,[(3,0,2),(1,3,5)]),(0,[(3,0,2),(1,1,5)]),(0,[(3,0,2),(2,1,5)]),(0,[(2,0,2),(2,1,5)]),(1,[(1,2,3),(0,0,5)]),(5,[]),(3,[]),(0,[(2,1,3),(1,4,5)]),(4,[]),(1,[(0,2,4),(1,3,5)]),(1,[(2,2,4),(1,3,5)]),(7,[]),(6,[(3,2,3)]),(1,[(2,2,4),(1,2,3)]),(0,[(1,1,4),(3,3,5)]),(0,[(1,1,4),(3,3,5),(1,4,6)]),(9,[]),(13,[]),(0,[(3,3,4),(1,0,3)]),(0,[(3,3,4),(0,1,2),(1,0,3)]),(0,[(3,3,4),(1,1,2),(1,0,3)]),(0,[(2,1,2),(3,3,4),(1,0,3)]),(0,[(3,1,2),(3,3,4),(1,0,3)]),(4,[(3,0,2)]),(0,[(1,1,3),(1,0,2),(0,5,6)]),(1,[(1,2,3)]),(7,[(3,1,3)]),(0,[(2,1,3),(1,4,5),(1,2,5)]),(1,[(3,1,2),(1,2,3)]),(0,[(2,1,3),(2,0,3),(1,4,5)]),(0,[(2,1,3),(1,4,5),(2,2,6)]),(16,[]),(0,[(1,1,2),(2,1,3),(1,4,6)]),(0,[(2,1,3),(2,4,5),(1,2,5)]),(2,[(2,1,4),(2,3,5)]),(1,[(2,2,4)]),(2,[(2,1,4)]),(0,[(2,1,3),(2,0,3),(1,2,5)]),(0,[(1,1,4),(2,1,3),(1,2,6)]),(0,[(2,1,4),(2,1,3),(1,2,6)]),(1,[(0,2,4)]),(1,[(3,1,2),(1,3,5)]),(0,[(2,0,3),(3,0,1),(3,3,6)]),(0,[(2,1,3),(2,0,3),(1,1,6)]),(0,[(2,1,3),(2,0,3),(2,1,6)]),(0,[(2,1,3),(2,0,3),(1,1,4)]),(1,[(3,2,4)]),(0,[(2,1,3),(2,0,3),(1,1,2)]),(1,[(1,2,4)]),(0,[(3,1,2),(2,1,3),(2,0,3)]),(0,[(2,2,4),(2,1,3),(1,5,6)]),(2,[(0,1,2)]),(0,[(1,1,4),(1,2,3),(1,1,2)]),(0,[(1,1,4),(1,2,3),(0,5,6)]),(0,[(2,1,4),(1,2,3),(1,1,2)]),(0,[(1,2,4),(1,2,3),(0,1,6)]),(0,[(1,2,3),(1,2,4),(3,1,6)]),(0,[(1,2,3),(2,2,4),(1,1,6)]),(0,[(2,2,4),(1,2,3),(0,1,6)]),(0,[(1,2,3),(1,1,2),(3,4,6)]),(0,[(1,2,3),(3,1,2),(1,4,6)]),(1,[(1,1,4),(3,3,5)]),(1,[(0,0,1),(1,2,4)]),(1,[(3,2,4),(0,0,1)]),(0,[(1,0,3),(1,1,5)]),(1,[(0,0,1),(3,1,2)]),(0,[(1,0,3),(2,2,5)]),(1,[(1,1,4),(0,0,1)]),(6,[(0,2,3)]),(0,[(2,0,3),(1,1,2),(1,0,3)]),(0,[(2,1,2),(1,1,4)]),(1,[(1,2,3),(1,1,2)]),(0,[(0,1,2),(1,2,4)]),(2,[(1,2,4)]),(0,[(2,1,2),(2,2,4)]),(0,[(0,1,2),(1,4,5)]),(0,[(2,1,2),(1,4,5)]),(1,[(0,0,1),(1,2,3)]),(0,[(1,0,3),(1,1,4),(3,3,6)]),(0,[(1,1,4),(1,1,2),(1,0,3)]),(1,[(1,2,3),(1,2,4)]),(7,[(0,2,3)]),(0,[(2,1,2),(1,1,4),(1,0,3)]),(7,[(3,2,3)]),(0,[(1,0,3),(1,1,2),(1,4,6)]),(0,[(1,0,3),(1,1,4),(3,2,6)]),(0,[(1,0,3),(2,1,4),(1,3,6)]),(0,[(1,0,3),(2,1,4),(1,2,6)]),(0,[(2,1,4),(1,1,2),(1,0,3)]),(0,[(1,0,3),(1,2,4),(3,3,6)]),(0,[(0,1,2),(1,2,4),(1,0,3)]),(0,[(2,1,2),(1,2,4),(1,0,3)]),(0,[(1,0,3),(1,2,4),(3,1,6)]),(0,[(1,0,3),(2,2,4),(1,3,6)]),(0,[(1,0,3),(2,2,4),(1,1,6)]),(0,[(2,1,2),(2,2,4),(1,0,3)]),(0,[(1,0,3),(0,1,2),(1,4,6)]),(0,[(1,0,3),(1,1,2),(3,4,6)]),(0,[(1,0,3),(2,1,2),(1,4,6)]),(0,[(1,0,3),(3,1,2),(1,4,6)]),(1,[(1,1,2),(3,4,5)]),(0,[(1,0,3),(2,1,5),(1,4,6)]),(1,[(3,1,2),(1,4,5)]),(0,[(1,0,3),(1,2,5),(3,4,6)]),(0,[(2,0,3),(1,1,2),(3,3,6)]),(0,[(2,0,3),(3,1,2),(1,3,6)]),(0,[(2,0,3),(1,0,1),(3,3,6)]),(0,[(2,0,3),(1,0,1),(0,2,6)]),(0,[(2,0,3),(1,0,1),(3,2,6)]),(0,[(2,0,3),(3,0,1),(1,2,6)]),(4,[(3,1,3)]),(0,[(2,0,3),(1,1,5),(0,2,6)]),(0,[(2,0,3),(1,1,5),(3,2,6)]),(0,[(2,0,3),(2,1,5),(1,2,6)]),(0,[(2,0,3),(1,1,4),(3,5,6)]),(0,[(2,0,3),(1,1,4),(3,3,6)]),(2,[(2,2,4)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(3,3,5),(0,0,6)]),(0,[(2,1,2),(1,1,4),(3,3,6)]),(0,[(3,0,1),(1,1,4),(3,3,6)]),(0,[(1,1,4),(3,3,5),(0,2,5)]),(0,[(1,1,4),(3,3,5),(1,2,6)]),(0,[(1,1,4),(1,1,2),(1,0,2)]),(0,[(1,1,4),(1,1,2),(3,0,6)]),(0,[(2,1,2),(1,1,4),(3,5,6)]),(0,[(1,1,4),(2,1,2),(1,0,6)]),(0,[(1,1,4),(3,0,1),(3,2,6)]),(0,[(2,1,2),(1,1,4),(3,0,6)]),(0,[(1,1,4),(1,0,1),(3,3,6)]),(0,[(1,1,4),(1,0,1),(3,2,6)]),(0,[(1,1,4),(3,0,1),(1,2,6)]),(0,[(3,0,1),(1,1,4),(3,2,6)]),(0,[(3,0,1),(1,1,4),(3,0,6)]),(0,[(1,1,4),(3,0,5),(1,3,6)]),(15,[]),(0,[(1,1,4),(1,0,2),(0,5,6)]),(2,[(0,1,3)]),(19,[]),(0,[(2,1,4),(1,0,1),(3,3,6)]),(0,[(2,1,4),(1,0,1),(3,2,6)]),(0,[(2,1,4),(3,0,1),(1,2,6)]),(0,[(1,0,2),(1,2,4),(3,1,6)]),(0,[(1,2,4),(1,0,2),(0,1,6)]),(0,[(1,0,2),(2,2,4),(1,1,6)]),(0,[(2,1,2),(2,2,4),(1,5,6)]),(0,[(2,2,4),(1,0,2),(0,1,6)]),(2,[(0,2,3),(2,1,5)]),(0,[(0,0,4),(1,1,2),(3,4,6)]),(0,[(0,0,4),(1,1,2),(3,0,6)]),(2,[(0,2,3)]),(0,[(0,0,4),(3,1,2),(1,0,6)]),(0,[(2,0,4),(1,1,2),(3,4,6)]),(0,[(1,1,2),(0,1,2),(1,3,6)]),(0,[(0,1,2),(1,1,2),(3,5,6)]),(0,[(1,0,2),(1,1,2),(3,4,6)]),(0,[(1,1,2),(1,0,2),(3,3,6)]),(0,[(1,1,2),(3,0,2),(1,3,6)]),(0,[(2,1,2),(3,1,2),(1,4,6)]),(0,[(1,0,2),(3,1,2),(1,4,6)]),(0,[(3,1,2),(0,0,1),(1,2,6)]),(0,[(3,1,2),(1,0,2),(3,3,6)]),(0,[(1,0,1),(3,3,5),(1,2,6)]),(0,[(1,0,1),(3,3,5),(3,2,6)]),(0,[(1,0,1),(3,3,5),(3,0,6)]),(0,[(3,3,4),(1,0,3),(1,1,2),(3,4,7)]),(20,[]),(12,[]),(14,[]),(18,[]),(1,[(1,2,3),(0,1,5)]),(0,[(2,1,3),(1,4,5),(3,0,6)]),(2,[(2,2,4),(2,1,4)]),(0,[(2,1,3),(2,0,3),(1,1,6),(3,2,7)]),(0,[(2,1,3),(1,1,4),(2,0,3),(2,6,7)]),(8,[]),(17,[]),(1,[(0,0,1),(1,2,3),(3,5,6)]),(0,[(1,1,4),(3,3,5),(3,0,6)]),(1,[(3,1,2),(0,0,1),(1,2,3)]),(1,[(1,2,3),(1,1,2),(3,4,6)]),(1,[(1,2,3),(3,1,2),(1,4,6)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,0,3),(1,0,1),(3,3,6)]),(0,[(1,0,3),(3,0,2),(1,3,6)]),(21,[]),(1,[(0,0,1),(1,2,3),(1,2,4)]),(1,[(0,0,1),(3,1,2),(1,4,6)]),(0,[(1,1,4),(3,0,5)]),(11,[]),(1,[(3,1,2),(1,2,3),(0,0,1),(2,6,7)]),(1,[(0,0,1),(1,2,3),(3,1,2),(1,4,7)]),(22,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,11,12,13,16,17,18,19,27,37,41,43,45,48,49,50,51,53,57,59,61],[0,1,2,3,4,5,6,7,10,14,15,20,21,22,23,24,25,26,28,29,30,31,32,33,34,35,36,38,39,40,42,44,46,47,52,54,55,56,58,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,2048,4096,8192,65536,131072,262144,524288,134217728,137438953472,2199023255552,8796093022208,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,144115188075855872,576460752303423488,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,1024,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,4398046511104,17592186044416,70368744177664,140737488355328,4503599627370496,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 374 374 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[373,198,350,349,319,347,189,186,37,187,33,370,366,192,357,35],[356,34,193,197,249,348,297,212,254,207,264,42,44,217,216,206],[229,262,1,359,227,221,291,119,316,30,232,71,251,363,376,369],[353,377,45,204,281,374,405,331,195,375,384,391,106,563,380,382],[385,394,395,397,402,403,406,381,383,386,390,393,396,401,413,351],[549,378,379,389,404,407,412,414,416,417,318,566,116,573,387,388],[392,398,399,400,408,409,410,415,418,428,194,438,53,476,564,567],[569,570,257,591,620,731,732,733,419,420,422,185,426,429,432,477],[485,500,505,537,538,548,551,555,253,559,565,568,283,578,590,601],[605,622,625,641,651,656,660,691,696,702,703,734,735,739,754,411],[421,423,427,188,215,463,471,222,503,504,506,508,90,520,521,526],[527,535,536,542,246,550,553,557,558,561,571,574,579,587,588,589],[592,595,597,608,615,629,633,649,655,661,663,673,677,679,688,704],[714,736,737,738,740,741,759,760,772,776,10,104,424,425,352,434],[453,454,457,458,459,460,461,462,464,465,468,470,473,474,479,481],[486,490,491,497,501,502,509,510,511,518,519,522,523,524,525,528],[529,530,531,532,533,541,245,547,552,270,560]]
def stop_d_4 : List (List Nat) := [[w277,w129,w278,w6,w279],[w280,w281,w6,w14,w282],[w278,w1,w2,w283,w86],[w278,w1,w2,w284,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [32]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 4 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w277,w129,w278,w6,w14,w282],[w129,w278,w2,w6,w86,w279],[w44,w129,w278,w2,w6,w279],[w129,w278,w2,w6,w14,w286],[w129,w278,w2,w284,w6,w14],[w277,w129,w0,w6,w282,w279],[w287,w0,w288,w289,w14,w290],[w287,w0,w289,w6,w14,w286],[w291,w0,w288,w289,w14],[w292,w1,w289,w6,w14,w293],[w11,w294,w288,w2,w14],[w11,w287,w294,w2,w295,w14],[w11,w269,w296,w2,w14],[w297,w278,w281,w6,w14,w298],[w299,w278,w300,w6,w14,w298],[w301,w302,w1,w2,w125,w14],[w278,w1,w2,w125,w86,w303],[w278,w1,w2,w125,w14,w304],[w278,w1,w2,w6,w305,w14],[w266,w278,w1,w2,w14,w304],[w51,w278,w1,w2,w6,w303],[w278,w1,w2,w306,w6,w46],[w278,w1,w2,w6,w285,w303],[w260,w278,w1,w2,w306,w6],[w277,w278,w1,w2,w6,w303],[w278,w1,w2,w264,w6,w303],[w44,w278,w1,w2,w6,w307],[w308,w0,w2,w125,w86,w282],[w51,w308,w0,w2,w6,w282],[w51,w0,w309,w2,w6,w282],[w308,w0,w2,w6,w285,w282],[w277,w308,w0,w2,w6,w282],[w308,w0,w2,w264,w6,w282],[w310,w281,w6,w14,w282],[w297,w278,w281,w6,w14,w282],[w299,w278,w300,w6,w14,w282],[w253,w302,w2,w6,w14,w282],[w311,w302,w1,w2,w125,w14],[w278,w1,w2,w125,w86,w279],[w278,w1,w2,w125,w14,w286],[w278,w1,w2,w6,w283,w14],[w266,w278,w1,w2,w14,w286],[w51,w278,w1,w2,w6,w279],[w278,w1,w2,w284,w6,w46],[w278,w1,w2,w6,w285,w279],[w260,w278,w1,w2,w284,w6],[w277,w278,w1,w2,w6,w279],[w278,w1,w2,w264,w6,w279],[w44,w278,w1,w2,w6,w312],[w0,w1,w2,w283,w86,w282],[w51,w0,w1,w2,w313,w282],[w0,w1,w2,w284,w285,w282],[w314,w253,w315,w2,w6,w14],[w314,w253,w0,w2,w6,w316],[w253,w317,w2,w6,w14,w318],[w314,w253,w0,w2,w6,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 37 [2161925602989354413,17501003686333178093,15152112404349531933,491523124404186371,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 56 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w277,w0,w1,w9,w6,w298,w303],[w0,w309,w2,w9,w6,w86,w298],[w319,w0,w320,w2,w6,w14,w282],[w129,w278,w2,w321,w6,w14,w282],[w129,w278,w2,w6,w14,w86,w282],[w319,w129,w278,w2,w6,w14,w282],[w44,w129,w278,w2,w6,w14,w282],[w311,w129,w278,w2,w6,w14],[w129,w278,w2,w6,w14,w279],[w319,w322,w129,w0,w6,w14,w282],[w277,w129,w0,w6,w14,w282],[w129,w0,w2,w6,w86,w282,w279],[w323,w129,w0,w2,w6,w86,w282],[w44,w129,w0,w2,w6,w282,w279],[w0,w324,w2,w6,w14,w282],[w325,w129,w0,w6,w14,w282],[w326,w129,w0,w2,w6,w14,w282],[w327,w0,w2,w6,w14,w282],[w129,w0,w328,w6,w14,w282],[w129,w0,w2,w6,w14,w286,w282],[w0,w329,w2,w6,w14,w282],[w330,w129,w0,w6,w14,w282],[w129,w0,w2,w284,w6,w14,w282],[w331,w0,w2,w6,w14,w282],[w129,w0,w332,w6,w14,w282],[w129,w0,w2,w313,w6,w14,w282],[w150,w0,w320,w2,w6,w14,w298],[w11,w0,w333,w2,w6,w14],[w266,w11,w287,w0,w289,w14],[w11,w0,w334,w2,w6,w14],[w0,w335,w1,w6,w14,w298],[w287,w0,w289,w6,w14,w290,w298],[w287,w0,w289,w6,w14,w290],[w0,w1,w336,w6,w14,w298],[w337,w287,w0,w289,w6,w14],[w0,w338,w1,w6,w14,w298],[w0,w1,w289,w6,w14,w339,w298],[w0,w1,w289,w6,w339,w298],[w0,w1,w340,w289,w6,w298],[w291,w0,w289,w6,w14,w298],[w341,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w286,w298],[w311,w287,w0,w289,w6,w14],[w11,w342,w0,w289,w6,w14],[w287,w291,w0,w289,w6,w14],[w11,w0,w333,w289,w6,w14],[w11,w287,w0,w289,w343,w14],[w11,w287,w0,w288,w289,w14],[w11,w0,w334,w289,w6,w14],[w344,w253,w0,w2,w6,w14],[w342,w253,w0,w289,w6,w14],[w314,w253,w0,w289,w6,w14],[w253,w0,w345,w289,w6,w14],[w344,w253,w0,w289,w6,w14],[w319,w253,w0,w289,w6,w14,w298],[w346,w0,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w347],[w348,w0,w1,w289,w6,w14],[w0,w349,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w350]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 199 [4396410647947837493,4314504986280263907,16213018166344625712,17373288533658440768,13705928456691176817,7940374369997304801,16168471183509151853,16361839902617579063,16361050654302653461,1013840148491804244,3666596640726065935,16162910966758183459,4327728554411556401,1265002300008512334,17200622801318256099,4476882473197101840,3679174826150392035,14700873095458262563,13033758942823339235,3188781036]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w0,w1,w289,w351,w6,w14],[w0,w1,w289,w6,w14,w352,w298],[w0,w1,w289,w6,w352,w298],[w353,w0,w1,w289,w6,w298],[w344,w0,w1,w345,w6,w14],[w0,w1,w345,w289,w354,w14],[w355,w0,w1,w345,w289,w6,w14],[w355,w0,w1,w345,w289,w14],[w0,w1,w345,w289,w6,w14,w352],[w0,w1,w345,w289,w6,w352],[w353,w0,w1,w345,w289,w6],[w319,w0,w1,w345,w289,w6,w14],[w356,w0,w289,w6,w14,w298],[w292,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w293,w298],[w344,w292,w1,w289,w6,w14],[w344,w0,w1,w289,w6,w14,w293],[w0,w357,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w307,w298],[w0,w1,w289,w6,w307,w298],[w358,w0,w1,w289,w6,w298],[w359,w1,w289,w6,w14,w298],[w360,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w304,w298],[w0,w309,w289,w6,w14,w298],[w0,w361,w1,w6,w14,w286,w298],[w11,w287,w0,w362,w6,w14],[w0,w1,w363,w2,w6,w298],[w11,w287,w0,w288,w2,w14,w290],[w364,w0,w1,w2,w6,w298],[w11,w287,w0,w365,w6,w14],[w0,w1,w366,w2,w6,w339,w298],[w11,w287,w0,w288,w366,w2,w14],[w0,w1,w367,w2,w6,w14],[w368,w0,w1,w2,w6,w14],[w11,w287,w341,w2,w6,w14],[w11,w287,w0,w328,w6,w14],[w11,w287,w0,w2,w6,w14,w286],[w327,w0,w328,w6,w14,w298],[w11,w287,w359,w2,w6,w14],[w360,w11,w287,w0,w2,w6,w14],[w11,w291,w0,w288,w2,w14],[w291,w0,w288,w2,w6,w14],[w11,w0,w288,w2,w343,w14],[w11,w287,w294,w2,w6,w14],[w369,w11,w287,w0,w2,w6,w14],[w11,w287,w294,w2,w343,w14],[w11,w287,w0,w2,w295,w343,w14],[w369,w11,w287,w0,w2,w343,w14],[w11,w0,w296,w2,w6,w14],[w11,w287,w269,w2,w6,w14],[w266,w11,w287,w0,w125,w14],[w319,w11,w287,w0,w2,w125,w14],[w255,w11,w287,w0,w2,w6,w14],[w11,w0,w296,w2,w125,w14],[w11,w0,w296,w2,w14],[w11,w287,w269,w2,w125,w14],[w11,w0,w334,w2,w125,w14],[w0,w1,w370,w2,w6,w307,w298],[w0,w1,w371,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 217 [16502001633997095905,1013311076703493688,2185340030999737056,16373718262857121251,16158419648527535906,14631673906429750448,16289021983698653502,16378267062702722582,3955460353530147096,4633667376521625843,16222494712112997629,17388663219576361507,1432726658739199824,6137846507782672910,1217162824584676066,17374340977650687774,7052388887142741533,2388791389424853475,16511359399637687793,5765980756756008962,14754324603363058478,28188]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w372,w6,w14,w298],[w0,w1,w373,w6,w14,w298],[w0,w1,w374,w6,w14,w298],[w66,w269,w1,w6,w14,w298],[w66,w253,w0,w6,w14,w298],[w66,w0,w1,w6,w375,w14],[w376,w51,w0,w1,w2,w6,w298],[w376,w0,w1,w2,w6,w285,w298],[w260,w0,w1,w2,w284,w6,w298],[w377,w0,w1,w2,w6,w86,w298],[w378,w0,w1,w2,w6,w27,w298],[w0,w1,w2,w264,w6,w298,w279],[w253,w0,w379,w2,w14,w298],[w0,w379,w320,w2,w6,w14,w298],[w0,w1,w2,w125,w86,w298,w380],[w51,w0,w1,w2,w6,w298,w380],[w277,w0,w1,w2,w6,w298,w380],[w0,w1,w2,w6,w381,w86,w298],[w382,w278,w2,w6,w14,w298],[w278,w1,w281,w6,w14,w298],[w299,w278,w1,w6,w14,w298],[w278,w383,w2,w6,w14,w298],[w302,w1,w2,w6,w125,w14,w298],[w302,w1,w2,w6,w14,w298],[w253,w278,w2,w6,w125,w14,w298],[w253,w278,w2,w6,w14,w298],[w278,w1,w2,w125,w14,w86,w298],[w319,w278,w1,w2,w125,w14,w298],[w301,w278,w1,w2,w6,w125,w14],[w301,w278,w1,w2,w125,w14],[w384,w278,w1,w2,w6,w125,w14],[w278,w1,w2,w6,w125,w14,w303],[w266,w278,w1,w2,w14,w86,w298],[w301,w266,w278,w1,w2,w14],[w278,w1,w2,w321,w6,w46,w298],[w51,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w6,w46,w303],[w278,w261,w2,w6,w14,w298],[w278,w1,w2,w6,w285,w14,w298],[w319,w260,w278,w1,w2,w6,w298],[w260,w278,w1,w2,w6,w303],[w278,w1,w2,w6,w385,w14,w298],[w277,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w386,w6,w14,w86],[w278,w1,w2,w6,w86,w303],[w278,w1,w2,w387,w6,w14,w298],[w278,w1,w2,w264,w6,w14,w298],[w44,w278,w1,w2,w386,w6,w14],[w44,w278,w1,w2,w6,w303],[w278,w1,w2,w6,w14,w307],[w278,w1,w2,w6,w307],[w278,w1,w2,w6,w14,w304],[w278,w1,w2,w306,w6,w14],[w278,w1,w2,w388,w6,w14],[w0,w1,w2,w125,w86,w282,w303],[w291,w0,w2,w125,w14,w282],[w360,w0,w1,w2,w125,w14,w282],[w0,w389,w2,w125,w14,w282],[w0,w1,w2,w125,w14,w304,w282],[w308,w0,w2,w6,w125,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 261 [16507352188704546785,8456404090467121,2369087880970645003,4470735227773448206,585340468387360992,1009056664549080587,795733263919547276,16150753444606721807,3678886874848624883,17362221745163668994,16302532620949959859,3316354676384989681,4023598210555467,16190756267510247475,3402486242555797249,3390965206730454198,339091456367406923,3423567734361829602,15997034563803066551,1296476914612221106,16361026915231118514,8138609136454533361,13021228276902668303,2256038560047956707,1009053926193946946,4819327554447023617,12692062945748770894,137628426737]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w1,w2,w6,w305,w14,w282],[w266,w291,w0,w2,w14,w282],[w360,w266,w0,w1,w2,w14,w282],[w266,w0,w389,w2,w14,w282],[w266,w0,w1,w2,w14,w304,w282],[w51,w0,w1,w2,w6,w282,w303],[w390,w51,w0,w1,w2,w6,w282],[w308,w0,w2,w6,w46,w282],[w0,w1,w2,w306,w6,w46,w282],[w0,w309,w2,w6,w46,w282],[w0,w1,w2,w391,w6,w46,w282],[w0,w1,w2,w6,w285,w282,w303],[w260,w308,w0,w2,w6,w282],[w260,w0,w1,w2,w306,w6,w282],[w277,w0,w1,w2,w6,w282,w303],[w308,w0,w2,w6,w86,w282],[w0,w309,w2,w6,w86,w282],[w0,w1,w2,w264,w6,w282,w303],[w44,w0,w1,w2,w6,w307,w282],[w44,w308,w0,w2,w6,w282],[w291,w0,w2,w392,w6,w14],[w310,w393,w2,w6,w14,w282],[w310,w278,w2,w6,w14,w86,w282],[w311,w310,w278,w2,w6,w14],[w310,w278,w2,w6,w14,w279],[w382,w278,w2,w6,w14,w282],[w278,w394,w2,w6,w14,w282],[w278,w1,w281,w6,w14,w282],[w395,w278,w2,w6,w14,w282],[w299,w278,w1,w6,w14,w282],[w278,w383,w2,w6,w14,w282],[w302,w1,w2,w6,w125,w14,w282],[w302,w1,w2,w6,w14,w282],[w253,w278,w2,w6,w125,w14,w282],[w253,w278,w2,w6,w14,w282],[w278,w1,w2,w125,w14,w86,w282],[w319,w278,w1,w2,w125,w14,w282],[w311,w278,w1,w2,w6,w125,w14],[w311,w278,w1,w2,w125,w14],[w314,w278,w1,w2,w6,w125,w14],[w278,w1,w2,w6,w125,w14,w279],[w278,w396,w2,w6,w14,w282],[w266,w278,w1,w2,w14,w86,w282],[w311,w266,w278,w1,w2,w14],[w140,w278,w2,w6,w14,w282],[w278,w1,w2,w321,w6,w46,w282],[w51,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w6,w46,w279],[w278,w261,w2,w6,w14,w282],[w278,w1,w2,w6,w285,w14,w282],[w319,w260,w278,w1,w2,w6,w282],[w260,w278,w1,w2,w6,w279],[w278,w1,w2,w6,w385,w14,w282],[w277,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w392,w6,w14,w86],[w278,w1,w2,w6,w86,w279],[w278,w1,w2,w387,w6,w14,w282],[w278,w1,w2,w264,w6,w14,w282],[w44,w278,w1,w2,w392,w6,w14],[w44,w278,w1,w2,w6,w279]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 353 [5035884278269027631,17334625510066741262,5425589556776067232,1011637895401092879,10517229701591855391,13638640752482323979,6117210719955066658,12751994782007361598,2314326709102119691,12682738948325253600,12685282257234952368,4484395685875221427,7052413678781467403,136148002502544909,3316303759499213662,16190618724912210403,63628785379520256,3386775343678415678,4277914835777227530,17753716835753254974,12732767334742388658,229748654548771760,7052367649851854384,2453054562479316799,17501044360247182115,37750599510327366,2453057866782605875,16144210528807662067,16339887252819345958,3522045738371235329,16284206042611331086,135301701323198027,16194151520206139147,18073001526787259958,17451116770827652067,2356028344387285681,17519568928350358302,2355582094253443926,266888953355]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w278,w1,w2,w6,w14,w312],[w278,w1,w2,w6,w312],[w278,w1,w2,w6,w14,w286],[w278,w1,w2,w284,w6,w14],[w278,w1,w2,w397,w6,w14],[w253,w269,w2,w6,w14,w282],[w314,w269,w1,w2,w6,w14],[w319,w269,w1,w2,w6,w14,w282],[w253,w0,w2,w6,w398,w14],[w322,w253,w0,w6,w14,w282],[w319,w253,w0,w2,w6,w14,w282],[w0,w1,w2,w125,w86,w282,w279],[w319,w0,w1,w2,w6,w398,w14],[w319,w0,w1,w2,w399,w14,w282],[w326,w0,w1,w2,w125,w14,w282],[w0,w1,w2,w125,w14,w286,w282],[w346,w0,w2,w6,w14,w282],[w314,w317,w1,w2,w6,w125,w14],[w0,w1,w2,w6,w283,w14,w282],[w0,w400,w2,w6,w14,w282],[w326,w266,w0,w1,w2,w14,w282],[w266,w0,w1,w2,w14,w286,w282],[w51,w0,w1,w2,w6,w282,w279],[w323,w51,w0,w1,w2,w6,w282],[w0,w1,w2,w284,w6,w46,w282],[w0,w1,w2,w313,w6,w46,w282],[w322,w0,w261,w6,w14,w282],[w0,w1,w2,w6,w285,w282,w279],[w260,w0,w1,w2,w284,w6,w282],[w401,w0,w2,w6,w14,w282],[w402,w0,w1,w2,w6,w282],[w0,w403,w2,w6,w14,w282],[w277,w0,w1,w2,w6,w282,w279],[w319,w404,w0,w2,w6,w14,w282],[w404,w0,w2,w6,w14,w282],[w405,w0,w2,w6,w14,w282],[w0,w1,w2,w264,w6,w282,w279],[w44,w0,w1,w2,w6,w312,w282],[w406,w0,w1,w2,w6,w14],[w327,w0,w328,w6,w14,w282],[w330,w0,w329,w6,w14,w282],[w359,w288,w1,w2,w6,w14],[w287,w407,w0,w2,w6,w14],[w408,w287,w0,w1,w6,w14],[w359,w1,w409,w2,w6,w14],[w291,w0,w409,w2,w6,w14],[w287,w291,w359,w2,w6,w14],[w287,w359,w1,w2,w6,w410,w14],[w360,w287,w359,w1,w2,w6,w14],[w287,w291,w0,w2,w6,w410,w14],[w360,w287,w291,w0,w2,w6,w14],[w411,w287,w0,w2,w6,w14],[w287,w0,w412,w2,w6,w14],[w413,w287,w0,w2,w6,w14],[w294,w288,w1,w2,w6,w14],[w287,w291,w294,w2,w6,w14],[w287,w294,w1,w2,w6,w295,w14],[w369,w287,w294,w1,w2,w6,w14],[w287,w291,w0,w2,w6,w295,w14],[w369,w287,w291,w0,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 192 [3327948242265591776,16194732377663176672,17429055762344648179,2172458135027724081,5413905099021090335,356312917295905611,91207521235173438,1504220983900111150,17488028084086329824,17518886130854293281,2453054757877622301,463604895293840131,17334633278605615902,17573075367884861344,15272461701622603730,3459296807294480608,16370043399920566110,4557555916101332484,16357142251310382595,4478233473796083271,18252573500637230308,21731610848]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w414,w287,w0,w1,w6,w14],[w415,w287,w0,w2,w6,w416],[w287,w0,w263,w2,w6,w416],[w415,w287,w0,w417,w2,w6],[w269,w296,w1,w2,w6,w14],[w253,w0,w296,w2,w6,w14],[w314,w0,w296,w2,w6,w14],[w253,w287,w269,w2,w6,w14],[w319,w287,w269,w1,w2,w6,w14],[w319,w253,w287,w0,w2,w6,w14],[w415,w287,w0,w2,w125,w14],[w319,w287,w0,w1,w2,w399,w14],[w0,w418,w1,w2,w6,w14],[w346,w287,w0,w2,w6,w14],[w266,w415,w287,w0,w2,w14],[w287,w0,w419,w2,w6,w14],[w420,w287,w0,w2,w6,w14],[w402,w287,w0,w1,w2,w6],[w253,w269,w289,w6,w14,w298],[w342,w253,w269,w2,w6,w14],[w314,w253,w269,w2,w6,w14,w298],[w314,w253,w269,w2,w6,w14],[w301,w269,w1,w2,w421,w14,w298],[w269,w1,w334,w2,w6,w14],[w314,w384,w269,w1,w2,w6,w14],[w422,w269,w1,w6,w14,w298],[w269,w423,w2,w6,w14,w298],[w269,w1,w2,w6,w14,w424],[w301,w269,w1,w2,w321,w14,w298],[w253,w0,w2,w6,w425,w14],[w253,w0,w334,w2,w6,w14],[w253,w0,w289,w6,w375,w14],[w384,w253,w0,w289,w6,w14],[w253,w317,w2,w6,w125,w14,w298],[w314,w253,w317,w2,w6,w125,w14],[w314,w253,w0,w2,w6,w398,w14],[w253,w0,w362,w6,w14,w298],[w426,w253,w0,w2,w6,w14],[w253,w0,w365,w6,w14,w298],[w253,w0,w2,w6,w14,w427],[w319,w342,w253,w0,w2,w6,w14],[w253,w317,w2,w6,w14,w298],[w253,w0,w328,w6,w14,w298],[w314,w253,w317,w2,w6,w14],[w314,w253,w0,w328,w6,w14],[w314,w253,w0,w428,w6,w14],[w314,w253,w0,w2,w392,w6,w14],[w314,w253,w0,w2,w6,w14,w318],[w314,w319,w253,w0,w2,w6,w14],[w308,w0,w1,w2,w125,w86,w298],[w319,w0,w1,w2,w6,w425,w14],[w291,w0,w429,w125,w14,w298],[w311,w291,w0,w2,w125,w14],[w430,w346,w0,w2,w6,w14],[w431,w346,w0,w2,w6,w14],[w0,w1,w432,w2,w6,w14],[w384,w317,w1,w2,w6,w125,w14],[w384,w327,w0,w2,w6,w14],[w0,w1,w2,w433,w6,w298],[w301,w266,w434,w1,w2,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 193 [17501320491733763554,16434178963004080608,4486395573997855318,4819764354335261409,1183905622525206974,10096508551735356929,16429146906299142479,3337413881113937104,3020988341420962272,13929389569569505294,4089637064352575928,13010388834940659,4480801131573726003,3593958483080130563,1306011959475363918,1013838017651081278,16361088039781601003,5634015288612757008,702178]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w266,w407,w0,w2,w14,w298],[w301,w266,w359,w1,w2,w14],[w301,w266,w291,w0,w2,w14],[w266,w291,w359,w2,w14,w298],[w360,w266,w359,w1,w2,w14,w298],[w360,w266,w0,w435,w2,w14,w298],[w266,w291,w0,w2,w410,w14,w298],[w360,w266,w291,w0,w2,w14,w298],[w311,w266,w291,w0,w2,w14],[w0,w1,w2,w208,w391,w46,w298],[w51,w0,w1,w2,w391,w46,w298],[w51,w0,w1,w2,w436,w14,w298],[w51,w308,w0,w1,w2,w6,w298],[w51,w0,w1,w309,w2,w6,w298],[w308,w0,w1,w2,w6,w285,w298],[w437,w0,w289,w6,w14,w298],[w311,w437,w0,w2,w6,w14],[w437,w0,w289,w354,w14,w298],[w311,w437,w0,w2,w354,w14],[w301,w438,w0,w2,w6,w14],[w439,w0,w320,w2,w6,w14,w298],[w0,w320,w328,w6,w14,w298],[w330,w0,w320,w6,w14,w298],[w0,w440,w320,w2,w6,w14,w298],[w277,w0,w320,w6,w14,w298],[w441,w0,w1,w2,w6,w298],[w442,w0,w1,w2,w6,w86,w298],[w415,w0,w309,w2,w6,w86,w298],[w277,w308,w0,w1,w2,w6,w298],[w443,w0,w2,w6,w14,w298],[w319,w327,w0,w2,w6,w14,w298],[w308,w0,w1,w2,w264,w6,w298],[w444,w0,w1,w264,w6,w298,w303],[w0,w445,w2,w6,w14,w298],[w44,w446,w0,w1,w2,w6,w298],[w291,w0,w2,w6,w447,w14],[w448,w0,w1,w2,w6,w14],[w448,w291,w0,w2,w6,w14],[w0,w1,w449,w2,w6,w14],[w359,w1,w389,w2,w6,w14],[w450,w359,w1,w6,w14,w298],[w359,w451,w2,w6,w14,w298],[w291,w0,w389,w2,w6,w14],[w452,w1,w389,w2,w6,w14],[w0,w389,w453,w2,w6,w14],[w314,w327,w0,w2,w6,w14],[w454,w0,w1,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 78 [10242277703564799659,16254047474919989555,352129585621519929,16213062085350842670,1089338743829971087,3324184557470629403,1217013359728009696,7931085695009350718]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 407 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w455,w1,w2,w6,w14,w298],[w456,w0,w1,w2,w6,w14],[w457,w0,w396,w2,w6,w14,w298],[w457,w0,w1,w289,w6,w14,w298],[w0,w1,w2,w458,w6,w14,w298],[w459,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w460,w14,w298],[w277,w0,w1,w9,w6,w14,w298],[w461,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w9,w6,w86,w298,w303],[w390,w0,w1,w2,w9,w6,w86,w298],[w0,w1,w2,w462,w6,w14,w298],[w0,w1,w2,w463,w6,w14,w298],[w44,w0,w1,w2,w9,w6,w298,w303],[w291,w0,w2,w9,w6,w14,w298],[w464,w0,w1,w2,w6,w14,w298],[w360,w0,w1,w2,w9,w6,w14,w298],[w0,w1,w2,w465,w6,w14,w298],[w0,w1,w2,w9,w6,w14,w304,w298],[w466,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w9,w306,w6,w14,w298],[w0,w309,w2,w9,w6,w14,w298],[w0,w1,w2,w467,w6,w14,w298],[w0,w1,w2,w9,w391,w6,w14,w298],[w468,w1,w2,w6,w14,w298],[w319,w0,w1,w2,w61,w14,w298],[w469,w0,w1,w2,w6,w14],[w0,w1,w470,w2,w14,w86,w298],[w319,w0,w1,w470,w2,w14,w298],[w0,w1,w2,w321,w6,w87,w298],[w0,w1,w2,w471,w6,w14,w298],[w11,w253,w0,w2,w6,w14,w298],[w129,w11,w0,w289,w6,w14,w298],[w129,w11,w0,w2,w321,w6,w14,w298],[w319,w129,w11,w0,w2,w6,w14,w298],[w0,w320,w2,w6,w14,w282],[w129,w278,w2,w6,w14,w282],[w322,w129,w0,w6,w14,w282],[w129,w0,w2,w321,w6,w14,w282],[w129,w0,w2,w6,w14,w86,w282],[w319,w129,w0,w2,w6,w14,w282],[w44,w129,w0,w2,w6,w14,w282],[w129,w0,w2,w6,w14,w282,w472],[w311,w129,w0,w2,w6,w14,w282],[w129,w0,w2,w6,w14,w282,w279],[w323,w129,w0,w2,w6,w14,w282],[w0,w1,w2,w6,w473,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 538 [12891886011212103169,2164839949611735278,3594169378951855851,7940661148181740334,459897257272094267,1274825321154224382,16261097343983674782,12329478459646624855,1179609595177526638,12758730943995187633,1648335106857655274,16216900275350278158,1635191498467188310,1244135800048903550,5971790809218814176,6831976380690180638,1031349467843059726,16167483200676868064,11377515818407108177,12747278229082925886,1793873493766353376,5900297214978679310,12543338262957022190,1274993813946769894,1360952494354287646,5625245851184443518,16144994607945356003,17785471255379530335,16195210205220773729,130869724218147056,13107036282167549790,13897946884335334745,229935898875870808,16843707885204803153,2179775315606200817,17658358716699841789,122072183525814496,13897830480072737040,17807018858937847290,16506076429075328013,4626134967284511155,16234281346618441953,230861415115861841,3995083848162110,12746032413594940213,16144900191007146977,13165393962337312560,16387309583352139270,6774556233773080064,2248128610679627291,1089397083728778033,7130695608567533144,14844116653646872805,2297147044766047759,513486416]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w1,w474,w2,w6,w14,w298],[w129,w415,w0,w2,w6,w14,w298],[w277,w129,w0,w1,w6,w14,w298],[w475,w0,w1,w2,w6,w14,w298],[w181,w0,w1,w2,w6,w14,w298],[w129,w0,w263,w2,w6,w14,w298],[w11,w0,w289,w6,w10,w14,w298],[w11,w0,w361,w6,w10,w14,w298],[w266,w11,w0,w2,w10,w14,w298],[w150,w0,w1,w2,w125,w14,w298],[w476,w0,w1,w2,w125,w14,w298],[w266,w0,w1,w2,w14,w245,w298],[w150,w266,w0,w1,w2,w14,w298],[w266,w0,w1,w2,w14,w298,w472],[w476,w266,w0,w1,w2,w14,w298],[w0,w1,w2,w6,w477,w14,w298],[w0,w1,w478,w2,w6,w14,w298],[w150,w260,w0,w1,w2,w6,w298],[w0,w320,w2,w6,w10,w14,w298],[w0,w1,w479,w2,w6,w14,w298],[w150,w480,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w10,w307,w298],[w358,w0,w1,w2,w6,w10,w298],[w481,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w482,w6,w14,w298],[w452,w1,w2,w6,w14,w298],[w325,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w483,w6,w14,w298],[w484,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w485,w14,w298],[w0,w1,w2,w6,w486,w14,w298],[w0,w1,w2,w6,w487,w14,w298],[w11,w287,w0,w2,w289,w6,w14],[w266,w11,w0,w1,w289,w14,w298],[w11,w0,w1,w2,w345,w6,w14],[w344,w11,w0,w1,w2,w6,w14],[w488,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w290,w298],[w337,w0,w1,w289,w6,w14,w298],[w0,w1,w366,w289,w6,w14,w298],[w489,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w298,w490],[w311,w0,w1,w289,w6,w14,w298],[w0,w1,w491,w289,w6,w14,w298],[w11,w253,w0,w289,w6,w14,w298],[w11,w287,w0,w289,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 539 [16599777728354194496,4675121542447633472,280627531901453281,16226041877766413083,1289188769007344386,16362391578243646798,3330096513616526915,6043951757410574816,12961361919611102014,7944881073539645925,13250010473170871265,16437615568226160870,2187480689355603457,2443401678962103010,12817559210609021214,12543052788287942175,7110646014036946741,13105512861419142726,16150546178665461996,10280340378490563763,142723506484691685,16150478810375068433,136601236752200223,7941730353814758478,7947690075803767008,3330097665375334880,13106440438034890331,3882296667183917032,17518557584094538574,14042591068532302625,16335084924976434708,16329508964219826482,3319399277063523889,7732118791718306847,2178420856044008161,16361895359426642401,2707209718140177939,15050763979746860847,16347533451822240480,11669076353495343617,4483667054370624035,12836754479458136289,11741134153693663468,319670842458955555,3811087497997000528,14632568891716607934,4305990671835623214,4484268851215597795,17155024288073512419,3102438166134711042,16281460513086575886,16409942432523875811,4264382056734904819,57177263734776606]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w11,w287,w0,w289,w6,w14],[w11,w0,w1,w345,w289,w6,w14],[w344,w11,w0,w1,w289,w6,w14],[w253,w0,w2,w289,w6,w14,w298],[w266,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w46,w298],[w260,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w298,w492],[w480,w0,w1,w289,w6,w14,w298],[w0,w1,w2,w345,w289,w6,w14],[w344,w0,w1,w2,w289,w6,w14],[w344,w0,w1,w2,w6,w14],[w319,w0,w1,w2,w289,w6,w14,w298],[w253,w0,w289,w6,w14,w298],[w0,w1,w493,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w494,w298],[w495,w0,w1,w289,w6,w14,w298],[w496,w0,w1,w289,w6,w14,w298],[w0,w1,w345,w289,w6,w14,w298],[w0,w1,w345,w289,w6,w14],[w0,w1,w289,w6,w14,w298,w497],[w344,w0,w1,w289,w6,w14,w298],[w344,w0,w1,w289,w6,w14],[w498,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w321,w6,w14,w298],[w0,w1,w289,w6,w14,w86,w298],[w319,w0,w1,w289,w6,w14,w298],[w44,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w386,w6,w14,w298],[w0,w1,w289,w6,w14,w298,w499],[w301,w0,w1,w289,w6,w14,w298],[w500,w0,w1,w289,w6,w14,w298],[w0,w1,w289,w6,w501,w14,w298],[w0,w1,w289,w6,w14,w298,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 684 [14685061893407624139,3398826914808008251,1026292064206249753,3617920071305936191,3103345256786890226,1013786760910607123,2246787222131835875,4273422639964433982,16361895346540962078,16483420046822694419,7727707360418151956,13703114715242115854,12758713317373911781,4170798232905661969,3319154788045824030,1009404463227855147,2173881903742130917,1349355984268625123,17789357280876960062,16514158765245800001,12612299000903668529,1616533806702708195,16960153659961894206,359984359940942142,6157038546106454546,13971504008686277905,12624463811937637092,2184775570406896434,2174980472876242163,3466588411791487851,1035598275516542547,4472550587521454563,16370049067984741675,18022827442562789393,3523241133647534848,1225008901658830222,17441971732919227215,17568787659320597277,16401547868338732301,16068875416189854390,6565673213385110449,3459661922525130981,121626949818875395,16437880215547350555,17400534506414292789,18064464813091687197,16509664834268216093,12961674441799098130,5900065425825144370,2158266231641023006,2360413000262958075,1022386789209583845,17429968272675197410,2602803452908936221,14763836783640829742,1361513698643342060,3102421324513804562,16408270689735169249,16072874152664690257,16293483617354769872,3742261622253560321,3450600842891825378,13065473424706573295,12542562712809374129,13969900155239261109,16095367448833972980,1005958061487273921,13055415118441029327,2730111816777462707,16409396436284898034,6043934130830478867,4484193268646879678,4268005132618051043]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w390,w0,w1,w289,w6,w14,w298],[w502,w0,w1,w289,w6,w14,w298],[w11,w0,w396,w2,w6,w14,w298],[w457,w11,w287,w0,w2,w6,w14],[w488,w0,w361,w1,w6,w14,w298],[w0,w361,w1,w6,w14,w290,w298],[w337,w0,w361,w1,w6,w14,w298],[w0,w361,w1,w366,w6,w14,w298],[w0,w361,w1,w6,w14,w298,w490],[w311,w0,w361,w1,w6,w14,w298],[w11,w287,w0,w361,w6,w14],[w0,w361,w1,w321,w6,w14,w298],[w0,w361,w1,w6,w14,w86,w298],[w319,w0,w361,w1,w6,w14,w298],[w44,w0,w361,w1,w6,w14,w298],[w11,w0,w2,w6,w503,w14,w298],[w11,w0,w1,w362,w6,w14,w298],[w488,w0,w1,w2,w6,w290,w298],[w488,w11,w287,w0,w2,w6,w14],[w489,w0,w1,w2,w6,w14,w290,w298],[w11,w287,w0,w2,w6,w14,w290,w298],[w11,w287,w0,w2,w6,w14,w290],[w0,w1,w2,w125,w14,w290,w298],[w266,w0,w1,w2,w14,w290,w298],[w504,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w321,w6,w290,w298],[w0,w1,w2,w386,w6,w14,w290,w298],[w390,w0,w1,w2,w6,w290,w298],[w11,w0,w505,w2,w6,w14,w298],[w11,w0,w1,w365,w6,w14,w298],[w337,w0,w1,w366,w2,w6,w298],[w337,w11,w287,w0,w2,w6,w14],[w0,w1,w2,w365,w6,w14,w298],[w0,w1,w365,w6,w14,w298],[w337,w0,w1,w2,w125,w14,w298],[w337,w266,w0,w1,w2,w14,w298],[w337,w260,w0,w1,w2,w6,w298],[w337,w44,w0,w1,w2,w6,w298],[w489,w0,w1,w366,w2,w6,w14,w298],[w11,w287,w0,w366,w2,w6,w14,w298],[w11,w287,w0,w366,w2,w6,w14],[w11,w0,w2,w6,w447,w14,w298],[w11,w0,w1,w506,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w339,w298],[w11,w0,w1,w2,w6,w339,w298],[w11,w0,w1,w340,w2,w6,w298],[w489,w0,w1,w2,w6,w14,w490],[w11,w287,w0,w2,w6,w14,w490]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 671 [3337924760875187771,13249680136677446114,6119462669069128172,12818016680745698018,13452721650903290339,2247828050782797370,1004550649010064954,153155511458541165,2387486390959072176,359742728622629678,13034242057935266306,1958726165236422326,17447195245437575182,3316588032032174746,5481412574705738347,4252803683962723883,1337053534792822814,2612337022642043666,18365990515237285662,12890342151780688278,17501637393244890351,4791284653031518102,1218943035743986014,16221468114664226897,16293508942327059121,1307420115203145266,12624403080092203951,15339842230746287674,805135741318213861,16089972931473750993,3322265718708107984,16078149886309228893,16992326733842737872,15050799138348596817,10280340377229749852,12778513029801321189,1019425877082717715,4255447420899492550,2478719361467212558,2167607673830114275,3324050291622469931,13470598802908783587,3666973405675381681,16289990589927013807,15123666137431389104,13704756242559352373,3595295351807824097,3331275255543029534,71770681395884518,7053233372186694113,5995754684382700318,2184494402907339758,3666268011886744547,5631111896533511699,18064302104161530593,1202779968007703530,2509031731569188206,3331289414143843074,2730111814427615968,2387998703497568366,7760532180603923969,3593990246534674018,12638825550944956206,16293461492750257678,16144906718737916608,4403947461671603753,16221468320822899424,212933815]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w11,w291,w0,w2,w6,w14,w298],[w0,w1,w2,w125,w14,w298,w490],[w266,w0,w1,w2,w14,w298,w490],[w507,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w386,w6,w14,w490],[w11,w341,w1,w2,w6,w14,w298],[w11,w0,w389,w2,w6,w14,w298],[w11,w0,w1,w328,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w286,w298],[w311,w0,w1,w491,w2,w6,w14],[w311,w11,w287,w0,w2,w6,w14],[w341,w1,w2,w6,w14,w298],[w0,w1,w2,w328,w6,w14,w298],[w0,w1,w328,w6,w14,w298],[w311,w287,w0,w2,w6,w14],[w311,w0,w1,w2,w6,w125,w14,w298],[w311,w0,w1,w2,w125,w14,w298],[w311,w266,w0,w1,w2,w14,w298],[w311,w500,w0,w1,w2,w6,w14],[w11,w287,w0,w2,w6,w14,w499],[w301,w11,w287,w0,w2,w6,w14],[w11,w287,w0,w2,w6,w14,w303],[w390,w11,w287,w0,w2,w6,w14],[w11,w287,w291,w0,w2,w6,w14],[w287,w291,w0,w2,w6,w14],[w11,w287,w0,w2,w6,w343,w14],[w11,w287,w0,w2,w343,w14],[w11,w287,w0,w288,w2,w6,w14],[w11,w287,w0,w288,w2,w14],[w11,w287,w0,w2,w6,w14,w416],[w11,w287,w0,w417,w2,w6,w14],[w11,w287,w0,w2,w6,w125,w14],[w11,w287,w0,w2,w125,w14],[w266,w11,w287,w0,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 667 [12745523332367716043,658104348561182246,9084288549308850734,16374545003543884515,3319680823209289400,3344770438229478928,2242287817255235131,16144080075285859900,16406681843385978406,2167044732485336649,2585961330865594411,16400698272323256110,2581089519569671776,12948096590968971310,16360437507078036979,1019452573856170672,12746262212771515945,2369776360341835302,813826767337829134,1636180086945222624,16802461684269770078,17504487910334864883,136548468984352029,16819676395136477675,18332815964723341579,2605304578544033536,1315933015716725172,3314954670822157872,12745229511585652251,230495628540392174,16167412141543811982,12948378918562169108,6727833856125901811,4259879546752515874,6790146362741810206,16365583165263062500,2175770461021945381,2171266488787710434,17429241836182512235,4476895849245368786,13165395117244928479,16623042471283330566,12821486314132808698,11452968249129436646,2307217527900634731,1288276742047551262,16216914761250427359,1963045791460303143,2369011128579711259,16095420062229770529,13105722164267315424,17357486619993307110,4484193275975164451,16460159019978650852,2157862093458777122,16171136802032919229,16085924618530287408,17777593262301721297,16625567855353424708,2789947183175312419,7717799773623511838,6727795247733269086,4820737134897012763,4476002565913567518,1246967068795735540,2167725854919155935,4935415177015574293,13024711263465188971,10240621394479109090,1021769515248771551,5704701036494452415,1289075000645640885,1233488692130354206,4850783567]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w266,w11,w287,w0,w2,w14],[w11,w287,w0,w2,w6,w14,w46],[w260,w11,w287,w0,w2,w6,w14],[w11,w287,w0,w2,w321,w6,w14],[w11,w287,w0,w2,w6,w14,w86],[w319,w11,w287,w0,w2,w6,w14],[w44,w11,w287,w0,w2,w6,w14],[w11,w269,w1,w2,w6,w14,w298],[w266,w11,w0,w1,w125,w14,w298],[w319,w11,w0,w1,w2,w125,w14,w298],[w255,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w375,w14],[w384,w11,w0,w1,w2,w6,w14],[w11,w269,w1,w2,w125,w14,w298],[w11,w253,w0,w2,w125,w14,w298],[w11,w0,w1,w2,w375,w125,w14],[w384,w11,w0,w1,w2,w125,w14],[w266,w11,w0,w396,w2,w14,w298],[w508,w0,w1,w2,w6,w14,w298],[w0,w1,w509,w2,w6,w14,w298],[w11,w140,w0,w2,w6,w14,w298],[w510,w0,w1,w2,w6,w14,w298],[w511,w0,w1,w2,w6,w14,w298],[w11,w0,w261,w2,w6,w14,w298],[w512,w0,w1,w2,w6,w14,w298],[w513,w0,w1,w2,w6,w14,w298],[w11,w0,w320,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w307,w298],[w11,w0,w1,w2,w6,w307,w298],[w358,w11,w0,w1,w2,w6,w298],[w11,w359,w1,w2,w6,w14,w298],[w360,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w304,w298],[w0,w1,w2,w6,w14,w514,w298],[w515,w0,w1,w2,w6,w14,w298],[w516,w0,w1,w2,w6,w14,w298],[w0,w1,w517,w2,w6,w14,w298],[w11,w308,w0,w2,w6,w14,w298],[w518,w0,w1,w2,w6,w14,w298],[w519,w0,w1,w2,w6,w14,w298],[w11,w0,w309,w2,w6,w14,w298],[w520,w0,w1,w2,w6,w14,w298],[w521,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 705 [17374389551713102609,1361129315804457812,1001682723010582799,5650766376989511707,1216937351711928592,7732135318844875294,6727601664967368974,1536010314699636257,14258752723713330721,6723332067945311817,1017832337331593697,2383448460746260001,1953205740526984462,16072859854433411328,2163367061677274848,16147007012805604065,12746594655851789848,1419164251270132194,12760867295083164238,1707116111282831283,297006754745425393,12889371175424824702,2178385602943001830,16361895359426642401,351648030650297875,12961692125492157968,7724523150523060706,12817260288616042723,3459662682180204257,5831797446190546718,2503470108700128014,2310815129943651296,639794479069462542,8003180350132848609,4481387713887573753,9083181982045823761,3679722499656376606,13033714731149496864,1612817661531402474,2176333390110843393,16221404972437304033,207447255720922674,16153868567970211118,6773807614524993046,1153732042293687266,279625603275087918,7363322040062959406,17056731779246720689,2945580784383299072,17055659684021562190,7732163652539345650,1015493405290127374,16182032557827760352,16077852997882695203,16305193579181488321,16180953013182272576,12745202604403797552,16370086628655236580,1009336284959612401,14849462745237961490,136064830869398016,2458457300616339982,12818028358918692189,2157755415467537635,16407425714812412926,4084540193598287412,13106070854720152078,850631384180596274,1022583056268779646,4058563871813856]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w269,w1,w2,w6,w14,w27,w298],[w253,w0,w2,w6,w14,w27,w298],[w66,w0,w1,w6,w125,w14,w298],[w0,w1,w2,w125,w27,w86,w298],[w0,w1,w2,w6,w522,w14,w298],[w0,w1,w2,w6,w375,w14,w27],[w384,w0,w1,w2,w6,w14,w27],[w523,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w524,w6,w14,w298],[w266,w0,w1,w2,w27,w86,w298],[w0,w1,w2,w190,w6,w46,w298],[w51,w0,w1,w2,w6,w27,w298],[w376,w0,w1,w2,w6,w46,w298],[w0,w1,w2,w6,w285,w27,w298],[w260,w0,w1,w2,w190,w6,w298],[w260,w0,w1,w2,w6,w298,w279],[w376,w260,w0,w1,w2,w6,w298],[w0,w1,w525,w2,w6,w14,w298],[w66,w480,w0,w1,w6,w14,w298],[w0,w320,w2,w6,w14,w27,w298],[w0,w1,w526,w2,w6,w14,w298],[w277,w0,w1,w2,w6,w27,w298],[w0,w1,w2,w190,w6,w86,w298],[w0,w1,w2,w386,w6,w27,w86,w298],[w376,w0,w1,w2,w6,w86,w298],[w0,w1,w2,w264,w6,w27,w298],[w44,w0,w1,w2,w190,w6,w298],[w44,w0,w1,w2,w386,w6,w27,w298],[w301,w44,w0,w1,w2,w6,w27,w298],[w44,w0,w1,w2,w6,w298,w279],[w376,w44,w0,w1,w2,w6,w298],[w0,w1,w2,w6,w527,w14,w298],[w0,w1,w2,w528,w6,w14,w298],[w377,w0,w1,w2,w6,w14,w298],[w359,w1,w2,w6,w14,w27,w298],[w291,w0,w2,w6,w14,w27,w298],[w0,w1,w2,w6,w14,w529,w298],[w0,w1,w2,w6,w14,w530,w298],[w0,w1,w2,w531,w6,w14,w298],[w532,w1,w2,w6,w14,w298],[w330,w0,w1,w2,w6,w14,w298],[w330,w0,w1,w6,w14,w298],[w0,w1,w2,w284,w6,w14,w298],[w0,w1,w2,w533,w6,w14,w298],[w0,w1,w2,w534,w6,w14,w298],[w0,w1,w200,w6,w125,w14,w298],[w0,w1,w2,w535,w6,w14,w298],[w536,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w537,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 553 [6596636223537567968,16515560027978981470,6799079868168528562,1783162007216587235,1032227211600584542,1053294691073596912,16203764329083705061,6561301134427210986,352861877797453950,16554313811350244126,13467226350140214788,1031571078035781093,26998164876580578,13694867109654184677,16559188209199616229,16203690317035333050,3338943234257589789,16097259133237061323,3340384606809616096,1176947326643660208,12746152664289566542,13766096884510798309,13786942100082974906,7376352909352509017,3904077593638732257,64649092838711358,3697755345285080350,1720411444178977253,1247023073872270702,6583721357636147893,8058899484626284318,17646546877218700846,1217397850391256845,13250217997444732751,3340392147292976484,1031573003321888267,13956954410129951522,1225016494482397158,383619737170591403,420787634900644750,12746099574028428142,16364729759882424800,3338064753510049205,16515546335086878288,16550746086647209545,2152754028136648229,3315182649283174478,1022850576437943067,16626778611439636959,17730695795213819537,3595475462889203371,16408267168495660547,16288959539593342132,5998385315981430788,17435371109975210782,16285049611069831966,9242496534]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w538,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w539,w6,w14,w298],[w0,w379,w1,w2,w6,w86,w298],[w0,w379,w1,w2,w125,w14,w298],[w266,w0,w379,w1,w2,w14,w298],[w0,w379,w1,w2,w6,w46,w298],[w480,w0,w379,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w125,w14,w298,w380],[w0,w1,w2,w6,w46,w298,w380],[w540,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w86,w298,w380],[w0,w1,w2,w541,w6,w14,w298],[w0,w542,w1,w2,w6,w14,w298],[w250,w269,w1,w2,w6,w14,w298],[w253,w250,w0,w2,w6,w14,w298],[w250,w0,w1,w2,w125,w86,w298],[w250,w0,w1,w2,w6,w254,w298],[w250,w0,w1,w2,w6,w375,w14],[w384,w250,w0,w1,w2,w6,w14],[w543,w0,w1,w2,w6,w14,w298],[w250,w0,w1,w2,w6,w544,w298],[w266,w250,w0,w1,w2,w86,w298],[w51,w250,w0,w1,w2,w6,w298],[w545,w0,w1,w2,w6,w14,w298],[w250,w0,w320,w2,w6,w14,w298],[w0,w1,w546,w2,w6,w86,w298],[w277,w250,w0,w1,w2,w6,w298],[w250,w0,w1,w2,w386,w6,w86,w298],[w301,w250,w0,w1,w2,w6,w86,w298],[w250,w0,w1,w2,w6,w547,w86,w298],[w548,w250,w0,w1,w2,w6,w86,w298],[w0,w1,w2,w6,w381,w14,w298],[w250,w0,w1,w2,w6,w307,w298],[w0,w1,w549,w2,w6,w14,w298],[w250,w359,w1,w2,w6,w14,w298],[w250,w291,w0,w2,w6,w14,w298],[w550,w0,w1,w2,w6,w14,w298],[w250,w0,w1,w2,w6,w304,w298],[w551,w0,w1,w2,w6,w14,w298],[w287,w278,w2,w6,w14,w282],[w278,w1,w2,w6,w552,w14,w298],[w393,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w6,w14,w553,w298],[w554,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w6,w125,w14,w298],[w266,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w6,w14,w46,w298],[w260,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w321,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 631 [1289206352764318128,16239693400012618542,4477398325714230874,5659633102849291233,12560797395382648403,12760197346099260082,17428684511614218479,5418683517370040363,5404500835129143818,207497656388074431,572205703434732769,4268932109060273330,3385596416840616782,13034858760337949410,5899734677377255400,16506060231441025870,3111512360766530912,1237980723775749771,1035513090247955685,7930841010941922955,3338821120555897312,4490617379562197248,12329478096266022539,2514502463810364846,63347404211923790,10068907373711646990,2383017742802223585,16153940035739997664,16162910108771094866,1242522773615181332,1924411066905727717,16158436059326950847,16212110780235063343,12761477370473671867,10029008261361553888,16768277030613934942,16361141939554238003,7053550208620290224,5035919433622310454,1011953272951278350,1504323821472126179,2161926509313457665,17344453078293546217,792827833906561069,3324748035288399950,17294914057195761136,796580659591130647,16085659430832628235,1011503284166570498,16408267314928033291,16158364736689397938,3311274785207673776,16297981418472595536,17297464166632124416,3238615946168568604,5413573209674805392,3324922063602322251,5544178188615165311,17502307965157552715,562669246710958956,16191016310338702110,706795761345366418,4478513952071814667,12835453228620121727,1018060570930811360,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w278,w1,w2,w6,w14,w86,w298],[w319,w278,w1,w2,w6,w14,w298],[w44,w278,w1,w2,w6,w14,w298],[w278,w1,w2,w386,w6,w14],[w301,w278,w1,w2,w6,w14],[w278,w1,w2,w6,w14,w303],[w502,w278,w1,w2,w6,w14],[w287,w0,w2,w321,w6,w14,w282],[w287,w0,w2,w6,w14,w86,w282],[w319,w287,w0,w2,w6,w14,w282],[w44,w287,w0,w2,w6,w14,w282],[w287,w0,w2,w392,w6,w14],[w253,w0,w2,w6,w125,w14,w298,w282],[w253,w0,w2,w6,w14,w298,w282],[w322,w0,w1,w6,w125,w14,w298],[w0,w1,w2,w125,w14,w86,w298,w282],[w319,w0,w1,w2,w125,w14,w298,w282],[w0,w1,w2,w125,w14,w282,w499],[w301,w0,w1,w2,w6,w125,w14,w282],[w301,w0,w1,w2,w125,w14,w282],[w384,w0,w1,w2,w6,w125,w14,w282],[w314,w0,w1,w2,w6,w125,w14,w298],[w0,w1,w2,w6,w125,w14,w282,w303],[w0,w396,w2,w6,w14,w298,w282],[w266,w0,w1,w2,w14,w86,w298,w282],[w266,w0,w1,w2,w14,w282,w499],[w301,w266,w0,w1,w2,w14,w282],[w140,w0,w2,w6,w14,w298,w282],[w0,w1,w2,w321,w6,w46,w298,w282],[w51,w0,w1,w2,w6,w14,w298,w282],[w0,w1,w2,w6,w46,w282,w303],[w390,w0,w1,w2,w6,w46,w282],[w0,w261,w2,w6,w14,w298,w282],[w0,w1,w2,w6,w285,w14,w298,w282],[w260,w322,w0,w1,w6,w14,w298],[w319,w260,w0,w1,w2,w6,w298,w282],[w260,w0,w1,w2,w6,w282,w303],[w0,w1,w2,w6,w555,w14,w282],[w0,w1,w556,w2,w6,w14,w282],[w0,w1,w2,w6,w14,w557,w282],[w319,w480,w0,w1,w2,w6,w14,w282],[w0,w1,w558,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 714 [15038843724697897739,5184346163818394322,12731927601744229552,136437638458213616,16077324981553925707,1017829231308057362,13389002833024771001,3666128768479208628,13021225987167088643,16077299817352106720,841311877893055728,658930724421271310,2440953394611019534,16825374511230560335,65603658243391126,714241782926162798,5425436219655647439,16408548631483452171,1006537882553540784,17631627987252215439,12834755442731862892,2512894788513797364,648743679114096274,11172880143562248958,16190689350199937870,16478404903766461218,13034626007794912758,658722081795358948,12745765817362882080,16695444082011648740,4746990700141940257,16432298053884316478,10367324017846837426,17415947817287147666,3459661776261778667,13784964181015076355,14355765708725775,3321932709813747763,16080085076251364889,3844766002257477744,12889391089585454942,5905031848548765921,9165071661421290259,3612114616257355322,14916735282079532098,1953701190531296829,4842741935478016030,3613244588011098336,3314932663430689044,17415422096363954715,13020815061721227836,3017430590785712640,5183889611197374494,14192781406159126799,3683384722474266851,16366712429666516095,7927993193050619392,14946966677522091727,2449995593093469428,18230095488690904304,17645998371747268790,3314173559838913511,5912960589169052451,5412825237598453550,562771852749950795,14363895854654270,91294709486415371,11942912132915397152,16364644319366092305,799309493889375475,13119794465662627854,3764761005806989488,16153906849590009902,3607681260603908175,16150538297668542035,1360111698132439321,46]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w319,w322,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w385,w14,w298,w282],[w277,w0,w1,w2,w6,w14,w298,w282],[w0,w1,w2,w386,w6,w14,w86,w282],[w0,w1,w2,w392,w6,w14,w86,w298],[w0,w1,w2,w6,w86,w282,w303],[w390,w0,w1,w2,w6,w86,w282],[w0,w1,w2,w387,w6,w14,w298,w282],[w0,w1,w2,w264,w6,w14,w298,w282],[w44,w0,w1,w2,w386,w6,w14,w282],[w44,w0,w1,w2,w392,w6,w14,w298],[w44,w0,w1,w2,w6,w282,w303],[w0,w1,w2,w6,w14,w307,w282],[w0,w1,w2,w6,w307,w282],[w358,w0,w1,w2,w6,w282],[w359,w1,w2,w6,w14,w282],[w291,w0,w2,w6,w14,w282],[w559,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w392,w6,w14,w499],[w360,w0,w1,w2,w6,w14,w282],[w0,w389,w2,w6,w14,w282],[w0,w1,w2,w560,w6,w14,w282],[w0,w1,w2,w6,w14,w304,w282],[w0,w1,w2,w6,w14,w561,w282],[w0,w1,w2,w6,w312,w298],[w0,w1,w2,w6,w14,w562,w282],[w563,w0,w1,w2,w6,w14,w282],[w308,w0,w2,w6,w14,w282],[w444,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w306,w6,w14,w282],[w564,w0,w1,w2,w6,w14,w282],[w0,w309,w2,w6,w14,w282],[w0,w1,w2,w565,w6,w14,w282],[w0,w1,w2,w6,w566,w14,w282],[w0,w1,w2,w391,w6,w14,w282],[w0,w1,w2,w6,w567,w14,w282],[w0,w1,w2,w388,w6,w14,w282],[w0,w1,w2,w397,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 570 [16098100729612407601,9571917043474433,8642445068890030114,6219575900228567343,12757473166447917135,2171267438423110115,2355952103595504959,3325415048360119070,17541488757648971,1709031544166486751,1007701165646807584,17867224480628139082,6643618334257804533,16288125636866040907,2442089042095104176,17378821278603030302,3184853400980312032,18302667227041497377,3449971916712227344,16145987753145134512,1013314229947547281,2202508441712533008,1521954090939867615,10457677055956927729,16231801070374785167,383114794163822848,18083045491615523134,144414386723621666,2512911774512636080,16407424539635490332,16285266942004224177,17603250722765484610,4774411543346721991,16357341431806691305,12963943935843926290,6864623874197026272,16289538372061316321,279791615933984784,12818668398496328958,16481451006940285156,16285265970588659713,1025481513671459377,5404895142935604747,5413854530308980351,3316875986858194239,3449843145428569873,12836067483769114192,3665683895776125875,12889884934858228722,7942942978000270516,10380776670723445220,355136629379498030,16202637684364346638,570003163277278641,13105525574309311454,4269090693874324963,3742743084113834654,10235360490053312219,795955091665370592,9082544390154534368]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w310,w278,w2,w6,w14,w282],[w278,w1,w2,w6,w552,w14,w282],[w393,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w6,w14,w553,w282],[w554,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w6,w125,w14,w282],[w266,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w6,w14,w46,w282],[w260,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w321,w6,w14,w282],[w278,w1,w2,w6,w14,w86,w282],[w319,w278,w1,w2,w6,w14,w282],[w44,w278,w1,w2,w6,w14,w282],[w278,w1,w2,w392,w6,w14],[w311,w278,w1,w2,w6,w14],[w278,w1,w2,w6,w14,w279],[w568,w278,w1,w2,w6,w14],[w269,w1,w2,w6,w125,w14,w282],[w269,w1,w2,w6,w14,w282],[w253,w0,w2,w6,w125,w14,w282],[w253,w0,w2,w6,w14,w282],[w266,w0,w1,w6,w125,w14,w282],[w322,w0,w1,w6,w125,w14,w282],[w0,w1,w2,w125,w14,w86,w282],[w319,w0,w1,w2,w6,w125,w14,w282],[w319,w0,w1,w2,w125,w14,w282],[w0,w1,w2,w125,w14,w282,w472],[w311,w0,w1,w2,w6,w125,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 716 [1095183460430000096,50577822090723838,6774081303273987870,13249617525846584843,795730163073417392,4912846917795836287,16191531737479652064,1095182851539202051,1009000603137751822,16169099074033729035,4470770664540599223,2164857035178434304,16191253980645699056,16407704355802581393,16187113509268475395,10335200401923513841,5256228591437363442,5407513567617352543,17334378252824742731,63728733929874733,211107008658673154,18303324820160720368,1011953145969855235,5971574417027191519,3315745214016932616,2644934459575365643,16184017361261253343,888017315386404879,16315740871102238219,825616618475564532,801678774701335051,793809955230638606,15190840231264467723,5638240609228492274,17632912252232568651,9867581057366422829,5404852478340443723,7124446266426132750,13334630792451465250,17632214805263623395,5408296152658068781,50492730751790603,12685245527949527883,5696476350769918944,812387294589618958,3242029540710735630,2441119182022970889,10573600440868350095,16827187607608662399,16183669055492626416,1093978824610210738,17439502928898332668,13021226695627419768,10308161612469439984,9155240664368394976,10308163468163747321,6866584265859991934,16089993578787419316,3312773756219601250,748405704926357910,50864166796255376,17396844473490479918,6133340709396264493,18305231434186679552,16485672852807161124,1216818381899177474,10308229502254932703,3827517297097973234,1011272595836776019,6188704434024022495,2158597014173936414,3106973698130665008,74078433585586094,4479689724288761907,5829928607452213474,16183088788246762021,5827692427327431090,1233493845273890821,1289438926676554895,16501210911826908254,13646715476696850193,8277367702908957219,17523810951813522722,8078880897348038685,6895544821433364271,17356624546764087374,3827793815692840444,3311005552280092209,4547243647293928263,53513868816936]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w311,w0,w1,w2,w125,w14,w282],[w0,w1,w2,w6,w14,w254,w282],[w255,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w398,w125,w14],[w0,w1,w2,w6,w398,w14],[w314,w0,w1,w2,w6,w125,w14,w282],[w314,w0,w1,w2,w6,w125,w14],[w314,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w125,w14,w282,w279],[w266,w0,w396,w2,w6,w14,w282],[w0,w396,w2,w6,w14,w282],[w0,w1,w2,w6,w14,w544,w282],[w569,w0,w1,w2,w6,w14,w282],[w266,w0,w1,w2,w14,w86,w282],[w319,w266,w0,w1,w2,w14,w282],[w266,w0,w1,w2,w14,w282,w472],[w311,w266,w0,w1,w2,w14,w282],[w140,w0,w2,w6,w14,w46,w282],[w140,w0,w2,w6,w14,w282],[w0,w1,w2,w321,w6,w46,w282],[w319,w0,w1,w2,w6,w46,w282],[w0,w1,w2,w208,w6,w14,w282],[w51,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w46,w282,w279],[w323,w0,w1,w2,w6,w46,w282],[w0,w261,w2,w6,w14,w282],[w0,w1,w2,w6,w285,w14,w282],[w0,w1,w570,w2,w6,w14,w282],[w260,w322,w0,w1,w6,w14,w282],[w319,w260,w0,w1,w2,w6,w282],[w260,w0,w1,w2,w6,w282,w279],[w459,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w571,w14,w282],[w0,w1,w558,w2,w6,w14,w282],[w0,w1,w2,w6,w14,w572,w282],[w319,w322,w0,w1,w2,w6,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 664 [4219606777147486691,2169425437111017486,12746031495176638687,1218507232330514982,279587438149508592,16479763132498964961,13178969687357264131,11537647330850132207,16149368080091663179,17414861341385155000,383052332180562277,16074807212985614481,1958504263652676210,3538338584778068703,17199603730567708944,10093010903991324160,7933303425748356110,16774194537405780709,1945872936664477711,1204698753152471775,9740707653917808479,2185056159851548962,2157754453525089851,2211300361837280944,16334556819183992363,134828850812100904,13396718427527492588,1156892455591982820,16510443753898396462,2158441242640118036,16285102155764130256,5828700139650345651,4345778158739264014,16370051443462430478,2441996830924589040,16623877459646877234,5411938197794004480,17208076378194634059,1022319198976860851,17074926156545586144,14356645809105694,3314369912085803059,16505300444189417333,13069375422950757648,5425431404210225636,2657491272282387169,16078165272014114322,2450539704153661713,9596591440055574000,16090004757918323167,16160588785873976434,16360238787310248368,16482737991667545265,3310397655794130436,17632914031155144183,2297418410651014957,16335085889843965424,18006148737622814227,229687086206879789,1287947227454706143,16236006257244532243,15818313295030456320,2223421496483737147,589391977984709090,78496670561645281,17789533036188711600,4692183819649696029,17297775449519665377,4481610173807201157,16368383367380348975,5841133609941204480,2164420657724404913,5782586935056798226,3692390828407331150,1499197591569]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w1,w2,w6,w385,w14,w282],[w0,w1,w2,w321,w6,w86,w282],[w277,w0,w1,w2,w6,w14,w282],[w319,w0,w1,w2,w6,w86,w282],[w0,w1,w2,w392,w6,w14,w86,w282],[w0,w1,w2,w6,w86,w282,w279],[w323,w0,w1,w2,w6,w86,w282],[w319,w0,w1,w2,w387,w6,w14,w282],[w0,w1,w2,w387,w6,w14,w282],[w319,w44,w0,w1,w2,w6,w282],[w0,w1,w2,w264,w6,w14,w282],[w44,w0,w1,w2,w392,w6,w14,w282],[w44,w0,w1,w2,w6,w282,w279],[w0,w1,w2,w6,w14,w312,w282],[w0,w1,w2,w6,w312,w282],[w573,w0,w1,w2,w6,w282],[w0,w1,w2,w392,w6,w14,w472],[w452,w1,w2,w6,w14,w282],[w325,w0,w1,w2,w6,w14,w282],[w326,w0,w1,w2,w6,w14,w282],[w341,w1,w2,w6,w14,w282],[w0,w1,w2,w328,w6,w14,w282],[w0,w1,w328,w6,w14,w282],[w0,w1,w2,w6,w14,w286,w282],[w311,w574,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w575,w282],[w0,w1,w2,w6,w14,w576,w282],[w577,w0,w1,w2,w6,w14,w282],[w532,w1,w2,w6,w14,w282],[w330,w0,w1,w2,w6,w14,w282],[w330,w0,w1,w6,w14,w282],[w0,w1,w2,w284,w6,w14,w282],[w578,w0,w1,w2,w6,w14,w282],[w579,w1,w2,w6,w14,w282],[w0,w1,w2,w332,w6,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 547 [2161255990229540337,16074726690599788369,4473980235307225986,2513305713902748389,1228959892825498129,16912567870463613723,6998013425332052224,15123475805152403230,16072813485059477023,2180836989948024450,16406822026331354081,16307800462362815985,13151319375751369713,16286112130154570932,2441989919231599605,16078415690885901839,16650334548945610626,18090386934347476468,1707295464653519646,2315415242254824750,4264365559816662513,4503914028121318446,16213488078180016863,2167728823546792177,6522020753148346853,3310806941774831435,3311237201358687144,2518042375115115350,359732041964454882,16131913736275670194,6866664662228834544,1306009114966687241,3207371342576914286,16797864901957640206,5625011414437539331,16190739762448826853,10235274715853875669,5129024591319994269,18302877435738878687,7999798117102039586,16357341294310130156,3338821998735592978,17503523619888559081,1837124490138431174,10457677098284868894,17343564899797568350,18054661861155020565,792930544308172589,1504305820808979054,16505971926943530497,13393808970935362737,50864173008945636,16162873765364961710,1216096075990896126,17357747192365966606,16514157709360359469,16081963857112665649,16408277081224897264,16290067663392484853,16296325822512308246,16407938022807571969,5414137565605301780,16172023762017837086,1233484985892102906,6459866882277]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w1,w2,w6,w580,w14,w282],[w0,w1,w2,w313,w6,w14,w282],[w0,w1,w2,w6,w581,w14,w282],[w0,w1,w2,w397,w6,w14,w282],[w294,w1,w2,w6,w14,w298],[w0,w288,w1,w2,w6,w14,w499],[w44,w0,w1,w2,w6,w416,w298],[w0,w1,w2,w582,w6,w14,w298],[w0,w1,w2,w6,w583,w14,w298],[w287,w0,w1,w2,w6,w14,w584],[w0,w585,w1,w2,w6,w14,w298],[w415,w287,w0,w2,w6,w14,w298],[w287,w0,w1,w2,w6,w86,w303],[w390,w287,w0,w1,w2,w6,w86],[w287,w0,w1,w2,w6,w14,w586],[w548,w287,w0,w1,w2,w6,w14],[w587,w0,w1,w2,w6,w14,w298],[w287,w0,w1,w2,w6,w14,w588],[w589,w287,w0,w1,w2,w6,w14],[w590,w0,w1,w2,w6,w14,w298],[w287,w0,w263,w2,w6,w14,w298],[w287,w0,w1,w2,w6,w14,w591],[w44,w287,w0,w1,w2,w6,w303],[w0,w1,w409,w2,w6,w14,w499],[w287,w359,w1,w2,w6,w14,w499],[w287,w359,w1,w2,w6,w14],[w287,w291,w0,w2,w6,w14,w499],[w287,w0,w1,w2,w6,w410,w14,w499],[w360,w287,w0,w1,w2,w6,w14,w499],[w360,w287,w0,w1,w2,w6,w14],[w301,w592,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w14,w304],[w0,w1,w593,w2,w6,w14,w303],[w287,w0,w1,w2,w306,w6,w14],[w564,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w566,w14],[w287,w0,w1,w2,w391,w6,w14],[w0,w288,w1,w2,w6,w343,w14],[w287,w294,w1,w2,w6,w343,w14],[w287,w294,w1,w2,w6,w14],[w287,w291,w0,w2,w6,w343,w14],[w287,w0,w1,w2,w6,w295,w343,w14],[w287,w0,w1,w2,w6,w14,w594]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 655 [12889502112158932539,103062924995834093,17127786262937071845,71505504944606754,49744529712414219,5755724293189012446,1179430245206359664,1018627301460557630,7127425669578595876,1955127825847608398,16985578564100743835,1955127272065404498,4900457027383210978,13857090489691331650,10512296834255431405,3595110751596044100,16289028242796682819,5107648139035419201,12758715397291908644,16259667978392509201,13599763774594736385,7946916158541770978,12695157121684357696,3323664121570640305,4286070193529152123,16374562344092722750,12804344844671794725,2176050283516145665,13487795920992055524,1287820879867954286,16221386300509855294,3687960889080734750,16438702561663310916,4768822635601866385,3312927667400083682,2967295882812318265,16480346821149920795,18221641688966031605,2389687487904604376,1153451714795463236,17717458837804489567,2440925677371724280,16098448874774957904,9645505180717345,16302602941913635611,16437711118753999248,16099883912339382785,4747394199908336161,3018706072896411124,12682738980742030094,16298134930068307497,1963089826066730497,1153170720855024155,3323964259756539966,4520310123517648400,2172115688666281698,16341643240382021307,16223076232545296647,2166479620799421987,15649432689886421471,4970054193687426532,2157435193679281376,2590944467886924013,2131010845867207458,11736202641487630769,4764243887588941584,1170416592763180223,17429216298257199376,1236851564551987621,48316]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w369,w287,w0,w1,w2,w6,w343,w14],[w369,w287,w0,w1,w2,w6,w14],[w311,w287,w0,w288,w2,w6,w14],[w287,w0,w1,w2,w6,w14,w595],[w596,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w416,w86],[w44,w287,w0,w1,w2,w6,w416],[w287,w0,w1,w2,w582,w6,w14],[w597,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w598,w14],[w599,w287,w0,w1,w2,w6,w14],[w287,w0,w417,w1,w2,w6,w86],[w0,w296,w1,w2,w6,w125,w14],[w0,w296,w1,w2,w6,w14],[w287,w269,w1,w2,w6,w125,w14],[w287,w269,w1,w2,w6,w14],[w253,w287,w0,w2,w6,w125,w14],[w253,w287,w0,w2,w6,w14],[w266,w287,w0,w1,w6,w125,w14],[w287,w0,w1,w2,w125,w14,w86],[w319,w287,w0,w1,w2,w6,w125,w14],[w319,w287,w0,w1,w2,w125,w14],[w287,w0,w1,w2,w6,w14,w254],[w255,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w14,w544],[w569,w287,w0,w1,w2,w6,w14],[w266,w287,w0,w1,w2,w14,w86],[w319,w266,w287,w0,w1,w2,w14],[w287,w0,w1,w2,w321,w6,w46],[w319,w287,w0,w1,w2,w6,w46],[w287,w0,w1,w2,w208,w6,w14],[w51,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w285,w14],[w287,w0,w1,w570,w2,w6,w14],[w319,w260,w287,w0,w1,w2,w6],[w287,w0,w1,w2,w6,w583,w14],[w287,w0,w1,w2,w6,w385,w14],[w287,w0,w1,w2,w321,w6,w86],[w287,w0,w585,w1,w2,w6,w14],[w415,w287,w0,w2,w6,w14,w86],[w415,w287,w0,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 723 [3323081625909669365,1953155009663246237,13020155280707564288,2454776786529669668,6835408832573612607,2157756540342517307,4748520099814880354,3018706072897459700,12980041375022783278,16446619053339651623,2171548908876213794,2639917668244655804,1981066760136306242,16433074161277689376,17429523311700462528,16285084491026966829,16077305510069002774,12804545449629195154,12746329183708127233,16307782871252083431,17366247681869098568,1027074847702870573,1264981474340781633,16081886844457918156,9956881458158102305,17577184192408743659,2389703559422623261,1945632704368795716,16073874910492221723,16076441108244994466,2169225249556399329,3023180248942059028,9375915091664244756,7749620096671605006,16335894031032770411,16726895712161963606,64381001225593525,4768772486056764014,5628552715888354321,16080025165836063205,3310809785876478626,3310679519603331770,16535904075694282202,1054650583775854924,2166299666471915777,12690716406021333727,13020158373091234225,4487008294734520148,1967545408661312576,4912954276053057563,135689879376961057,11173749801523371552,13236611560242788785,12690787875306544663,16239453679927563444,122075357792758196,5624996901409386768,5459736168340000992,16213487639876161089,1153169276457922033,3320808863940274097,2168403730429714107,3004711820204433749,6817110775398683982,1434872680211526114,3337978031675388176,1030303147036120802,16285265034326728412,4750665268035249296,2220589024609952030,17526826404915430625,3319413586386981797,1287768970846362716,15835679796587545069,3311352908580067829,13552968731878966474,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w277,w287,w0,w1,w2,w6,w14],[w319,w287,w0,w1,w2,w6,w86],[w287,w587,w0,w1,w2,w6,w14],[w319,w287,w0,w1,w2,w387,w6,w14],[w287,w0,w1,w2,w387,w6,w14],[w319,w44,w287,w0,w1,w2,w6],[w287,w590,w0,w1,w2,w6,w14],[w287,w0,w263,w2,w6,w14],[w287,w0,w1,w2,w264,w6,w14],[w0,w1,w2,w321,w6,w600,w298],[w601,w0,w1,w6,w14,w298],[w0,w1,w265,w6,w385,w14,w298],[w602,w0,w1,w2,w6,w14,w298],[w0,w1,w265,w387,w6,w14,w298],[w0,w1,w2,w603,w6,w14,w298],[w604,w269,w1,w6,w125,w14,w298],[w269,w201,w2,w6,w14,w298],[w253,w269,w1,w2,w6,w14,w298],[w253,w269,w2,w6,w14,w298],[w266,w269,w1,w2,w6,w14,w298],[w319,w269,w1,w2,w125,w14,w298],[w301,w269,w1,w2,w125,w14,w298],[w269,w1,w2,w6,w421,w14,w298],[w255,w269,w1,w2,w6,w14,w298],[w269,w1,w2,w6,w375,w14],[w384,w269,w1,w2,w6,w14,w298],[w384,w269,w1,w2,w6,w14],[w269,w1,w2,w6,w14,w605,w298],[w606,w269,w1,w2,w6,w14,w298],[w269,w1,w2,w6,w14,w46,w298],[w260,w269,w1,w2,w6,w14,w298],[w269,w1,w2,w321,w6,w14,w298],[w319,w269,w1,w2,w6,w14,w298],[w301,w269,w1,w2,w6,w14,w298],[w269,w1,w2,w6,w14,w298,w303],[w390,w269,w1,w2,w6,w14,w298],[w319,w0,w201,w2,w125,w14,w298],[w301,w0,w201,w2,w125,w14,w298],[w0,w201,w2,w6,w421,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 600 [4748358247677362660,2311158247196798529,12817943257898344750,12988911766080264967,5845705447296870327,12758719630170108181,14264064287243480593,17133351193393881668,1020379920639992899,17154737844829676544,3313443044370649905,3323073860593433418,16983606577998859792,5972264222809014596,12686115570343563582,3315463050633064881,8854837599267389671,2187427878465038430,1217148767316324784,12758713300195097438,16468887865178222570,4472883743016435217,16167485330976296965,1009621389659811349,16532169214921359105,694362543982042882,356088604017957057,3310527453954200033,12686203507145105259,2161979739271615925,2185056631880615399,10024537785347491808,14867985259615312686,306491195645624551,64411525285020702,1033309986935136068,16767437211338073435,2157230110154675700,12707839002752126626,137120086524767829,16473606567263274238,12889091048038487473,6576784091724328441,4491695971133415509,65054060982456801,13525118216069768462,14640627687684441829,15793543757110837477,7935026482485678816,1009156355833863648,6557495999558146907,8195054861804981,13308188073700383627,16129129661697480453,13692946568525167266,3336709300010900293,16509733360578342880,209616258156170752,287772660193604069,305711571683095520,5772301270891291694,605730812395774]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w255,w0,w201,w2,w6,w14,w298],[w0,w201,w2,w6,w375,w14],[w384,w0,w201,w2,w6,w14,w298],[w384,w0,w201,w2,w6,w14],[w253,w0,w1,w2,w6,w375,w14],[w384,w253,w0,w1,w2,w6,w14],[w342,w253,w0,w1,w2,w6,w14],[w314,w253,w0,w1,w2,w6,w14],[w319,w253,w0,w1,w2,w6,w14,w298],[w253,w0,w289,w6,w125,w14,w298],[w342,w253,w0,w2,w6,w125,w14],[w314,w253,w0,w2,w6,w125,w14,w298],[w314,w253,w0,w2,w6,w125,w14],[w266,w253,w0,w2,w6,w14,w298],[w319,w253,w0,w2,w125,w14,w298],[w301,w253,w0,w2,w125,w14,w298],[w253,w0,w2,w6,w421,w14,w298],[w255,w253,w0,w2,w6,w14,w298],[w253,w0,w2,w6,w375,w14],[w384,w253,w0,w2,w6,w14,w298],[w384,w253,w0,w2,w6,w14],[w457,w253,w0,w2,w6,w14,w298],[w607,w253,w0,w2,w6,w14,w298],[w253,w0,w2,w6,w14,w202,w298],[w608,w253,w0,w2,w6,w14,w298],[w253,w0,w609,w2,w6,w14,w298],[w342,w253,w0,w2,w6,w14],[w253,w0,w2,w6,w14,w298,w610],[w314,w253,w0,w2,w6,w14,w298],[w314,w253,w0,w2,w6,w14],[w253,w0,w2,w6,w14,w46,w298],[w260,w253,w0,w2,w6,w14,w298],[w253,w0,w2,w321,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 710 [16510763476416836016,5755633801436859926,153655504472908832,5927346164704850352,16951074124378627589,4752108075826479614,7740330978837534944,136633071836268257,3791765014351629342,16270447799499438275,16532182896861195860,17501408231421940528,1636692190515486785,16377887477404329310,3338541491119305136,17271556832057418035,2484598375328198704,3116028747271581173,1491499690263371537,16515641982128492017,3183467766433576626,12817600961432523073,16073605600795035318,6260301115191006642,2309901391505624110,12913706037964627778,17526515840612614374,13970602053713615917,8876015485411139100,1953293775003356177,3595418488538026724,18168047968004770622,9102034477140787741,2440725891252503267,9102978480969289293,12819301001847513567,16508818554007795432,12803752906154065522,136991528523337233,1041140953538160304,16712413031379874528,6261159184965166769,3710477034660619572,6261186791452412980,1237414510213543220,5901757391356158412,16144966943307553627,16505134910977192368,14042035622107651634,17922269224733707862,16073714667260644342,17446373098484793121,17514898078366687518,17430367735600479277,2176617075561565229,6332344414629664997,3537208155617227534,2440675013830667022,22072811735921131,1539786451944600037,17055431329281217951,10096569825618103827,14041998288771547918,16526903657232010812,2201149945969577472,13972051934500532707,4522422389663724264,17513705039359389171,12616466288325369133,16771938404799398162,10237476758503104025,7736721533085790480,16624159521923850542,16515567708501917202,16551625894182322616,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w319,w253,w0,w2,w6,w14,w298],[w301,w253,w0,w2,w6,w14,w298],[w253,w0,w2,w6,w14,w298,w303],[w390,w253,w0,w2,w6,w14,w298],[w384,w266,w0,w1,w2,w6,w14],[w319,w266,w0,w1,w125,w14,w298],[w301,w266,w0,w1,w125,w14,w298],[w319,w0,w1,w2,w125,w46,w298],[w0,w1,w2,w208,w125,w14,w298],[w384,w0,w1,w2,w6,w14,w46],[w0,w1,w570,w2,w125,w14,w298],[w319,w260,w0,w1,w2,w125,w298],[w255,w260,w0,w1,w2,w6,w298],[w384,w260,w0,w1,w2,w6,w14],[w611,w0,w1,w2,w6,w14,w298],[w301,w0,w1,w2,w321,w125,w14,w298],[w0,w1,w2,w321,w6,w375,w14],[w384,w0,w1,w2,w321,w6,w14],[w415,w0,w1,w2,w125,w14,w298],[w0,w1,w2,w125,w86,w298,w303],[w390,w0,w1,w2,w125,w86,w298],[w548,w0,w1,w2,w125,w14,w298],[w0,w1,w2,w6,w399,w14,w298],[w301,w319,w0,w1,w2,w125,w14,w298],[w319,w0,w1,w2,w6,w375,w14],[w384,w319,w0,w1,w2,w6,w14],[w0,w1,w505,w2,w125,w14,w298],[w319,w0,w1,w2,w399,w14,w298],[w0,w1,w2,w399,w125,w14,w298],[w0,w1,w2,w125,w14,w298,w588],[w589,w0,w1,w2,w125,w14,w298],[w319,w0,w1,w2,w375,w125,w14],[w384,w319,w0,w1,w2,w125,w14,w298],[w384,w319,w0,w1,w2,w125,w14],[w291,w0,w1,w2,w125,w14,w298],[w291,w0,w2,w125,w14,w298],[w360,w0,w1,w2,w125,w14,w298],[w0,w1,w389,w2,w125,w14,w298],[w0,w1,w2,w125,w14,w304,w298],[w301,w0,w1,w2,w421,w125,w14,w298],[w301,w255,w0,w1,w2,w125,w14,w298],[w301,w384,w0,w1,w2,w125,w14],[w0,w1,w2,w6,w421,w375,w14],[w384,w0,w1,w2,w6,w421,w14],[w612,w1,w2,w6,w14,w298],[w346,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 666 [12758731563415572827,17371882272297517800,1517363558354181977,6117043997429065137,4678432830612628532,4481560123868177230,1953240968914488923,3353895516733826304,2384063770053030884,4819641406642513726,1459768959250457524,16221538415588113182,1225793514186354959,8925597577210684699,1382195032112401182,2167129791019711294,4470682795625275771,16508818551748462561,2166832738441334390,5772218023593073499,3340434034968344510,16244021504170308069,17563567067571228161,16430008799623105069,6578157359775030768,4964460318844768991,16376247357547631685,16376229748173643249,16628382953009000000,16839495011600866088,122072707430933553,16695099665838554288,3340349840108155153,10020823776779362939,3595338212326068798,16505184544483435790,17447562740823357304,16768508201353033517,6619818876431703538,3683367519268169502,16396351871074405259,2187428046052647714,4836291735626833715,3606879406064415199,2187477812738385331,3595415647208269179,13237578178378282051,17668148134621893703,11407869858492535581,4473446818881864673,5904750189525922015,16587284154185855203,22073096130705073,16624706930214638355,7142131658272218610,16625010942177358174,16101246023131143729,8746517787171059505,16390602455042992119,5706979980565655552,16086369607436484155,7052434920518338609,12962360617340908618,3593606814284247269,3765910888791467961,16438390029135439902,16841060057523509681,1218701886798030263,8639485230502754737,16167485124821015326,1022320300367393202,8277390601374347545,67157036598]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w346,w0,w2,w6,w14,w298],[w390,w0,w1,w2,w6,w254,w298],[w613,w0,w1,w2,w6,w14],[w255,w0,w1,w2,w6,w375,w14],[w384,w255,w0,w1,w2,w6,w14],[w0,w1,w614,w2,w6,w14,w298],[w0,w1,w2,w6,w125,w425,w14],[w0,w1,w2,w6,w425,w14],[w615,w1,w2,w6,w14,w298],[w356,w0,w1,w2,w6,w14,w298],[w356,w0,w2,w6,w14,w298],[w0,w1,w334,w2,w6,w125,w14],[w314,w384,w0,w1,w2,w6,w125,w14],[w0,w1,w334,w2,w6,w14,w298],[w384,w0,w1,w334,w2,w6,w14],[w0,w1,w334,w2,w6,w14],[w384,w0,w1,w2,w560,w6,w14],[w384,w0,w1,w2,w6,w14,w616],[w384,w0,w1,w2,w6,w617,w14],[w308,w0,w1,w2,w6,w125,w14,w298],[w0,w1,w2,w6,w305,w14,w298],[w0,w1,w2,w391,w125,w14,w298],[w0,w1,w2,w6,w618,w14,w298],[w0,w1,w2,w321,w6,w191,w298],[w266,w601,w0,w1,w6,w14,w298],[w266,w0,w1,w6,w385,w14,w298],[w266,w0,w1,w570,w2,w14,w298],[w619,w0,w1,w2,w6,w544,w298],[w319,w266,w0,w1,w2,w544,w298],[w620,w0,w1,w2,w6,w14,w298],[w260,w0,w1,w2,w6,w544,w298],[w0,w1,w2,w321,w6,w544,w298],[w390,w0,w1,w2,w6,w544,w298],[w266,w0,w1,w387,w6,w14,w298],[w266,w0,w1,w2,w208,w14,w298],[w569,w0,w1,w2,w621,w6,w298],[w0,w1,w400,w2,w6,w14,w298],[w319,w266,w0,w1,w2,w621,w298],[w266,w434,w1,w2,w6,w14,w298],[w301,w266,w0,w1,w2,w14,w622],[w623,w266,w0,w1,w2,w6,w14,w298],[w434,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 595 [4022522822590862099,16581818495252901363,6805471262121669441,2185059589061235174,16833661507795747300,1289769174515659548,1953160250060236142,8895705608064235237,12701370437695404817,13064975589837787569,16144863581434510929,16149731344929513910,10381043493230349841,1500506907809285093,16536678935152447456,3337696661452951042,6260314759911964905,796700493058304798,3593624656849824606,12906737199791149291,17059942973335421198,1288045763808763713,17199718864797230430,3612092178559611904,5071737080564819680,12803736089497889614,16091997597426656321,6135069154830576433,7992497975872664031,16518713335163566607,3328459281515024913,801172211325017835,16443561445089653771,2586331006209708582,3472750310605046030,2157800048802265983,13412528038334324435,4511303198800816569,10083093041588902724,5886685545606566734,6570324413995977614,10065101080892649518,4891241502553617198,12271767697118817857,1938142192344610533,16304354412046049806,3667494337108467290,6072225717659624766,3335793221608299374,16505265122141517028,13395224877303195832,3842382313631404777,16409132485203538705,16406864672896396819,4486220876603215440,5107860375333651682,1022567513067305742,4765087699999723131,16794911810]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w624,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w560,w6,w14,w298],[w0,w1,w625,w2,w6,w14,w298],[w319,w266,w0,w1,w2,w46,w298],[w51,w266,w0,w1,w2,w14,w298],[w266,w0,w1,w2,w285,w14,w298],[w319,w266,w260,w0,w1,w2,w298],[w319,w266,w0,w1,w2,w86,w298],[w266,w0,w1,w2,w603,w14,w298],[w0,w1,w2,w603,w14,w86,w298],[w266,w415,w0,w1,w2,w14,w298],[w266,w0,w1,w2,w86,w298,w303],[w390,w266,w0,w1,w2,w86,w298],[w266,w0,w1,w2,w14,w298,w586],[w548,w266,w0,w1,w2,w14,w298],[w319,w44,w266,w0,w1,w2,w298],[w266,w0,w1,w505,w2,w14,w298],[w319,w266,w0,w1,w387,w14,w298],[w319,w266,w0,w1,w626,w14,w298],[w266,w0,w1,w2,w14,w298,w588],[w589,w266,w0,w1,w2,w14,w298],[w266,w359,w1,w2,w6,w14,w298],[w266,w291,w0,w2,w6,w14,w298],[w301,w266,w0,w1,w2,w14,w499],[w360,w266,w0,w1,w2,w6,w14,w298],[w266,w359,w1,w2,w14,w298,w499],[w266,w0,w435,w2,w14,w298,w499],[w266,w291,w0,w1,w2,w14,w298],[w266,w291,w0,w2,w14,w298,w499],[w266,w291,w0,w2,w14,w298],[w266,w0,w1,w2,w410,w14,w298,w499],[w360,w266,w0,w1,w2,w14,w298,w499],[w360,w266,w0,w1,w2,w14,w298],[w266,w0,w1,w389,w2,w14,w298],[w301,w266,w0,w1,w560,w14,w298],[w266,w0,w1,w2,w14,w304,w298],[w627,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w628,w6,w14,w298],[w266,w444,w0,w1,w6,w14,w298],[w629,w0,w1,w2,w6,w14,w298],[w630,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w566,w14,w298],[w266,w0,w1,w2,w391,w14,w298],[w0,w631,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w503,w46,w298],[w632,w0,w1,w2,w6,w46,w298],[w0,w1,w2,w6,w46,w298,w584],[w301,w0,w1,w2,w321,w6,w46,w298],[w633,w0,w1,w2,w321,w6,w46,w298],[w0,w1,w505,w2,w6,w46,w298],[w0,w1,w2,w6,w46,w298,w588],[w390,w0,w1,w2,w208,w6,w46,w298],[w0,w1,w2,w6,w634,w14,w298],[w390,w51,w0,w1,w2,w6,w46,w298],[w633,w51,w0,w1,w2,w6,w14,w298],[w0,w1,w419,w2,w6,w14,w298],[w51,w0,w1,w2,w6,w298,w303],[w390,w51,w0,w1,w2,w6,w298],[w359,w1,w2,w6,w14,w46,w298],[w291,w0,w2,w6,w14,w46,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 622 [3459013443010081248,153650810277012014,16149389162431440910,5621307614524161553,12747668438829309563,4819201524635668711,1290198009029190974,16247683511663845700,16527670653292623794,16433227251750870569,17590516861494251026,2514185219363431481,17933630725593900062,2613462235904741638,1504840147948135454,16379120372853680942,3323960961383738913,4259995259170328203,5035884218284368718,16239418282077794530,17501566584773034306,16434794002365211158,16438458490919013922,12948096585663015411,1015173661889074931,16374555181442146816,4715044002425174515,2180427276707029342,5701047190545119457,4268020554758032956,17429779509512746911,2167192339076821913,16081863068816251675,1038961733662793793,6774572668562105055,17915059961677717099,6787457531992019997,5639324478646207607,3325043846207238883,4746563401385130820,16252993037842456114,4484271510586199558,2442110550352658091,3523255345670579742,3339677190625550606,2186182257811538658,5643542625888906875,16696499950835970274,2306376882622542913,5634814016432976206,4483812945300206053,1023515460116356682,8876842454169488948,5901591517900072163,9085134911030832628,1553229451811233371,1586169347744992923,230161727757562627,2158463252167657185,12890619545870290740,16770247087190900968,10240306004806815299,1361971311368082912,6179726]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w0,w1,w2,w6,w14,w635,w298],[w0,w1,w389,w2,w6,w14,w46,w298],[w0,w1,w2,w6,w14,w636,w298],[w308,w0,w1,w2,w6,w46,w298],[w0,w1,w2,w306,w6,w46,w298],[w0,w1,w309,w2,w6,w46,w298],[w0,w1,w2,w391,w6,w46,w298],[w637,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w638,w6,w14,w298],[w0,w1,w639,w2,w6,w14,w46,w298],[w0,w1,w2,w436,w6,w14,w46,w298],[w0,w1,w639,w2,w6,w14,w298],[w0,w1,w2,w436,w6,w14,w298],[w0,w1,w640,w2,w6,w14,w298],[w420,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w285,w298,w303],[w0,w1,w2,w641,w6,w14,w298],[w642,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w643,w6,w14,w298],[w319,w644,w0,w1,w2,w6,w298],[w260,w0,w1,w505,w2,w6,w298],[w260,w0,w1,w2,w6,w298,w588],[w589,w260,w0,w1,w2,w6,w298],[w301,w319,w260,w0,w1,w2,w6,w298],[w0,w1,w2,w645,w6,w14,w298],[w260,w359,w1,w2,w6,w14,w298],[w260,w291,w0,w2,w6,w14,w298],[w260,w559,w0,w1,w6,w14,w298],[w360,w260,w0,w1,w2,w6,w298],[w646,w0,w1,w2,w6,w14,w298],[w260,w0,w1,w389,w2,w6,w14,w298],[w260,w308,w0,w1,w2,w6,w298],[w260,w0,w1,w2,w306,w6,w298,w303],[w260,w0,w1,w2,w306,w6,w298],[w564,w260,w0,w1,w2,w6,w298,w303],[w647,w1,w2,w6,w14,w298],[w437,w0,w2,w6,w14,w298],[w0,w1,w2,w321,w354,w14,w298],[w319,w0,w1,w2,w354,w14,w298],[w301,w0,w1,w2,w354,w14],[w647,w1,w2,w354,w14,w298],[w437,w0,w2,w354,w14,w298],[w0,w1,w2,w648,w354,w14,w298],[w649,w0,w1,w2,w354,w14,w298],[w650,w0,w1,w2,w321,w14,w298],[w650,w0,w1,w2,w14,w86,w298],[w319,w650,w0,w1,w2,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 677 [16216067313209815312,144186729040503991,856892568165892123,6133354864627829508,16097569579664814304,3765536247111903970,4998532823437749747,64512629519311668,6133340726963864079,16879063916485534431,16088122504688153664,3882241489736972514,16406614443478409502,3467291355911728657,17438236832591831115,3317344100935704109,9603146940547810,7358355020697443899,16505143846179139195,30981702303419936,16221456913590829281,2185404649546374961,4487200286340501327,1227809516467523163,1009618986812184034,230211890881373411,16307036537581771022,211599776320383411,17790531476716068427,10020849886874526749,810238253682909454,3329301632054125358,4819746651505374107,797522014084718772,16370174603320353102,1432342460956876304,1383423890533583630,16363518282015053681,3317778618261769827,792772361498702049,12691781556399453086,13532804440162787504,211918900540850915,14141559775926573875,4554017132270044239,16155708480688286132,1013786772963750447,12768044566810845919,137129354750456294,7745763523222941723,14348024341285941278,12805393673313891814,16767801799794995201,7629527923814322,16676271092404350699,11451297552762149634,359733739145527783,3310393232653682663,2191866616477323774,121665853156553439,136999044368776731,6803938372959645723,7629916442144395,18099557004385931003,2157754189910793022,2370175898918526596,12329523179773027342,5637150464907797150,13046403549039447803,495]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w44,w650,w0,w1,w2,w14,w298],[w651,w650,w0,w1,w2,w14,w298],[w650,w0,w1,w2,w14,w652,w298],[w653,w650,w0,w1,w2,w14,w298],[w650,w0,w1,w2,w654,w14,w298],[w0,w1,w2,w321,w6,w655,w298],[w44,w0,w1,w2,w6,w655,w298],[w0,w1,w2,w656,w6,w14,w298],[w0,w1,w2,w656,w6,w655,w298],[w657,w0,w1,w2,w6,w655,w298],[w0,w1,w2,w6,w658,w14,w298],[w301,w0,w1,w659,w2,w321,w6,w14],[w660,w0,w1,w2,w6,w14,w298],[w277,w0,w1,w659,w6,w14,w298],[w548,w0,w1,w659,w2,w6,w14],[w0,w1,w2,w661,w6,w14,w298],[w301,w319,w0,w1,w659,w2,w6,w14],[w0,w1,w2,w662,w6,w14,w298],[w0,w1,w659,w2,w6,w14,w591],[w301,w0,w1,w2,w663,w6,w14],[w664,w1,w2,w321,w6,w14,w298],[w664,w1,w2,w6,w14,w86,w298],[w319,w664,w1,w2,w6,w14,w298],[w44,w664,w1,w2,w6,w14,w298],[w301,w664,w1,w2,w6,w14],[w319,w0,w1,w2,w665,w14,w298],[w0,w1,w2,w666,w14,w86,w298],[w319,w0,w1,w2,w666,w14,w298],[w0,w1,w2,w321,w6,w667,w298],[w0,w1,w2,w668,w6,w14,w298],[w0,w1,w2,w669,w6,w14,w298],[w0,w1,w2,w6,w14,w670,w298],[w671,w0,w1,w2,w6,w14,w298],[w672,w0,w1,w2,w6,w14,w298],[w319,w0,w1,w320,w2,w6,w14,w298],[w0,w320,w2,w6,w673,w14,w298],[w513,w0,w320,w2,w6,w14,w298],[w0,w320,w2,w6,w14,w674,w298],[w675,w0,w320,w2,w6,w14,w298],[w0,w320,w2,w321,w6,w14,w298],[w0,w320,w2,w6,w14,w86,w298],[w319,w0,w320,w2,w6,w14,w298],[w44,w0,w320,w2,w6,w14,w298],[w676,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w677,w6,w14,w298],[w678,w0,w1,w2,w6,w14,w298],[w44,w0,w1,w2,w6,w557,w298],[w0,w1,w2,w679,w6,w14,w298],[w0,w1,w2,w6,w680,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 612 [16439804056449429732,16451205709525068644,4748694960878853664,12804930139326635790,17272680824048593386,9520030041564188228,4746657796435746555,121665646326645176,2205389821108296475,5079685446663614043,10262646075710941982,121639391785272550,2205389821108296475,5079685446663614043,12803763446324570910,12892908574182532801,3332820589799473637,17648112583346701312,6821708917033436189,17601724850041668727,4676500091918591005,71770737920290830,121718733998349963,3372367107386900139,5637453259834446308,16158410669763215591,12747506992082263568,12839211743123522272,5462491531640447200,40783102019232782,12962680113513307707,12334808670256636647,13036425880050469758,10393907643447582272,5759737651620405278,12745801070453990432,2441153216703214055,16298099608979929966,7808743874194467920,16553515655814702734,12586183562524614834,13254007819992347876,837294794985054952,3459661775628053326,17536138774239198467,4552561846758138678,4474009652401406177,16091889708080053867,5621025818501534962,352144296355370213,1033503430778294606,711879975944668211,12817614943636287969,1153818713371201095,16695917937116337409,6332342667482304852,6778445498289294917,3315180659846566624,4482879253752319595,1433655419360661728,7630591160000468302,3675536414312817982,129770044389]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w1,w681,w2,w6,w14,w298],[w277,w480,w0,w1,w6,w14,w298],[w682,w0,w1,w2,w6,w14,w298],[w683,w0,w1,w2,w6,w14,w298],[w684,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w503,w86,w298],[w401,w0,w1,w2,w6,w14,w298],[w301,w0,w1,w2,w6,w385,w14,w298],[w685,w0,w1,w2,w6,w385,w14,w298],[w686,w0,w1,w2,w6,w14,w298],[w687,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w86,w298,w584],[w0,w1,w2,w386,w6,w14,w584],[w277,w0,w1,w2,w321,w6,w298],[w402,w0,w1,w2,w6,w298],[w0,w1,w2,w321,w6,w307,w298],[w359,w1,w2,w321,w6,w14,w298],[w291,w0,w2,w321,w6,w14,w298],[w688,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w321,w6,w304,w298],[w0,w1,w2,w6,w14,w689,w298],[w390,w415,w0,w1,w2,w6,w86,w298],[w0,w1,w2,w690,w6,w14,w298],[w319,w277,w0,w1,w2,w6,w298],[w0,w1,w403,w2,w6,w14,w298],[w277,w0,w1,w2,w6,w298,w303],[w390,w277,w0,w1,w2,w6,w298],[w0,w1,w505,w2,w6,w86,w298],[w0,w1,w2,w6,w86,w298,w588],[w0,w1,w2,w6,w447,w14,w86,w298],[w378,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w691,w298],[w308,w0,w1,w2,w6,w86,w298],[w0,w1,w2,w306,w6,w86,w298],[w0,w1,w309,w2,w6,w86,w298],[w0,w1,w2,w391,w6,w86,w298],[w0,w1,w2,w6,w692,w86,w298],[w693,w1,w2,w6,w14,w298],[w407,w0,w1,w2,w6,w14,w298],[w407,w0,w2,w6,w14,w298],[w408,w0,w1,w2,w6,w14,w298],[w408,w0,w1,w6,w14,w298],[w0,w1,w694,w2,w6,w14,w298],[w0,w1,w2,w695,w6,w14,w298],[w696,w0,w1,w2,w6,w14,w298],[w44,w0,w1,w505,w2,w6,w298],[w319,w404,w0,w1,w2,w6,w14,w298],[w404,w0,w1,w2,w6,w14,w298],[w697,w0,w1,w2,w387,w6,w14,w298],[w301,w0,w1,w2,w387,w6,w14,w298],[w319,w698,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 669 [7558278228605808915,1653629280864564452,1953159552983754030,12803981672800892643,1946930658309926449,16104346585727820571,1953157237995089473,16225961368121680865,76811024093875796,5682446632630624258,16298776413092950498,1953170608242964880,1025499316362286307,16839489169912643810,16520300418889817634,1292324045259673159,4765985480489655179,5201079699445334495,4477954312754716450,4478798717765430939,4506728987395940609,10020833595882517474,3324133386187039278,4484228961907986043,4277216719710261730,17501725322594476622,1625290461557219273,10440188560117159230,5148988206454268228,16453951766171762702,2163168112766365271,3335745515291014317,16514209340885110342,12961678921268596291,748778606436425955,12684357783979234065,124381200824858592,16450312643036269380,17429605806479442957,17448649342563849501,12623015964311495251,11465702049721880162,17087260746744481211,3325414792791716322,11665482074313075871,2802448198897230894,12804543386811883598,1383416534342733329,1025236538609428094,4749509771414397233,500716899692067601,12803767163632370150,16911317747480718001,16532339384811523673,1576456560613330498,6805381998921770286,7947046716967223782,3535398542620116576,16243986820283379726,1505076503315557968,16289842977321379118,16073722146122084630,4473873098312714114,1022564703921910245,144416527330345695,8199025184]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w699,w0,w1,w2,w6,w14,w298],[w698,w0,w1,w2,w6,w14,w298],[w44,w0,w1,w2,w6,w298,w588],[w0,w1,w2,w386,w6,w14,w588],[w0,w1,w700,w2,w6,w14,w298],[w0,w1,w2,w701,w6,w14,w298],[w589,w44,w0,w1,w2,w6,w298],[w319,w402,w0,w1,w2,w6,w298],[w319,w0,w1,w2,w264,w6,w298],[w319,w359,w1,w2,w6,w14,w298],[w319,w291,w0,w2,w6,w14,w298],[w319,w559,w0,w1,w2,w6,w14,w298],[w319,w0,w1,w2,w560,w6,w14,w298],[w702,w0,w1,w2,w6,w14,w298],[w405,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w264,w6,w298,w303],[w703,w0,w1,w2,w6,w14,w298],[w704,w0,w1,w2,w6,w14,w298],[w44,w0,w1,w2,w6,w447,w14,w298],[w44,w0,w1,w2,w6,w307,w298],[w0,w1,w2,w6,w705,w298,w303],[w44,w308,w0,w1,w2,w6,w298],[w44,w444,w0,w1,w2,w6,w298,w303],[w44,w0,w1,w2,w306,w6,w298],[w0,w1,w2,w6,w447,w14,w499],[w446,w0,w1,w2,w6,w14,w298],[w446,w0,w1,w2,w6,w307,w298],[w0,w1,w2,w306,w6,w307,w298],[w359,w1,w2,w386,w6,w14],[w291,w0,w1,w2,w386,w6,w14],[w291,w0,w2,w386,w6,w14],[w706,w0,w1,w2,w6,w14],[w359,w435,w2,w6,w14,w298],[w291,w359,w1,w2,w6,w14,w298],[w291,w359,w2,w6,w14,w298],[w559,w359,w1,w2,w6,w14,w298],[w359,w1,w2,w6,w410,w14,w298],[w360,w359,w1,w2,w6,w14,w298],[w301,w359,w1,w2,w6,w14],[w359,w1,w2,w6,w14,w707,w298],[w708,w359,w1,w2,w6,w14,w298],[w559,w0,w435,w2,w6,w14,w298],[w0,w435,w2,w6,w410,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 685 [2765243315162034608,3522394124456960014,12803957139628595470,2383498347188145713,16407990091783386596,6782674073303064098,3328698224674124339,3612417981944849122,16509768654274105601,12818438796479700530,12759227907506586336,2369933430614794472,2158426335220916519,12889714717006880565,5637150533406827235,2178367988585009778,12759386536335543057,3523980212088866021,1953157136822250994,3679039459700470243,6404429948382601520,2158407059584181278,16491950900664827717,364309652557475314,5110374895827295003,3580842550658412068,16523161736257396510,3674993912476601970,13596400625955198528,7300861860717150220,16190973662314103775,17500775650909546933,2159003091438648253,3312877059615875685,16185413823709354991,16299389334637985298,148986238800510453,16140969191770482366,1037200165544717489,4477954274631836128,2187375185074728603,8571657125879842,279133025598375137,13597974429805776385,2191896297176305196,1563183385955992543,7727643704677005024,2458467448570427246,2933501567046725023,1946030090154418779,16671913184590946622,4026602929881415169,2168166692495090225,3522014951161062147,2501171400537936659,17503061878378782873,137780291167064185,1027348679285334366,17343555906158257169,9082492096799116264,17645302251533632304,6816041774544808237,8565880096938066911,2194150455722773262,16158364807580418415,6776613810858751417,1051001955913055728,16239418062290334176,16527659838409285204,1040928379]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w360,w0,w435,w2,w6,w14,w298],[w291,w0,w1,w2,w6,w410,w14,w298],[w360,w291,w0,w1,w2,w6,w14,w298],[w301,w291,w0,w1,w2,w6,w14],[w0,w1,w2,w429,w6,w14,w298],[w311,w291,w0,w1,w2,w6,w14],[w559,w291,w0,w2,w6,w14,w298],[w291,w0,w2,w6,w410,w14,w298],[w360,w291,w0,w2,w6,w14,w298],[w301,w291,w0,w2,w6,w14],[w291,w0,w2,w429,w6,w14,w298],[w464,w291,w0,w2,w6,w14,w298],[w709,w291,w0,w2,w6,w14,w298],[w291,w0,w2,w6,w14,w710,w298],[w711,w291,w0,w2,w6,w14,w298],[w291,w0,w712,w2,w6,w14,w298],[w311,w291,w0,w2,w6,w14],[w360,w559,w0,w1,w2,w6,w14,w298],[w0,w1,w324,w2,w6,w14,w298],[w0,w1,w389,w2,w6,w14,w499],[w0,w1,w713,w2,w6,w14,w298],[w0,w1,w2,w714,w6,w14,w298],[w715,w0,w1,w2,w6,w14,w298],[w0,w1,w389,w2,w6,w14,w472],[w500,w0,w1,w389,w2,w6,w14],[w301,w327,w0,w2,w6,w14,w298],[w0,w716,w2,w560,w6,w14,w298],[w327,w0,w1,w2,w6,w14,w298],[w327,w0,w2,w560,w6,w14,w298],[w327,w0,w2,w6,w14,w298],[w411,w0,w1,w2,w6,w14,w298],[w717,w0,w1,w2,w6,w14,w298],[w301,w706,w0,w1,w2,w6,w14],[w301,w0,w1,w453,w2,w6,w14],[w718,w0,w1,w2,w6,w14,w298],[w719,w0,w1,w2,w6,w14,w298],[w0,w1,w720,w2,w6,w14,w298],[w0,w1,w2,w721,w6,w14,w298],[w0,w722,w1,w2,w6,w14,w298],[w444,w0,w1,w2,w306,w6,w14,w298],[w0,w1,w329,w2,w6,w14,w298],[w0,w1,w723,w2,w6,w14,w298],[w0,w1,w2,w6,w724,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 693 [13035863804215107083,16365538365756003044,10325399554753620432,17976977813157184703,3359419377658726701,4026555952229518994,6043898968870493745,2170736045583294510,9084663014310686367,16623599979646477075,16433991344183251986,17811186740117975346,1505530378449850521,3335846308190806193,8583327212055899633,1374475947290834153,16191253960035865454,16370174808012303985,3882768280663765270,12961801897520456241,12600028643321360817,4506729051686232849,16077440818983514595,2166482871590451025,7718689953636897247,16357103649904365794,1024658933953062321,16216070361898541835,2493056902897983664,10416753992686231915,12745586153698221854,1867113539061358102,3546271204298796529,13319624669382385953,9080434442395058408,17861927299090088677,2189277957057667817,4470686151424390115,16239421570004072421,278977015525158484,16306989022572404265,16222768440654446064,4994001268266708514,16144917457057025603,2180557155514542869,6043999123078704107,7740330966105842478,1434027111633278433,7944880879829921822,1960090527729103589,2191864941436264731,3344960928350647013,16623878796038222096,12683038033426904154,16397055388219748832,807157180860863984,13106669358413242670,3459930146002051811,15704582553479537214,13034294748554068706,2162028951599195624,16149445773113870305,10037964889424717489,2172389021158727710,16151703638981230139,3765024844547108384,1023972284154886579,16408267374661088783,2535581971585994257,135809868856943307]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w0,w1,w2,w6,w725,w14,w298],[w0,w1,w412,w2,w6,w14,w298],[w0,w1,w2,w726,w6,w14,w298],[w727,w0,w1,w2,w6,w14,w298],[w0,w728,w1,w2,w6,w14,w298],[w0,w1,w309,w2,w6,w14,w279],[w331,w0,w1,w2,w6,w14,w298],[w0,w1,w729,w2,w6,w14,w298],[w413,w0,w1,w2,w6,w14,w298],[w730,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w731,w14,w298],[w0,w1,w2,w6,w732,w14,w298],[w733,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w734,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 407) (nx := stop_x_6) (decHints stop_P 185 [3358382268049588635,7931652243404685329,278957164669251059,2187589907571031580,208658809308979940,63717059132056174,3522446372380992782,1034615028652958464,12540239343876432640,1289068396640526387,16221468114866347918,16081828579001885382,2186463664067713938,2875748349949196770,16518887989607234334,1378803055463567362,5620745990946297312,128947960035]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((((((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15) ++ stop_d_7_16) ++ stop_d_7_17) ++ stop_d_7_18) ++ stop_d_7_19) ++ stop_d_7_20) ++ stop_d_7_21) ++ stop_d_7_22) ++ stop_d_7_23) ++ stop_d_7_24) ++ stop_d_7_25)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15) stop_l_7_16) stop_l_7_17) stop_l_7_18) stop_l_7_19) stop_l_7_20) stop_l_7_21) stop_l_7_22) stop_l_7_23) stop_l_7_24) stop_l_7_25)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1080 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w0,w1,w2,w6,w155,w14,w298],[w457,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w139,w298],[w0,w1,w2,w6,w14,w298,w735],[w0,w1,w2,w9,w321,w6,w14,w298],[w0,w1,w2,w9,w6,w14,w86,w298],[w319,w0,w1,w2,w9,w6,w14,w298],[w44,w0,w1,w2,w9,w6,w14,w298],[w0,w1,w2,w9,w6,w14,w298,w499],[w301,w0,w1,w2,w9,w6,w14,w298],[w0,w1,w2,w9,w6,w14,w298,w303],[w390,w0,w1,w2,w9,w6,w14,w298],[w0,w1,w2,w6,w61,w14,w298],[w0,w1,w470,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w87,w298],[w129,w11,w0,w2,w6,w14,w298],[w129,w0,w2,w6,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 623 [8192865404236756704,15532399710588481581,16692283666696364733,1012985691098965856,12957612600026259507,7323149882690556594,2384902918517073249,1300975329058947504,7039433943967457810,13145492182962954286,3343394057440226786,652564679639446279,8061493146143361022,16815880160195715361,16501664072386485761,3050350176911032415,1032385696275555703,1225771961165353011,16267267802735304987,1225284835906512545,1423666695581549583,7629512041815311,17273013559685250811,2180320494899762512,12837434212818079483,495677550410142039,6128853809996107537,1031341815335923763,13249681566426270484,5634021404969999841,63921341436294912,17526848726634541904,1248432726114644736,9803826422156902368,6926590102429645056,17302603133234466358,229684901177405392,64581968609694990,1247744097416861022,3337255352995305487,8079026586015224288,12689739497943758383,15957910132309013473,9432634327840194091,17902626686278466136,1945584842842564738,3120461285878020926,5758033961328645118,6809693947772924192,1958608640276502240,17502853980714052478,15181933685511480977,4479782066466242011,3110613374119700151,17863159796927216399,3407570969695248909,8939066814645354057,7961253573925469672,5114655544460573487,15127805536448412447,14567773048351]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w129,w0,w1,w2,w321,w6,w14,w298],[w129,w0,w1,w2,w6,w14,w86,w298],[w319,w129,w0,w1,w2,w6,w14,w298],[w44,w129,w0,w1,w2,w6,w14,w298],[w11,w0,w2,w6,w10,w14,w298],[w0,w1,w2,w10,w125,w14,w298],[w266,w0,w1,w2,w6,w10,w14,w298],[w266,w0,w1,w2,w10,w14,w298],[w184,w0,w1,w2,w6,w10,w14,w298],[w184,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w10,w14,w46,w298],[w260,w0,w1,w2,w6,w10,w14,w298],[w0,w1,w2,w6,w10,w14,w298,w492],[w480,w0,w1,w2,w6,w10,w14,w298],[w0,w1,w2,w321,w6,w10,w14,w298],[w319,w0,w1,w2,w6,w10,w14,w298],[w0,w1,w2,w386,w6,w10,w14,w298],[w301,w0,w1,w2,w6,w10,w14,w298],[w0,w1,w2,w6,w736,w10,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 730 [6189060038197294491,1034155687425516880,6494048070207138234,3523357892411072411,4933515357136507971,78268739004809759,9084236606168461124,4486464021917146716,16463785938702507536,8890424175323310004,4996162909003374350,17271558699334138638,1036295271790096243,4364815849910418081,64476821734563707,1953154938306735889,6044112235327852800,1433303939905822277,3331331472186602574,1314535549877450481,16646428482224710418,16434783061187962098,1005466283261283954,3125095780049211026,13222254832656283486,16711202292127116146,1945611152368737778,1225792823426460443,3346986121428078882,208327916505867233,1010902959323618075,121633567777104613,8062202336043036187,17358028679224291616,1945592715468993610,208313575586259739,1314613352931582481,16335083743356137026,744807364546443124,12689738649467164960,7938454643173143777,1160540021250212370,16216999376618369457,1491218203234343592,3521897442592559457,12169007784548901379,13092491382175635217,1953173560109441256,4543722614458159073,18318637993989048496,1256803699315237379,16175555437084614153,16073875346773906096,6693279236918286513,2313446014463112206,8585357332578792050,6574728670640742674,1233458539594441294,8225558778853731979,9104889932776173095,13898672494360789730,17919923707807379456,2180380909395229469,2163384785615662599,16460133426197840450,121738900000744491,8584424962266396450,2842301390787584274,1976178]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w6,w14,w245,w298],[w150,w0,w1,w2,w6,w10,w14,w298],[w150,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w737,w10,w14,w298],[w0,w1,w2,w6,w14,w298,w472],[w476,w0,w1,w2,w6,w10,w14,w298],[w476,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w10,w501,w14,w298],[w0,w1,w2,w6,w10,w14,w298,w303],[w390,w0,w1,w2,w6,w10,w14,w298],[w502,w0,w1,w2,w6,w10,w14,w298],[w11,w0,w1,w2,w289,w6,w14,w298],[w11,w0,w1,w289,w6,w14,w298],[w0,w1,w2,w289,w6,w14,w298],[w0,w1,w289,w6,w14,w298],[w457,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w361,w1,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 661 [6930584522426949212,7486604277447924526,16574062693764775516,353143832802172402,3324196526395658470,2842301390851574545,3347267511370524558,16599771585226601186,11690847657271172592,3452889681474524134,2876144259263620032,17451360866491544031,136829992043715357,3501235134830797486,13617442844678688304,1061990690048571310,337539589319360028,16715987371014619393,2368627967207812762,1027456245150134766,2605864952391409887,16196613459857535460,16194960274915004053,16072918323197546499,17600084801737453088,5425504607332006429,16793432912260149259,16429693065838586224,12268962199842014213,1004830873329329254,16329590034026098418,13196217774070570483,3459241362061266469,10055256105445155422,7936242085281382879,5467470270109890019,2648643392463372334,12961428290530938370,7859110301603573765,9723802741569891089,1432913305281645694,1495509767185293757,4479742635350077198,16072845425944630035,5509856513708210369,11165139195959332395,12029900698527378161,3336045815695334130,16122407789764333231,3103277338840658641,3878126168489267987,9726845200246116882,15041880005708353278,16335893828342768317,16337038404232132336,17357632447485516784,11629808975631596829,2159833309209699312,3459661800119009517,2158038685552504579,2158560313557797902,17676432953005170478,16275883837704232795,16275954206446152697,1089308030483176957,7274423764003977407,17378892944117594559,13452721650903290326,1301024696201778915,16422080144773145106,13025171814639406576,17794132185954640626,13542887063577107954,13754046997365705714,13793327379452559330,2336967696685]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w361,w1,w6,w14,w298],[w488,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w290,w298],[w0,w1,w2,w6,w14,w290,w298],[w337,w11,w0,w1,w2,w6,w14,w298],[w337,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w366,w2,w6,w14,w298],[w489,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w298,w490],[w0,w1,w2,w6,w14,w298,w490],[w311,w11,w0,w1,w2,w6,w14,w298],[w311,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w491,w2,w6,w14,w298],[w11,w287,w0,w2,w6,w14,w298],[w11,w287,w0,w2,w6,w14],[w11,w0,w1,w2,w6,w125,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 724 [1224464037627950816,17438745967715156703,17523008492873986093,12746119528633810989,12618583557495046690,14897674617833328183,4593440876611379682,12623046464451318046,2215537980858109464,16073711087884755302,16216604088498053424,18307992239233572393,17370892909850549259,12802393379669468716,17803544902198883860,6946324089981415767,6697747904488433934,1928141733593149667,16072847544420852657,2868559962284637169,16293522964356522798,17430685817879334384,12422766286291001244,5756217008083866598,2717499454521336768,17502710229017454463,1288927653203665556,1188684334417974814,12767132987834870286,18221896364129849521,1162494325734490413,17357022445400351262,17294036023354913069,3310919787183276589,16144907337750274082,14767913488154263328,16407430057030451426,2385710494954495508,4259852342611022113,1288524455377035582,16073007397422896415,16268887386594731056,9156237591522174652,3356272506925543706,2030731454188694991,1051078802510241838,3311187723322073568,13992104478362516386,12881077726664110307,4377233006962554083,4268164372390169378,16497497073044929919,3444982539695039203,16799321606099734729,16834712009547057281,894859580154976240,13785294119046704078,11434651871902445350,10682308040188015134,2138943849065734174,12948095292865044494,12817291819540535283,3468300846257545446,2191983543535657518,16171075155872919099,7740328844131008288,12830592494537718351,18223454627072046310,12989016847325847059,17502876285805131446,14064162085193870179,2167347090326614575,17491540311039913771,17928562934146804699,16071362342912343980,12773016702220156722,10237797620419077622,16081039450804772651,13277420029167400514,10315770111617936882,5489344676171303155,1239599310582410795,1004605490990559455,3102542404994731619,16232149483182084414,3675316564395131890,5971492804832989888,110043410]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w11,w0,w1,w2,w125,w14,w298],[w266,w11,w0,w1,w2,w6,w14,w298],[w266,w11,w0,w1,w2,w14,w298],[w11,w0,w1,w2,w6,w14,w46,w298],[w260,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w298,w492],[w480,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w321,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w86,w298],[w319,w11,w0,w1,w2,w6,w14,w298],[w44,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w386,w6,w14,w298],[w11,w0,w1,w2,w6,w14,w298,w499],[w301,w11,w0,w1,w2,w6,w14,w298],[w500,w11,w0,w1,w2,w6,w14,w298],[w11,w0,w1,w2,w6,w501,w14,w298],[w11,w0,w1,w2,w6,w14,w298,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 801 [3119886266008711600,9165694402181403998,3313213573462708026,8718373741717937989,17488239601853894187,3914436225374497667,13394461974850776563,12889630948134425571,16264453054814464794,3321373600113550000,17371056861220835919,13034178055110791555,3326899182135063267,5704739369082075199,14921021687258538674,2319119951993470754,16099223165417491954,1945592443402893122,16334803844681949467,1244665722908551696,1490984302682398998,1288794621157248497,13277420302332809951,11592584307334320866,1539968981246598929,1017341683848715035,1274993692696174891,2174128298195533630,3521552172839358305,3321759727512064233,13775966864669748268,1246935388625309202,16149463297251381529,17387836379791615665,4468002873997915437,3473648787644310239,1016636897382948894,16623878512137294048,11179477942451495861,4516092432747594463,17482475804276814529,1057257671569236641,1248922143915111650,11749311859602362594,3310394001499283742,11244949925905096976,14849751366969150228,135704004735871220,17455454773357821986,1216536029162431068,3306169050004090427,16583093833926836146,17717885453689661968,1351854915347386168,2450677354854408028,17158137204048072176,6997081860109889761,16947290662088481103,16407390665311555088,16145066006454332596,2440964243726582305,63815589964817791,9109495766548250558,13989133578100666594,2157753697483238898,2918633897241665807,13070254389516437774,13988285063202337251,2504813167761101281,2163100844376337906,3653176735764196923,16379093955654918686,13021226909506440177,3328691979597450784,16148815503330374370,1577297971252355187,2387154153558368030,4524747925844189201,3371821740541260512,14684899183663772127,14669963399727178463,16625003161654799563,16407141397102248469,16581734919530552881,2747941438944881184,3883153337049889634,17518699232967713326,13835306734931272595,706]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w390,w11,w0,w1,w2,w6,w14,w298],[w502,w11,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w125,w14,w27,w298],[w266,w0,w1,w2,w6,w14,w27,w298],[w0,w1,w2,w6,w27,w46,w298],[w260,w0,w1,w2,w6,w27,w298],[w66,w0,w1,w2,w6,w14,w27,w298],[w66,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w27,w298,w492],[w480,w0,w1,w2,w6,w14,w27,w298],[w0,w1,w2,w6,w27,w86,w298],[w44,w0,w1,w2,w6,w27,w298],[w0,w1,w2,w190,w6,w14,w27,w298],[w0,w1,w2,w190,w6,w14,w298],[w20,w0,w1,w2,w6,w14,w27,w298],[w20,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 664 [12950701981746470444,16354309615291950579,5637101429265183408,17492511470886056419,17501619490178083916,18208862723501057015,16174099722004006701,12390225782151979290,328211258746605259,3369552271387814718,13036848757095214581,1034541844100241378,6577276314072560613,9177029214736125726,6171433838543484342,393315467237159647,2164105923949720287,5782146939796587867,6221081824204252686,1004359180470932837,3311576065031618259,6304848390745286071,18366539029826035763,16336313054457113351,16629310684178065006,16604256168865902070,1035949560232881649,17359687914165034922,16337509321505960717,109479680643387439,2895248004268084019,3698385832562974667,16527652140435602987,1239367728260604728,6774555067725796149,17397811874646879787,655608018300385325,17316308401696857934,17573803198616651565,229687086064945197,6125233185300145086,16182935759213605344,220116390489107961,9430310984590835283,3311023166015275830,1009339800073921352,14296648157321314527,17373355816758567909,12802458504541943597,14482068861797398036,12118610342806557873,7127674263933199078,359764662548081834,12818684985255558812,17705264780355676954,16730298385044560788,4674571896057980251,6171431111822825443,16577287772283024135,936243007108292177,367375374931918508,14352392455369963762,13899887626317651797,10561506809932109290,3311568943035933186,2180883470343070408,12397937988114691813,16635826313359196976,1005504917951079857,2967292606022438468,10441495742305992935,16843515263753060583,7054640605370925103,4547556]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w1,w2,w386,w6,w14,w27,w298],[w0,w1,w2,w6,w14,w27,w298,w499],[w301,w0,w1,w2,w6,w14,w27,w298],[w500,w0,w1,w2,w6,w14,w27,w298],[w0,w1,w2,w6,w14,w738,w27,w298],[w0,w1,w2,w6,w14,w298,w279],[w376,w0,w1,w2,w6,w14,w27,w298],[w376,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w200,w6,w14,w298],[w0,w1,w2,w6,w537,w14,w298],[w0,w379,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w298,w380],[w250,w0,w1,w2,w6,w125,w14,w298],[w266,w250,w0,w1,w2,w6,w14,w298],[w250,w0,w1,w2,w6,w46,w298],[w250,w0,w1,w2,w6,w14,w298,w492]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 647 [16573299473677033440,16126015903490943488,3279429533005820818,1959913683476132900,13997433046420905776,16422643351855968481,17573993916103189945,1024062535196961069,3523559858840279835,17938741335082742698,14857622311254679347,13092865936124469067,16169611848665924836,13177756584726363313,2298246474903173356,16616282833818965344,16096005716872998402,17204009309129566610,9652030001044807727,16098841305243214816,10583228903590882194,16591506877576588956,3676034382438297169,5995793854365057247,6777176798086227534,8136035206192558313,4047207429697769,18306293550977773798,17680695489446563840,6244291418502735917,7630052458928735,12961393407381478171,13804341184352530402,8174325991118972386,41536252081932789,9515526475520082410,3310962710473870078,4749672726038775594,1040407286515100206,13884572641037035385,716716852011607523,2316233505562622971,16108003882277284137,9956889927547926178,18060166977836527850,11821370584747600409,12262721281827015934,10655532848693357088,16922889104459489070,17196764961009774224,16571326825133879728,7651044814097962368,3311649125553572747,372397622661539322,3149157385815538165,5830108613727614334,3524263189734656798,12889026847165509861,17679459048432285012,12803915506303462189,6319358479723024385,6795961640483490318,2315459279142399473,6185119116135294210,3310966297523560675,66069851180935818,16336774323905433966,16073846184239734847,5643819792699951538,16187442658568888849,792726997517246037,46]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w480,w250,w0,w1,w2,w6,w14,w298],[w250,w0,w1,w2,w6,w86,w298],[w250,w0,w1,w2,w386,w6,w14,w298],[w250,w0,w1,w2,w6,w14,w298,w499],[w301,w250,w0,w1,w2,w6,w14,w298],[w500,w250,w0,w1,w2,w6,w14,w298],[w278,w1,w2,w6,w14,w298,w282],[w278,w1,w2,w6,w14,w298],[w287,w0,w2,w6,w14,w282],[w0,w1,w2,w6,w125,w14,w298,w282],[w266,w0,w1,w2,w6,w14,w298,w282],[w0,w1,w2,w6,w14,w46,w298,w282],[w260,w0,w1,w2,w6,w14,w298,w282],[w0,w1,w2,w6,w14,w282,w492],[w480,w0,w1,w2,w6,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 636 [765617823759159776,3521862247929536334,3310450175646033200,7199586118531223962,18063008879177496298,215807804129860141,17371143383854284380,12383542113971671509,17435107502489410225,6830586249954062665,777938751262080176,917816094572691982,2232725683530892190,2164857068808199936,3707370888369845219,16071952117017915575,13899150846981092802,10020894235166717665,3311054052441764067,424233417420911484,837916614838914571,891161931631813454,16180041530792469278,12249944418184722610,10038184017949932256,18303447690551151422,11520306735480843532,16149504605733735200,2202788114661908113,17351293976324209376,4674455952616905773,18362316917233159677,17297532256846213120,3310673685742886189,15194966119733714749,39738521733488390,16720408421947223545,13755134546081484273,11815730316755989919,17983276834732899135,3311801285159223328,11492624296017009660,9115534403909482998,17298495435253516784,1155141276964937641,5425442336475922288,691551992774975499,17429099462579032382,17448598989946859053,13020484874449108525,2585226891473322164,2161959678740341394,3312362487192358815,16347823510027100878,2450524386263768622,17428962641277100544,9430817093046493396,5408592211544509246,21128349354341554,13020873316831724721,16186031748881001972,13114831799518466065,356592514693633204,147316063762860830,805583503869283118,203470802915277067,9273448667144052510,12757465240915800222,13591594342300717056,795877027984814256,2165923893240790538,2203914014619079186,3111435589572756456,3310392700392628267,986535430108274863,423370194423195902]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w322,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w321,w6,w14,w298,w282],[w0,w1,w2,w6,w14,w86,w298,w282],[w319,w0,w1,w2,w6,w14,w298,w282],[w44,w0,w1,w2,w6,w14,w298,w282],[w0,w1,w2,w386,w6,w14,w282],[w0,w1,w2,w6,w14,w282,w499],[w301,w0,w1,w2,w6,w14,w282],[w500,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w392,w6,w14,w298],[w574,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w501,w14,w282],[w0,w1,w2,w6,w14,w282,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 578 [3310392510111451872,143600208081641695,8011329656897744864,819094309007611360,12886190381205741470,1149226106864234025,3005346173777030642,138970723186172498,801642854196833712,17634093757785039374,6648454537605238061,14856797305473070206,1491160969164141744,4463261504521770004,12775324575803420944,13663722580769370852,13339944553624003044,13123775963227854004,2171548319963255988,2309866182928565215,2491088874326532754,16408252674194735654,11466943049187926481,14928854626628225833,16288128072121524859,4463070747777557685,13340767881582873440,138970718891147757,16077300283309678768,12988503662811955776,17343937352413809434,1202999796966322237,17127383691570384395,63254951389360305,658930755058994174,12817438319730482974,2378990360484396541,2670060498437211103,16848034345714778366,16269304351907188210,11462189083416992903,10655534382991667482,1432022778235838254,17503762351078264464,16086456417315787069,13984766511061066576,16145003427725742816,16851078459888176785,3312923320356364487,9835312392479893901,16347829694780334815,5413864997590354702,647958598083218251,16202559499366501897,18303824183641055855,17734622308267552563,16153055111694803261,4463681441682939682,724523317869928449,5755739354016262958,15780755197333159412,2223386238188249118,11084167443283988703,17042446469334884158,16071398596279191678,17344685355491789538,5416163351146520777,16830019911516619743,12232126176427064818,256456458634473]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w390,w0,w1,w2,w6,w14,w282],[w502,w0,w1,w2,w6,w14,w282],[w568,w0,w1,w2,w6,w14,w298],[w278,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w125,w14,w282],[w266,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w14,w46,w282],[w260,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w14,w282,w735],[w322,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w321,w6,w14,w282],[w0,w1,w2,w6,w14,w86,w282],[w319,w0,w1,w2,w6,w14,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 604 [17352907224439976169,16230393516403839293,17131433356288524521,16200548809472884208,9430769521344712178,4552559664772447757,15841972155427380053,1314471304436902158,503850104491208928,5425442343707398879,17358685714436710411,7115652411639083581,1068494339801800734,4463877382049375199,17325978819097391186,3374337357377471037,16070426212413864751,802730393246566691,4466765846610191327,4463070795532591074,3737864554875427091,17178151679246069907,16596010244194513887,16483709346175401466,13273198212845331125,13345255441493296098,3737827349173760690,3737903294363787962,16132806395498282492,4464715746617720627,4890642791995929876,16092555508497768195,4890643144713934403,1020978412995534936,5632776344929125343,4464715475472430047,1810462124535575988,4463084716892818953,9227843415223361442,17377388447276149518,4463667444853167165,16068880862531154676,5827572421939423312,16074822548384297448,17129127514844869203,4464387972861861377,1244083204778824005,338058404324721631,9601099048847100718,1004831121244965707,13354262696377925269,11906937893534151906,15822251304704478939,4463119909854838798,9227843415256915906,4464442435190383288,12758061487333759941,16145083491803836416,18303425898239357087,16811375701052655618,3317516774792584705,7196486124399705608,16202559487823777281,16186849633413558559,3908545398478028277,4463243080658542081,12822569207740817362,4463328614900891308,17358399441888926534,15791065519376119101,16130487511372716860,3251048205071005027,16555763148903090686,17373549269601759730,5411846001442009917,7196488395900522513,15804888102113843894,9673154677459640139,13021986658005488817,13022831083192204788,6774836539316474116,14284849999450889788,5408502077825760754,17305408261148074975,1008564282272384269,17862344981373263365,3439962726527267523,5423809447602308063,3908546338481233883,7196712030453415346,130109287869]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w44,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w392,w6,w14,w282],[w0,w1,w2,w6,w14,w282,w472],[w311,w0,w1,w2,w6,w14,w282],[w574,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w739,w14,w282],[w0,w1,w2,w6,w14,w282,w279],[w323,w0,w1,w2,w6,w14,w282],[w568,w0,w1,w2,w6,w14,w282],[w0,w1,w2,w6,w343,w14,w298],[w0,w288,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w416,w298],[w287,w0,w1,w2,w321,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 512 [17360732154235015391,15793520330273449533,2297206203659172158,16843991818797530608,16509651355575304946,7196504656934804145,15842274470732365245,16072218975142966239,503841784816599347,16151946695827987977,7196506876932914609,9080510151095738152,8349550832547523535,15128402316997111445,1288097633563934236,1157693651109688287,10457682088838468576,15789216636404528095,3321392533774136041,2395335323588747017,2205202371703599593,16840997436486714032,16109428512650075568,16198919192331588147,305680947980930967,12685315560919260960,16081950425186705054,17357031911501765747,1308575026506684221,17609040214384369682,2223371902933591869,16086309968594973664,4509004687216733008,16956297988135968656,17048797420004241088,12691289151493979641,1032413979201584628,16109802336663288126,17344691903509766787,17503583265471661885,17647636883762137149,15647057474323644173,16818760913339366896,17360733915594021632,18338391571560106045,9083149063583623425,15804684968407663881,1070632121610908128,685636806595426025,17325313200773914382,13021226697693872957,16100402168071941632,16269504758588275587,16752858989039044472,1043179733971267711,14199274479366446710,2759062700193221886,904815073158924870,9502463565021178078,17203979194726309516,15581877355511972015,3344459778497199606,2458654294629966568,11682375882985594523,17172470630955332066,16316148985150533156,13524908450422909872,138399798032801803]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w287,w0,w1,w2,w6,w14,w86,w298],[w319,w287,w0,w1,w2,w6,w14,w298],[w44,w287,w0,w1,w2,w6,w14,w298],[w287,w0,w1,w2,w6,w14,w499],[w301,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w14,w303],[w390,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w343,w14],[w287,w0,w288,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w14,w416],[w287,w0,w417,w1,w2,w6,w14],[w287,w0,w1,w2,w6,w125,w14],[w266,w287,w0,w1,w2,w6,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 627 [1038049251012071647,16087988468709608098,6648543356499804563,1963364671364658270,16081162546346441188,4615702069998498707,12990232762330463732,154849141316526567,16289092271561879984,16078564518814294592,12835794816226961811,6980313505598415591,2731347602131788263,16985240403209009934,1945630305282154305,2205841593339215899,12991921612166771940,4662384525587778491,1027361389211007870,8016945840807502047,4463835988190684176,4465011802536590297,16240226449157777608,1004482899258241039,18149999489381588502,1302104335369312829,6430561629124816897,16106178346533911473,10655734294437135779,5454578782339993356,16770078536897045471,5658595401602043378,888324996909392095,6980349092524714014,17844351926647953539,14285258503051163149,4124729644400151022,2928429569568390076,11808202463069443039,2162257442291523209,12267225855186976269,4503858818511212219,12826734287432416905,16725821424750612971,16721508389720144823,4465473665995014595,11808365956079675594,16269786233577291261,4465285835589093624,1298160951404670970,17416509493993529106,17503445645071952701,9279821667654747405,17028355719547838318,1084324339762905199,12961161482862641346,16108826915635453733,2875581399303057474,10288628727209165860,13866562709293546430,2310321040567695086,10033452328779243452,4463660133554798066,13297923435163153003,1953155450660425357,15342552275893492480,13525399360289800928,7930010718600818923,16121685443155644815,16721350013924130227,2202176517113245743,14114013217594630367,4818761628672986609,17493071110622948852,12877132599220976701,14114023182680473074,6608214158270545397,16770096335244805087,16090845926521942021,12411346331910714563,3326821519513632245,4490118524184692712,3131178176636468779,4463389261814816590,7990014668]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w287,w0,w1,w2,w6,w14,w46],[w260,w287,w0,w1,w2,w6,w14],[w287,w0,w1,w2,w321,w6,w14],[w287,w0,w1,w2,w6,w14,w86],[w319,w287,w0,w1,w2,w6,w14],[w44,w287,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w14,w600,w298],[w0,w1,w265,w6,w125,w14,w298],[w0,w1,w265,w2,w321,w6,w14,w298],[w0,w1,w265,w2,w6,w14,w86,w298],[w319,w0,w1,w265,w2,w6,w14,w298],[w44,w0,w1,w265,w2,w6,w14,w298],[w269,w1,w2,w6,w125,w14,w298],[w269,w1,w2,w6,w14,w298],[w0,w201,w2,w6,w125,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 645 [1648318556735189992,7629512529084849,16336881174337768987,18141040524837761135,14114018259369065533,10268721580578430744,13514096191685943519,4412948105001164558,16104453227716021947,10677461745042187872,16077493915698834987,11813538741677176019,12826917209343171547,8065472901890645547,13483404155540138688,13054723708245237518,13901404093426896473,16081997465971190707,14331681842191789904,5599064759165730299,17929920007759978256,14019545506561062157,17603115050900258277,1243359376279100477,13534406565406433040,13606464900908793339,17438726373098898155,6980300607071640893,16135621141575484903,16985246536724066259,16672571410198952896,8867063094888382241,7943450849210148786,4464971443698123663,16121896951941856124,13527490834349150147,13478778886180560828,6980298959749373726,11254000661755049440,66344410808236862,2163431999395974065,12961284334953721756,7970489558123998136,16095507925651014799,208884194393960675,16096392708039488230,18340679000280425699,6980349061473820419,8680580716395935209,2197774105359803359,2205368480489565755,17434810608434406058,3358399159468220958,17433964414450602210,1143370807578268686,18078713608671422017,2514048610319065585,8872627510347702318,4270553885438436319,16583016948948728670,16289816890826730000,3319154788299436528,12326684517402797023,3315264088275248830,12555456069607645407,386002252417066752,1040578925245255470,3349521296683979487,17306873651319858143,4499096869003088701,17430986652813026271,16102355751429209661,17302393210148909555,17572851398493028157,17302116726566750069,17831686611724693309,16068907174070186037,4465160822161671731,16185723689197498606,17800406325074542065,17239214172504837949,13708385033634313184,15545910856206119655,10244407909568996029,21940651440337383,8215936873349308279,4633625566884261918,5888525272287]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w253,w0,w1,w2,w6,w125,w14,w298],[w253,w0,w1,w2,w6,w14,w298],[w253,w0,w2,w6,w125,w14,w298],[w253,w0,w2,w6,w14,w298],[w266,w0,w1,w2,w6,w125,w14,w298],[w266,w0,w1,w6,w125,w14,w298],[w0,w1,w2,w6,w125,w14,w46,w298],[w260,w0,w1,w2,w6,w125,w14,w298],[w0,w1,w2,w321,w6,w125,w14,w298],[w0,w1,w2,w125,w14,w86,w298],[w319,w0,w1,w2,w6,w125,w14,w298],[w319,w0,w1,w2,w125,w14,w298],[w0,w1,w2,w125,w14,w298,w499],[w301,w0,w1,w2,w6,w125,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 816 [16559220486346748336,1604371762742630530,17136509822147227089,1689379052010651920,4490905951033981169,3187972759091017375,1586638172269532897,16662998723634454321,1609502894484350144,351062071334723338,432025666595315609,13534074338234019404,12889036237329789154,16336864683203093169,1553226661061588657,15925625497562252511,10337099366512136478,351071747999215223,17136724682683506460,12794406783156477817,16623320033306558066,1503971859486416500,3552760556552058737,5616524477974622695,15944250486976470865,1503936322320935710,9317370073969902263,13480645468517635295,16234910497835666934,8267744522390148319,17775748271238565367,16100972158509584973,17777750956699251492,16577177065583759949,6980331220106469662,16577170918395023854,9359025718209424142,9432020127777350958,17176974475445355534,16298058533618920211,16577172878964166129,17450977859923535710,16090926903252390717,2706233625366394916,1274827605221054594,5616408933910515023,2656910866512666882,9736320265791845818,1590229033292244312,10098442010127438177,1258578043714252910,1256810035986375903,1269801725260105535,5616408937735516443,10079704630280511762,16741553606387672408,17730092187306031120,17249032131934287182,16510844885229403728,3809857394748755572,2543959731473157713,3809934745422728795,508332074975831379,2157679449623160702,6137967677192212816,16077416548074347151,16087336422585865524,4499115704885134787,8203842758535246308,16461586779297674677,10016535361985836912,13345536986800259163,16101742852761651384,10337821770833689587,5618135316892469029,8609594126128897842,8279218181531557669,7054249127594130206,16079956461567549046,15226099371987532852,13238248988902588251,13219682515031379445,12773580025136806071,17698616563411247575,16573033277819934194,3737875484244004336,18113723269325486941,5617495224626807373,8910184360135523298,4921857444915856607,16685299018212137813,16077431650255310322,11461151085200149744,5618051753949233978,16649391003572602724,17836352727360700035,5795643709410125581,16087951268305061300,4621306912908266739,17592431524413456436,17574332509408489005,1040864378937942861,2608625936020491]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w301,w0,w1,w2,w125,w14,w298],[w0,w1,w2,w6,w421,w125,w14,w298],[w0,w1,w2,w6,w14,w254,w298],[w255,w0,w1,w2,w6,w125,w14,w298],[w255,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w375,w125,w14],[w0,w1,w2,w6,w375,w14],[w0,w1,w2,w6,w14,w298,w740],[w384,w0,w1,w2,w6,w125,w14,w298],[w384,w0,w1,w2,w6,w125,w14],[w384,w0,w1,w2,w6,w14,w298],[w384,w0,w1,w2,w6,w14],[w0,w1,w2,w6,w125,w14,w298,w303],[w390,w0,w1,w2,w6,w125,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 762 [5708388253065916848,16084963269829100351,16108855858090492228,1004840095276986611,1503978250129309725,16731855776391561985,17628300568589127152,16772616617908810829,6133689341297434099,5838036750595400159,7949107391001583390,5616241296170373607,8378202798929173412,13068677420875714135,7990354268406435312,1505170804330939615,3342434013669353070,16089973149933786335,16514216889715831107,16086413559403516657,6115767238303572564,2123136192824079971,1004403119895171815,8133313113445699159,16077377900637999333,12891305791194026772,12891288245401153765,6148784905913716215,7373763742844416223,16573500014430452494,16069096993362087536,5971622671714084208,17849087227754917457,16072890658800245821,5438016484912119588,16100421334632177255,2199135890518733811,9828312274497836063,3480709666643072223,16519570633039672039,17431092778653662849,16101468512210854989,1006400949608938820,2679069426111938151,8587784009672875912,8301506228598287856,12747278233359824095,8192865300584531680,13186682547177185581,8886973681211747954,3349079332436305950,5324063176253077638,5570141598854342734,3684593538907979252,5858607195595530048,4847245107194113524,5422532706568533774,2183477652896579812,4890862251270266689,4989570900280950342,16672112480076256603,8134006778818258130,5786553553788264206,16528577832562848487,8207096896200538241,16709566242654314318,17359509925483859440,1052690084763657549,16142869521264938646,17186274424203189794,2202796910866350658,454299877427504344,10476744837531188729,7268689285544966040,16963080069494727891,8641100563145585375,3809917899775616223,1006487781368876528,17705266365198962311,4523215134431020813,625487929159932720,9287001343382215515,3523422621689142110,6562956274696654427,6598436590784374302,6582967111438884622,1949585735783242518,16108121386461233179,6157924090913535588,4464480687522014431,15268875153918612975,16539485394666724944,5984874282167167154,2674727022820122382,7769]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w0,w1,w2,w6,w14,w191,w298],[w0,w1,w2,w6,w191,w298],[w0,w1,w2,w6,w741,w298],[w81,w266,w0,w1,w6,w14,w298],[w81,w0,w1,w2,w321,w6,w14,w298],[w319,w81,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w396,w2,w6,w14,w298],[w0,w1,w396,w2,w6,w14,w298],[w457,w266,w0,w1,w2,w6,w14,w298],[w619,w266,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w6,w14,w544,w298],[w0,w1,w2,w6,w14,w544,w298],[w569,w266,w0,w1,w2,w6,w14,w298],[w569,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w621,w6,w14,w298],[w266,w0,w1,w2,w6,w14,w298,w622],[w0,w1,w2,w6,w14,w298,w622],[w742,w266,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 599 [7650814251726560,16096463076783665894,18340679042022140004,9086968830709129221,16750690646499130923,936233072990817781,6790858024786231786,12817274342283835368,65071309571495138,16743955578709192731,16094543919616298481,1034568208757406004,14874314964326345146,5617367193053868306,6579472083508222739,17271563440978033454,3349458149759720820,2187360894357041375,16230147508565815728,7932037283133448448,13178821403402064607,12889335281625223906,1946136697346458033,17934094383665308080,11834892347627154390,46550460278177323,16438465068974248338,13182283629271581219,12759772440640245777,3325874369370336786,17373309422248584118,17680593254846936653,16288983164375123533,5617517791449386480,8133252755471357382,6729749279497957868,16437611853644894020,16604396939874078193,16595187271695281649,12411344754086638773,3341793402539631332,9432234500997136687,7022483246720250598,1361136096294004230,5852231938583355182,8421543726628070325,15496307846053028436,7350127854512825934,64901860879132479,2442479388720984287,1014079840353797087,2189279513998242277,1034315967274595653,18350762970202797279,6044972371197103878,5668675387421783263,17560344815412855362,2299861249853978445,5974040472629227040,12990035051649752866,10498710586131023840,580560706666933037,4757206981324779152,16837145366218310722,17501302866194303074,16230475177187723085,63769548009123413]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w742,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w6,w14,w46,w298],[w266,w260,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w321,w6,w14,w298],[w266,w0,w1,w2,w6,w14,w86,w298],[w266,w0,w1,w2,w14,w86,w298],[w319,w266,w0,w1,w2,w6,w14,w298],[w319,w266,w0,w1,w2,w14,w298],[w44,w266,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w6,w14,w298,w499],[w266,w0,w1,w2,w14,w298,w499],[w301,w266,w0,w1,w2,w6,w14,w298],[w301,w266,w0,w1,w2,w14,w298],[w266,w0,w1,w2,w6,w14,w298,w303],[w390,w266,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w270,w14,w298],[w0,w1,w2,w270,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 733 [11345939178876443394,11594905269997998094,6260405950837817577,16734885913896806686,6128949259453274880,2200590476603662618,5617419087451894032,8421482897120104935,6994423449046673439,16093297709026051857,122072310127419236,7268543787710766608,17658069781310597147,3048465135672236109,8421465577477251714,7268667235252178512,6980334115935847770,16217218228083101275,16473672591801216529,5972070510389760241,16437616252296231121,1034164846605504753,17430135957465915210,6176455939504406032,1550609436717964639,14114072137031279327,17929643759731008844,9574526718369052173,5225546720079044438,2315556258717467871,1329933062178225058,8206225079660324994,4478517270188810722,10169709770846822181,11809186225696441567,13280537156568351368,8889125859179526130,1092208640804095199,9574437201739232177,2438739738926244799,3055496588423389018,4463751526042623790,16667247579035017956,1707465587237904213,7930840806498123249,7974489627967770895,5369662232854414053,22026816569883422,18010426732382727739,1013755077138232801,10727343698726490343,4267527830997634626,17719487586972590414,16649232317707904781,4459371833081389086,16083281103305962371,16733288103028848276,5616701553648422398,16728988019122823081,16773461065485968313,16437614051269551139,5637115342605263904,2603613376621069282,4273495913366680036,9809406180149031470,3356553097371292895,16408910657112474847,4910094102579121698,17253535494687743880,17162638612780417039,2371178339009095731,3428610674432020066,4254298507092304482,15139498801259602494,9821774516725501432,2371183172118699810,12950701243548969486,16079791506297867763,4275364811305264292,16507748674049402174,6306410922018071200,12758663113474580005,16744002882048786402,936233072981446137,6193642]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w743,w0,w1,w2,w6,w14,w298],[w743,w0,w1,w2,w14,w298],[w140,w0,w1,w2,w6,w14,w46,w298],[w140,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w321,w6,w46,w298],[w319,w0,w1,w2,w6,w46,w298],[w0,w1,w2,w208,w6,w14,w46,w298],[w0,w1,w2,w208,w6,w14,w298],[w51,w0,w1,w2,w6,w14,w46,w298],[w51,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w46,w298,w499],[w301,w0,w1,w2,w6,w14,w46,w298],[w0,w1,w2,w6,w46,w298,w303],[w390,w0,w1,w2,w6,w46,w298],[w0,w1,w2,w6,w14,w298,w744],[w633,w0,w1,w2,w6,w14,w46,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 730 [6822639739110038272,1953154979820602856,9649543835432124906,2208138962888929438,18314853259844387304,16337336629796661249,12758958323479654663,5409357644255604241,2176049365237453791,12746875924621689648,11880310098664297954,17429092808908483414,1974267346642938860,7111952726181686094,2683582302853671694,229687086064983595,6315418036210756943,1392701966076273061,16214464687721668507,11880401320775629475,1256804370810272424,5617848123928811959,16863701086277789370,17358801842127527520,4464398606211618829,16075528242911202117,16697836583246699044,17430642160296214113,11736677909918735882,16581713628585078378,1234720678485288373,11880232132060111023,3395544992156946463,1162161659168767474,16073824592889253914,2370615905301934964,7062086842202529386,2886233564706119966,788440688802521374,10237212471115166896,16090905039839564006,9286159765630697652,8074517303083824354,11666443230195382798,3450461959800459495,3312598561236348432,17588337612507967899,7275369420107816253,5617746056607556630,121896552194083643,16272896452154052081,9803798404925362871,16481509144510381025,7256626887068109665,7629572579333905,13448644039628338399,13142179126578995428,121679978039211188,16738525423653402651,4777099081614942387,9081872910917898306,2189597340185362655,12343789223592292232,9490455773917504488,16577332305405539870,426376650421853827,16169761779525481194,3474493806388904374,2164664083899450085,13033226371111757023,797539589262364144,2184774951111647358,16783594141962502633,8280425702103789163,886628591728617192,2039551277438337099,232017961857128680,16073643985981453158,16480952858022407076,8156760930]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w633,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w141,w14,w298],[w0,w1,w2,w745,w6,w14,w298],[w0,w1,w261,w2,w6,w14,w298],[w0,w1,w2,w6,w285,w14,w298],[w0,w1,w570,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w298,w746],[w319,w260,w0,w1,w2,w6,w298],[w260,w0,w1,w2,w6,w14,w298,w499],[w301,w260,w0,w1,w2,w6,w14,w298],[w260,w0,w1,w2,w6,w298,w303],[w0,w1,w2,w6,w354,w14,w298],[w0,w1,w2,w354,w14,w298],[w650,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 612 [10575823642596088576,17359530385754611726,13177644928322845773,3324474624261009635,821393357230105446,16645840157509849576,2233270285847888306,16653865400448541159,12803735603420106368,18314888557958914993,2189416304143147551,11587731608402034916,11737152842028165902,3140484437416807979,6192855694036562334,16334802764313939617,9286157037072293544,14186108411658162149,17500725278340414117,8377491212695059957,11614553024470769422,12046749565649609758,14186244781749240846,1157618508773658278,16892462750349378783,2581652351576044064,10449070903669505808,16073859777260583826,2171836861958237028,2198295439981019626,16869960706452685033,9855247275671432848,5616245052568896766,12415843698878900636,13568774691950104058,16896233740206572790,13674300026856115040,16095485799632382136,4466338750532677616,5616405781990060501,16074164769663160802,5623727174951444164,18180451912540844314,1004831241970589195,1284897113963225599,796594889576212526,15339011891147171854,13030284860422480051,6723296865751961776,16072796945758289931,4776994306917449156,3522010521164188452,5616184345508085939,18061825539417246700,16681578683418963021,3731778624054755359,16732795520648868664,5616895647194893822,16753636536025931740,9286192061753552911,13534688453624772840,16072921373855530978,17099596528304946644,9740865874812184456,16140142362423779150,3102502916065978496,8278987695277933822,16262501453871837672,11845140620881108481,1953154979820602856,17442157869873693104,6795353830901169741,612107177460]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w650,w0,w1,w2,w14,w298],[w0,w1,w2,w6,w14,w655,w298],[w0,w1,w2,w6,w655,w298],[w747,w0,w1,w2,w6,w298],[w0,w1,w659,w2,w321,w6,w14,w298],[w0,w1,w659,w2,w6,w14,w86,w298],[w319,w0,w1,w659,w2,w6,w14,w298],[w44,w0,w1,w659,w2,w6,w14,w298],[w301,w0,w1,w659,w2,w6,w14],[w0,w1,w2,w321,w6,w14,w298,w492],[w0,w1,w2,w6,w14,w86,w298,w492],[w319,w0,w1,w2,w6,w14,w298,w492],[w44,w0,w1,w2,w6,w14,w298,w492],[w664,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w665,w14,w298],[w0,w1,w2,w666,w6,w14,w298],[w0,w1,w2,w6,w14,w667,w298],[w748,w0,w1,w2,w321,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 551 [9101199676438327728,10008370142930068703,17161949459483385886,3341672779394974184,18438502004405174299,7846641841257897825,16142588295932404959,16336774346722443702,10368657875291467903,16262528413698353758,14261071390824129207,12258405725783834086,5616722645734095282,2219639433527407934,15295122517368086171,16897751127439290604,4921957154329389749,4630936544036405478,5616520915672059380,208426990272963647,2213534559806288100,8873767881491042043,2196364966558492598,15339110727196311775,1038003153329617789,8920862086271838843,4515736895945635039,4612890277853393984,64333859659894078,17602172817026875615,17067768337699991117,2222541748684287553,1010194698882469611,17199334858415883075,16069686309821575279,16532163681507557876,10529501738180995517,16190970686490159650,4620659412331860227,1228326784614681406,2171548333654511894,2491089064528060433,9113928994003216310,1360284882284204258,78550833243753342,814664853819039243,1946030144040132654,5619072723847097214,17431427883786887103,16645840157419302733,17285580499751469490,11711697142453050993,16739183955104194791,4259027559877672451,2161212760522862622,6770077820965250210,16167501429322150400,9086907664042754486,17502712589755088427,17447015224025952349,13887681639750504148,3035991452541724390,837916585898216254,802450738243333198,8718]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w748,w0,w1,w2,w6,w14,w86,w298],[w748,w319,w0,w1,w2,w6,w14,w298],[w748,w44,w0,w1,w2,w6,w14,w298],[w748,w301,w0,w1,w2,w6,w14],[w0,w1,w320,w2,w6,w14,w298],[w0,w320,w2,w6,w14,w298],[w0,w1,w2,w6,w555,w14,w298],[w0,w1,w556,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w557,w298],[w480,w0,w1,w2,w321,w6,w14,w298],[w480,w0,w1,w2,w6,w14,w86,w298],[w319,w480,w0,w1,w2,w6,w14,w298],[w44,w480,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w503,w14,w298],[w0,w1,w2,w6,w385,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 649 [5620071081393946847,4613338878465452991,6770106802328579659,5686553117431120976,1026889207391511732,2450562953903269817,14937863492150088230,17357716624082139963,5637286416860975197,2803407087862959867,8096896292755737358,12745821223082278980,828287448962166960,12701445203412560766,9572827498415015146,11451509595797774222,17431567776273383063,4774384047891609613,3310392545505300448,3310392395449819158,16172007213252141243,11592371958338084976,16147662919625604651,16104339011586949566,423087265580955909,13415971620965446075,16167356439001465265,7927997811625231839,16262527948545262055,216478305391484439,8110956762329116899,16721432271029200942,4268879184062529032,2404343093848551454,16072837132402094337,11628964538896038642,7928279573343530984,9086907663779999771,9445701183754621699,16081897421868576248,18340679019183170581,423072634818846467,7016033443761622621,17992695418888474709,1033493843931957517,16221430455501931571,16599729194701708784,17600086452342991376,11390132944934039901,2167689682788228672,1576040727055754363,135830226469610281,2196364934132072499,9249821578007580895,8134130018268677599,13615190344942905895,1575997090143753959,16212988461312995610,1013560127516460375,16093016903845418463,5900927260810957845,17792245277006028612,2588097448076132397,1576066712272380469,12402414562623485275,16915905003949679134,11540800738148625952,12744923955484286750,3526604252053893406,18387619922497631489,17993802318542562271,6818914164499639869,16861865686714097307,13381859282738158003,1054099297632385305]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w1,w2,w6,w14,w298,w584],[w0,w1,w2,w321,w6,w86,w298],[w0,w1,w2,w321,w386,w6,w14,w298],[w0,w1,w2,w321,w6,w14,w298,w499],[w301,w0,w1,w2,w321,w6,w14,w298],[w500,w0,w1,w2,w321,w6,w14,w298],[w415,w0,w1,w2,w6,w14,w86,w298],[w415,w0,w1,w2,w6,w14,w298],[w0,w1,w749,w2,w6,w14,w86,w298],[w277,w0,w1,w2,w6,w14,w86,w298],[w277,w0,w1,w2,w6,w14,w298],[w319,w0,w1,w2,w6,w86,w298],[w0,w1,w2,w386,w6,w14,w86,w298],[w301,w0,w1,w2,w6,w14,w86,w298],[w0,w1,w2,w6,w86,w298,w303],[w390,w0,w1,w2,w6,w86,w298],[w0,w1,w2,w6,w14,w547,w86,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 739 [11736976773876125919,17503531362050828558,11880401420965511773,1323480948106530473,3629330715975737258,18368497231697146601,1576157481971644685,17448462141397995180,4782249851580742973,12272975252829397476,2946398573138421215,17277656308488510334,2532675703729430529,17277538664391254030,2729073875701468705,2173767348185588663,3004202702992844255,12867450383109098322,13065473093679325669,805752229228356137,10235451465185746702,2464840228391482338,795764178772731103,3317789679551384354,6770514331602927163,16840052188579257266,1004934227925592242,4616522128666205833,7125027251656135857,15266992597430821134,2728915709267955225,1037490998094281916,6629651533826748673,10449197099074221854,16555320090495484307,2189049479751857138,1273742381687987804,1613230183309194463,4373333660500410851,18307608642855179363,3391525396600157953,16581766632950939201,16221423742252638480,3332682546460168437,7053782121819857199,2729012122651517982,6769193218471027822,2195523398392672754,5267311678024220929,17373778028261151472,3311649320604983654,17606369602684450267,1217676489890512189,17690524100490907124,17743705506455110237,6770289110699803485,7148865613482878499,17486932201094307598,17430950171254093373,8278990908148885581,1456315348336828286,279165195079633140,3881896901840662081,12818403587507621445,4947870789791927108,49790711330038886,3765279719834262340,6794592911254611019,2606756391845335263,16078466662279472686,17602096900736164755,1037031350697485133,3326649284757042655,4496947995923199455,11771839786906416618,17046370238829289386,6770109679398625327,4776416990159905986,16088116045080376543,5378111676865593940,4901125081055248430,4950776821583229979,7944603447552947264,4820700860632416742,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w1,w2,w6,w14,w298,w586],[w548,w0,w1,w2,w6,w14,w86,w298],[w548,w0,w1,w2,w6,w14,w298],[w319,w0,w1,w505,w2,w6,w14,w298],[w0,w1,w505,w2,w6,w14,w298],[w319,w0,w1,w2,w387,w6,w14,w298],[w0,w1,w2,w387,w6,w14,w298],[w319,w0,w1,w626,w2,w6,w14,w298],[w319,w0,w1,w2,w6,w14,w298,w588],[w0,w1,w2,w6,w14,w298,w588],[w589,w0,w1,w2,w6,w14,w298],[w319,w0,w1,w2,w6,w14,w750,w298],[w319,w44,w0,w1,w2,w6,w298],[w319,w0,w1,w2,w386,w6,w14,w298],[w319,w0,w1,w2,w6,w14,w298,w499],[w301,w319,w0,w1,w2,w6,w14,w298],[w319,w500,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 780 [495592650008957745,16225732453489401334,13117113512296517222,9094420751412309618,9656531370289454894,16646533442189521639,12975413207913553512,16073633230446296644,12917486752060665232,3333479691819843140,6769166833515622886,16799655799281477908,1036084109336701184,16358479954711733764,10655251258835086881,5297604547048240198,7359419792919956326,10439174811556942052,16767617396553703662,1074405322931789298,2803687078345728482,17190485168673164062,14106909480168874159,17532780540581383779,16573987966855361629,16108003853376432689,5617743027056983348,13308668771758028490,2613740949186239992,10020763430381849374,10043564494807098902,17922269202877773750,16351793971973805149,2200886294335137104,8910954495099177757,16073575662189710114,1085387280164659120,17430388606003777557,15267056898552057917,5616236736371822191,9340780616056460583,1709036970623475969,1707401576789073401,122079211519755743,13308390284517225264,10439113567327948392,12253884594837762799,5616637978303050214,2171548327893657304,16612428129086517899,7100819973453385250,16769511513911950219,2175449591512501805,9889325240531968738,5618436954165274889,11880324191417961220,3355232560926886765,10030464117916779999,3358917723790106507,3357354040321126042,6769163325617861862,16642029812273178340,1006887009746118144,10441083509182627354,12773580025762144046,4450927722281361189,16408277026654578206,1038429956049935906,13107643024773177570,5935171555087036136,2491882869290577467,16081305194084606993,17863287532509667413,7196513477387495949,9574404808027009581,2587232095944007242,16078429300319462050,8880576075551092037,18171508422000829054,16407432239671045691,12922480026753064435,6769440462746014179,6187764861495224133,9378286951035233717,6769440403100936738,13448327251903361637,1017857796346881251,16078663999660039755,8020346632930011700,6769442063805189707,12891748623715285906,16302567956319970787,158472464304]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w1,w263,w2,w6,w14,w298],[w0,w1,w2,w264,w6,w14,w298],[w0,w1,w2,w6,w14,w298,w591],[w44,w0,w1,w2,w386,w6,w14,w298],[w301,w44,w0,w1,w2,w6,w14,w298],[w44,w0,w1,w2,w6,w298,w303],[w0,w1,w2,w6,w447,w14,w298],[w0,w1,w2,w6,w14,w307,w298],[w0,w1,w2,w6,w307,w298],[w358,w0,w1,w2,w6,w298],[w0,w1,w2,w386,w6,w14,w499],[w359,w1,w2,w6,w14,w298,w499],[w359,w1,w2,w6,w14,w298],[w0,w435,w2,w6,w14,w298,w499],[w291,w0,w1,w2,w6,w14,w298,w499]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 606 [3358575299798474975,14573257030204244303,1158238604212696297,2193270710940409359,16213963144038080156,11615851196344114769,1165887701176606494,18027373115504336399,16590687098790537877,5829647446592184129,6820721319536242341,2692575239100207364,16072970306421187754,1054653882053944736,6769729418131534569,16829756064594584741,3355721262053910786,16618528841097187367,7160146043668777729,17378944620211478756,4467515317349893469,2232894114968953968,16191907268756751076,6769157332189580098,16191535774839999237,16192098771376025078,7127673591074270784,8794965292102583018,4464160429604734206,2511023069827375760,458788981617677791,2330013719731237602,16775355003991624354,3881856626961809503,2460757541111848740,18303388513428595168,6570189455743835904,14041993153056268123,4465463504097140835,3343401414698199200,9740835816458769887,3314737186294662654,16097557641266115039,6772543783309968485,3452676025457010262,13483205408111422976,13852493774399397659,1945809773717363483,16730439845640405424,6582905930481294835,9682166861670901643,8747643548740890600,1044111682386190478,17959775772779493089,13140926364479518473,1173554883572686327,4502867211671822352,16854261949059171305,16142974678631603698,8493509028008679286,819379579418799618,16069072434896421599,13033136486037782691,8585513584607682309,16111458745593320927,16834701139530219637,16834700797825900410,5616806211223544256,8493558497459310681,6769447961318997619,16704107579364796743,16154016099909991953,16704162617242085328,4463675887234280976,16302489584457753114,17449044882485632498,34653]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w291,w0,w1,w2,w6,w14,w298],[w291,w0,w2,w6,w14,w298,w499],[w291,w0,w2,w6,w14,w298],[w559,w0,w1,w2,w6,w14,w298,w499],[w559,w0,w1,w2,w6,w14,w298],[w301,w0,w1,w2,w6,w14,w499],[w0,w1,w2,w6,w410,w14,w298,w499],[w360,w0,w1,w2,w6,w14,w298,w499],[w360,w0,w1,w2,w6,w14,w298],[w301,w0,w1,w389,w2,w6,w14,w298],[w0,w1,w389,w2,w6,w14,w298],[w301,w0,w1,w2,w560,w6,w14,w298],[w0,w1,w2,w560,w6,w14,w298],[w301,w0,w1,w2,w6,w14,w304,w298],[w0,w1,w2,w6,w14,w304,w298],[w301,w0,w1,w2,w6,w751,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 783 [1834617683050978941,7035500036314109983,14530686017739727203,4823603416735929057,17420177406461414940,3310394003396893777,13878370283496021100,1248708695968380593,1302136231924503775,2317231609498459634,16078467727145991426,18337828771388858787,8135703144775415552,7723182159616597806,8592467762492601063,15518826976874722025,16098994819067408617,14372428330385145717,4061669095745543665,9646597302297855455,4962815868101113525,16099112260824522614,16077405493365487284,7340704065038284837,17778406720626620792,4702108230679964173,11592003578271694926,16077309116734640362,16653820027416419189,16088098521613676098,2240406532733135520,6203244586883510296,7930891628567289482,9288443948255117797,6187740547815628606,10990435925479669317,8079435332699723886,8300475928995198431,3350244775469375278,850749395124262111,14559559117927997246,8493636246532862000,17854342564906137460,8464404509367507277,6815703303548102990,13035863803754991115,16194774793685017568,17842481336571006449,8493638770388064093,6771012167313710973,16802379865739290472,10979196338823630323,64924366070481126,436448832739242214,11380870930917859551,8871640890808442235,8883981349112856057,10727355844446670327,3342207158042177131,16865407286069786551,16439302903229049118,4477684829248839152,9287110606264394905,13900656013843756516,2395344690447972064,9646499361093370009,5054809133134430283,2165121586282074122,17638715127153090372,12686275513182096205,17602466336641008142,3459241358305581149,16077361684431366446,6769441356100464544,9880419934293779432,17601168539258143582,16196899088837310989,17366162673942158832,16224602424761846109,16758712461589749330,6204359603355340274,21815843448850966,16190696014562582341,16193271090709940546,6813981302795273013,1582222799502618847,14041993194074543604,4465674816488104040,10686466075054262593,17502679090494496580,3344527314626300253,6936833042128776808,10839681904714082574,1022375255075275790,21089156681]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w301,w500,w0,w1,w2,w6,w14],[w0,w1,w453,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w561,w298],[w0,w1,w2,w6,w14,w752,w298],[w0,w1,w2,w6,w14,w562,w298],[w563,w0,w1,w2,w6,w14,w298],[w308,w0,w1,w2,w6,w14,w298,w303],[w308,w0,w1,w2,w6,w14,w298],[w444,w0,w1,w2,w6,w14,w298,w303],[w444,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w306,w6,w14,w298,w303],[w0,w1,w2,w306,w6,w14,w298],[w564,w0,w1,w2,w6,w14,w298,w303],[w564,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 613 [3331421679713345016,2587355661156769266,16107153813997634596,16004401037709313685,137182254915237601,1010751000428353534,16186183767451959527,6769438083146187442,12890994170922786921,6769726085721368545,16575496801077921913,18302699153226375794,2206834084653689371,10279150135140184288,2207240901271663328,65898232469972736,8159951365378879088,16753007882548576232,11051255271331573769,6820393832569777650,11651287341454984680,4465460773554413598,3102408295184263297,10515555373780624158,7359513095715217438,7197365950635450857,6785532638240178402,3467554653467574502,10799393480626069280,1061493729094921931,4570850904618432736,16113528598210465481,2325631954730981651,492264255332343648,6187870464990208542,12803746600479366703,1007935723895148081,16590752941844155963,9806144629593497074,1154297753309696486,17369926435172357599,9361116592038082893,16077428800370040782,9949541750781383408,6118155935797272414,13094183542112289126,10799463249465964069,16293574018573946476,16072826317688675938,187785655881819792,16331791616160914930,16078608499280430690,2331468630764562595,16098594448454161631,7055373515683031988,18187371850684080654,7062240770295686623,2406575158076126687,16293525794665402002,4477394597884310017,5617728321165365471,2514765757247792285,1041990337115079694,11952287810506040799,1043182436951789170,16213801206797050089,16078626091466012262,2193785278288898467,284076617334]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w1,w309,w2,w6,w14,w298],[w0,w1,w2,w565,w6,w14,w298],[w0,w1,w2,w6,w566,w14,w298],[w0,w1,w2,w391,w6,w14,w298],[w0,w1,w753,w2,w6,w14,w298],[w0,w1,w2,w6,w567,w14,w298],[w0,w1,w2,w388,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1080) (nx := stop_x_7) (decHints stop_P 342 [940423981035794655,3318579177701037839,939454705964208138,17439409307280078080,5666203373162089053,135337689483180288,2164636902579299589,4513136854198247338,1225455943122270176,17366181367016188443,16230401441236347485,11952293826018190056,12459300336707245847,16216053144050067486,17447484311412598534,17430947766072439101,16904927449128061517,5666136491989544513,8867009230693000962,16077894317333678846,2371758896103565989,12694420153417481714,2568423018384219640,11935910278390407051,4513143048642448890,11538759916418905567,2371464193887297294,16748325052583117290,16577195383236005382,13141713582673496576,3346225619839704576,6769727206628133659,16722496503900692682,16620304095481065647,1080453852775845489,2837021670695183328,18339260075573208622,2189416303874712074,452676]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 412 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w0,w1,w2,w9,w6,w14,w298],[w129,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w10,w14,w298],[w11,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w27,w298],[w250,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w298,w282],[w0,w1,w2,w6,w14,w282],[w287,w0,w1,w2,w6,w14,w298],[w287,w0,w1,w2,w6,w14],[w0,w1,w265,w2,w6,w14,w298],[w0,w1,w2,w6,w125,w14,w298],[w81,w0,w1,w2,w6,w14,w298],[w266,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 412) (nx := stop_x_8) (decHints stop_P 738 [15100537324089508063,16335629945685467834,7059407995579280288,15056676548431116063,16357319168784072072,12911554238315160242,16095453911728713954,3135061567640429312,17667340953732577358,12674256210690969345,14343820212111402944,7131466988474513383,9437063407969184555,13406982517252300587,17848037714627891698,18099820267782207393,18167371577886973766,15275418158693687234,14343820082710183487,12639070051768644279,8571107994436971249,16869906203238403627,12655592000112796127,12817045656534376324,16501434808583259125,1084941457810767951,13380721756490950599,2157993544100027890,3164656091559747531,16080960217222722015,2158281810702627265,2159407711663796044,12658204235024281484,13725858951479554747,8010719505957765610,3110838328932393658,4403942993844462550,13792939191983648555,17734041537986624096,4592860123414984370,12877546150141314290,17635929075647686306,8074382814820118045,16883464973621963358,16887356116993895040,16645549967544294899,17489139585566359599,13808803787234315805,14852294017137970854,18366206009533390762,17431899174657326621,2158053111728358413,8971988244933697343,12391825837998274766,526642674597943032,16071102762992465963,990734725146999793,207043549409051359,2275446868580425474,11438867088433758108,13806351451695325119,4674523640544299668,16699888656631790828,3238851534573596914,13078219430921752363,17856610850545814770,8644236590144147340,13920058081751136335,16752414653368105679,17359389943317170168,62855216988946989,8974299628753137640,16131480207417997406,16763801679541694754,17921215898278449648,5727468769260923100,9953763916669421510,16032830050006961231,17488013681514999420,14928277121062087623,12916078480929581055,18314736701505664226,9948046196617486093,4541304353352331134,9214019650909135861,5516325019413851647,16100684720404966187,13992450034086312625,18389005458032012663,3155601332071498797,9417818039484211679,1797604239044283519,9530425509028688479,16102131044572283615,8681043284496086850,11857823402594812639,3312581526494852599,5971607041606547477,9760758303371000052,62802473693556216,17431400121083540203,3312994059624097069,3099882475639662789,16514125762691795198,13109872268655537655,2751120354352624306,6980325376705375213,17609883385803509388,7124581319511594541,16115618865720821928,12695629343050955618,14636121228318929634,16275775574377345503,10196011790185001657,3312492051744892408,16138136831738116310,3976100621227257970,16097885947232023263,3313399767407392626,2215]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w1,w236,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w46,w298],[w60,w0,w1,w2,w6,w14,w298],[w260,w0,w1,w2,w6,w14,w298],[w0,w1,w659,w2,w6,w14,w298],[w0,w1,w2,w6,w14,w298,w492],[w748,w0,w1,w2,w6,w14,w298],[w480,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w321,w6,w14,w298],[w0,w1,w2,w6,w14,w86,w298],[w319,w0,w1,w2,w6,w14,w298],[w44,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w386,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 412) (nx := stop_x_8) (decHints stop_P 675 [17365847937194393823,3310676500103018285,16725984954683678679,1005965310049660584,17488074586184154832,13168427294817774365,16138418310168273586,5729340137128767618,12145472482224299918,16097701227382631048,17746484855549436546,7506926096342382133,17739266077935283704,17969187590601833160,1004839748925114413,16338640395626557152,6813102769783429360,11578722413339082975,17222010572206678496,16116741558486634149,16072961772311457024,17874403822286054034,13334927783969615885,9289495541605670386,3312675668740275823,2200713112722995284,7578993640395370986,18302925688995904136,3312559012674677514,13343596779684113305,3159607176396217899,3310163219136248350,9413331404942663673,16217707649031135006,54569904802496687,16717490391070216111,5345192421307942609,10326334616799932831,7965329933927530374,3310727228230340831,17357640023028935562,16337831152115755565,3099318911505590432,18276416297270513406,9484332942527293997,12889054206061764446,4505789587845230065,16072930023913196639,16361822699775755698,126627494813892655,17793736291989705183,17848573924648806400,16433880637405061077,14609694424242503855,13667486073686777770,9199744265385795500,16926762856579099888,3311341627728670192,6893592857044770660,16089723194438520488,11894252538921090210,12889205439538061118,3311447504907611821,6632393094055717404,13970015807539103519,14253296746377246371,3310922940654759781,2512828808965348412,8593676712701799922,14042125139339932383,3311767366286046852,18276415540327276396,14042059652766268205,8773820733829623463,6482553169058532854,16098341365820960250,17901741310816943554,16072553165620138253,3312507218377531858,5561375509122834221,7354623915936059048,15194976723647933944,215698952606789111,14631979693432311612,14696312549487156723,16092472043201874127,3314458970985199682,11972870146691882791,16874414558214224735,15195048123185147231,14121951030070665129,8002515999723055722,9289262405381721760,1055706254087872426,14704142845060648440,13185033032125145337,11887754586007126250,2208016021424698175,3314546930133148383,17832559752537893531,9299353694056916873,613255470654164222,16275730048058591775,17329824977845612558,9719576866819969293,16133566121464691230,16347934292253210818,28296]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w1,w2,w6,w14,w298,w499],[w301,w0,w1,w2,w6,w14,w298],[w500,w0,w1,w2,w6,w14,w298],[w0,w1,w2,w6,w501,w14,w298],[w0,w1,w2,w6,w14,w298,w303],[w390,w0,w1,w2,w6,w14,w298],[w502,w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 412) (nx := stop_x_8) (decHints stop_P 425 [16113367026934354143,2035900116884126434,14145556273998295496,9876444530780020209,17833337729019135263,18294430712959514561,11830383993530871341,9764612710638528759,17500855561879457423,17904693084854103536,17913417727076765229,3313098751810879277,3961215899728535375,8011324022906753247,14553523761195228063,16116463908534481631,16104078393224329970,1007136017556810994,17350131656098643601,17086077306350275730,10521217492296261388,8277479291021207544,3312547256955514359,11494206081420097641,17980773224473701876,17431351170876438582,16784684848943902989,16072935925205598896,16938283452079181810,269942952865693743,18079700911007991999,17500757837628251181,3314842754174889613,9224462237139144223,17334329590956681771,9361444447502995517,15063963409697532478,14785296199797181694,9942814975178087166,16081057667817065295,13328549529698038531,6873593612348460904,17772897237123070057,8087893844029318745,17857581134991290015,16765365025654149181,16072963267795828386,13852492917396908803,17359916678106480874,1215920282253582397,4543429251663146991,2880475179420152029,9976281884210876297,16116727755540278778,9361310759567403970,278957657189048094,16717711431032311439,1048512840493776368,1026589818938728671,12459269909733837743,2322500198]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 34 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w6,w14,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (decHints stop_P 44 [15549477883886960863,8962717166839519182,4681434703293040415,3401060010355055887,141070644657750516,17739539230338643471,2279095254839209842,43481365465]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15407049483148641535
def wit : Circuit := ⟨[⟨.and, [1,2]⟩, ⟨.or, [1,5]⟩, ⟨.and, [0,7]⟩, ⟨.not, [8]⟩, ⟨.or, [9,6]⟩, ⟨.or, [2,3]⟩, ⟨.and, [10,11]⟩, ⟨.and, [11,7]⟩, ⟨.or, [13,4]⟩, ⟨.and, [12,14]⟩, ⟨.or, [3,14]⟩, ⟨.not, [16]⟩, ⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 10) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127476__k13

theorem PEqualNP.Outside.V_meta_127476__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15407049483148641535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15407049483148641535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127476__k13.upper, PEqualNP.Outside.V_meta_127476__k13.lower⟩
