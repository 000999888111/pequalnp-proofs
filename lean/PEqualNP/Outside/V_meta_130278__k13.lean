import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130278__k13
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
def w1 : Nat := 17361641481138401520
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18442521884633399280
def w6 : Nat := 4919131752989213764
def w7 : Nat := 71776119077928960
def w8 : Nat := 17216961135462248174
def w9 : Nat := 723401728380766730
def w10 : Nat := 1080880403494997760
def w11 : Nat := 18229723555195321596
def w12 : Nat := 9838263505978427528
def w13 : Nat := 67555025218437360
def w14 : Nat := 17361376567555522560
def w15 : Nat := 17294086455919964160
def w16 : Nat := 14973571339666640844
def w17 : Nat := 17365598692207165440
def w18 : Nat := 47851476196393130
def w19 : Nat := 17365863605790044400
def w20 : Nat := 70369817935872250
def w21 : Nat := 18085043209519168250
def w22 : Nat := 216176080698999552
def w23 : Nat := 4222124651642880
def w24 : Nat := 71776849222369450
def w25 : Nat := 2814792717434890
def w26 : Nat := 187647121205930
def w27 : Nat := 18378908608601456640
def w28 : Nat := 1084258154755919628
def w29 : Nat := 14902075604643794638
def w30 : Nat := 17298044697780879360
def w31 : Nat := 1085086035472220160
def w32 : Nat := 14757245141270676548
def w33 : Nat := 17364456273855836410
def w34 : Nat := 18379188984066604800
def w35 : Nat := 13889313184910721216
def w36 : Nat := 1152640029898506240
def w37 : Nat := 9982943851654580874
def w38 : Nat := 17577817561837401072
def w39 : Nat := 18446742978492890880
def w40 : Nat := 12297641735351828480
def w41 : Nat := 18422818335611355050
def w42 : Nat := 4222167601315850
def w43 : Nat := 868082074056920076
def w44 : Nat := 1012762419733073422
def w45 : Nat := 17651002172490708212
def w46 : Nat := 17294087486712115440
def w47 : Nat := 18445899635894321148
def w48 : Nat := 18377781652132396810
def w49 : Nat := 18446650250148948650
def w50 : Nat := 18432388630850633676
def w51 : Nat := 11574427654092267680
def w52 : Nat := 144680345676153346
def w53 : Nat := 1148435428713435120
def w54 : Nat := 18374967589559402410
def w55 : Nat := 12153149036796881064
def w56 : Nat := 14178673876263027908
def w57 : Nat := 3674993371882992384
def w58 : Nat := 18446744009285042160
def w59 : Nat := 18446727516610621680
def w60 : Nat := 17506321826814554866
def w61 : Nat := 5642533481369980494
def w62 : Nat := 71777149870080240
def w63 : Nat := 17361652519204354810
def w64 : Nat := 67555068168110330
def w65 : Nat := 10054439586677427080
def w66 : Nat := 10342674360942759816
def w67 : Nat := 4919281870686178508
def w68 : Nat := 18445336677350834170
def w69 : Nat := 12321754755499010730
def w70 : Nat := 72041032660807920
def w71 : Nat := 18445336634401161200
def w72 : Nat := 18422817605466914560
def w73 : Nat := 17365863648739717370
def w74 : Nat := 9404222468949967490
def w75 : Nat := 9982380893111093896
def w76 : Nat := 6076574518398440532
def w77 : Nat := 11577242446809702570
def w78 : Nat := 17213020485787381486
def w79 : Nat := 264913582878960
def w80 : Nat := 18374403900871474942
def w81 : Nat := 11719107999768421026
def w82 : Nat := 1083695196212432650
def w83 : Nat := 4340410370284600380
def w84 : Nat := 17294098181180684970
def w85 : Nat := 67553994426286080
def w86 : Nat := 18442521927583072250
def w87 : Nat := 13892690936171643084
def w88 : Nat := 68680942305411316
def w89 : Nat := 14755143424793693380
def w90 : Nat := 18394107449893519172
def w91 : Nat := 275951648832250
def w92 : Nat := 6148820867675914240
def w93 : Nat := 14754017559246326988
def w94 : Nat := 18443647801720373236
def w95 : Nat := 12587190073825341102
def w96 : Nat := 12249977906276641280
def w97 : Nat := 17296901248637399050
def w98 : Nat := 14757432788391882478
def w99 : Nat := 18374686483949813760
def w100 : Nat := 3038287259199220266
def w101 : Nat := 3688504376926679856
def w102 : Nat := 9847833801217706154
def w103 : Nat := 5711777382218878788
def w104 : Nat := 18446463676769566970
def w105 : Nat := 4957412349830775876
def w106 : Nat := 49258851080274090
def w107 : Nat := 18374967890207113200
def w108 : Nat := 14719114078010526788
def w109 : Nat := 11574438692158220970
def w110 : Nat := 15914838024376868060
def w111 : Nat := 18376093858833694720
def w112 : Nat := 13527405908887011328
def w113 : Nat := 12249978636421081770
def w114 : Nat := 18085032171453214960
def w115 : Nat := 795460421947099914
def w116 : Nat := 4556586450983599932
def w117 : Nat := 5787213827046133840
def w118 : Nat := 12658122850304700330
def w119 : Nat := 18082228416801733360
def w120 : Nat := 1072119417533427438
def w121 : Nat := 67554681621053600
def w122 : Nat := 12295014632705272490
def w123 : Nat := 18446463333172183210
def w124 : Nat := 1085097073538173450
def w125 : Nat := 14916149568230969088
def w126 : Nat := 792645629229665024
def w127 : Nat := 6124988953138320640
def w128 : Nat := 17361657973812822000
def w129 : Nat := 18377781609182723840
def w130 : Nat := 71776162027601930
def w131 : Nat := 18446537661876225092
def w132 : Nat := 67741985144875770
def w133 : Nat := 45223643405396650
def w134 : Nat := 17294086799517347920
def w135 : Nat := 18442240478376099840
def w136 : Nat := 18442505391958978800
def w137 : Nat := 17361464872083148880
def w138 : Nat := 2459565876494606882
def w139 : Nat := 12655308057587265440
def w140 : Nat := 12659248767391674286
def w141 : Nat := 18158790778715962368
def w142 : Nat := 17072280789786094828
def w143 : Nat := 14699973487531969536
def w144 : Nat := 579284341248100362
def w145 : Nat := 918959500742937804
def w146 : Nat := 17298309611363758320
def w147 : Nat := 14757958217511128270
def w148 : Nat := 17298308580571607040
def w149 : Nat := 18446479095702163200
def w150 : Nat := 12297829339523361440
def w151 : Nat := 4922227977733751876
def w152 : Nat := 70368744194048000
def w153 : Nat := 17364191317323284480
def w154 : Nat := 281449206972410
def w155 : Nat := 18446462645977415690
def w156 : Nat := 225176545447116
def w157 : Nat := 1085102528146640640
def w158 : Nat := 18442520853841248000
def w159 : Nat := 18446463633819894000
def w160 : Nat := 18084767257870336000
def w161 : Nat := 3472328296227680304
def w162 : Nat := 6866968313454157644
def w163 : Nat := 11574990612635754658
def w164 : Nat := 3396328892856938274
def w165 : Nat := 14901512646100307660
def w166 : Nat := 18216212550151634124
def w167 : Nat := 578721382704613384
def w168 : Nat := 10126498280243760264
def w169 : Nat := 14105489265609720768
def w170 : Nat := 768438411859724970
def w171 : Nat := 57421771435671756
def w172 : Nat := 765799583952448170
def w173 : Nat := 1151250221430870010
def w174 : Nat := 18427602680072109824
def w175 : Nat := 1152657553365078000
def w176 : Nat := 17364456230906163440
def w177 : Nat := 1073741824250
def w178 : Nat := 17650732843681447936
def w179 : Nat := 18446473641093696010
def w180 : Nat := 730144440490
def w181 : Nat := 792363097690933770
def w182 : Nat := 17294102948594384640
def w183 : Nat := 18082228459751406330
def w184 : Nat := 47850746051952640
def w185 : Nat := 12369325117495880616
def w186 : Nat := 13744632839234567870
def w187 : Nat := 13513256877861419912
def w188 : Nat := 940140767623253260
def w189 : Nat := 4991190446555546948
def w190 : Nat := 17207390840222969548
def w191 : Nat := 6269106340270987008
def w192 : Nat := 17940362863843014904
def w193 : Nat := 16204214169021509358
def w194 : Nat := 1082006320581971716
def w195 : Nat := 1085086078421893130
def w196 : Nat := 17294087529661788410
def w197 : Nat := 1152651755159227050
def w198 : Nat := 17298308623521280010
def w199 : Nat := 17298308967118663770
def w200 : Nat := 18443929259517280240
def w201 : Nat := 1152641060690657520
def w202 : Nat := 70369774986199280
def w203 : Nat := 18062513142518968320
def w204 : Nat := 12320160764286075120
def w205 : Nat := 11577065794804776960
def w206 : Nat := 1152656522572926720
def w207 : Nat := 17339139675023015850
def w208 : Nat := 14766965554206919918
def w209 : Nat := 68961369310167040
def w210 : Nat := 6147694899049332720
def w211 : Nat := 71963766199134890
def w212 : Nat := 18379189027016277770
def w213 : Nat := 17365775344212091050
def w214 : Nat := 18442334280461866320
def w215 : Nat := 17294087143114731680
def w216 : Nat := 13889326430589865164
def w217 : Nat := 72056494543077120
def w218 : Nat := 12731870419501494448
def w219 : Nat := 12297818344407081120
def w220 : Nat := 17723071912712929280
def w221 : Nat := 5787390436101386480
def w222 : Nat := 3617008641903833650
def w223 : Nat := 3324270199290605090
def w224 : Nat := 17866052336102733808
def w225 : Nat := 8606510212828919664
def w226 : Nat := 1083132237668945672
def w227 : Nat := 8391460049216894068
def w228 : Nat := 3458817291183992832
def w229 : Nat := 864704322795998208
def w230 : Nat := 9259542123273814144
def w231 : Nat := 14323354221939181254
def w232 : Nat := 12649678472152395660
def w233 : Nat := 6144129543616877892
def w234 : Nat := 12295014589755599520
def w235 : Nat := 5495601301519879236
def w236 : Nat := 2893606913523066920
def w237 : Nat := 15336116641672254676
def w238 : Nat := 14033993530586874562
def w239 : Nat := 18391855615719571260
def w240 : Nat := 14051445245434970880
def w241 : Nat := 11718545041224934048
def w242 : Nat := 16126510436727971788
def w243 : Nat := 18420003542893920160
def w244 : Nat := 504410854964332288
def w245 : Nat := 6655295901103053916
def w246 : Nat := 3036035425025272354
def w247 : Nat := 13524516048731159472
def w248 : Nat := 18373840942327987964
def w249 : Nat := 6123863036051346684
def w250 : Nat := 15402545749803718080
def w251 : Nat := 18422255377067868072
def w252 : Nat := 12322036599842974464
def w253 : Nat := 722838769837279752
def w254 : Nat := 361419384918639876
def w255 : Nat := 17289019829028581358
def w256 : Nat := 6845575888801652480
def w257 : Nat := 17721934948970067440
def w258 : Nat := 15982393049595305420
def w259 : Nat := 17072843748329581806
def w260 : Nat := 17654379923751630080
def w261 : Nat := 17316604797659443280
def w262 : Nat := 12604149216054013678
def w263 : Nat := 1085366410937368320
def w264 : Nat := 17362800478063496970
def w265 : Nat := 17152783861504732682
def w266 : Nat := 17216698429492559872
def w267 : Nat := 66992066674950382
def w268 : Nat := 18063844281733327530
def w269 : Nat := 18217004198523817164
def w270 : Nat := 1152644720002794564
def w271 : Nat := 18445618109377937392
def w272 : Nat := 17216773488341042244
def w273 : Nat := 4919319400110419694
def w274 : Nat := 1152641103640330490
def w275 : Nat := 17365598735156838410
def w276 : Nat := 17341938275713741050
def w277 : Nat := 1151250178481197040
def w278 : Nat := 1152640760042946730
def w279 : Nat := 5533873102268417092
def w280 : Nat := 17215835235555143406
def w281 : Nat := 18154287110368066544
def w282 : Nat := 13474975696904305408
def w283 : Nat := 71776411135705156
def w284 : Nat := 18157371240484696304
def w285 : Nat := 17361658016762494970
def w286 : Nat := 70644695842880250
def w287 : Nat := 18084768331612160250
def w288 : Nat := 17361641524088074490
def w289 : Nat := 45036726428631210
def w290 : Nat := 17364192047467724970
def w291 : Nat := 17721945944086347760
def w292 : Nat := 17216923606038006988
def w293 : Nat := 6149008514797120170
def w294 : Nat := 17361564214676728490
def w295 : Nat := 4222854796083370
def w296 : Nat := 67554724570726570
def w297 : Nat := 264956532551930
def w298 : Nat := 18442510889517118960
def w299 : Nat := 1080880446444670730
def w300 : Nat := 67554338023669840
def w301 : Nat := 42949672970
def w302 : Nat := 12682042725772536490
def w303 : Nat := 11529402695874030250
def w304 : Nat := 3377751260921868
def w305 : Nat := 18445055228143861760
def w306 : Nat := 14699974363705298124
def w307 : Nat := 14180784388833035332
def w308 : Nat := 12659524727630441130
def w309 : Nat := 17364467268972116730
def w310 : Nat := 17365880098464464880
def w311 : Nat := 18085032214402887930
def w312 : Nat := 18422818679208738810
def w313 : Nat := 17361377598347673840
def w314 : Nat := 48038393173158570
def w315 : Nat := 17361553176610775200
def w316 : Nat := 17723336826295808240
def w317 : Nat := 18086362279875422890
def w318 : Nat := 23925373025976320
def w319 : Nat := 9114861777597660798
def w320 : Nat := 1011636502646099466
def w321 : Nat := 9186357512620507004
def w322 : Nat := 9475718203972813696
def w323 : Nat := 10272304543006887566
def w324 : Nat := 10343800278029733772
def w325 : Nat := 5714029216392826700
def w326 : Nat := 3109782994222066472
def w327 : Nat := 794897463403612936
def w328 : Nat := 11790603734791267232
def w329 : Nat := 8607636129915893620
def w330 : Nat := 13297080797162420360
def w331 : Nat := 5135307833688213316
def w332 : Nat := 16493559407081481444
def w333 : Nat := 4550956865548730152
def w334 : Nat := 15546663136936384448
def w335 : Nat := 11068327923497474458
def w336 : Nat := 6438556861860567386
def w337 : Nat := 1084821113299406606
def w338 : Nat := 16107369846249414536
def w339 : Nat := 12943542831852598176
def w340 : Nat := 9261793957447762056
def w341 : Nat := 6799976246779207262
def w342 : Nat := 6871471981802053468
def w343 : Nat := 14468034567615334600
def w344 : Nat := 18383974196110753568
def w345 : Nat := 18388477864458649392
def w346 : Nat := 12288259087233755784
def w347 : Nat := 14754017507706719424
def w348 : Nat := 14971319505492692932
def w349 : Nat := 17505758868271067888
def w350 : Nat := 18384537154654240546
def w351 : Nat := 11934721121923933600
def w352 : Nat := 4485090715960753726
def w353 : Nat := 18398611118241414996
def w354 : Nat := 4551519824092217130
def w355 : Nat := 18206079296368868520
def w356 : Nat := 216739039242486530
def w357 : Nat := 6221254864074593878
def w358 : Nat := 6292750599097440084
def w359 : Nat := 6288246930749544260
def w360 : Nat := 1081443362038484738
def w361 : Nat := 17508573660988502778
def w362 : Nat := 17940925822386501882
def w363 : Nat := 5859272520612467024
def w364 : Nat := 17723060866057041396
def w365 : Nat := 18441395967546425324
def w366 : Nat := 8574984534393648896
def w367 : Nat := 17050888365133589664
def w368 : Nat := 1075813776603614958
def w369 : Nat := 14482108531202509050
def w370 : Nat := 16208139425533583598
def w371 : Nat := 17798497310884296448
def w372 : Nat := 4251462920413657856
def w373 : Nat := 14180925710436975820
def w374 : Nat := 17510262536618963712
def w375 : Nat := 4195730024608447034
def w376 : Nat := 14846905667382070794
def w377 : Nat := 146932179850101258
def w378 : Nat := 18226345803934399728
def w379 : Nat := 13522827173100698538
def w380 : Nat := 18017488184300730890
def w381 : Nat := 18436892299198529500
def w382 : Nat := 17582321230185296896
def w383 : Nat := 61925439783567580
def w384 : Nat := 17279449533789302732
def w385 : Nat := 15875430926332779600
def w386 : Nat := 1012199461189586444
def w387 : Nat := 16915778314696714944
def w388 : Nat := 12541590431802895884
def w389 : Nat := 18301782248761654780
def w390 : Nat := 12176793295623334140
def w391 : Nat := 6704836252929907980
def w392 : Nat := 70932776479359228
def w393 : Nat := 9944099712153979392
def w394 : Nat := 18413810998915563402
def w395 : Nat := 38844139500601482
def w396 : Nat := 6701458501668986112
def w397 : Nat := 14911082941339586286
def w398 : Nat := 12144141700101089416
def w399 : Nat := 720586935663331840
def w400 : Nat := 10127624197330734220
def w401 : Nat := 12610271374108307200
def w402 : Nat := 4539697694678990592
def w403 : Nat := 3684563667122271010
def w404 : Nat := 17604364531361858628
def w405 : Nat := 306319833580979268
def w406 : Nat := 14144755591805682756
def w407 : Nat := 6072334732841272388
def w408 : Nat := 18393843292224884484
def w409 : Nat := 1149561345800409076
def w410 : Nat := 18378063084159500032
def w411 : Nat := 16496197547793990724
def w412 : Nat := 4964355396394610414
def w413 : Nat := 66991044472733696
def w414 : Nat := 16204198715729174752
def w415 : Nat := 16207013508446609642
def w416 : Nat := 64177273957515492
def w417 : Nat := 1148429587557911200
def w418 : Nat := 17298220662591037450
def w419 : Nat := 1148435085116051360
def w420 : Nat := 1148424476546827770
def w421 : Nat := 1148435471663108090
def w422 : Nat := 17294086498869637130
def w423 : Nat := 1148611393523593210
def w424 : Nat := 1149842803597316080
def w425 : Nat := 17294104022336208890
def w426 : Nat := 1152640072848179210
def w427 : Nat := 1152640081438113804
def w428 : Nat := 18446462654567350284
def w429 : Nat := 1148646586485624828
def w430 : Nat := 18393826782370594816
def w431 : Nat := 68679894333390848
def w432 : Nat := 17364472792300060672
def w433 : Nat := 18443631291866083568
def w434 : Nat := 68949223142651124
def w435 : Nat := 17651001124518687744
def w436 : Nat := 17650733891653468404
def w437 : Nat := 17312117639165837124
def w438 : Nat := 18424507211241815984
def w439 : Nat := 22236523165319168
def w440 : Nat := 17654093982008865008
def w441 : Nat := 13546751815982234368
def w442 : Nat := 4971763914334224624
def w443 : Nat := 12754106942666813616
def w444 : Nat := 4222141831512068
def w445 : Nat := 17365669353009135684
def w446 : Nat := 1085090450698601476
def w447 : Nat := 17365863622969913588
def w448 : Nat := 70651249962975472
def w449 : Nat := 18139355811178868736
def w450 : Nat := 13545421338192838896
def w451 : Nat := 4918005853082108996
def w452 : Nat := 17653904127274468420
def w453 : Nat := 12734772374285254656
def w454 : Nat := 18394108205807763444
def w455 : Nat := 17364737705882939632
def w456 : Nat := 17312101885225791728
def w457 : Nat := 18086450541453376240
def w458 : Nat := 18374967933156786170
def w459 : Nat := 45317101893779370
def w460 : Nat := 67835443633258490
def w461 : Nat := 17339123182348595370
def w462 : Nat := 72052070726761210
def w463 : Nat := 18374697522015767050
def w464 : Nat := 18374966902364634890
def w465 : Nat := 18086185670820170250
def w466 : Nat := 1130122761900851370
def w467 : Nat := 18397485888349208560
def w468 : Nat := 4409771772848810
def w469 : Nat := 18442428125497305770
def w470 : Nat := 18379095568527895050
def w471 : Nat := 176652004925610
def w472 : Nat := 17365874643855997690
def w473 : Nat := 17365599422351605930
def w474 : Nat := 18442516430024932090
def w475 : Nat := 18442521197438631760
def w476 : Nat := 18374779942438196480
def w477 : Nat := 17294087186064404650
def w478 : Nat := 17365786339328371370
def w479 : Nat := 13835283235048836300
def w480 : Nat := 14757170082422194176
def w481 : Nat := 14758239683897969868
def w482 : Nat := 4921383552803423300
def w483 : Nat := 4955310667713531084
def w484 : Nat := 14766439987648720622
def w485 : Nat := 14721216344243323972
def w486 : Nat := 5497844305241064516
def w487 : Nat := 12320347681262840560
def w488 : Nat := 12317532974444751610
def w489 : Nat := 12321843060026637050
def w490 : Nat := 14699762432838994956
def w491 : Nat := 11936134037315627690
def w492 : Nat := 11578660816809863850
def w493 : Nat := 12317532630847367850
def w494 : Nat := 18420003585843593130
def w495 : Nat := 71777192819753210
def w496 : Nat := 14180925676077237444
def w497 : Nat := 4971692514797879296
def w498 : Nat := 4971767573646361668
def w499 : Nat := 52635820657147904
def w500 : Nat := 5497853135693827148
def w501 : Nat := 26740122793738240
def w502 : Nat := 71776806272696480
def w503 : Nat := 12321754025354570240
def w504 : Nat := 11601167776886005920
def w505 : Nat := 18422537230001766400
def w506 : Nat := 17362783942439403520
def w507 : Nat := 18445320141726740720
def w508 : Nat := 18085042135777344000
def w509 : Nat := 18014674465325120250
def w510 : Nat := 18398611856975790080
def w511 : Nat := 18397485201154441040
def w512 : Nat := 49258120935833600
def w513 : Nat := 71776462675312720
def w514 : Nat := 18086439546337095920
def w515 : Nat := 12321744061030441200
def w516 : Nat := 5836471947981967440
def w517 : Nat := 22519028934246640
def w518 : Nat := 2814749767761920
def w519 : Nat := 18374874131071019690
def w520 : Nat := 18398892232440938240
def w521 : Nat := 68962400102318320
def w522 : Nat := 18443647853259980800
def w523 : Nat := 12299236757356915370
def w524 : Nat := 5788532897402388480
def w525 : Nat := 12297828652328593920
def w526 : Nat := 18085043166569495280
def w527 : Nat := 12321755099096394490
def w528 : Nat := 14719114662126079180
def w529 : Nat := 17316605484854210800
def w530 : Nat := 18086450584403049210
def w531 : Nat := 4957412933946328268
def w532 : Nat := 18446639212082995360
def w533 : Nat := 6196671613727866880
def w534 : Nat := 18446550907555369040
def w535 : Nat := 12321567108377804800
def w536 : Nat := 18446726485818470400
def w537 : Nat := 281406257299440
def w538 : Nat := 17361640450346250240
def w539 : Nat := 12297642465496268970
def w540 : Nat := 18446744069414584320

def s0_T : Nat := 434041037028460038
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w21,w11],[w9,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w1,w11],[w9,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12306]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,1,3]]
def s1_d_1 : List (List Nat) := [[w2,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w8,w1],[w9,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10995706271387654296
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [1,2,4,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,2,1]]
def s2_d_1 : List (List Nat) := [[w222,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w2,w21],[w161,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9404222468949967490
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,128]
def s3_QM : List Nat := [1,4,8,16,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,2,1]]
def s3_d_1 : List (List Nat) := [[w9,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w12,w0,w1],[w9,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9114861777597660798
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1],[0,1],[0,1,0],[0],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,4,8,1,5,3,2,11,6,7,14,17]]
def s4_d_2 : List (List Nat) := [[w12,w8,w1],[w0,w2,w60],[w37,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 3 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w12,w0,w2,w1],[w0,w2,w8,w1],[w9,w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 3) (nx := s4_x_2) (decHints s4_P 4 [8448]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 12 [205163978892336]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2]]
def s5_d_1 : List (List Nat) := [[w12,w51],[w9,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w12,w0,w1],[w9,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [4896]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 9332163775383634306
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (18374966859414961920,5,[0,1,2],true) := mkSlice (w := 8) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(1085102592571150095,4,[0,3,1],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,4,[3,1,2],true),(18374966859414961920,5,[0,1,2],true)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(2,0,2)]),(2,[(1,0,2)]),(1,[]),(3,[(2,0,2)]),(0,[(0,0,2)]),(1,[(2,1,2)]),(2,[(2,1,2)]),(0,[]),(1,[(1,1,2)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(4,[]),(2,[]),(3,[]),(0,[(2,0,2)]),(3,[(1,0,2)]),(3,[(2,0,1)]),(3,[(1,0,1)]),(4,[(3,0,2)]),(4,[(2,0,2)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(4,[(1,1,2)]),(4,[(0,1,2)]),(4,[(1,0,2)]),(4,[(2,1,2)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(1,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[1,7,8,15],[0,2,3,4,5,6,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,128,256,32768]
def s7_QM : List Nat := [1,4,8,16,32,64,512,1024,2048,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 33 33 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,15,14,16,8,4,7,12,13,17,9,22,34,35,0,25],[6,1,11,32,20,33,29,5,39,2,19,45,18,40,28,46],[134,56,67,104,31,36,59,146,49,37,42,43,61,23,24,38],[41,44,57,58,62,66,68,69,74,84,94,124,50,47,53,54],[55,60,150,65,72,81,92,101,107,284,282,51,48,64,70,174],[76,78,80,87,91,93,97,100,105,106,108,109,110,112,120,122],[129,172,139,151,153,63,158,75,177,77,52,186,88,82,99,102],[73,114,116,117,118,121,128,132,356,152,161,165,168,171,196,197],[254,137,136,141,142,157,71,79,183,83,90,86,95,96,98,103],[111,113,115,125,227,230,131,133,379,130,145,155,160,162,163,164],[166,169,170,173,178,195,203,218,220,237,239,246,27,280,281,30],[144,289,138,143,148,149,179,187,190,191,10,123,126,228,231,232],[233,292,89,285,21,140,159,167,176,182,189,192,194,200,205,208],[209,210,216,224,226,234,247,251,252,26,273,275,426,184,119,199],[127,299,295,349,321,363,378,135,395,388,154,181,185,188,444,198],[201,202,204,207,211,212,213,217,221,222,223,235,236,242,243,245],[248,250,253,255,256,257,259,260,262,515,265]]
def s7_d_1 : List (List Nat) := [[w61,w16],[w9,w65],[w223,w139],[w319,w47],[w320,w66],[w321,w80],[w22,w74],[w52,w322],[w28,w323],[w44,w324],[w325,w29],[w115,w75],[w326,w0],[w100,w185],[w116,w186],[w327,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 16 = s7_d_1.length := rfl
def s7_d_2_0 : List (List Nat) := [[w28,w0,w29],[w9,w6,w16],[w22,w9,w12],[w0,w110,w224],[w12,w328,w0],[w61,w16,w4],[w10,w61,w16],[w61,w2,w16],[w61,w16],[w22,w61,w2],[w10,w61,w87],[w65,w1,w21],[w12,w38,w21],[w139,w87,w8],[w61,w51,w16],[w61,w16,w8],[w10,w223,w51],[w43,w225,w21],[w28,w61,w2],[w226,w0,w29],[w9,w65,w0],[w9,w6,w66],[w9,w65,w1],[w9,w227,w47],[w9,w329,w11],[w9,w65,w11],[w9,w65,w4],[w22,w9,w65],[w9,w12,w65],[w9,w65],[w9,w228,w187],[w9,w57,w330],[w9,w57,w65],[w9,w43,w66],[w9,w229,w66],[w9,w331,w2],[w9,w10,w65],[w9,w65,w2],[w230,w80,w47],[w52,w22,w230],[w61,w0,w16],[w0,w16,w332],[w44,w66,w0],[w28,w37,w8],[w44,w28,w12],[w44,w117,w16],[w44,w118,w16],[w44,w6,w16],[w44,w66,w2],[w61,w16,w1],[w10,w81,w29],[w10,w0,w231],[w162,w29,w1],[w12,w60,w38],[w28,w37,w29],[w28,w6,w29],[w232,w29,w1],[w28,w117,w29],[w28,w233,w29],[w28,w140,w29],[w28,w163,w29],[w9,w61,w16],[w6,w61,w16],[w9,w6,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2_0 : LevelN true s7_T 2 s7_d_2_0 := levelStep_fast (nl := 16) (nx := s7_x_1) (decHints s7_P 30 [13959675264613686187,140098404648923837,18184740190804569115,26279486418627580]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_d_2_1 : List (List Nat) := [[w9,w65,w16],[w9,w76,w16],[w164,w234,w2],[w9,w235,w16],[w82,w75,w2],[w22,w9,w75],[w188,w101,w0],[w22,w236,w0],[w0,w237,w47],[w22,w100,w55],[w100,w76,w47],[w333,w0,w11],[w0,w334,w11],[w0,w185,w35],[w116,w0,w80],[w22,w0,w238],[w116,w76,w0],[w22,w83,w186],[w74,w11,w239],[w74,w240,w11],[w22,w83,w74],[w22,w74,w0],[w74,w141,w4],[w74,w11,w47],[w22,w74,w11],[w22,w74,w4],[w22,w74],[w22,w116,w0],[w28,w6,w37],[w10,w101,w81],[w22,w28,w37],[w140,w165,w1],[w335,w2,w1],[w82,w241,w2],[w115,w241,w2],[w336,w2,w1],[w337,w75,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2_1 : LevelN true s7_T 2 s7_d_2_1 := levelStep_fast (nl := 16) (nx := s7_x_1) (decHints s7_P 18 [5479995691649313563,12830487998345530540,1176301]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_d_2 : List (List Nat) := (s7_d_2_0 ++ s7_d_2_1)
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := (LevelN_append s7_l_2_0 s7_l_2_1)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 101 = s7_d_2.length := by decide +kernel
def s7_d_3_0 : List (List Nat) := [[w0,w2,w60,w5],[w9,w0,w2,w16],[w9,w10,w12,w2],[w28,w0,w2,w142],[w0,w2,w224,w21],[w6,w0,w242,w1],[w0,w2,w338,w1],[w22,w12,w51,w0],[w12,w0,w339,w1],[w10,w61,w2,w4],[w10,w61,w2],[w22,w12,w1,w21],[w12,w38,w21,w4],[w10,w139,w2,w8],[w10,w51,w16,w8],[w12,w1,w38,w21],[w12,w38,w21],[w10,w51,w87,w8],[w162,w2,w8,w1],[w43,w12,w21,w5],[w28,w51,w2,w8],[w66,w2,w1,w21],[w0,w2,w60,w243],[w22,w9,w12,w0],[w9,w66,w0,w2],[w9,w10,w12,w29],[w9,w12,w11,w5],[w9,w10,w12,w11],[w22,w9,w12,w1],[w9,w227,w11,w4],[w9,w12,w141,w4],[w9,w12,w11,w47],[w22,w9,w12,w11],[w22,w9,w12,w4],[w22,w9,w12],[w9,w57,w12,w15],[w9,w10,w57,w12],[w9,w57,w187,w1],[w9,w228,w57,w12],[w9,w12,w1,w38],[w22,w9,w57,w12],[w9,w12,w166,w4],[w9,w225,w2,w1],[w9,w101,w12,w1],[w9,w66,w2,w1],[w9,w43,w10,w12],[w9,w10,w12,w143],[w9,w10,w12,w56],[w9,w10,w66,w2],[w9,w12,w66,w2],[w244,w9,w12,w2],[w9,w10,w340,w2],[w9,w229,w10,w12],[w9,w12,w2,w16],[w22,w9,w10,w12],[w22,w9,w12,w2],[w245,w0,w2,w47],[w341,w2,w11,w4],[w12,w1,w80,w47],[w52,w22,w12,w1],[w162,w0,w2,w11],[w66,w0,w1,w11],[w342,w0,w2,w11],[w65,w0,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 101) (nx := s7_x_2) (decHints s7_P 92 [17039358535335091036,16124525821813765967,13026432311203251920,14179952484616733949,13911455475452199132,12876933937572545020,3133779849486487794,17488244613923716237,12739046318823378850,13462016493963935986,5959717146668137554,18208932684451617660,638156071941135268]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_1 : List (List Nat) := [[w65,w0,w1],[w102,w0,w187,w1],[w0,w139,w87,w2],[w12,w0,w38,w21],[w6,w51,w0,w16],[w10,w246,w51,w2],[w66,w0,w8,w1],[w22,w44,w0,w2],[w0,w2,w38,w21],[w37,w8,w1,w50],[w44,w0,w2,w125],[w43,w101,w0,w21],[w44,w28,w0,w2],[w102,w8,w1,w50],[w6,w16,w1,w21],[w0,w2,w38,w80],[w44,w0,w16,w1],[w44,w10,w77,w2],[w44,w10,w0,w16],[w44,w0,w2,w16],[w44,w10,w0,w87],[w44,w10,w12,w2],[w102,w2,w38,w21],[w118,w16,w8,w1],[w12,w2,w38,w21],[w9,w0,w16,w8],[w6,w2,w38,w21],[w75,w16,w8,w1],[w189,w16,w8,w1],[w0,w343,w38,w21],[w44,w0,w16,w8],[w37,w2,w60,w4],[w9,w10,w81,w2],[w0,w231,w1,w4],[w0,w2,w60,w344],[w167,w10,w0,w29],[w12,w2,w60,w5],[w9,w28,w0,w29],[w9,w0,w29,w16],[w37,w29,w1,w50],[w0,w2,w60,w47],[w0,w2,w60,w345],[w43,w10,w0,w29],[w28,w0,w2,w29],[w28,w0,w29,w4],[w6,w2,w60,w5],[w346,w29,w1,w50],[w233,w29,w1,w50],[w0,w347,w60,w5],[w28,w0,w29,w1],[w28,w0,w29,w50],[w28,w0,w29],[w0,w2,w60,w38],[w9,w10,w55,w2],[w52,w10,w0,w56],[w52,w28,w0,w2],[w9,w28,w0,w56],[w9,w0,w2,w348],[w9,w0,w56,w16],[w0,w2,w349,w350],[w22,w9,w138,w0],[w9,w10,w61,w2],[w9,w247,w2,w1],[w9,w103,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 101) (nx := s7_x_2) (decHints s7_P 80 [17638863676795967359,919563044362444097,13177021972775892255,909998840549351265,13960557194283119820,8213651780139333040,5760940857610269359,6665874715372158686,9181609557520001884,17951335976200562685,6630971281438810032,3131408562319502317,253]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_2 : List (List Nat) := [[w9,w6,w16,w1],[w9,w103,w2,w4],[w9,w6,w16,w4],[w9,w10,w103,w2],[w9,w103,w2],[w9,w10,w6,w16],[w9,w6,w2,w16],[w9,w6,w16],[w22,w9,w6,w2],[w9,w10,w6,w87],[w9,w101,w0,w11],[w9,w0,w16,w11],[w22,w9,w55,w2],[w22,w9,w76,w2],[w9,w12,w2,w125],[w9,w6,w2,w125],[w9,w28,w140,w2],[w9,w28,w163,w2],[w9,w28,w12,w2],[w9,w28,w6,w2],[w164,w0,w2,w5],[w9,w10,w168,w1],[w9,w82,w77,w2],[w9,w10,w351,w2],[w9,w10,w168,w2],[w9,w10,w168],[w9,w77,w2,w16],[w9,w10,w235,w2],[w9,w10,w75,w2],[w9,w6,w0,w16],[w9,w75,w2,w16],[w9,w189,w2,w16],[w0,w2,w110,w38],[w0,w16,w45,w4],[w10,w0,w16,w45],[w0,w16,w45],[w126,w0,w2,w94],[w126,w0,w16,w45],[w126,w0,w247,w2],[w103,w0,w2,w5],[w103,w0,w2,w94],[w65,w0,w16,w1],[w0,w35,w248,w4],[w37,w190,w1,w4],[w249,w0,w35,w4],[w188,w0,w2,w5],[w0,w250,w11,w4],[w236,w0,w11,w4],[w0,w237,w11,w4],[w100,w55,w11,w4],[w100,w76,w11,w4],[w100,w0,w11,w47],[w22,w100,w0,w11],[w0,w35,w11,w251],[w191,w0,w35,w11],[w22,w55,w0,w35],[w352,w0,w11,w4],[w0,w35,w80,w47],[w0,w238,w11,w4],[w52,w22,w0,w35],[w0,w35,w11,w353],[w0,w252,w35,w11],[w76,w0,w35,w47],[w354,w0,w11,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 101) (nx := s7_x_2) (decHints s7_P 77 [3228478109691998783,12822415942482907935,17733782440265891229,17417586564461964085,11619007705664060080,1135458329749045019,12988129747446744060,16284206515749892593,16282989920589254635,5756155307357306655,2274584096086119931,438037320445]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_3 : List (List Nat) := [[w0,w35,w355,w4],[w356,w0,w35,w4],[w83,w186,w11,w4],[w83,w74,w11,w4],[w74,w0,w11,w4],[w74,w11,w4],[w83,w0,w11,w239],[w83,w0,w240,w11],[w83,w0,w141,w4],[w83,w0,w11,w47],[w22,w83,w0,w11],[w22,w83,w0,w4],[w22,w83,w0],[w116,w0,w11,w4],[w22,w0,w35,w47],[w116,w0,w11,w47],[w116,w0,w11],[w0,w169,w11,w4],[w22,w0,w169,w11],[w0,w169,w11],[w357,w2,w1,w4],[w358,w0,w2,w1],[w28,w55,w0,w2],[w0,w185,w2,w1],[w226,w55,w0,w2],[w359,w0,w2,w1],[w76,w0,w2,w38],[w28,w0,w16,w11],[w0,w16,w38,w11],[w10,w95,w2,w5],[w95,w16,w1,w4],[w10,w95,w16,w1],[w95,w16,w1],[w82,w81,w2,w4],[w82,w37,w2,w4],[w28,w37,w0,w2],[w52,w10,w81,w2],[w37,w165,w1,w4],[w360,w81,w2,w4],[w10,w81,w2,w5],[w28,w37,w2,w4],[w28,w37,w2,w50],[w28,w37,w2],[w22,w43,w101,w0],[w0,w95,w16,w1],[w0,w169,w2,w38],[w0,w2,w361,w5],[w28,w0,w165,w1],[w253,w140,w2,w1],[w115,w101,w0,w2],[w254,w163,w2,w1],[w75,w2,w1,w41],[w75,w118,w2,w1],[w115,w0,w2,w38],[w144,w115,w0,w2],[w0,w2,w38,w362],[w75,w2,w255,w1],[w144,w363,w2,w1],[w0,w2,w16,w364]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_3 : LevelN true s7_T 3 s7_d_3_3 := levelStep_fast (nl := 101) (nx := s7_x_2) (decHints s7_P 71 [10662341885103662071,17334147133341889455,7364219073807513205,7203727510401426424,17874225004281067583,14653326662061874944,18325012696638645423,17879109077988630296,18041336486632157829,17622387495188193203,6866007629508599744,50172]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3 : List (List Nat) := ((s7_d_3_0 ++ s7_d_3_1) ++ (s7_d_3_2 ++ s7_d_3_3))
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append (LevelN_append s7_l_3_0 s7_l_3_1) (LevelN_append s7_l_3_2 s7_l_3_3))
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 251 = s7_d_3.length := by decide +kernel
def s7_d_4_0 : List (List Nat) := [[w0,w2,w29,w1,w4],[w52,w0,w2,w1,w4],[w9,w0,w2,w11,w4],[w9,w57,w0,w2,w1],[w9,w10,w0,w2],[w12,w0,w142,w1,w4],[w9,w0,w2,w192,w4],[w55,w0,w2,w1,w4],[w0,w2,w142,w1,w50],[w10,w0,w2,w1,w192],[w0,w2,w142,w1,w365],[w244,w0,w2,w1,w192],[w0,w2,w242,w1],[w256,w12,w0,w2,w1],[w9,w366,w0,w2,w1],[w12,w51,w0,w11,w4],[w10,w12,w51,w0,w2],[w61,w2,w1,w4],[w12,w1,w21,w11,w4],[w10,w51,w2,w8,w4],[w10,w51,w2,w8],[w12,w2,w1,w21,w5],[w10,w12,w2,w1,w21],[w12,w0,w29,w1,w4],[w9,w12,w0,w11,w4],[w9,w57,w12,w0,w1],[w9,w10,w12,w0,w2],[w9,w12,w29,w1,w4],[w9,w12,w1,w11,w4],[w9,w12,w11,w4],[w9,w57,w12,w1,w4],[w9,w57,w12,w1],[w9,w12,w2,w15,w4],[w9,w12,w2,w1,w5],[w9,w10,w12,w2,w1],[w9,w10,w12,w2,w4],[w9,w10,w12,w2],[w12,w0,w190,w1,w4],[w245,w0,w2,w11,w4],[w12,w1,w11,w80,w4],[w52,w12,w1,w11,w4],[w12,w0,w1,w11,w5],[w10,w12,w0,w1,w11],[w12,w0,w1,w11,w47],[w22,w12,w0,w1,w11],[w22,w12,w0,w1],[w12,w0,w1,w38,w4],[w10,w0,w139,w2],[w10,w51,w77,w0,w2],[w10,w51,w0,w2,w16],[w12,w0,w1,w38],[w10,w51,w0,w87,w2],[w0,w2,w367,w1,w4],[w170,w12,w2,w1,w4],[w12,w0,w1,w166,w4],[w162,w0,w2,w1],[w28,w51,w0,w2],[w66,w0,w2,w1,w4],[w10,w66,w0,w2,w1],[w66,w0,w2,w1],[w55,w2,w8,w1,w4],[w44,w0,w2,w11,w4],[w22,w0,w2,w8,w1],[w37,w2,w8,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 251) (nx := s7_x_3) (decHints s7_P 313 [10736619417274278128,14133466753301395739,14997513599902397482,7717264641363715140,3687158560068268743,15522501501676663271,17442190998808698358,6318848773068021610,17509469644720007949,16081065011441578463,14519037216802673201,132310539191530838,1090427666577584944,13814647665693543128,2113306496022819326,13601697895271987068,17730392311764006175,8212542674164493665,6128834898685065743,11188445336777650271,5899692941688037137,2157418800357121909,17897569059612638341,7574810457259590941,7186354676965728059,7812950372062051103,39121384916155421,6390496772281810891,2242379814420859794,4253119853648155132,12979672385616822075,140214411768118028,12292850756509647327,8367110931339066059,4878640910380020227,9025484749009084194,18248458636775906863,248458585800570]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w0,w2,w125,w8,w1],[w43,w222,w0,w1,w4],[w43,w0,w2,w21,w5],[w44,w0,w2,w1,w50],[w28,w0,w2,w8,w1],[w102,w2,w8,w1,w4],[w10,w77,w2,w1,w21],[w0,w2,w16,w1,w21],[w44,w57,w0,w2,w1],[w44,w0,w2,w15,w4],[w44,w0,w2,w1,w5],[w44,w10,w0,w2,w1],[w44,w10,w0,w2,w4],[w44,w10,w0,w2],[w368,w0,w2,w1,w4],[w28,w0,w2,w1,w21],[w102,w2,w1,w21,w4],[w0,w2,w38,w21,w4],[w0,w369,w2,w1,w4],[w10,w77,w2,w8,w1],[w10,w0,w16,w8,w1],[w0,w2,w16,w8,w1],[w0,w2,w38,w21],[w10,w0,w87,w8,w1],[w10,w0,w2,w370,w1],[w9,w81,w2,w1,w4],[w9,w0,w2,w1,w371],[w167,w0,w29,w1,w4],[w167,w9,w10,w0,w2],[w52,w0,w2,w60,w4],[w9,w0,w29,w11,w4],[w9,w0,w29,w1,w50],[w9,w10,w0,w2,w29],[w9,w0,w2,w60,w4],[w37,w2,w29,w1,w4],[w0,w2,w60,w11,w4],[w43,w0,w29,w1,w4],[w0,w2,w29,w1,w50],[w0,w2,w60,w4,w5],[w0,w2,w60,w5],[w171,w0,w29,w1,w4],[w10,w0,w2,w1,w60],[w0,w2,w29,w1,w5],[w10,w0,w2,w29,w1],[w9,w55,w2,w1,w4],[w52,w0,w56,w1,w4],[w52,w9,w10,w0,w2],[w52,w55,w2,w1,w4],[w52,w0,w2,w1,w50],[w52,w10,w0,w2,w1],[w9,w372,w0,w2,w1],[w9,w0,w56,w11,w4],[w9,w0,w56,w1,w50],[w9,w10,w0,w56,w2],[w9,w77,w2,w1,w4],[w9,w0,w165,w1,w4],[w9,w0,w373,w1,w4],[w9,w0,w2,w119,w4],[w9,w138,w0,w11,w4],[w9,w10,w138,w0,w2],[w9,w61,w2,w1,w4],[w9,w6,w2,w15,w4],[w9,w6,w2,w1,w5],[w9,w10,w6,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 251) (nx := s7_x_3) (decHints s7_P 216 [17753716659409731451,2242778308425766429,16082625659468217871,10817070242190042977,9623085980033834900,555352200695930709,6358955628569781237,2157580515903101247,4787853288844252199,8357109665068171791,645547327890914335,10329950806185832927,4558974315942322929,15416420225741951229,18334681736893404463,106727666659953603,14626635488850641375,7273896051133796493,17831847626192846175,17964795091583360936,6907108414232147997,16134178639697634559,16929149385243381633,8138663338050621919,17474800770250636895,10591919897816481760,2819059882584111151,8316761586409791380,12894705933869622515,17397259518727402875,243]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2 : List (List Nat) := [[w9,w10,w6,w2,w4],[w9,w10,w6,w2],[w9,w0,w2,w11,w5],[w9,w10,w0,w2,w11],[w22,w9,w0,w2,w1],[w9,w55,w2,w11,w4],[w9,w76,w2,w11,w4],[w9,w0,w2,w11,w50],[w9,w57,w0,w2,w11],[w9,w0,w2,w11,w47],[w22,w9,w0,w2,w11],[w22,w9,w0,w2],[w9,w0,w2,w1,w374],[w9,w43,w10,w0,w2],[w9,w375,w0,w2,w4],[w9,w0,w2,w125],[w9,w161,w0,w2,w50],[w9,w161,w57,w0,w2],[w0,w2,w376,w1,w4],[w377,w0,w2,w1,w4],[w9,w0,w2,w378,w4],[w9,w28,w0,w2,w1],[w9,w28,w0,w2],[w164,w0,w2,w1,w4],[w144,w0,w2,w1,w4],[w9,w102,w2,w1,w4],[w10,w164,w0,w2,w1],[w144,w57,w0,w2,w1],[w9,w57,w379,w2,w1],[w9,w57,w102,w2,w1],[w9,w0,w2,w1,w38],[w9,w0,w2,w380,w4],[w9,w0,w2,w166,w4],[w9,w101,w0,w2,w1],[w9,w10,w118,w2,w1],[w9,w10,w77,w2,w1],[w9,w0,w2,w16,w1],[w9,w0,w2,w16,w4],[w9,w10,w82,w0,w2],[w9,w10,w118,w2],[w9,w10,w77,w0,w2],[w9,w10,w77,w2],[w9,w10,w0,w2,w16],[w9,w0,w2,w16],[w9,w10,w0,w87,w2],[w0,w143,w110,w1,w4],[w0,w2,w110,w1,w50],[w0,w2,w45,w4,w5],[w0,w2,w45,w5],[w171,w0,w110,w1,w4],[w10,w0,w2,w1,w45],[w10,w0,w2,w45,w4],[w10,w0,w2,w45],[w0,w2,w110,w1,w381],[w126,w0,w2,w1,w45],[w0,w2,w382,w45,w4],[w0,w2,w45,w4,w94],[w0,w2,w45,w94],[w383,w0,w110,w1,w4],[w126,w0,w2,w45,w4],[w126,w0,w2,w45],[w0,w2,w384,w1],[w0,w2,w385,w1,w4],[w170,w6,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 251) (nx := s7_x_3) (decHints s7_P 285 [8002152371250687996,1512241178535284564,2664944068235556463,2114175459249026409,8148172257475622747,3427889273704517913,12891907943603172966,18036771457828959665,2257140190834693990,1809278267746615350,14516112598767180699,9198872456136403564,10500546958105502713,653231966833736575,8738209753484803988,2159645195951471903,2598171550000740665,820494007846641136,12611720467553268591,168128793078487378,17121699886410846037,6885817986074268351,9170156082209533866,13371363112197802237,9458737617847672529,4792885102059489308,2766141914685247903,5945806282035647064,11500861894761940047,5721318609061695249,4769914854405432708,64]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_3 : List (List Nat) := [[w0,w232,w2,w1],[w103,w0,w2,w1,w4],[w6,w0,w16,w1,w4],[w10,w103,w0,w2,w1],[w103,w0,w2,w1],[w10,w6,w0,w16,w1],[w6,w0,w16,w1],[w0,w35,w2,w119,w4],[w43,w0,w2,w119,w4],[w0,w2,w1,w248,w4],[w386,w0,w2,w1,w4],[w0,w2,w387,w1,w4],[w96,w0,w35,w11,w4],[w249,w0,w2,w1,w4],[w0,w388,w2,w1,w4],[w37,w96,w2,w1,w4],[w0,w2,w257,w11,w4],[w43,w0,w258,w1,w4],[w0,w2,w1,w389,w4],[w188,w0,w2,w1,w4],[w0,w2,w250,w1,w4],[w127,w0,w35,w11,w4],[w390,w0,w2,w1,w4],[w391,w0,w2,w1,w4],[w127,w37,w2,w1,w4],[w100,w0,w11,w4],[w55,w0,w35,w11,w4],[w0,w35,w11,w80,w4],[w52,w0,w35,w11,w4],[w76,w0,w35,w11,w4],[w0,w35,w11,w4,w41],[w18,w0,w35,w11,w4],[w83,w0,w11,w4],[w0,w35,w141,w11,w4],[w0,w35,w11,w4,w47],[w0,w35,w11,w47],[w392,w0,w35,w11,w4],[w22,w0,w35,w11,w4],[w22,w0,w35,w11],[w191,w0,w2,w1,w11],[w55,w2,w1,w80,w4],[w55,w0,w2,w1,w47],[w22,w55,w0,w2,w1],[w55,w0,w2,w1,w251],[w191,w55,w0,w2,w1],[w55,w0,w2,w1,w50],[w10,w55,w0,w2,w1],[w0,w2,w1,w80,w47],[w22,w0,w2,w1,w80],[w52,w76,w2,w1,w4],[w52,w0,w2,w1,w47],[w52,w22,w0,w2,w1],[w0,w252,w2,w1,w11],[w76,w0,w2,w1,w47],[w22,w76,w0,w2,w1],[w28,w0,w2,w1,w11],[w28,w0,w2,w11],[w22,w0,w2,w1,w11],[w0,w2,w38,w11,w4],[w10,w0,w16,w1,w11],[w0,w2,w16,w1,w11],[w0,w2,w38,w11],[w10,w0,w87,w1,w11],[w22,w0,w2,w38,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 251) (nx := s7_x_3) (decHints s7_P 271 [17625858492362514331,3022600483989892125,7999002013683785531,8022413234879067204,4568180159881151729,7156004263648739181,1512998196586987766,4840084578525755124,2464488459171753762,13897863414466836415,17370968847035829246,13811407282773532489,17857018182002581275,1007803338566639465,17004957867617744829,17429176341487155647,6777339712772546457,11482196145953905247,16097430665167834362,18157510582058024672,7057385871841470968,4395353931460349807,11510064368583642614,17593503736304948983,17506018451830832397,8037269456180072377,3022160880863574520,17802452907121929458,2520520210538160017,7277446793003229663,8439177322429649375,18155645668385107311,7184856173489549439,18042592470002425803,4591972470178850521,13142071344506645102,10132856133574951972,9002847681311666655,70]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_4 : List (List Nat) := [[w0,w2,w16,w1],[w95,w2,w1,w4,w5],[w95,w2,w1,w5],[w10,w95,w2,w1,w4],[w10,w95,w2,w1],[w37,w2,w1,w4,w41],[w18,w37,w2,w1,w4],[w37,w0,w2,w1,w50],[w10,w81,w0,w2,w1],[w52,w37,w2,w1,w4],[w393,w37,w2,w1,w4],[w37,w2,w1,w4,w394],[w395,w37,w2,w1,w4],[w396,w81,w2,w1,w4],[w37,w2,w1,w4,w50],[w37,w2,w1,w50],[w10,w81,w2,w1,w4],[w10,w81,w2,w1],[w43,w101,w0,w1],[w43,w0,w16,w1,w4],[w43,w10,w0,w16,w1],[w43,w0,w16,w1],[w0,w2,w397,w1,w4],[w398,w0,w2,w1,w4],[w253,w28,w0,w2,w1],[w28,w0,w140,w2,w1],[w254,w28,w0,w2,w1],[w28,w163,w0,w2,w1],[w28,w0,w2,w16,w1],[w22,w28,w0,w2,w1],[w0,w2,w259,w1,w4],[w75,w0,w2,w1,w4],[w0,w118,w2,w16,w1],[w10,w168,w0,w1],[w115,w57,w0,w2,w1],[w115,w57,w0,w2],[w102,w0,w2,w1,w38],[w10,w0,w2,w259,w1],[w10,w75,w0,w2,w1],[w75,w0,w2,w16,w1],[w0,w2,w16,w255,w1],[w144,w0,w2,w1,w38],[w189,w0,w2,w16,w1],[w10,w246,w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 251) (nx := s7_x_3) (decHints s7_P 199 [6120997330469154111,6120828353799291336,2186591036419041743,2297100504244624887,16119497075297406846,14916488074616434690,17832696859956669691,18086983457287351020,17777598897274126365,16107280883101618205,134972441266880497,6961707717561676284,10389230836262961631,1287813175792496806,17785558940997746528,15037249709711151149,17599050132105031458,3403385540282970157,7195170088361729523,287825022881905467,13814530034030943732,18112114276733524895,4833171620240994783,5732875295633925056,17545808540667412726,5088802768221245741,11480007469920096735,278336]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4 : List (List Nat) := ((s7_d_4_0 ++ s7_d_4_1) ++ (s7_d_4_2 ++ (s7_d_4_3 ++ s7_d_4_4)))
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append s7_l_4_0 s7_l_4_1) (LevelN_append s7_l_4_2 (LevelN_append s7_l_4_3 s7_l_4_4)))
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 300 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w9,w0,w2,w1,w4],[w0,w2,w142,w1,w4],[w256,w0,w2,w1],[w12,w51,w0,w2,w1,w4],[w12,w2,w1,w21,w4],[w9,w12,w0,w2,w1,w4],[w9,w12,w2,w1,w4],[w12,w96,w0,w2,w1,w4],[w12,w0,w1,w11,w4],[w10,w51,w0,w2,w4],[w10,w51,w0,w2],[w12,w0,w2,w15,w1,w4],[w12,w0,w2,w1,w5],[w10,w12,w0,w2,w1,w4],[w10,w12,w0,w2,w1],[w0,w2,w8,w1,w11,w4],[w43,w0,w2,w1,w21,w4],[w0,w2,w8,w1,w50],[w10,w0,w2,w1,w21,w4],[w10,w0,w2,w1,w21],[w44,w0,w2,w1,w4],[w0,w143,w2,w1,w21,w4],[w0,w2,w8,w1,w5],[w10,w0,w2,w8,w1,w4],[w10,w0,w2,w8,w1],[w167,w9,w0,w2,w1,w4],[w9,w0,w2,w29,w1,w4],[w0,w2,w29,w1,w4],[w52,w9,w0,w2,w1,w4],[w52,w0,w2,w1,w4],[w9,w0,w56,w2,w1,w4],[w399,w9,w0,w2,w1,w4],[w9,w0,w2,w1,w260,w4],[w9,w138,w0,w2,w1,w4],[w9,w6,w2,w1,w4],[w9,w96,w0,w2,w1,w4],[w9,w0,w2,w1,w11,w4],[w9,w0,w2,w11,w4],[w9,w43,w0,w2,w1,w4],[w9,w161,w0,w2,w4],[w9,w0,w143,w2,w1,w4],[w9,w0,w2,w1,w50],[w9,w57,w0,w2,w1,w4],[w9,w57,w0,w2,w1],[w9,w0,w2,w15,w4],[w9,w0,w2,w1,w5],[w9,w10,w0,w2,w1,w4],[w9,w10,w0,w2,w1],[w9,w10,w0,w2,w4],[w9,w10,w0,w2],[w0,w2,w110,w1,w4],[w0,w2,w45,w4],[w400,w0,w1,w4],[w0,w401,w2,w1],[w6,w0,w2,w15,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 300) (nx := s7_x_4) (decHints s7_P 1077 [3981784822308319536,792645357122827056,223828420958572012,955626470932176158,14115407426377085474,2158715167901238336,2159106665970795957,13480636688798765093,16933591621229944652,4517145524388044275,1593694146304863027,1639621431806660407,14472268144127815899,136083762693211915,11741701840498552951,2435811316661809695,4746534192112681538,1292835947826650655,6050884315357106207,16354011963400769811,14687913149788987195,18387918011727130624,14640408314942704554,4596944820344222192,13839240253043842546,17753716607447473678,3756021338718193181,9189097064489873503,13527415067404967044,1119287232113115682,2160523562699315924,2610699441318639192,17767251089943149890,13123317473512547504,503283100887772091,18219254864785725029,2158246764402906818,1583212198388105716,9211020068228963827,1386886523413601777,10059676102702504721,13441872155471622539,13905061909970534905,4719503180066004467,108045678061507618,6196958586246997028,4013520822040337909,3707379641499105969,18167494637379597179,3387550381851418577,16077775429925281457,2052385547762124433,14492012618337717131,10040971257057440192,17524665661880081907,12980007646897633565,4187777279716704088,10055310862814736735,5899527705681126757,1945889230250050896,6849991564303643695,17511700769701689272,2159313649820974938,8897831945713420266,17711635935892975387,12817074066638715677,1913874759528035094,9193238475101829199,16075874510954059768,17723554282606841153,17414237625631289823,9167373843889074324,3450874620898420729,13344178076478339833,16570747034519929105,5749141761370818288,14415916925259578,4546097468478187315,17946755738133341951,9579188506711886621,1390557657493507,9021047677135051505,904998498729392599,17952746073242932464,12983650976989393250,1126145381261308082,10376340821320405248,18122231393633664399,3290350121982708493,9220544856904741873,8577987346299466010,15200017126211041722,17641990341551590316,284643924943785501,17861803104181825424,2159108643070784555,12735476028693000683,17838022483351863184,6628167646892384033,1090434742686774895,651616498975224568,10210187515105700875,2020866831184707612,116824224710724352,9435958367498857483,14595990488201825024,356997359427585388,17293910530418262027,833169376214785862,41868935600152754,795893633833189309,9651214353829244825,17665921042486916399,7131867804757049179,8024447925077394335,17924304586594623026,17428765622352727837,4616472204874362367,3459977065265549535,16124853415161881022,4098607978630280962,13782349889674293278,3311040737205830734,9940361417311847344,23343]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w6,w0,w2,w1,w5],[w10,w6,w0,w2,w1,w4],[w10,w6,w0,w2,w1],[w0,w2,w190,w1,w4],[w96,w0,w35,w2,w1,w4],[w96,w0,w2,w1,w11,w4],[w43,w96,w0,w2,w1,w4],[w0,w2,w258,w1,w4],[w127,w0,w35,w2,w1,w4],[w127,w0,w2,w1,w11,w4],[w43,w127,w0,w2,w1,w4],[w100,w0,w2,w1,w4],[w402,w0,w2,w1],[w0,w35,w11,w4],[w55,w0,w2,w1,w11,w4],[w55,w0,w2,w1,w4],[w0,w2,w1,w11,w80,w4],[w52,w0,w2,w1,w11,w4],[w76,w0,w2,w1,w11,w4],[w0,w2,w1,w11,w50],[w10,w0,w2,w1,w11,w4],[w10,w0,w2,w1,w11],[w0,w2,w1,w141,w11,w4],[w0,w2,w1,w11,w47],[w22,w0,w2,w1,w11,w4],[w22,w0,w2,w1,w11],[w22,w0,w2,w1],[w95,w2,w1,w4],[w37,w0,w2,w1,w4],[w37,w2,w1,w4],[w0,w2,w1,w11,w4],[w0,w2,w125,w1],[w43,w0,w2,w1,w5],[w43,w10,w0,w2,w1,w4],[w43,w10,w0,w2,w1],[w170,w0,w2,w1,w4],[w0,w2,w1,w166,w4],[w10,w0,w2,w1],[w28,w0,w2,w1],[w102,w0,w2,w1,w4],[w0,w2,w16,w1,w4],[w10,w0,w118,w2,w1],[w10,w77,w0,w2,w1],[w10,w0,w2,w16,w1],[w0,w2,w16,w1],[w10,w0,w87,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 300) (nx := s7_x_4) (decHints s7_P 994 [6484042030769735864,16112896651992760456,9929187156067650818,12389848922017708485,17665638493305709120,7174069689093742093,13806898490184944070,17397217714842371419,10030134760047845158,10035448094745556036,2489136051354797124,1359827727028892482,5377102719859592980,4753251726381736159,2536377127998139891,9170120288605692707,17583443686752011332,3805317693796655687,17356623455797638177,3756142525853528833,3239254863690012111,1243596043217744353,1289155522566488320,16149363043959120161,14977279796009983505,574718631937529079,13614946681825709841,8078892373416737999,15122946939881197569,2160777121533744882,3459639003437981600,2157825379995496723,9358369103751890128,16119278060265506041,5124525797865814578,2016953054894440399,14118980407335588319,1287844730140316659,76632790513188082,10321438859407084332,17731198763865857852,17758221079625691421,16256857732907392788,2879124734445986209,5696809594692796235,2615186491402628596,17364264841123860290,1099523877102359007,17613303066629698127,7052742571134939165,17662911850953703903,134957323278839069,12133011790678269434,16090029057980927183,1096614081768703298,17487791775872402623,17910749944733807836,16110552276394812461,9015641507498343953,18012993192508092895,2158832193344115167,5079847376691508848,2157610570844745204,15779398526558134045,3870545870657351759,2440707035163517374,12335365022408046515,17464805570437649179,2157489062582643229,2440670206192234338,2440869595525230072,2160639164686655610,17446372377336405970,16514133941015294431,12910741576294011872,5422336017250246961,15123001745010127394,9170469649568097385,17422316034011972678,14208281036198523421,3311210200001939456,36032369846515924,1423193685986131004,17591694776919979042,4927538756195533597,17951875215937893734,16097327277053846301,17360565081045624369,2159249380511604801,11458833254890807566,2159510107270168584,16084660903471869982,2388108792431653089,5079900135019462657,2163140822250431044,18028436606296449260,18244609221240795933,13904338447468978023,16785530957807411679,3313069873666895183,13814279416662148341,2158419464774463745,13493993620041523004,4746677452873354164,15297599144661737264,4836293441451475923,14989125393884527940,4985003464477270563,16275820253253245685,4746623763241456985,382932274559972690,3311346755001525536,16097023911671972887,17303442333941852385,6626026096777355123,1670259983187178319,18041283715533136612,8008514553131660317,6927104888616842315,10334602118800734527,7434872621176724979,4969950276794139103,11830385090918393791,15212581461919210998,7971164934090220706,4179013018606378485,122122546585668]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ s7_d_5_1)
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append s7_l_5_0 s7_l_5_1)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 101 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := [[w12,w0,w2,w1,w4],[w0,w2,w8,w1,w4],[w9,w0,w2,w1,w4],[w6,w0,w2,w1,w4],[w96,w0,w2,w1,w4],[w127,w0,w2,w1,w4],[w0,w35,w2,w1,w4],[w0,w2,w1,w11,w4],[w43,w0,w2,w1,w4],[w0,w143,w2,w1,w4],[w0,w2,w1,w50],[w10,w0,w2,w1,w4],[w10,w0,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 101) (nx := s7_x_5) (decHints s7_P 546 [1233052885864111121,3707856747640266256,14112959534289072401,17906169275615525682,3607186192803261783,17381017017178776339,16424927976311812369,3761406254160820527,14462482868161688114,2116968633576982486,2356545833439735709,14099993855235518987,14772663554227974151,15038996422419870495,17347354513731940541,3620789608679534689,17302335893006070062,4359276847186436867,2269272030490538302,2518910287777888712,11475243612080390466,17538973169734403136,11671939574774092676,2460142029379366909,3815449466867413811,17501606482065621811,2607061569237622565,2167097007319094318,1324034095280353760,13975814377641480238,17713007012998082577,12103792339868675857,17549478763287486413,17632923084411346385,5409632469281411505,5404620174611389711,5422667116247450783,17610748202195232095,14695548050188919139,2387503846242786415,15853100536755057681,4473023567234927439,3432851442614943248,8006858183980290324,16297389328592494361,2386926570991194388,17384706086629415327,18292655077348572944,11470033957510308600,10323168731300052521,2314323835718943042,144045338981788748,2234962047783730255,5629539314806334463,5494310133849936628,3421927516209018431,2591575238857782525,1123036928]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 13 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 13) (nx := s7_x_6) (decHints s7_P 28 [3107752894546254763,1107090403806604508,14001964847320608708,814374]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 3073753647438899880
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,128,512,2048,8192]
def s8_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [53216]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 2930199218849720490
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,5,7,11,13],[0,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,2048,8192]
def s9_QM : List Nat := [1,4,16,64,256,512,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 16922533817218558680
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,3,1],true) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[0,3,1],true),(3689348814741910323,4,[0,3,2],false),(71777214294589695,3,[1,2,0],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,2)]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,64,128,512,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,4,32,256,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,0,1,4,5,3,6]]
def s10_d_3 : List (List Nat) := [[w403,w0,w1,w4],[w0,w2,w261,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w117,w0,w2,w4],[w0,w2,w1,w4,w41],[w18,w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 8 [1093673489]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 13 [16248430434049724896,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 17213583384201326306
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,8,16,256,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1074687859516641002
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,4,16,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w2,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 1074934124351516388
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (868082074056920076,4,[0,4,3],true) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4222189076152335,4,[0,4,1],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (57421771435671756,4,[0,4,2],true) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (4919131752989213764,4,[4,2,3],true) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (16557098929935,3,[3,1,0],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (14757395258967641292,8,[4,2,3,0],true) := mkSlice (w := 2) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (71777214294589695,6,[0,2,1,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (281470681808895,4,[1,0,2,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (9838263505978427528,5,[2,3,4],false) := mkSlice (w := 3) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (1095216660735,3,[2,1,0],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(868082074056920076,4,[0,4,3],true),(14757170082422194176,4,[0,2,3],false),(4222189076152335,4,[0,4,1],false),(57421771435671756,4,[0,4,2],true),(4919131752989213764,4,[4,2,3],true),(2459565876494606882,5,[2,3,4],false),(6148820867675914240,4,[1,2,3],false),(16557098929935,3,[3,1,0],false),(14757395258967641292,8,[4,2,3,0],true),(3689348814741910323,6,[0,2,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(71777214294589695,6,[0,2,1,4],false),(1085102592571150095,6,[0,3,1,4],false),(281470681808895,4,[1,0,2,3],false),(18446462603027742720,5,[0,1,2,3],false),(9838263505978427528,5,[2,3,4],false),(1095216660735,3,[2,1,0],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(2,1,2)]),(1,[(2,0,1),(1,3,2)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,0,2),(2,3,1)]),(3,[(2,1,2)]),(2,[(1,1,2),(2,3,0)]),(4,[(2,0,2),(0,0,1)]),(0,[(2,0,2)]),(5,[(3,1,2),(1,3,0)]),(5,[(3,0,1),(3,3,2)]),(5,[]),(5,[(0,0,1),(1,0,1)]),(5,[(3,0,2),(1,3,1)]),(6,[]),(2,[]),(3,[]),(7,[]),(2,[(1,1,2)]),(2,[(3,1,2)]),(0,[]),(8,[]),(0,[(1,0,2)]),(1,[(2,0,1)]),(0,[(2,1,2)]),(4,[]),(4,[(0,0,1)]),(3,[(2,0,2)]),(9,[]),(1,[(2,0,2)]),(10,[]),(9,[(0,1,2),(1,1,2)]),(11,[(3,0,2)]),(12,[(3,0,2)]),(9,[(3,2,3),(1,4,1)]),(9,[(3,1,2),(3,4,3)]),(1,[]),(5,[(3,1,2),(3,3,0)]),(11,[]),(12,[]),(5,[(1,0,1)]),(5,[(3,0,1)]),(0,[(1,1,2)]),(13,[]),(5,[(0,0,1)]),(5,[(2,0,1)]),(14,[]),(5,[(1,1,2)]),(5,[(3,1,2)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(9,[(2,1,3),(1,4,2)]),(5,[(2,0,2),(1,3,1)]),(12,[(1,0,3),(2,4,1)]),(9,[(2,1,2),(3,4,3)]),(5,[(2,0,1),(3,3,2)]),(11,[(1,0,3)]),(15,[]),(16,[]),(12,[(2,0,3)]),(15,[(0,0,1),(1,0,1)]),(12,[(1,0,3)]),(11,[(1,0,3),(2,4,1)]),(12,[(2,0,3),(3,4,2)]),(11,[(2,0,3),(3,4,2)]),(8,[(2,0,1),(2,4,2)]),(15,[(2,0,1),(3,3,2)]),(9,[(3,1,3),(3,4,2)]),(9,[(2,1,3)]),(5,[(3,0,2)]),(4,[(2,0,2)]),(9,[(3,2,3)]),(8,[(3,2,3),(2,0,2)]),(8,[(3,1,3),(1,4,2)]),(8,[(2,0,2),(3,1,3)]),(8,[(1,1,2)]),(8,[(3,2,3),(1,4,1)]),(8,[(0,1,2),(3,0,3)]),(8,[(1,1,2),(3,0,3)]),(8,[(2,1,2),(3,0,3)]),(8,[(0,0,3),(0,1,2)]),(8,[(1,1,2),(0,0,3)]),(8,[(2,1,2),(0,0,3)]),(8,[(1,1,2),(3,4,3)]),(8,[(1,1,2),(2,0,1)]),(8,[(2,0,2),(1,1,2)]),(8,[(1,1,2),(0,4,0)]),(9,[(1,1,2)]),(8,[(2,0,2),(1,4,1)]),(8,[(2,0,1),(1,4,2)]),(9,[(2,1,2),(1,4,3)]),(4,[(2,0,1)]),(8,[(2,0,2),(0,0,1)]),(9,[(2,2,3),(1,4,1)]),(9,[(3,1,2),(1,4,3)]),(5,[(1,0,2)]),(5,[(0,0,2)]),(11,[(2,0,3)]),(9,[(2,1,2)]),(5,[(2,0,1),(1,3,2)]),(15,[(1,0,1)]),(9,[(0,1,2)]),(8,[(3,1,3)]),(8,[(0,2,3)]),(8,[(3,2,3)]),(8,[(3,0,3)]),(8,[(0,0,3)]),(8,[(2,1,2)]),(8,[(0,1,2)]),(9,[(0,1,3)]),(8,[(2,0,1)]),(9,[(1,1,3)]),(8,[(0,0,1)]),(8,[(2,0,2)]),(8,[(0,2,3),(1,4,1)]),(8,[(1,1,3),(1,1,2)]),(8,[(2,1,2),(1,2,3)]),(8,[(1,1,3),(1,0,1)]),(8,[(0,0,3),(1,4,1)]),(8,[(3,0,3),(1,4,2)]),(8,[(2,0,2),(1,2,3)]),(8,[(1,1,3),(2,4,2)]),(8,[(3,0,3),(1,4,1)]),(8,[(0,0,1),(1,2,3)]),(8,[(1,1,3),(1,0,2)]),(5,[(2,0,2)]),(8,[(3,0,1),(1,2,3)]),(8,[(2,0,2),(1,1,3)]),(8,[(3,1,3),(2,4,2)]),(8,[(3,2,3),(3,4,1)]),(8,[(0,0,3),(1,4,2)]),(8,[(1,1,2),(3,2,3)]),(8,[(2,1,2),(3,2,3)]),(8,[(3,2,3),(0,0,1)]),(8,[(3,2,3),(2,0,1)]),(8,[(3,2,3),(0,0,2)]),(8,[(0,1,2),(3,4,3)]),(8,[(0,1,2),(3,4,0)]),(8,[(0,1,2),(1,1,2)]),(8,[(1,1,2),(1,4,3)]),(8,[(0,0,1),(1,1,2)]),(8,[(1,1,2),(1,0,1)]),(8,[(1,1,2),(1,4,0)]),(8,[(1,0,2),(2,4,1)]),(8,[(1,0,1),(2,4,2)]),(8,[(1,1,2),(3,4,0)]),(8,[(3,1,2),(3,4,3)]),(8,[(2,1,2),(1,4,0)]),(8,[(3,1,2),(3,4,0)]),(8,[(2,1,2),(2,0,1)]),(8,[(2,1,2),(1,0,2)]),(8,[(2,1,2),(2,0,2)]),(8,[(0,0,2),(3,4,3)]),(8,[(0,0,2),(1,4,1)]),(8,[(0,0,1),(1,0,2)]),(8,[(3,0,2),(3,4,3)]),(8,[(3,0,2),(1,4,1)]),(8,[(3,0,1),(1,4,2)]),(8,[(3,0,2),(3,4,1)]),(8,[(3,0,1),(2,0,2)]),(8,[(2,0,2),(0,4,1)]),(8,[(2,0,2),(2,4,1)]),(8,[(2,0,2),(3,4,1)]),(8,[(2,0,2),(2,0,1)]),(8,[(0,1,3)]),(8,[(1,1,3)]),(8,[(1,0,1)]),(8,[(3,0,1)]),(8,[(1,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[2]],[2,5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,26,27],[0,1,3,4,8,12,16,18,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s13_QM : List Nat := [1,2,8,16,256,4096,65536,262144,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 169 169 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[14,11,15,30,39,46,38,17,20,28,25,43,21,16,2,3],[57,36,58,33,32,40,59,56,8,48,12,53,45,10,13,65],[9,44,87,97,71,61,41,75,35,64,88,5,113,0,31,55],[290,85,63,288,22,98,49,69,95,76,24,173,179,92,96,148],[174,180,171,217,186,205,206,252,54,249,254,255,287,1,169,177],[176,223,225,188,203,37,47,228,232,319,122,170,183,184,189,196],[229,246,250,253,256,266,276,72,86,172,211,175,220,181,224,187],[190,192,194,195,198,200,207,209,216,212,213,237,238,423,251,257],[258,268,279,284,292,432,101,144,191,193,197,199,201,202,204,227],[356,377,222,50,230,231,411,233,234,235,236,239,262,263,267,270],[62,282,315,317,337,339,70,83,107,178,208,226,354,34,214,215],[396,221,51,241,245,247,269,271,273,281,289,296,306,307,308,328],[334,342,343,431,524,346,84,89,357,370,433,536,104,109,112,218],[219,182,359,389,393,417,243,425,248,261,264,272,274,275,285,291],[293,299,300,302,310,314,330,336,340,347,348,78,81,358,385,970],[424,443,444,449,472,478,483,517,523,571,579,108,111,118,138,149],[166,4,7,185,19,355,384,42,392,394,400]]
def s13_d_2 : List (List Nat) := [[w25,w120,w0],[w25,w120,w3],[w25,w120,w30],[w25,w120],[w25,w172,w145],[w25,w262,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [11565]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 6 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w88,w263,w6,w0],[w6,w0,w30,w94],[w25,w6,w0,w30],[w0,w30,w404,w5],[w405,w0,w30,w5],[w20,w78,w1,w3],[w20,w8,w17,w59],[w20,w8,w17,w19],[w25,w20,w8,w17],[w8,w1,w264,w4],[w20,w8,w19,w104],[w20,w8,w19,w111],[w193,w265,w4,w3],[w193,w266,w4,w48],[w267,w31,w265,w3],[w18,w8,w19,w27],[w18,w78,w1,w27],[w18,w8,w146,w3],[w18,w78,w46,w3],[w42,w0,w2,w30],[w0,w32,w30,w5],[w173,w8,w3,w58],[w25,w0,w147,w30],[w25,w0,w89,w30],[w25,w0,w8,w30],[w25,w8,w30,w3],[w25,w8,w30],[w25,w78,w15,w3],[w25,w8,w148,w3],[w25,w2,w30,w268],[w25,w172,w2,w30],[w25,w0,w30,w269],[w25,w145,w0,w30],[w120,w0,w5,w3],[w120,w0,w30,w5],[w120,w0,w5],[w0,w2,w30,w94],[w0,w406,w30,w5],[w172,w145,w0,w5],[w407,w0,w30,w5],[w0,w262,w30,w5],[w88,w263,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 6) (nx := s13_x_2) (decHints s13_P 38 [12835014781525217823,16344882664382444467,17497280267473088753,8138056207816404224,16010134991785490127,959537204231729362,543]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 42 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w88,w6,w0,w1,w149],[w88,w6,w0,w14,w39],[w70,w6,w0,w1,w90],[w88,w31,w8,w4,w3],[w79,w7,w194,w6,w0],[w7,w6,w0,w1,w408],[w88,w6,w0,w128,w3],[w270,w6,w0,w5,w3],[w6,w0,w15,w271,w3],[w6,w0,w1,w27,w174],[w6,w0,w15,w71,w3],[w6,w0,w1,w27,w72],[w0,w272,w15,w5,w3],[w0,w272,w1,w17,w4],[w6,w0,w84,w5,w3],[w273,w0,w15,w5,w3],[w273,w0,w1,w17,w4],[w53,w6,w0,w94,w3],[w409,w6,w0,w5,w3],[w6,w0,w97,w5,w3],[w25,w53,w6,w0,w3],[w6,w0,w30,w5,w3],[w6,w0,w30,w5],[w6,w150,w15,w5,w3],[w175,w6,w0,w5,w3],[w151,w0,w15,w5,w3],[w6,w0,w148,w5,w3],[w6,w0,w1,w17,w34],[w6,w0,w1,w410,w27],[w0,w411,w1,w17,w4],[w6,w0,w1,w129,w27],[w412,w0,w1,w4,w27],[w151,w0,w1,w17,w4],[w6,w0,w146,w4,w3],[w20,w31,w8,w5,w3],[w274,w0,w2,w5,w3],[w20,w8,w33,w5,w3],[w23,w20,w8,w1,w3],[w78,w1,w21,w4,w3],[w8,w1,w27,w41,w39],[w20,w8,w1,w17,w3],[w20,w0,w2,w17,w59],[w8,w1,w27,w34,w41],[w20,w8,w1,w17],[w20,w0,w2,w17,w19],[w25,w20,w0,w2,w17],[w25,w13,w82,w8,w3],[w13,w82,w8,w3,w39],[w20,w62,w8,w1,w3],[w20,w8,w176,w4,w3],[w0,w2,w1,w264,w4],[w152,w8,w1,w4,w104],[w20,w195,w8,w4,w3],[w20,w7,w8,w1,w104],[w20,w0,w2,w19,w104],[w177,w8,w1,w4,w111],[w20,w7,w8,w1,w111],[w20,w0,w2,w19,w111],[w20,w8,w19,w4,w3],[w20,w7,w8,w19,w3],[w20,w8,w1,w19,w3],[w20,w8,w19,w3],[w20,w7,w8,w46,w3],[w7,w8,w33,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 42) (nx := s13_x_3) (decHints s13_P 77 [2302169348114084383,3396262581391848178,4255298501106265520,8139329095361166895,17710422375029608267,4263848135962344195,2250482533840172063,14107542711954391541,4256166900992508853,16408319201409704207,17430555700818724288,6044497]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w0,w2,w196,w5,w3],[w8,w97,w1,w48,w3],[w7,w8,w1,w153,w33],[w8,w1,w48,w34,w3],[w7,w8,w33,w19,w3],[w7,w8,w46,w33,w3],[w413,w8,w1,w33,w3],[w193,w8,w4,w48,w3],[w7,w414,w8,w33,w3],[w267,w31,w8,w48,w3],[w7,w415,w8,w1,w3],[w416,w31,w8,w4,w3],[w7,w266,w8,w1,w33],[w130,w0,w2,w1,w17],[w7,w0,w2,w1,w275],[w18,w78,w1,w4,w3],[w18,w7,w8,w1,w27],[w18,w0,w2,w19,w27],[w23,w18,w8,w1,w27],[w18,w13,w8,w19,w3],[w24,w0,w2,w14,w19],[w42,w7,w0,w2,w14],[w18,w7,w8,w14,w19],[w18,w0,w2,w146,w3],[w18,w85,w8,w19,w3],[w23,w18,w8,w46,w3],[w18,w7,w78,w1,w3],[w7,w8,w276,w1,w3],[w53,w67,w0,w5,w3],[w0,w8,w15,w71,w3],[w277,w0,w2,w71,w3],[w0,w8,w1,w27,w72],[w277,w0,w2,w5,w3],[w42,w36,w0,w2,w3],[w417,w197,w0,w2,w3],[w0,w2,w30,w5,w49],[w0,w2,w418,w5,w3],[w42,w53,w0,w2,w3],[w0,w2,w198,w5,w3],[w42,w0,w2,w198,w3],[w24,w0,w2,w198,w3],[w24,w419,w0,w2,w3],[w121,w24,w0,w2,w17],[w42,w24,w0,w2,w17],[w42,w278,w0,w2,w3],[w0,w2,w199,w4,w3],[w24,w0,w2,w199,w3],[w42,w0,w2,w199,w3],[w0,w32,w84,w5,w3],[w36,w0,w32,w5,w3],[w53,w0,w32,w5,w3],[w7,w0,w32,w14,w5],[w64,w0,w2,w1,w17],[w420,w0,w2,w1,w3],[w0,w98,w84,w5,w3],[w0,w8,w84,w5,w3],[w421,w0,w2,w5,w3],[w0,w2,w422,w5,w3],[w423,w0,w2,w5,w3],[w26,w0,w2,w30,w5],[w53,w0,w2,w200,w3],[w424,w0,w2,w5,w3],[w36,w279,w0,w5,w3],[w36,w8,w5,w68,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 42) (nx := s13_x_3) (decHints s13_P 53 [17455720159728319488,8211785136753221481,17451181629009698619,17488092375803285282,10445042855218994320,2891073600065950783,3670664744869689375,242615]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w25,w36,w8,w5,w3],[w0,w2,w425,w5,w3],[w154,w36,w0,w2,w5],[w426,w0,w2,w5,w3],[w36,w0,w89,w5,w3],[w36,w0,w2,w5,w155],[w427,w0,w2,w5,w3],[w36,w0,w2,w5,w428],[w173,w8,w5,w3],[w8,w15,w68,w3,w58],[w173,w0,w2,w3,w58],[w0,w147,w97,w5,w3],[w25,w53,w0,w147,w3],[w0,w89,w97,w5,w3],[w25,w53,w0,w89,w3],[w25,w8,w97,w5,w3],[w0,w8,w97,w5,w3],[w8,w97,w5,w3],[w25,w53,w0,w8,w3],[w25,w53,w8,w3],[w25,w23,w8,w15,w3],[w25,w0,w2,w30,w3],[w25,w0,w2,w30],[w25,w0,w2,w148,w3],[w0,w8,w30,w5,w3],[w156,w0,w2,w30,w5],[w12,w0,w2,w30,w5],[w0,w8,w30,w5],[w6,w0,w2,w30,w5],[w0,w2,w30,w268,w5],[w172,w0,w2,w30,w5],[w0,w30,w269,w5],[w145,w0,w2,w30,w5],[w145,w0,w30,w5],[w53,w0,w2,w94,w3],[w429,w0,w2,w5,w3],[w175,w0,w8,w5,w3],[w0,w8,w148,w5,w3],[w0,w78,w15,w5,w3],[w78,w1,w4,w68,w3],[w8,w33,w48,w5,w3],[w25,w78,w1,w4,w3],[w7,w105,w0,w14,w5],[w105,w0,w46,w5,w3],[w122,w280,w1,w4,w3],[w0,w78,w1,w34,w3],[w0,w8,w1,w17,w34],[w0,w8,w1,w129,w27],[w0,w78,w1,w17,w4],[w106,w201,w0,w2,w3],[w70,w0,w2,w1,w90],[w0,w8,w146,w4,w3],[w0,w78,w46,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 42) (nx := s13_x_3) (decHints s13_P 116 [4552852508367338299,5754285270213325749,5682218760505507261,12749044804264808267,4827222974647234787,7205001988255498063,10662007330984615503,8355009576254566495,16497727432052486751,12925209919327059771,1084685747801354451,12965968540759236384,971158080853077773,18104319924787494669,4320344967667081116,4827213455195952175,1093607183753213647,71274748]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ (s13_d_4_1 ++ s13_d_4_2))
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 (LevelN_append s13_l_4_1 s13_l_4_2))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 181 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w88,w6,w0,w1,w5,w3],[w6,w0,w1,w45,w4,w149],[w6,w0,w1,w17,w45,w4],[w13,w194,w6,w0,w4,w3],[w88,w6,w0,w14,w4,w3],[w6,w0,w14,w45,w4,w39],[w7,w6,w0,w14,w45,w4],[w6,w0,w1,w178,w4,w59],[w7,w6,w0,w1,w4,w430],[w88,w31,w6,w0,w4,w3],[w7,w6,w0,w14,w1,w90],[w79,w7,w6,w0,w1,w90],[w431,w6,w0,w1,w4,w3],[w6,w0,w1,w432,w4,w3],[w88,w6,w0,w1,w3,w39],[w79,w194,w6,w0,w4,w3],[w6,w0,w1,w4,w433,w3],[w6,w0,w1,w178,w4,w39],[w7,w6,w0,w1,w178,w4],[w434,w6,w0,w1,w4,w3],[w62,w6,w0,w1,w90,w3],[w6,w0,w1,w435,w4,w3],[w6,w0,w1,w107,w90,w3],[w6,w0,w1,w436,w4,w3],[w6,w0,w437,w1,w4,w3],[w7,w6,w0,w1,w438,w3],[w439,w6,w0,w1,w4,w3],[w7,w6,w0,w1,w281,w3],[w6,w0,w1,w440,w4,w3],[w7,w6,w0,w441,w1,w3],[w6,w442,w0,w1,w4,w3],[w62,w6,w0,w282,w1,w3],[w6,w0,w443,w1,w4,w3],[w270,w6,w0,w1,w4,w3],[w6,w0,w15,w5,w3,w131],[w283,w6,w0,w1,w5,w3],[w444,w6,w0,w1,w4,w3],[w6,w0,w1,w17,w4,w131],[w6,w0,w1,w445,w4,w3],[w13,w446,w6,w0,w4,w3],[w6,w0,w1,w447,w4,w3],[w6,w0,w15,w1,w174,w3],[w13,w6,w0,w1,w174,w3],[w6,w0,w14,w284,w4,w3],[w7,w6,w0,w1,w174,w3],[w6,w0,w1,w4,w271,w3],[w448,w6,w0,w1,w4,w3],[w6,w0,w1,w449,w4,w3],[w6,w0,w112,w15,w5,w3],[w6,w0,w450,w1,w4,w3],[w6,w0,w112,w1,w17,w4],[w6,w0,w1,w48,w5,w3],[w13,w6,w0,w33,w4,w3],[w18,w6,w0,w1,w4,w27],[w6,w0,w15,w1,w72,w3],[w13,w6,w0,w1,w72,w3],[w6,w0,w1,w4,w71,w3],[w202,w6,w0,w1,w4,w3],[w6,w0,w1,w203,w4,w3],[w6,w40,w0,w15,w5,w3],[w6,w0,w204,w1,w4,w3],[w6,w40,w0,w1,w17,w4],[w6,w0,w1,w54,w5,w3],[w13,w6,w0,w63,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 104 [15212925830846599608,1004355071949217279,13245083218184626033,8140202644078472961,212266947460650255,17338876000091115743,6194942978377232653,11869976432517123577,12128748302366849611,3584425104121725626,13231299401899196913,1142572742281280404,1090979628253056817,9316705309581837489,3]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w6,w0,w1,w4,w86,w3],[w64,w6,w0,w1,w4,w3],[w6,w0,w84,w1,w4,w3],[w26,w6,w0,w15,w5,w3],[w132,w6,w0,w1,w4,w3],[w26,w6,w0,w1,w17,w4],[w36,w6,w0,w5,w3],[w6,w0,w15,w5,w94,w3],[w25,w6,w0,w15,w5,w3],[w53,w6,w0,w5,w3],[w6,w0,w15,w5,w3,w58],[w23,w6,w0,w15,w5,w3],[w7,w6,w0,w14,w5,w3],[w7,w6,w0,w14,w5],[w62,w6,w0,w1,w5,w3],[w6,w0,w1,w34,w5,w3],[w7,w6,w0,w19,w5,w3],[w7,w6,w0,w46,w5,w3],[w7,w31,w6,w0,w5,w3],[w6,w150,w1,w4,w5,w3],[w151,w0,w1,w4,w5,w3],[w23,w151,w0,w1,w4,w3],[w23,w451,w0,w1,w4,w3],[w23,w6,w0,w1,w34,w3],[w6,w0,w1,w17,w4,w59],[w7,w6,w0,w1,w4,w27],[w6,w0,w1,w17,w452,w4],[w6,w0,w453,w1,w17,w4],[w6,w205,w0,w1,w17,w4],[w133,w6,w0,w1,w4,w27],[w6,w0,w1,w17,w19,w4],[w23,w6,w0,w1,w17,w4],[w7,w206,w6,w0,w1,w3],[w13,w157,w6,w0,w4,w3],[w13,w6,w0,w19,w4,w3],[w7,w6,w0,w1,w158,w3],[w70,w6,w0,w1,w4],[w6,w0,w14,w19,w4,w3],[w7,w6,w0,w14,w19,w4],[w6,w0,w1,w107,w454,w3],[w7,w70,w6,w0,w1,w4],[w7,w6,w0,w455,w4,w3],[w7,w6,w0,w456,w4,w3],[w85,w6,w0,w19,w4,w3],[w7,w6,w0,w1,w34,w3],[w7,w151,w0,w1,w4,w3],[w23,w6,w0,w46,w4,w3],[w7,w0,w2,w19,w119,w3],[w7,w0,w2,w1,w457,w3],[w0,w2,w1,w54,w5,w3],[w7,w8,w1,w41,w5,w3],[w20,w31,w0,w2,w5,w3],[w20,w0,w2,w33,w5,w3],[w20,w8,w1,w5,w3],[w23,w20,w0,w2,w1,w3],[w0,w2,w1,w4,w71,w3],[w0,w2,w1,w458,w5,w3],[w0,w2,w1,w4,w86,w3],[w91,w7,w0,w2,w1,w5],[w91,w23,w0,w2,w1,w4],[w0,w2,w207,w4,w5,w3],[w7,w8,w1,w21,w5,w3],[w23,w8,w1,w21,w4,w3],[w8,w1,w21,w4,w149]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 181 [13317012238111806200,17946804156524037300,5442656214974413635,13022456877881310990,4604073823313015540,196381608440493015,5425430500316790736,11190187349944611256,8355935750066309931,1974249766057574313,13578880178057802207,6845545091241583604,5436109092590158518,11530727483104774912,6891054670436235807,269036217574762018,18066957429964239711,15797427095276215200,8867407422368758047,6679947670469349956,17563140502586637071,65124589948876]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w8,w1,w17,w21,w4,w3],[w0,w2,w1,w27,w41,w39],[w20,w0,w2,w1,w17,w3],[w91,w0,w2,w1,w17,w4],[w8,w1,w17,w21,w4],[w0,w2,w1,w27,w34,w41],[w459,w0,w2,w1,w4,w27],[w20,w0,w2,w1,w17],[w25,w13,w82,w0,w2,w3],[w13,w82,w8,w4,w3],[w13,w82,w0,w2,w3,w39],[w13,w0,w2,w207,w4,w3],[w13,w31,w8,w4,w41,w3],[w91,w7,w10,w0,w2,w1],[w13,w8,w1,w41,w3,w39],[w460,w0,w2,w1,w4,w3],[w13,w0,w2,w285,w4,w3],[w20,w8,w1,w4,w3,w59],[w20,w62,w0,w2,w1,w3],[w0,w2,w461,w1,w4,w3],[w62,w8,w1,w21,w4,w3],[w8,w1,w19,w4,w41,w3],[w64,w0,w2,w1,w4,w3],[w91,w0,w2,w1,w4,w34],[w274,w0,w2,w1,w4,w3],[w20,w31,w8,w1,w4,w3],[w20,w8,w1,w33,w4,w3],[w25,w20,w8,w1,w4,w3],[w20,w0,w2,w176,w4,w3],[w152,w0,w2,w1,w4,w104],[w152,w20,w8,w1,w4,w3],[w20,w8,w1,w4,w3,w104],[w20,w195,w0,w2,w4,w3],[w20,w7,w0,w2,w1,w104],[w177,w0,w2,w1,w4,w111],[w177,w20,w8,w1,w4,w3],[w20,w8,w1,w4,w111,w3],[w20,w7,w0,w2,w1,w111],[w20,w8,w1,w99,w3],[w20,w8,w1,w4,w3,w39],[w20,w0,w2,w19,w4,w3],[w20,w7,w8,w1,w4,w3],[w20,w7,w0,w2,w19,w3],[w20,w0,w2,w1,w19,w3],[w20,w0,w2,w19,w3],[w20,w7,w0,w2,w46,w3],[w20,w7,w8,w1,w3],[w7,w462,w0,w2,w1,w4],[w91,w0,w2,w1,w19,w4],[w286,w8,w1,w4,w3],[w62,w8,w1,w4,w41,w3],[w8,w1,w107,w41,w3],[w8,w1,w287,w4,w3],[w7,w8,w19,w21,w4,w3],[w8,w1,w19,w21,w4,w3],[w8,w1,w34,w41,w3],[w7,w8,w46,w21,w4,w3],[w0,w56,w1,w48,w5,w3],[w13,w0,w108,w33,w4,w3],[w18,w0,w108,w1,w4,w27],[w7,w0,w108,w1,w5,w3],[w7,w0,w56,w1,w5,w3],[w23,w0,w56,w1,w4,w3],[w0,w56,w1,w17,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 292 [2161569233559396188,12838933462047984504,15921002852507509443,4556283956368784187,14034200642433577726,1365702027802108914,2048077110895042555,17762723657549560604,17429428083632118937,954608946740411347,13636685227992789680,17560587993673041219,1097477267140231552,4252347017541629384,13952419768516606735,332997015685416123,4589728447472074703,17382616888334029809,12916320374613221223,573961646985131006,4268152337900746527,16999732049625299901,17560587954435677963,14249529279651327937,6871419080639550965,13195395107118821658,18090843108471340734,7294489025438235557,13635700358183632187,11329822164313324302,216237906868010811,6862225739045878576,4849946645792248,5976527102637998139,4302613061788728892,17709213405244502843,12703488575528254373,161788036]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w0,w56,w1,w17,w4],[w13,w31,w0,w108,w4,w3],[w0,w56,w1,w4,w34,w3],[w0,w56,w1,w19,w4,w3],[w0,w208,w33,w4,w5,w3],[w18,w8,w33,w4,w5,w3],[w13,w0,w208,w33,w4,w3],[w18,w13,w8,w33,w4,w3],[w0,w8,w1,w48,w5,w3],[w8,w1,w48,w5,w3],[w7,w0,w2,w33,w5,w3],[w0,w2,w97,w1,w48,w3],[w13,w0,w8,w33,w4,w3],[w13,w8,w33,w4,w3],[w7,w8,w1,w4,w48,w3],[w8,w1,w153,w33,w4,w3],[w7,w0,w2,w1,w153,w33],[w209,w8,w1,w4,w48,w3],[w8,w14,w4,w48,w3],[w0,w2,w1,w48,w34,w3],[w0,w2,w196,w1,w4,w3],[w7,w8,w1,w33,w4,w3],[w7,w0,w2,w33,w19,w3],[w7,w0,w2,w46,w33,w3],[w7,w0,w2,w1,w73,w3],[w7,w0,w2,w196,w1,w3],[w7,w2,w8,w1,w33,w3],[w7,w8,w1,w33,w3],[w0,w2,w1,w129,w5,w3],[w0,w2,w1,w129,w71,w3],[w7,w0,w2,w1,w5,w179],[w130,w0,w2,w1,w5,w3],[w23,w0,w2,w1,w4,w123],[w0,w2,w1,w17,w4,w179],[w0,w2,w1,w275,w4,w3],[w13,w31,w0,w2,w4,w123],[w13,w195,w0,w2,w4,w3],[w0,w2,w1,w19,w4,w179],[w7,w0,w2,w1,w463,w4],[w130,w0,w2,w1,w73,w3],[w42,w130,w0,w2,w1,w3],[w0,w2,w1,w19,w4,w123],[w0,w2,w1,w464,w5,w3],[w13,w0,w2,w288,w4,w3],[w180,w0,w2,w1,w4,w27],[w181,w0,w2,w1,w5,w3],[w18,w31,w8,w4,w5,w3],[w18,w7,w8,w1,w5,w3],[w23,w18,w8,w1,w4,w3],[w18,w8,w1,w4,w27,w3],[w18,w7,w0,w2,w1,w27],[w18,w0,w208,w1,w4,w27],[w0,w2,w1,w17,w465,w4],[w289,w0,w2,w1,w4,w27],[w18,w0,w8,w1,w4,w27],[w18,w8,w1,w4,w27],[w23,w18,w0,w2,w1,w27],[w13,w466,w0,w2,w4,w3],[w18,w13,w31,w8,w4,w3],[w18,w13,w0,w2,w19,w3],[w18,w13,w7,w8,w1,w3],[w8,w1,w290,w4,w3],[w7,w24,w0,w2,w14,w1],[w18,w7,w69,w2,w14,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 236 [5440431136084581419,12699500249479231547,15256458007768315954,16072849163619119337,563496161323990417,15850733284124278111,3475376956353076027,12682224573343986144,4254170826407131603,6859612209492058158,17454803222406081020,2157346290119536644,5730813187397275482,265713030793247218,13998351413521833758,6674862035225161570,16099056054480642527,347050201105613872,4268020124951490603,17351823160445345552,9669055560627916658,13029175082366582031,3408393914555952563,3412667673509967095,13551297125424742647,61707904776203699,17883735862009732528,240]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w18,w7,w0,w2,w14,w19],[w18,w7,w8,w14,w1],[w7,w181,w0,w2,w14,w4],[w18,w8,w1,w4,w34,w3],[w18,w31,w8,w1,w99],[w18,w8,w1,w19,w4,w3],[w24,w0,w2,w1,w19,w3],[w23,w24,w0,w2,w1,w3],[w42,w7,w0,w2,w1,w3],[w18,w85,w0,w2,w19,w3],[w18,w85,w7,w8,w1,w3],[w18,w7,w8,w1,w19,w3],[w23,w18,w0,w2,w46,w3],[w23,w18,w7,w8,w1,w3],[w7,w0,w2,w276,w1,w3],[w18,w7,w8,w46,w1,w3],[w67,w0,w1,w4,w71,w3],[w67,w0,w1,w291,w4,w3],[w67,w210,w0,w1,w4,w3],[w67,w0,w15,w5,w3],[w67,w0,w1,w17,w4],[w0,w2,w1,w467,w72,w3],[w0,w292,w1,w4,w71,w3],[w0,w8,w15,w1,w72,w3],[w0,w2,w15,w71,w3],[w0,w2,w1,w27,w72],[w13,w0,w8,w1,w72,w3],[w0,w8,w1,w4,w71,w3],[w202,w0,w8,w1,w4,w3],[w293,w2,w1,w4,w5,w3],[w0,w8,w1,w203,w4,w3],[w0,w2,w15,w5,w71,w3],[w40,w0,w8,w15,w5,w3],[w53,w40,w0,w2,w5,w3],[w210,w0,w292,w1,w4,w3],[w0,w204,w8,w1,w4,w3],[w40,w0,w8,w1,w17,w4],[w36,w0,w2,w5,w3,w49],[w24,w36,w0,w2,w1,w3],[w197,w0,w2,w5,w3],[w53,w0,w2,w5,w3,w49],[w42,w0,w2,w15,w5,w3],[w42,w0,w2,w15,w3],[w42,w24,w0,w2,w15,w3],[w211,w0,w2,w1,w5,w3],[w7,w0,w2,w14,w5,w49],[w24,w0,w2,w14,w5,w3],[w42,w0,w2,w14,w4,w3],[w0,w2,w294,w4,w5,w3],[w7,w124,w0,w2,w5,w3],[w0,w2,w1,w212,w5,w3],[w24,w0,w2,w73,w5,w3],[w24,w0,w2,w134,w5,w3],[w24,w0,w2,w1,w135,w3],[w468,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w469,w3],[w42,w0,w2,w1,w212,w3],[w24,w0,w2,w1,w27,w3],[w24,w0,w2,w1,w17,w3],[w24,w0,w2,w1,w4,w27],[w24,w0,w2,w1,w27],[w24,w0,w2,w1,w17],[w42,w0,w2,w1,w470,w3],[w471,w0,w2,w1,w213,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 214 [1038132252203055,140371019512676411,4345973834678876987,15047566356595658971,12948081685062463488,13271891682956126707,17955672429250811324,5711969568037293938,2237166070357771504,4264941775381041914,4620118448481219919,8320183719408112880,3997836559916857224,17802994786424287668,18010870593273952038,3427272239235536625,14916342664461489906,18027675873600806392,18428646399997603746,14408097432119800420,12736373242047886447,17362024724056559551,12980970990374798628,7246768644817622081,17487280871446477595,106445230845106]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w7,w0,w2,w1,w213,w3],[w13,w24,w31,w0,w2,w3],[w121,w24,w10,w0,w2,w3],[w42,w13,w124,w0,w2,w3],[w13,w0,w2,w73,w4,w3],[w13,w24,w0,w2,w73,w3],[w24,w0,w2,w1,w158,w3],[w24,w0,w2,w1,w136,w3],[w295,w0,w2,w1,w4,w3],[w0,w2,w1,w472,w4,w3],[w0,w2,w14,w4,w212,w3],[w7,w124,w0,w2,w14,w4],[w0,w2,w14,w19,w4,w49],[w24,w0,w2,w1,w473,w3],[w295,w24,w0,w2,w1,w3],[w42,w24,w0,w2,w14,w3],[w24,w0,w2,w1,w34,w3],[w296,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w474,w3],[w24,w278,w0,w2,w1,w3],[w296,w24,w0,w2,w1,w3],[w121,w24,w31,w0,w2,w3],[w42,w7,w124,w0,w2,w3],[w121,w0,w2,w73,w4,w3],[w0,w2,w1,w17,w73,w4],[w297,w0,w2,w1,w73,w4],[w42,w0,w2,w134,w4,w3],[w121,w24,w0,w2,w73,w3],[w42,w24,w0,w2,w73,w3],[w24,w0,w2,w1,w17,w73],[w297,w24,w0,w2,w1,w73],[w42,w24,w0,w2,w134,w3],[w42,w0,w2,w134,w3],[w0,w32,w1,w54,w5,w3],[w13,w0,w32,w63,w4,w3],[w0,w32,w1,w4,w86,w3],[w64,w0,w32,w1,w4,w3],[w0,w32,w1,w4,w298,w3],[w0,w32,w137,w4,w5,w3],[w0,w32,w84,w1,w4,w3],[w26,w0,w32,w15,w5,w3],[w0,w32,w1,w4,w214,w3],[w132,w0,w32,w1,w4,w3],[w26,w0,w32,w1,w17,w4],[w36,w0,w32,w1,w4,w3],[w0,w32,w15,w5,w3],[w0,w32,w14,w4,w5,w3],[w7,w0,w32,w1,w5,w3],[w0,w32,w1,w4,w135,w3],[w23,w0,w32,w1,w4,w3],[w0,w32,w1,w17,w4,w3],[w0,w32,w1,w17,w4],[w13,w31,w0,w32,w4,w3],[w0,w32,w1,w4,w136,w3],[w7,w0,w32,w14,w1,w4],[w0,w32,w1,w19,w4,w3],[w0,w2,w63,w54,w5,w3],[w64,w0,w2,w1,w54,w3],[w0,w2,w1,w54,w475,w3],[w0,w2,w137,w54,w5,w3],[w64,w0,w2,w1,w476,w3],[w0,w98,w1,w54,w5,w3],[w13,w0,w98,w63,w4,w3],[w0,w98,w1,w4,w86,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 106 [8042336018603110831,14222809290774511461,14201464487754789106,6129926188620837104,1288012978236380428,18113792116022144806,6570667192615630671,1288024833622757323,6016143832398147784,1147547061302775055,14632722871297176253,13280930412704327422,9583033203479489429,6018007243880119260]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w64,w0,w98,w1,w4,w3],[w64,w0,w2,w1,w5,w3],[w0,w8,w1,w54,w5,w3],[w0,w2,w215,w54,w5,w3],[w64,w0,w2,w63,w5,w3],[w0,w2,w14,w54,w5,w3],[w7,w0,w2,w63,w5,w3],[w0,w2,w477,w1,w54,w3],[w13,w0,w8,w63,w4,w3],[w0,w2,w1,w63,w17,w4],[w13,w299,w0,w2,w4,w3],[w0,w2,w215,w4,w86,w3],[w64,w0,w2,w1,w86,w3],[w0,w8,w1,w4,w86,w3],[w300,w299,w0,w2,w4,w3],[w64,w0,w2,w1,w4,w104],[w64,w0,w2,w1,w4,w27],[w64,w0,w8,w1,w4,w3],[w64,w0,w2,w1,w99,w3],[w64,w7,w0,w2,w1,w3],[w0,w2,w1,w54,w158,w3],[w0,w2,w1,w54,w34,w3],[w0,w98,w84,w1,w4,w3],[w26,w0,w2,w84,w5,w3],[w0,w8,w84,w1,w4,w3],[w0,w2,w84,w5,w3],[w26,w36,w0,w2,w5,w3],[w26,w0,w98,w15,w5,w3],[w0,w2,w15,w5,w86,w3],[w301,w0,w2,w15,w5,w3],[w26,w0,w8,w15,w5,w3],[w26,w53,w0,w2,w5,w3],[w0,w98,w1,w4,w214,w3],[w26,w7,w0,w2,w14,w5],[w132,w0,w98,w1,w4,w3],[w132,w0,w8,w1,w4,w3],[w26,w0,w98,w1,w17,w4],[w26,w0,w2,w1,w478,w4],[w26,w0,w8,w1,w17,w4],[w0,w2,w15,w5,w200,w3],[w53,w92,w0,w2,w5,w3],[w36,w0,w302,w2,w5,w3],[w36,w279,w0,w1,w4,w3],[w36,w303,w0,w2,w5,w3],[w36,w0,w479,w2,w5,w3],[w36,w0,w2,w5,w3,w58],[w36,w12,w0,w2,w5,w3],[w36,w0,w8,w5,w3],[w36,w6,w0,w2,w5,w3],[w36,w0,w2,w5,w68,w3],[w25,w36,w0,w2,w5,w3],[w304,w36,w0,w2,w5,w3],[w156,w36,w0,w2,w5,w3],[w8,w15,w5,w68,w3],[w173,w0,w2,w5,w3],[w0,w2,w15,w68,w3,w58],[w154,w0,w2,w15,w5,w3],[w25,w0,w147,w15,w5,w3],[w25,w0,w89,w15,w5,w3],[w0,w89,w15,w5,w3],[w25,w0,w2,w97,w5,w3],[w0,w2,w97,w5,w3],[w0,w2,w15,w5,w3,w155],[w25,w0,w8,w15,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 205 [13484986430253177672,17738867439732740709,15122873272541855005,1292844371904594242,2391285564237672735,17875336498330252354,5402222938618583287,6363583614807039874,2440769538341324824,9737309760291975030,4268155202951389663,2200327134759127944,2346272180467678011,12669221654743706359,17866375599402906232,18103677734854525725,17559871260153756667,5743254670336056072,3440663468103695223,8226090316454637490,15796644758464111071,8295065062641840607,3252125658427735480,2157931336144974735,4909629470546058131,2158560917058006903,124779411]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w25,w8,w15,w5,w3],[w25,w53,w0,w2,w3],[w25,w23,w0,w2,w15,w3],[w0,w2,w30,w5,w3],[w0,w2,w30,w5],[w53,w12,w0,w2,w5,w3],[w53,w0,w8,w5,w3],[w53,w6,w0,w2,w5,w3],[w53,w0,w480,w2,w5,w3],[w156,w53,w0,w2,w5,w3],[w0,w8,w15,w5,w3,w58],[w150,w0,w2,w15,w5,w3],[w304,w0,w2,w15,w3,w58],[w175,w0,w2,w5,w3,w58],[w175,w0,w2,w5,w3],[w122,w0,w2,w15,w5,w3],[w0,w93,w15,w5,w3],[w0,w2,w148,w5,w3],[w23,w0,w8,w15,w5,w3],[w7,w8,w1,w5,w68,w3],[w154,w7,w0,w2,w1,w5],[w8,w1,w4,w68,w3,w58],[w150,w2,w1,w4,w68,w3],[w0,w2,w1,w4,w305,w58],[w122,w2,w1,w4,w68,w3],[w23,w8,w1,w4,w68,w3],[w154,w23,w0,w2,w1,w4],[w0,w89,w1,w48,w5,w3],[w7,w0,w89,w1,w5,w3],[w23,w0,w89,w1,w4,w3],[w0,w147,w1,w48,w5,w3],[w0,w2,w33,w48,w5,w3],[w25,w8,w1,w48,w5,w3],[w7,w0,w2,w1,w5,w155],[w23,w0,w2,w1,w4,w155],[w25,w7,w8,w1,w5,w3],[w25,w23,w8,w1,w4,w3],[w7,w0,w8,w14,w5,w3],[w156,w7,w0,w2,w14,w5],[w7,w0,w69,w2,w14,w5],[w7,w113,w0,w2,w14,w5],[w7,w0,w306,w2,w14,w5],[w7,w12,w0,w2,w14,w5],[w7,w0,w8,w14,w5],[w7,w6,w0,w2,w14,w5],[w62,w0,w8,w1,w5,w3],[w0,w8,w1,w34,w5,w3],[w0,w69,w2,w46,w5,w3],[w109,w0,w2,w182,w5,w3],[w7,w105,w0,w1,w5,w3],[w7,w0,w8,w19,w5,w3],[w0,w216,w2,w182,w5,w3],[w7,w0,w8,w46,w5,w3],[w7,w31,w0,w8,w5,w3],[w62,w157,w0,w2,w5,w3],[w0,w93,w1,w4,w3,w58],[w0,w93,w1,w34,w5,w3],[w0,w481,w1,w34,w5,w3],[w0,w2,w19,w34,w5,w3],[w122,w0,w93,w1,w4,w3],[w23,w482,w0,w1,w4,w3],[w0,w93,w1,w34,w3],[w23,w0,w280,w1,w4,w3],[w23,w0,w8,w1,w34,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 290 [18134585817113287499,18283543422059863035,16078466088852754973,16365502850708403505,18283543424746847775,17475919569779161906,5728070610534208541,5126255196005438710,4908343959037623844,7214194672137264909,969085298840912351,17717859878063436943,16407150258587120669,4289876840078908912,17431396891147857723,4746644659455874077,4746577510601449260,4918566484285275533,4432155903682016290,17431073471659195899,5630696085780971352,1025561729397169656,6573913059402955727,17546551073559998811,13377010631861055920,4447708475613453187,2160043041578799602,1089871675479584549,3169968212656193503,265777506853519403,17560590288225022011,4288486431330914940,986165370437027867,12698752555803183727,826827759701598723,17963770569329183183,12733658824756057373,17565662257878261527,7016]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w106,w0,w2,w1,w27,w3],[w0,w307,w1,w17,w4,w3],[w0,w8,w1,w17,w4,w59],[w171,w0,w2,w1,w27,w39],[w109,w0,w2,w1,w17,w4],[w0,w2,w1,w17,w34],[w7,w0,w8,w1,w4,w27],[w483,w0,w1,w4,w27],[w0,w2,w1,w129,w27],[w205,w0,w8,w1,w17,w4],[w106,w0,w2,w1,w4,w27],[w106,w0,w2,w1,w27],[w133,w0,w484,w1,w4,w27],[w133,w0,w485,w1,w4,w27],[w0,w307,w1,w17,w4],[w0,w2,w1,w17,w183,w4],[w133,w0,w8,w1,w4,w27],[w0,w8,w1,w17,w19,w4],[w171,w0,w2,w1,w27,w34],[w122,w0,w2,w1,w17,w4],[w0,w93,w1,w17,w4],[w23,w0,w8,w1,w17,w4],[w201,w0,w308,w2,w4,w3],[w201,w0,w216,w2,w4,w3],[w7,w206,w0,w8,w1,w3],[w106,w13,w31,w0,w2,w3],[w13,w31,w486,w0,w4,w3],[w0,w487,w2,w1,w4,w3],[w13,w157,w0,w8,w4,w3],[w0,w488,w2,w1,w4,w3],[w13,w0,w8,w19,w4,w3],[w8,w1,w309,w4,w3],[w7,w0,w8,w1,w158,w3],[w217,w0,w2,w1,w310,w3],[w70,w0,w489,w2,w1,w4],[w70,w0,w490,w2,w1,w4],[w70,w0,w8,w1,w4],[w70,w6,w0,w2,w1,w4],[w0,w8,w14,w19,w4,w3],[w156,w0,w2,w14,w19,w4],[w0,w69,w2,w14,w19,w4],[w106,w31,w0,w2,w1,w99],[w7,w105,w0,w14,w1,w4],[w0,w216,w2,w1,w99,w34],[w7,w0,w8,w14,w19,w4],[w8,w1,w311,w4,w3],[w8,w1,w107,w312,w3],[w7,w0,w2,w128,w310,w3],[w70,w0,w69,w2,w1,w4],[w70,w0,w306,w2,w1,w4],[w7,w70,w0,w8,w1,w4],[w491,w2,w1,w4,w3],[w492,w0,w2,w1,w4,w3],[w106,w0,w2,w1,w34,w3],[w0,w493,w2,w1,w4,w3],[w106,w0,w2,w182,w1,w3],[w85,w105,w0,w1,w4,w3],[w105,w0,w1,w19,w4,w3],[w0,w2,w1,w34,w494,w3],[w23,w105,w0,w1,w4,w3],[w105,w0,w46,w1,w4,w3],[w0,w2,w46,w183,w4,w3],[w0,w2,w146,w4,w3],[w85,w0,w8,w19,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 161 [17456787302887688351,8613381616150979208,18262623666258334175,15150355235085209645,12878272884426981572,14967464819046665922,12732458844989172621,5726601056233420720,10330131690630582090,266753847088365817,1889738367402256,12819126904393055083,9435047570304594867,8909333069017567,15256457965580006890,2162769817205470137,17348344915930645762,11104712096241103885,6670660243106552560,18515296175]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w495,w0,w2,w1,w19,w3],[w0,w496,w1,w19,w4,w3],[w7,w0,w8,w1,w34,w3],[w0,w93,w46,w4,w3],[w23,w0,w8,w46,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 181) (nx := s13_x_4) (decHints s13_P 14 [2268584932946992172,18424178925164869498,84]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ (s13_d_5_3 ++ s13_d_5_4))) ++ ((s13_d_5_5 ++ s13_d_5_6) ++ (s13_d_5_7 ++ (s13_d_5_8 ++ s13_d_5_9))))
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 (LevelN_append s13_l_5_3 s13_l_5_4))) (LevelN_append (LevelN_append s13_l_5_5 s13_l_5_6) (LevelN_append s13_l_5_7 (LevelN_append s13_l_5_8 s13_l_5_9))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 581 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w6,w0,w1,w45,w4,w5,w3],[w13,w6,w0,w1,w4,w90,w3],[w6,w0,w14,w45,w4,w3],[w6,w0,w1,w45,w4,w3,w59],[w7,w6,w0,w1,w4,w90,w3],[w7,w6,w0,w1,w90,w3],[w88,w6,w0,w1,w4,w3],[w6,w0,w1,w178,w4,w3],[w6,w0,w14,w1,w4,w90,w3],[w6,w0,w1,w45,w4,w3,w39],[w79,w6,w0,w1,w4,w90,w3],[w7,w6,w0,w1,w45,w4,w3],[w6,w0,w1,w281,w4,w3],[w6,w497,w0,w1,w4,w3],[w7,w6,w0,w282,w1,w3],[w6,w0,w218,w1,w4,w3,w39],[w7,w6,w0,w218,w1,w4,w3],[w6,w0,w15,w1,w4,w3,w131],[w6,w0,w1,w4,w5,w3,w131],[w13,w6,w0,w1,w4,w3,w131],[w283,w6,w0,w1,w4,w3],[w6,w0,w1,w284,w4,w3],[w6,w0,w112,w15,w1,w4,w3],[w6,w0,w112,w1,w4,w5,w3],[w13,w6,w0,w112,w1,w4,w3],[w6,w0,w112,w14,w1,w4,w3],[w7,w6,w0,w112,w1,w4,w3],[w6,w0,w1,w119,w4,w3],[w6,w0,w1,w33,w4,w3],[w18,w6,w0,w1,w4,w5,w3],[w18,w13,w6,w0,w1,w4,w3],[w6,w0,w1,w114,w4,w3],[w6,w40,w0,w15,w1,w4,w3],[w6,w40,w0,w1,w4,w5,w3],[w13,w6,w40,w0,w1,w4,w3],[w6,w0,w1,w63,w4,w3],[w26,w6,w0,w15,w1,w4,w3],[w26,w6,w0,w1,w4,w5,w3],[w26,w13,w6,w0,w1,w4,w3],[w36,w6,w0,w1,w4,w3],[w6,w0,w15,w5,w3],[w6,w0,w1,w4,w5,w94,w3],[w25,w6,w0,w1,w4,w5,w3],[w6,w0,w14,w4,w5,w3],[w6,w0,w1,w4,w5,w3,w59],[w7,w6,w0,w1,w4,w5,w3],[w7,w6,w0,w1,w5,w3],[w6,w0,w1,w4,w135,w3],[w6,w0,w1,w4,w5,w3,w58],[w23,w6,w0,w1,w4,w5,w3],[w23,w6,w0,w1,w4,w3],[w6,w0,w1,w4,w159],[w6,w0,w1,w17,w4,w3],[w6,w0,w1,w17,w4],[w13,w31,w6,w0,w4,w3],[w13,w6,w0,w1,w4,w3,w39],[w13,w7,w6,w0,w1,w4,w3],[w6,w0,w1,w4,w136,w3],[w6,w0,w14,w1,w4,w39],[w7,w6,w0,w14,w1,w4,w3],[w7,w6,w0,w14,w1,w4],[w62,w6,w0,w1,w4,w3],[w6,w0,w1,w128,w4,w3],[w6,w0,w1,w107,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 1089 [11144624785013127832,3102749245327776425,78964281703594139,1215916422439237808,15751344047781839098,13378674601074119164,11082073973448096178,18354923555844524305,9164257270938966978,12180951712057585935,162035619549221786,2209368421588479472,3451710112164344607,1417131578942762481,8011328828080171539,1128762090210909995,1170367080245707769,1112685911936209119,10444181354156259509,18059605844786041840,2591275278476726333,17311735872504455082,12293298567140842422,4464389611336053050,9240805913517672816,9444385876769779611,2209297747188514639,13348407170101365579,11187768348903596729,5458430892496866048,12123432887988010488,17464865388116948799,11173780288949954961,3548256655628350303,11144710299011906216,10424296087819399443,11530644270355835401,16116715191687293214,11618722162390464275,18054940987623702315,12885044305153985235,18050696387141206258,12231546799637178441,18057650723763104169,1383636056703409139,111676297245831955,1383636056715115070,1729496542296879891,4085085778411913905,17487812951912132913,11793153599889152103,4463965743036930714,9183387952999554882,5040605564300694192,13975432840161255299,4332202580321972415,17585988251435631919,3691432833544991551,12685830644496019761,1004321420368397810,2017435824356193029,14263915581957481439,5827520500136801459,4155295457197216242,2198513093833687825,12878193461281397643,1084792158718467714,13294894213855267645,13975998403453880504,3390639566854512635,13399528784462919864,1007200784555761483,4464115280035110671,9835662834133974802,9850137646421052920,16481076284995898155,13309456333069588464,11170258033014716664,342423917880626176,18306992072500681627,15688764887977736306,13382921330873530070,12703305399561852916,1374628858132508420,13261042940222572976,17634864325924798692,3408104217058722621,17356606469004195784,10385206934596871348,17955847678096249145,9231899077225696200,16140388643633859456,16180176413838850640,15902489330863747767,13929401194988516767,4968800496149134338,11177418606449516363,13674915608568503083,12970894538596810180,3620316602101774770,3111059620765802315,18011217000833719195,3142275774730378027,39324093467844491,3110732799892230027,37792272014946792,7875670441866869903,12189884419736032496,6043631817898267561,17324023955761187841,16070165850922961744,9244565123559109203,9195054081712344219,9163500997175869449,284306360617723068,5425477721464573771,12291647977571437355,5426283727775011129,18050146535683851952,3098481697596634173,10717811607997379760,11181030581802502810,16153159256330218395,9154398266036289668,567606972382053559]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w6,w0,w313,w4,w3],[w79,w7,w6,w0,w1,w4],[w7,w6,w498,w0,w1,w4,w3],[w499,w7,w6,w0,w1,w4,w3],[w85,w7,w6,w0,w1,w4,w3],[w7,w6,w0,w1,w19,w4,w3],[w6,w0,w1,w19,w4,w3],[w23,w7,w6,w0,w1,w4,w3],[w7,w6,w0,w46,w1,w4,w3],[w7,w31,w6,w0,w1,w4,w3],[w7,w500,w0,w1,w4,w3],[w7,w0,w2,w1,w243,w3],[w501,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w119,w3],[w502,w0,w2,w1,w4,w3],[w7,w0,w503,w2,w1,w3],[w7,w96,w0,w2,w1,w19,w3],[w504,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w41,w5,w3],[w20,w0,w2,w1,w5,w3],[w0,w2,w1,w160,w4,w5,w3],[w91,w0,w2,w1,w4,w5,w3],[w7,w0,w2,w1,w21,w5,w3],[w23,w0,w2,w1,w21,w4,w3],[w77,w2,w1,w21,w4,w3],[w0,w2,w1,w21,w4,w149],[w0,w2,w1,w17,w21,w4,w3],[w0,w2,w1,w17,w21,w4],[w13,w82,w0,w2,w4,w3],[w13,w31,w0,w2,w4,w41,w3],[w13,w0,w2,w1,w41,w3,w39],[w91,w10,w0,w2,w1,w4,w3],[w219,w2,w1,w21,w4,w3],[w20,w0,w2,w1,w4,w3,w59],[w0,w2,w1,w160,w4,w59],[w62,w0,w2,w1,w21,w4,w3],[w7,w113,w2,w1,w4,w41,w3],[w109,w2,w1,w21,w4,w3],[w0,w2,w1,w19,w4,w41,w3],[w7,w0,w2,w1,w4,w54,w3],[w20,w31,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w4,w505],[w91,w31,w0,w2,w1,w4],[w20,w0,w2,w1,w33,w4,w3],[w25,w20,w0,w2,w1,w4,w3],[w152,w20,w0,w2,w1,w4,w3],[w152,w0,w2,w1,w4,w3],[w20,w0,w2,w1,w4,w3,w104],[w177,w20,w0,w2,w1,w4,w3],[w20,w0,w2,w1,w4,w111,w3],[w0,w2,w1,w506,w4,w3],[w20,w0,w2,w1,w99,w3],[w20,w0,w2,w1,w4,w3,w39],[w20,w7,w0,w2,w1,w4,w3],[w20,w7,w0,w2,w1,w3],[w0,w2,w1,w4,w507,w3],[w0,w2,w1,w160,w4,w39],[w7,w0,w2,w1,w160,w4],[w0,w2,w1,w285,w4,w3],[w91,w7,w0,w2,w1,w4],[w314,w2,w1,w21,w4,w3],[w286,w0,w2,w1,w4,w3],[w62,w0,w2,w1,w4,w41,w3],[w0,w2,w1,w508,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 1020 [13382924273393041536,626809775739952642,21123266964921134,1082746294687609520,13184756046413956278,4755589185202526640,17920655588605610442,14410972674664947634,2878503836380150192,16090256542562822569,5112908769839150403,12857542742486802251,16106196846938622393,4890710532114990609,13380323105651258613,16081097204432318210,5448037363336395347,297874266620859215,4841369737434947616,144790485821838660,5267834507602756896,2157259555671639074,172893832850436737,1953316565508497410,16168560677056946761,7349968403972825633,7384751032071775778,443296665980314114,6071455455819411731,144779447187555909,16080966544039813152,1460331414892323171,13695973870219500353,2904577810109639354,514409845394719007,3879129246631976715,7196598912680655794,1490533567994912586,2819780243581834675,4913679752921919775,10361920727177996835,16081198742514052608,23932117729853008,1166260639494184432,13886760579725194753,3180152857892352706,3980604542495343138,8349404517961444386,14006249675552876068,8349400196817493526,17420424134996653093,288838344913984536,4465078451689813856,17812263452737925303,8349504209300124200,4831899753530455406,17813275088044416308,1155014021942075306,8486752512966870046,8570957499145117457,3523419143358394711,2724169658456568644,6162014414284124439,292205197087954513,2904579995695259829,12781216528742420747,820261444372051473,16092801907550766342,3755426159892164673,2158099525951165359,2244272416798007108,4915469944522808827,4662126162822765459,16102598387421641483,17960882137041950273,16119541908313412282,15284648970698841153,12772563750724407058,8868735674840854768,827267099499170679,16122250414503428198,6823765004364013377,5840020598680521595,1306696860805565265,6410130451815863573,2257743763607056865,13742611031369345265,13338414362065228334,4906505587879803761,8891929777068383745,1588375872226787504,8597967687281280534,1986423000934690998,6427163773453554105,2158703152396721509,10745010236346934661,12941925512162662735,28767253453615333,1604183692630647878,15749015041570048865,16929084957785992155,1986572609187087728,6299517514560564]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w0,w2,w1,w107,w41,w3],[w0,w2,w1,w287,w4,w3],[w7,w0,w2,w19,w21,w4,w3],[w0,w2,w1,w19,w21,w4,w3],[w0,w2,w1,w34,w41,w3],[w7,w0,w2,w46,w21,w4,w3],[w7,w0,w2,w1,w509,w4,w3],[w0,w2,w207,w1,w4,w3],[w0,w56,w1,w4,w48,w3],[w0,w56,w1,w260,w4,w3],[w18,w0,w108,w1,w4,w5,w3],[w18,w13,w0,w108,w1,w4,w3],[w0,w56,w1,w4,w5,w3],[w13,w0,w108,w1,w4,w3],[w7,w0,w108,w1,w4,w3],[w0,w56,w1,w99,w4,w3],[w7,w0,w56,w1,w4,w3],[w18,w0,w2,w33,w4,w5,w3],[w18,w13,w0,w2,w33,w4,w3],[w0,w2,w1,w48,w5,w3],[w13,w0,w2,w33,w4,w3],[w7,w0,w2,w1,w4,w48,w3],[w0,w2,w1,w153,w33,w4,w3],[w0,w2,w1,w153,w4,w3],[w209,w0,w2,w1,w4,w48,w3],[w209,w0,w2,w1,w4,w3],[w0,w2,w14,w4,w48,w3],[w7,w0,w2,w1,w33,w4,w3],[w7,w0,w2,w1,w33,w3],[w0,w2,w1,w176,w4,w3],[w0,w2,w1,w129,w3],[w184,w0,w2,w1,w4,w5,w3],[w0,w2,w1,w4,w5,w3,w123],[w13,w0,w2,w1,w4,w3,w123],[w7,w0,w2,w1,w4,w179],[w130,w0,w2,w1,w4,w3],[w130,w0,w2,w1,w3],[w7,w0,w2,w1,w4,w123],[w0,w2,w1,w288,w4,w3],[w180,w0,w2,w1,w4,w5,w3],[w180,w13,w0,w2,w1,w4,w3],[w0,w2,w1,w220,w4,w5,w3],[w7,w0,w2,w1,w4,w510],[w7,w0,w2,w1,w220,w4],[w18,w31,w0,w2,w4,w5,w3],[w18,w7,w0,w2,w1,w5,w3],[w23,w18,w0,w2,w1,w4,w3],[w18,w0,w2,w1,w4,w27,w3],[w18,w0,w2,w1,w4,w27],[w18,w13,w31,w0,w2,w4,w3],[w18,w13,w7,w0,w2,w1,w3],[w0,w2,w1,w290,w4,w3],[w18,w7,w0,w2,w14,w1],[w7,w181,w0,w2,w1,w4,w3],[w181,w0,w2,w1,w4,w3],[w18,w0,w2,w1,w4,w34,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 1053 [9160360137879910864,302867230172348295,15356703391314412292,4630185420018442720,6000451935798083,8002423606651958274,1239089350224769210,4340508096823226915,2860765650568110559,10655301666090378178,4334907265044165162,7052367684902272011,4385614768548571377,3703178534372218422,1007174157470011718,6599384969096913812,3674963789611921791,6598671966410519520,231008155378296249,3103845783082760254,3552122912583686931,1426668600804726256,10037266521478768915,3167359343542635339,13378667345214373963,5404324727100846770,9922196245252514783,4206889040887892779,16072007816498025233,2162484296680783011,16153009684290182044,15752060981476330449,21111605597799611,9919902831344738379,13836377505641816543,18031835387841486345,4466834015827308619,17525304839954969722,6949580905242424861,3548728655340466655,17447549953919566386,3675068426038250301,2157787180634422770,4929187277216668503,793327454885589111,6848573155964296693,1986572321426710022,2105772049907723,5767703796108473355,1987232302338044383,8587802295424600347,2612616335938146304,802137572622262318,2161290077385126332,18406738502238515255,2157226592834928572,144227467186528056,11832168111897206558,13207922131072039198,18316214470513532423,16175652786803436032,14660405171335429253,17702363448342266847,4994425875844108953,2078444163316110303,16093028594485419827,15267053331816669057,13344468432664745249,7148995237963403697,16072464096781841376,17348400891253641939,6332094408276697084,2962791551272381214,6135347314807888287,1986572609183241814,15300215702138642227,16103892964824375797,17621533509886626003,16092567761612981217,12713679509496743313,3581311684879321904,13200901555633987078,29120719550112608,13420159058308840950,8727402578322906884,159629286665202464,1238527317729280626,11095923761383584531,17571425032198020875,10511397398267343749,17450145800827826357,15057045969261682640,16071980188728992735,13804059575115969251,2471675063146520061,3034845927205643474,16095873142666420103,16120054331564827553,11664282363061204129,295990425456877062,293088018558891060,157068693210136627,3215400833831141888,229122832919818960,1987232352113222998,3919627381061536027,7574485162075086947,1963002704217760735,2159392268909482812,136138]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w18,w31,w0,w2,w1,w99],[w7,w24,w0,w2,w1,w4,w3],[w18,w7,w69,w2,w1,w4,w3],[w18,w0,w2,w1,w19,w4,w3],[w7,w24,w0,w2,w1,w3],[w18,w7,w69,w2,w1,w3],[w18,w85,w7,w0,w2,w1,w3],[w18,w7,w0,w2,w1,w19,w3],[w23,w18,w7,w0,w2,w1,w3],[w18,w7,w0,w2,w46,w1,w3],[w7,w0,w2,w1,w511,w3],[w512,w0,w2,w1,w4,w3],[w513,w0,w2,w1,w4,w3],[w0,w2,w1,w514,w4,w3],[w0,w515,w2,w1,w4,w3],[w516,w0,w2,w1,w4,w3],[w117,w0,w2,w19,w4,w3],[w26,w40,w2,w1,w4,w5,w3],[w67,w0,w1,w114,w4,w3],[w67,w221,w0,w1,w4,w3],[w67,w40,w0,w1,w4,w5,w3],[w67,w0,w15,w1,w4,w3],[w67,w0,w1,w4,w5,w3],[w13,w67,w0,w1,w4,w3],[w67,w0,w14,w1,w4,w3],[w7,w67,w0,w1,w4,w3],[w0,w2,w1,w114,w4,w72,w3],[w221,w0,w2,w1,w4,w72,w3],[w40,w0,w2,w1,w4,w71,w3],[w0,w2,w15,w1,w72,w3],[w0,w2,w1,w114,w4,w5,w3],[w13,w0,w2,w1,w4,w72,w3],[w13,w0,w2,w1,w72,w3],[w0,w2,w14,w114,w4,w3],[w7,w0,w2,w1,w72,w3],[w0,w2,w1,w114,w4,w71,w3],[w0,w2,w1,w4,w71,w3],[w202,w0,w2,w1,w4,w3],[w517,w0,w2,w1,w4,w72,w3],[w40,w0,w2,w1,w291,w4,w3],[w293,w2,w1,w4,w3],[w40,w2,w1,w4,w5,w3,w49],[w0,w2,w1,w203,w4,w3],[w40,w0,w2,w15,w5,w3],[w0,w2,w1,w4,w5,w71,w3],[w518,w0,w2,w1,w4,w5,w3],[w210,w40,w0,w2,w1,w4,w3],[w0,w204,w2,w1,w4,w3],[w40,w0,w2,w1,w17,w4],[w36,w0,w2,w1,w4,w3,w49],[w197,w0,w2,w1,w4,w3],[w0,w2,w15,w5,w3,w49],[w24,w0,w2,w15,w1,w3],[w0,w2,w14,w4,w5,w3,w49],[w7,w0,w2,w1,w5,w3,w49],[w24,w0,w2,w1,w4,w5,w3],[w24,w0,w2,w1,w5,w3],[w0,w2,w1,w4,w135,w3,w49],[w23,w0,w2,w1,w4,w3,w49],[w42,w0,w2,w1,w4,w5,w3],[w42,w0,w2,w1,w4,w3],[w0,w2,w1,w17,w4,w3,w49],[w0,w2,w1,w17,w4,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 1094 [2306438954146132959,5990383498255338754,16139998790836865893,16101420016187863219,6938391155392344721,17348247686277563730,17563869620057296776,78009181972813304,414097154638078075,3106915703642439915,4323299372188283359,7827057269382258165,11885821589082279600,2157442688765768159,10024438489908310139,4923916819806163462,3829504587151960866,13013444753474949905,3368325430607356448,4766094498167067422,5918325872045348437,10500444982238598482,7090167794181911067,13339100457124381254,7225574073313825201,10498375826800771074,16999791471413707300,802246712740922082,11142810659152157788,8895507776369178971,10448377212848436992,8300997481717938523,13200912531306050527,9758160865176289287,827386284593552024,11297411039579540224,8896790125794638490,4155292691803006766,13186547454855050001,538100404506873328,8866213281878678160,49540109955726091,8121972758396184843,3097012650117888,12817073623277221744,2159392972570707902,2237196062289944571,17849747792050221878,15304231433996302219,8320175441163518792,16081261289140171575,3460866468520129473,827267051192059219,50396118483236784,5764619734538743987,8609604880975312757,1986423023465143798,16658387830228873657,5267834508458153233,8377945146004026167,8626494487323074315,13237336804927675895,4094936465025998322,2159438731883189106,826060746773739372,10913405196570467829,4906165345489893659,5169918485139536753,2844233773203530871,2197681987129309042,13313167678565644283,15609278361077512119,3762594742724955512,10895911695189548532,8171655510383729435,8609601972551644228,15855782491119651851,824244455248605663,8890300717702259211,795757658666563083,5675063000042025233,10669396686312576223,14646012482624756507,14323351389396364310,18157330395633155258,15581741676203068363,17014032807936117635,945192682769829044,16139543296266153906,17348090871647286225,488292915773984029,6679344803103838465,2160061922710134261,6541970101466165869,12474393093354689759,13018521413573671154,15933169035030678716,13454051170021809220,18211366883730456842,5716664414071913757,2160249128940937402,6862907549628324861,15122808607626274034,3536183699996532507,16112097218970127865,2536120455840646692,881894042001779627,15081982254422685039,13792492819998359439,13673122752394086603,2504612913427430850,3210119090077770975,7934765079550717110]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w0,w2,w1,w213,w4,w3],[w13,w31,w0,w2,w4,w3,w49],[w13,w124,w0,w2,w4,w3],[w13,w24,w0,w2,w1,w4,w3],[w13,w24,w0,w2,w1,w3],[w0,w2,w1,w4,w136,w3,w49],[w211,w0,w2,w1,w4,w3],[w24,w0,w2,w1,w99,w3],[w7,w0,w2,w14,w1,w4,w49],[w24,w0,w2,w14,w1,w4,w3],[w24,w0,w2,w14,w1,w3],[w0,w2,w1,w19,w4,w3,w49],[w7,w0,w2,w1,w519,w4,w3],[w0,w2,w294,w1,w4,w3],[w7,w0,w2,w315,w4,w3],[w7,w124,w0,w2,w1,w4,w3],[w7,w124,w0,w2,w4,w3],[w121,w24,w0,w2,w1,w4,w3],[w24,w0,w2,w1,w73,w4,w3],[w0,w2,w1,w73,w4,w3],[w42,w24,w0,w2,w1,w4,w3],[w24,w0,w2,w134,w1,w4,w3],[w121,w24,w0,w2,w1,w3],[w24,w0,w2,w1,w73,w3],[w42,w24,w0,w2,w1,w3],[w24,w0,w2,w134,w1,w3],[w0,w32,w1,w63,w4,w3],[w0,w32,w137,w1,w4,w3],[w26,w0,w32,w15,w1,w4,w3],[w26,w0,w32,w1,w4,w5,w3],[w26,w13,w0,w32,w1,w4,w3],[w0,w32,w15,w1,w4,w3],[w0,w32,w1,w4,w5,w3],[w13,w0,w32,w1,w4,w3],[w0,w32,w14,w1,w4,w3],[w7,w0,w32,w1,w4,w3],[w0,w2,w1,w63,w4,w54,w3],[w0,w2,w137,w1,w4,w54,w3],[w26,w0,w2,w1,w54,w5,w3],[w26,w13,w0,w2,w63,w4,w3],[w26,w0,w2,w1,w4,w86,w3],[w26,w64,w0,w2,w1,w4,w3],[w0,w2,w1,w63,w4,w5,w3],[w0,w2,w1,w54,w5,w3],[w13,w0,w2,w63,w4,w3],[w13,w0,w2,w1,w4,w54,w3],[w0,w2,w215,w1,w4,w54,w3],[w0,w2,w1,w63,w4,w86,w3],[w0,w2,w1,w4,w86,w3],[w64,w0,w2,w1,w63,w4,w3],[w64,w0,w2,w1,w4,w3],[w300,w0,w2,w1,w4,w54,w3],[w0,w2,w14,w1,w4,w54,w3],[w7,w0,w2,w1,w63,w4,w3],[w26,w0,w2,w1,w4,w298,w3],[w26,w0,w2,w137,w4,w5,w3],[w26,w92,w2,w1,w4,w5,w3],[w26,w0,w2,w84,w1,w4,w3],[w0,w2,w84,w1,w4,w3],[w26,w36,w0,w2,w1,w4,w3],[w26,w0,w2,w15,w5,w3],[w0,w2,w1,w4,w5,w86,w3],[w301,w0,w2,w1,w4,w5,w3],[w26,w0,w2,w1,w4,w214,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 1044 [10500631522201484476,14001122470724879387,1277919259783908299,18209804686082862260,16081155960030469661,6582872945646553825,16117351014889863873,16095923203595958308,13453400097828400353,13597737395182231386,76749261979632076,6128286854347601329,16275831061062213388,12546448851894067406,17587136116195282418,17623062226633384781,1247889923967495965,13101498347666411878,6707231500103214428,12776729803761212597,6679050392464743189,17722192073206609119,12980766447607377181,16126028792188575228,6128410760691372001,13254620846664761935,1153012006263845068,888716650202791952,16379013910154494693,5875212840703627979,1987582789539595862,310174718378660281,13389728637757616607,2468354517445444955,6135347610443392340,3809953970763639845,16079531782933790206,4464459074776201937,1163140343148109663,16092891254705467649,16163170530040345412,16275827336292947697,16122356635950657012,16126578776142114818,13599846936220192481,2657030440069174806,14835383890206388422,6224259317896036672,4881764891961197279,17510803914477388123,206967401070152989,868311949023188675,7785621725919645867,16081824239326661644,2025509378189030881,13766448727259733772,14426400954910163148,18065540484952034251,6260530955400961995,1225472559069725407,17373393013155356432,13766567231235275979,17940373747617771004,16109127354839536863,900770438060950596,6562027260672017119,18166946250350446001,3700716143469859555,17982851690620994783,1374498734631342125,16135328371735640371,17306758398008087380,3597303059974739325,17306769614327321311,17553047026663031519,3680249247378121005,9841858277461981309,13613447005604483859,3314306093749851628,11137737490602716257,13613393629971138522,9056128956546342892,17679182561374131423,5759148074963542317,16104121678318520283,9042643696063737956,85902700606094828,18358174798778555280,8155444421425182285,1242732772638152061,16069456962938166163,13164549883423087122,14263232013956745718,8524746407895061854,3311911385866362764,4909732337347234866,18015207072206578911,3727629621754008109,9380423313155829235,16109989344859859343,13498733799859420418,3311893771937773070,17603483385785376690,5619967728536004429,18136898769515725639,6150720083061331789,8017646288507166651,3311402802734193990,18168329348136354611,17975237711949480749,3547815486038627117,8421529259091762065,4301519445557240314,16092256458759977814,3695514774482992244,6161819242733972980,14798726318330032863,17003468896984756707,5617498580315812575,5245905076247983223,16090836862167434463,2158555971917598852,14064168731361915439,4793604606747683666,18398295125394989917,17828657991733363245,4818624277574054701,1987270778065006064,12975229187969466809,17927629154118662347,3311227094713979181,1359872756484180036,13484953743271321414,2757011474545263803,13527676348065106939,4818776817240358839,17748111374111472568,16108599576599601887,17961163885267768209,6103341]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w26,w0,w2,w14,w4,w5,w3],[w26,w7,w0,w2,w1,w5,w3],[w26,w0,w2,w1,w4,w135,w3],[w26,w23,w0,w2,w1,w4,w3],[w26,w132,w0,w2,w1,w4,w3],[w132,w0,w2,w1,w4,w3],[w26,w0,w2,w1,w17,w4,w3],[w26,w0,w2,w1,w17,w4],[w26,w13,w31,w0,w2,w4,w3],[w26,w0,w2,w1,w4,w136,w3],[w26,w7,w0,w2,w14,w1,w4],[w7,w211,w0,w2,w1,w4,w3],[w26,w0,w2,w1,w19,w4,w3],[w0,w2,w1,w316,w4,w5,w3],[w13,w0,w2,w1,w4,w520,w3],[w521,w0,w2,w1,w4,w3],[w92,w0,w2,w15,w5,w3],[w0,w2,w1,w4,w5,w200,w3],[w92,w0,w2,w1,w17,w4],[w36,w0,w302,w2,w1,w4,w3],[w36,w303,w0,w2,w1,w4,w3],[w36,w0,w2,w5,w3],[w0,w2,w15,w5,w68,w3],[w25,w0,w2,w15,w5,w3],[w53,w0,w2,w5,w3],[w0,w2,w15,w5,w3,w58],[w23,w0,w2,w15,w5,w3],[w7,w0,w2,w1,w5,w68,w3],[w0,w2,w1,w4,w68,w3,w58],[w23,w0,w2,w1,w4,w68,w3],[w0,w2,w1,w4,w5,w305,w3],[w154,w0,w2,w1,w4,w5,w3],[w25,w0,w89,w1,w4,w5,w3],[w0,w89,w1,w4,w5,w3],[w25,w0,w2,w1,w48,w5,w3],[w0,w2,w1,w4,w5,w3,w155],[w0,w2,w1,w4,w5,w522,w3],[w25,w7,w0,w2,w1,w5,w3],[w25,w23,w0,w2,w1,w4,w3],[w7,w0,w2,w14,w5,w3],[w7,w0,w2,w14,w5],[w219,w0,w2,w1,w4,w5,w3],[w7,w0,w2,w1,w5,w3,w39],[w62,w0,w2,w1,w5,w3],[w109,w0,w2,w1,w4,w5,w3],[w7,w0,w2,w19,w4,w5,w3],[w0,w2,w1,w34,w5,w3],[w7,w0,w69,w2,w1,w5,w3],[w7,w113,w0,w2,w1,w5,w3],[w7,w0,w2,w19,w5,w3],[w7,w0,w2,w46,w5,w3],[w7,w0,w2,w1,w5,w3,w58],[w7,w0,w2,w1,w107,w3],[w7,w31,w0,w2,w5,w3],[w150,w0,w2,w1,w4,w5,w3],[w62,w0,w2,w1,w5,w3,w58],[w23,w0,w2,w1,w4,w3,w58],[w122,w0,w2,w1,w4,w5,w3],[w23,w0,w93,w1,w4,w5,w3],[w0,w93,w1,w4,w5,w3],[w23,w0,w2,w1,w34,w5,w3],[w23,w0,w523,w2,w1,w4,w3],[w23,w122,w0,w2,w1,w4,w3],[w23,w0,w93,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 992 [16297957306315910648,15407341696450278738,17706840020874103286,2159778248827184173,6602609058183765774,12775921791478718273,7220195008380617787,17603358271529164637,13527601502042965037,15856624307941748210,15871017074449793759,12483400042447377119,16098337624185646578,14215832958825463618,18307940812552593290,2374025863596484685,1892320587269739231,4057162871908099429,465692386953125698,1475852157152658529,4746865563847997761,9785039824278652740,8246182036058358744,1526147976659976119,13596562402648973175,7136834005617521328,3657703599995138918,5617168560560321291,12903467004330899009,3312192114612428672,6137835127040767781,3311346540828876578,8040383255149410421,16101130826880835360,8702412398809317057,2478437688027721208,2520885378181742519,18096070497397777147,16139540225032409823,15143096658876112994,4410763430515322355,7362807417772729055,17826423765578248955,9799192198541706797,3054248838645821362,9812828341737837279,7124631036207711298,3312668203240795645,3054248817838841607,17889105986019049951,16105280046746441005,18131271295288115826,4818846409441805869,2899618687874969526,3311960878723817278,16104792151077036663,10893631180713195634,13199472312789950247,2827745319685779679,4466571236708130343,18334963148260835862,9430293554673088301,1563174440252050768,16080153003324292188,13002880443623797859,589394689069115319,3879129246482030347,15505316019476770290,9430428003427954165,8972123593831640852,5425616719732526155,5452818954453279455,7506920056912273166,9812768006042299890,17826055681524379124,7674942852018011213,5164310645031525839,14919019634365987707,16084357534476889469,3468348419255466626,13271534718883206059,3313948797983501067,2469192247432979126,7862712106380853983,2880102538558456543,661456459205322530,2491299284051897847,4120215463334912610,3411808769516167165,15239206842906193446,5931939046339277368,17735845709690978932,2677176810831046957,13484724235848875141,17839566411599579940,16319712597125512409,2604279330153703347,16138915383319923490,12190671143556739218,3310957449729728336,17807904068789473209,5618389988429760813,18271911976427071262,2604525506751767154,2624341201519792763,6135352269179344194,2469192255987406162,5758184116552357218,17381875293599637507,2676390381732683712,11736216961406918436,17381030868618998816,7948282176853973037,826330310994141919,8976143663567124943,3349404282162739145,17346123082421547495,2610449449857526317,17637157999962295118,16090317130016960769,5479554932804728226,16103477804573068059,12690996612683576994,8063856]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w23,w0,w2,w1,w34,w3],[w7,w0,w2,w1,w149],[w7,w0,w2,w1,w4,w159],[w62,w0,w2,w1,w4,w159],[w0,w2,w1,w17,w317,w4,w3],[w133,w0,w2,w1,w4,w27,w3],[w0,w2,w1,w17,w4,w59],[w7,w0,w2,w1,w4,w27],[w205,w0,w2,w1,w17,w4],[w0,w2,w1,w17,w317,w4],[w133,w0,w2,w1,w4,w27],[w524,w0,w2,w1,w17,w4],[w0,w2,w1,w17,w19,w4],[w23,w0,w2,w1,w17,w4],[w7,w206,w0,w2,w1,w3],[w13,w31,w0,w308,w2,w4,w3],[w13,w31,w109,w0,w2,w4,w3],[w13,w525,w0,w2,w1,w4,w3],[w13,w157,w0,w2,w4,w3],[w13,w113,w0,w2,w1,w4,w3],[w13,w0,w2,w19,w4,w3],[w0,w2,w1,w309,w4,w3],[w7,w0,w2,w1,w158,w3],[w217,w0,w2,w1,w3],[w7,w0,w2,w14,w4,w59],[w62,w0,w2,w14,w4,w3],[w70,w0,w2,w1,w4,w3],[w7,w0,w2,w14,w1,w39],[w70,w0,w2,w1,w4,w59],[w70,w0,w2,w1,w4],[w0,w2,w14,w19,w4,w3],[w7,w0,w69,w2,w14,w1,w4],[w7,w113,w0,w2,w14,w1,w4],[w7,w0,w2,w14,w19,w4],[w0,w2,w1,w526,w4,w3],[w0,w2,w1,w19,w4,w3,w39],[w7,w157,w0,w2,w1,w3],[w62,w0,w527,w2,w1,w4,w3],[w0,w2,w1,w311,w4,w3],[w7,w0,w2,w1,w128,w3],[w0,w2,w1,w107,w312,w3],[w7,w0,w2,w128,w3],[w7,w217,w0,w2,w1,w3],[w7,w70,w0,w2,w1,w4],[w79,w7,w0,w69,w2,w1,w4],[w7,w0,w528,w1,w4,w3],[w7,w0,w2,w176,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 1012 [8121858057679276860,2491326922301250338,8244731008312541707,12877675783732487719,5095971076901327542,7374192902943364130,2689812564585918944,13066390929380875781,13791128502479293200,14132265804398119787,5744954787249736634,8850663074713452020,4774587198959734258,12853944194312577547,1119156805200557264,2356546160307604301,6124793097550410850,13885266937650525682,5619859775978254520,2355583767951749727,3111413446757888178,3204226205665644191,15910033369793825550,5616600213082594347,14469147209697799311,7934775963365567666,9837465635413602486,13496431425443246815,15197711394110645435,13527600998640384708,13527604731864995024,2357403244196576432,805067227303119627,8046575700172024843,8350763516062809586,2459736990489271794,3173738278803255819,12745944168538496779,2355982989385399744,16082248626801124063,4638134100116055779,7300342037382291319,16078572077950623534,18791612033535922,6000134867734683520,6134500859863292027,11742505867581604901,3408644600933250082,12889990599379634904,17453409822262119920,18028514204616772125,13338417880247798829,4616477764726432561,3310745734764315147,443079161557700508,12406839090575272734,3128627728910017147,5919619627354499947,9822084023584037,6246582706839377186,1953316565460865570,6077084612620984905,2789230859569202724,821382349607752994,4909738492292891938,6246586339305997652,3310184093683164853,16342487685471340476,991600518665229649,144150512973824735,16315176622823485984,16068884996080545267,949679745872737777,12836424580598997618,1576019897361497264,17442313852882669319,16075930855033290029,12817967322105950674,14551694204810223392,10679211409311998578,10187150842678851867,7306381356438999399,6147419158408733765,13798137057519206,5063768051839640400,1536115695884669369,13165675815035695616,3312907967063570098,9763671497232277629,3128644966539076644,461099499166788395,6796695666341045630,13197432238694850662,382808057677112864,15194981776964047583,16097595039799385642,13390009979261942738,8122710951565000716,12685363814882871051,818716197301452800,51636227320869047,11]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w7,w0,w2,w529,w4,w3],[w184,w69,w2,w1,w4,w3],[w85,w0,w69,w2,w1,w4,w3],[w0,w69,w2,w1,w19,w4,w3],[w23,w0,w69,w2,w1,w4,w3],[w0,w69,w2,w46,w1,w4,w3],[w106,w31,w0,w2,w1,w4,w3],[w318,w113,w2,w1,w4,w3],[w85,w113,w0,w2,w1,w4,w3],[w109,w0,w2,w1,w4,w34,w3],[w23,w109,w0,w2,w1,w4,w3],[w109,w0,w2,w182,w1,w4,w3],[w7,w105,w0,w1,w4,w3],[w7,w0,w2,w1,w183,w4,w3],[w0,w2,w1,w183,w4,w3],[w85,w0,w2,w19,w4,w3],[w0,w2,w1,w19,w530,w4,w3],[w289,w0,w2,w1,w4,w34,w3],[w7,w0,w2,w1,w34,w3],[w0,w2,w1,w19,w4,w3,w58],[w7,w0,w93,w1,w4,w3],[w23,w0,w2,w46,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 581) (nx := s13_x_5) (decHints s13_P 298 [297882025217175555,18352696385127768096,17296951812261155421,3629323025470267997,16126014974011065104,90100920160206802,2923644302517460804,16079380356487022128,3310922939342126802,3096303629241133,16347929160619732464,7079146203788593393,14820733807111123505,15466027367413440332,3310212618930484796,17429738909752535449,26509177612348973,12190663691191976172,4152018670716383,7976460353476765151,1987270708642460383,76682274655121849,2485474583814021724,12896306981443072178,3685597160523111922,10346208646826684972,15266943126950010364,795796731088843555,2457600219189545788,2473883918705353439,1203063986538817035,16100562976659775153,12735303295593135076,13222207564670873783,16193289544333462384,16347821168010437105,17470868005324988599,8776735517]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ s13_d_6_3)) ++ ((s13_d_6_4 ++ s13_d_6_5) ++ (s13_d_6_6 ++ s13_d_6_7)))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 s13_l_6_1) (LevelN_append s13_l_6_2 s13_l_6_3)) (LevelN_append (LevelN_append s13_l_6_4 s13_l_6_5) (LevelN_append s13_l_6_6 s13_l_6_7)))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 444 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w6,w0,w1,w45,w4,w3],[w6,w0,w218,w1,w4,w3],[w6,w0,w1,w4,w3,w131],[w6,w0,w112,w1,w4,w3],[w6,w51,w0,w1,w4,w3],[w18,w6,w0,w1,w4,w3],[w6,w40,w0,w1,w4,w3],[w26,w6,w0,w1,w4,w3],[w6,w0,w15,w1,w4,w3],[w6,w0,w1,w4,w5,w3],[w13,w6,w0,w1,w4,w3],[w6,w0,w14,w1,w4,w3],[w6,w0,w1,w4,w3,w59],[w79,w6,w0,w1,w4,w3],[w7,w6,w0,w1,w4,w3],[w531,w0,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 827 [11140115376112529817,10799943141536751966,10044766565076798361,3312787713171846927,2281812356523211430,18334108101015284389,11068327369387275821,16220577250587807386,13450588723341859227,10052723623210298025,3976107517536864440,13731925569509142347,1088482502854683034,11664471666395661305,11214491487044823691,10275693806300099306,16220577250587810202,18062402820555909803,18252976700296701741,17295863087361838947,1262116265441359661,3594206822382570995,230698650085547827,13297871726015742771,3544744183970496008,3688748859351060275,143571613006181168,16184536253958155795,1369373671673508119,16083261036586857267,6850323447876367490,1576392008428103153,3887507060490821395,3690843789778793267,1126166955842068891,10513756733629772795,3136960243705625227,18108852035719502747,13310415330469427412,17780597444734299016,11208100299937442976,13312481666456402104,10054482674548210104,12748786414635890872,14223176432342544888,13365736812116752823,12361083518049025188,11210579573029896927,2734049183535903563,14121521210143215531,17581559862315944843,8037580829478805387,12795534721832040637,580915924907800569,12153167578013495371,10053031728830974347,17297916655555883215,3312840489724217363,15001379895310936233,10056062624593533370,14492472575735216267,10054764355672388593,17992794872871434379,13306053026039064689,11475722399724040440,1779774244908561586,220403705189505072,10273519490419712075,10259445741585664907,2445913201983371,3441295773462662027,17920332966025784069,320563839116697372,73093377092618542,906032267241500931,10583178637420519563,10511566400665628175,13528460602417312,16199997215481922463,10052177168876566961,338967198765987979,4470019307648628958,11290347993373986143,10017398660744000265,9176630633068687695,11244957268157925560,5832178678204319247,12719273697310907292,12817414967741442830,10583348563079542777,17356826715765064187,10500583001585990066,16581710558069975323,33464822726689]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w0,w2,w1,w119,w4,w3],[w0,w2,w1,w4,w3,w532],[w533,w0,w2,w1,w4,w3],[w7,w96,w0,w2,w1,w3],[w7,w51,w0,w2,w1,w4,w3],[w0,w2,w1,w21,w4,w5,w3],[w13,w0,w2,w1,w4,w41,w3],[w0,w2,w1,w21,w4,w3,w59],[w7,w0,w2,w1,w4,w41,w3],[w20,w0,w2,w1,w4,w3],[w0,w2,w1,w160,w4,w3],[w91,w0,w2,w1,w4,w3],[w0,w2,w14,w1,w4,w41,w3],[w0,w2,w1,w21,w4,w3,w39],[w79,w0,w2,w1,w4,w41,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 921 [3617308568064155555,3472809959681569571,7042101614847076896,17437975614799391518,5774290124257233709,11773239446012293712,3698352702554901040,13432863579480085301,16436829472492283302,7301851107164677209,229966169246050293,16068847907188120489,219041010907611570,12590411111736665603,7052672331462345190,12788816670662434638,3342370079527318194,16169722762077625952,4818889947491281707,3765176345721761908,2307006573221450513,2358190482964787936,382918119838839302,9044783206892062,5384113887667486722,8940229178905873076,2182755272713406408,3076633816138203714,7355261177018084367,140250043674966063,3311026508542439426,2608818274744775131,155726989115003921,14042218337917645535,7357803475393229248,5071731224940537372,14273863155594707522,9256237397664212721,17308534052936315103,2087450248718946333,4882710413163191064,17356074924017467422,1518503682614035766,4928327783665374035,1928349037095886515,201305170836020059,16936614402672898822,9731701270735450335,11253260057433271083,3297443268842966827,5885936343653417058,4702146190054913515,3405443813692510561,16073650686979342043,6809257995394151953,10884621825194456687,14041980375255805921,4249233305249656609,1230835171123600882,9084237160166051348,8660267069520966667,17018523206529583995,13208789207968364043,6704469508417982823,1950535350245998865,17682615609935086993,18136347411698023725,3337922887542619120,1132389168890050895,1288837785101480179,11482795525437136896,2604314399883829122,15145093118847882257,15194917484823200300,51035696756031528,1378139834782972703,1563078588955827987,17743670107948843099,5791487331569741745,1535750633796869893,1373932141825491472,658052350749006683,1004374464604948064,18262341680195887063,9529862140633081613,2162290926322729183,21762]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w7,w0,w2,w1,w21,w4,w3],[w18,w0,w108,w1,w4,w3],[w0,w56,w1,w4,w3],[w18,w0,w2,w1,w33,w4,w3],[w0,w2,w1,w33,w4,w3],[w25,w0,w2,w1,w4,w3],[w18,w0,w2,w261,w1,w4,w3],[w184,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w3,w123],[w180,w0,w2,w1,w4,w3],[w0,w2,w1,w220,w4,w3],[w18,w0,w2,w1,w4,w5,w3],[w18,w13,w0,w2,w1,w4,w3],[w18,w0,w2,w14,w1,w4,w3],[w18,w31,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 903 [12640183678248497427,811926635683917303,2157524049397764075,13741080652778826738,2459001594192530942,17302548480684432384,16135248917249010733,16957689489450466833,6562080016749532405,16083266738886750641,16213859172298596066,17991985932238133745,16797188001816088360,5989216556844716465,4552558718494105483,11665329216610120159,2532117958905967597,7053742725778357300,4225978830062563681,4469278784351087347,14069051373212593571,13561506385860174651,13447426251535090467,787477761751686865,2913592507522757434,3394522432896179714,5787130048035111451,18387619962706326239,10512338442841612032,15220358257342880563,230619486918406974,3020470800007275315,3313017144190033950,225711201243177966,3558234244866089731,1252909604658680366,12914386606024171014,16083273019536650673,17524704494028191297,8784835114869925901,3504656161540109455,6211927693411233840,7757092379713164849,18208534420449209946,278992677740975133,6342158253569627223,6153418539586356191,12804641173542098513,17590483191237647153,16380497227597169459,8055524395166113807,217028411061590217,3473123049325400131,12178219997760300803,291056164806490907,16175648182597911553,2602500044107038194,17854078371915576160,3312329972752332813,4909643971294852127,17600404005333513899,18303719373422059336,10660780634020722701,12349188148406151862,16079651834684970417,4003418759370007889,18074744385675796804,5309652945892558861,17825744588534392687,12768585726018809786,16077850817392416181,17488744950754310225,14296145267373328397,16207037414527885921,4914820133663279233,163260160226078496,9286381751133930496,1309985848105709573,2747864288904720731,15356694324666434080,266061997276070659,1006587566270384899,16087990309569233126,4464475486143122162,12768007314627102064,7462189833327220149,5622322881830449154,11979544759950546,371060768]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w18,w0,w2,w1,w99,w3],[w18,w7,w0,w2,w1,w4,w3],[w18,w7,w0,w2,w1,w3],[w0,w2,w1,w257,w4,w3],[w0,w2,w1,w4,w3,w534],[w0,w535,w2,w1,w4,w3],[w117,w0,w2,w1,w4,w3,w39],[w7,w117,w0,w2,w1,w4,w3],[w26,w40,w2,w1,w4,w3],[w67,w40,w0,w1,w4,w3],[w67,w0,w1,w4,w3],[w40,w0,w2,w1,w114,w4,w3],[w0,w2,w1,w114,w4,w3],[w221,w40,w0,w2,w1,w4,w3],[w40,w2,w1,w4,w3,w49],[w40,w0,w2,w15,w1,w4,w3],[w40,w0,w2,w1,w4,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 874 [432363100031551078,8650837305035083782,17488073315864438240,16581697551970564109,1369945726974373377,12683932100732326271,2157350794091823570,17295327753282789444,13092301671427273638,12710952721324569109,14048528265296003826,7376938980233668331,7354466279380485728,361763537374109190,14047267098247479070,16106594066700876847,3386713957726026081,3453067938605613820,5395626871123553804,1952748120967299345,16316086119515140497,2478745913094454770,4472609352015041106,1841428968607977956,16511604700847640859,1460527603334337890,1952677770138353918,17347410427032179121,1289751435579392573,2586767268073563710,442021314319559456,16069482584412799061,6562080214317271843,9007346361574833,16078044672834356256,1564351269915864161,2450033110496965236,17448634477032713906,13740681828612879901,1229518080749732366,12817647172735840539,6563347613736852277,17823859033079748017,16220658613060351976,3689417723197075519,3692709661010850271,8205401375967818719,16797179461477890933,16102371936996138522,4463074236943956081,16404113084436963171,4482051259493437345,9456982760354957111,1563086633972196099,8205400224533031515,18028700557661797245,3696843103187841955,15971737918624355143,15770791886494345594,18028999419174627245,9021800508204513053,17761972490122461663,4464898877385820189,8574978433610774068,3681048043082427635,2175613655343971831,16389798916632753034,3675749848512404977,220981706940200874,16256289320342848259,16518660160558649213,17836655289623072273,9358329685554094004,8805627399779071803,7383624229993276487,7787589165600792439,13220154483911890807,17831298467791982775,16108469989643698152,17806657294133871985,7246207404168446943,9943246350690677539,12331691537223654899,14964075159830511531,12370080950236473598,801204123257534391,2901]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w13,w40,w0,w2,w1,w4,w3],[w40,w0,w2,w14,w1,w4,w3],[w7,w40,w0,w2,w1,w4,w3],[w0,w2,w15,w1,w4,w3,w49],[w0,w2,w1,w4,w5,w3,w49],[w13,w0,w2,w1,w4,w3,w49],[w0,w2,w14,w1,w4,w3,w49],[w7,w0,w2,w1,w4,w3,w49],[w0,w2,w315,w4,w3],[w24,w0,w2,w1,w4,w3],[w24,w0,w2,w1,w3],[w26,w0,w32,w1,w4,w3],[w0,w32,w1,w4,w3],[w26,w0,w2,w1,w63,w4,w3],[w0,w2,w1,w63,w4,w3],[w26,w0,w2,w137,w1,w4,w3],[w26,w92,w2,w1,w4,w3],[w26,w0,w2,w15,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 936 [1383577556341978164,800505449625792817,8914827349899825239,5148888836823550087,16102451654979997558,8606873561242661456,17482692862596708219,4918265255262700389,2340469104315588464,5764628426920112608,12733171531162956037,816567132312023223,7161023256738332848,12779908505562845363,3098570005161642864,7063626024753037341,6116000445096654768,14196765498060835589,8557134730301093574,17921218959300327276,17680212724980431028,12976015583102642461,10511343995859105484,7830711661534952628,7839472578776355807,3547352950772175327,6563346777253935793,14164348368922855548,6043664802469629114,18065156223786068803,2157879391594239293,12360443597570094713,3125310851259142623,13587886815416332971,1373943892132044282,14612697303957461851,13059869732586149210,17422953698901639620,12499584390539298109,11505795090518608600,11664073086076197962,17420945764389362786,5368915760466461,6155113464459187536,12451234806325097816,12423493973973097157,4464664019122962917,17710956743529067830,1564351269917010461,14651806860330524588,5971938298754113013,17839284976200929365,6818976855534589245,7306340303612774645,16446606380784254821,6135561160040406545,1952616300637233631,16080979832442786225,2161043784431694769,14642703640697050203,2158791986764906006,11664105460328423305,4464576447423315124,15632415549786409910,2159390119480391137,1319367606233325451,14284843362700690686,12817019353041670449,3923725111424660282,18307978001506361139,18352696088705089281,1277212195606079293,17348393509240564126,16092817350796238731,3729507526484295539,16405239028077689374,16083693333653437363,1527618785907126659,16080170584312754523,13970038629482190785,6891617911741438153,3696561647527973683,17433492692918940859,11465913593031750138,11913915412715270586,13223658861220311859,2187546020065058299,18166947674337362655,17497011343460454879,14041965344373274685,16383283958899793740,4548559992485263521,5990733213014932292,6563347001517478707,6398404043793445722,17388773900000556305,3834029142636695961,6320692089849114133,17908797074754729822,2158424867236171643,5454909434979400605,14323290199511776068,12906104020092063222,14245267252511011131,2158732445462804166,845476964646828989]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w26,w0,w2,w1,w4,w5,w3],[w26,w13,w0,w2,w1,w4,w3],[w26,w0,w2,w14,w1,w4,w3],[w26,w7,w0,w2,w1,w4,w3],[w0,w2,w1,w316,w4,w3],[w92,w0,w2,w15,w1,w4,w3],[w92,w0,w2,w1,w4,w5,w3],[w13,w92,w0,w2,w1,w4,w3],[w92,w0,w2,w14,w1,w4,w3],[w7,w92,w0,w2,w1,w4,w3],[w170,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w3,w536],[w36,w0,w2,w1,w4,w3],[w0,w2,w15,w5,w3],[w234,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w5,w68,w3],[w25,w0,w2,w1,w4,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 924 [17927845776564420239,9502384940197403421,13852500174626889202,4464969245788721631,7175324694231506792,16131082394552709686,12839711819350094033,16785251415911824058,13453854466671356843,1048419302916017082,16121685832824316383,17677439835781856403,16275933522524652475,1007354361156975413,5242099716614293748,13527630334886658527,2025609861565118020,13767146812835180819,17484064174066351024,13963327078571915837,16121633285999434865,2159112463169116385,6607983356367582508,3460262412955898965,13092345737584312625,13315936438688896342,17706840212235214683,6242516566151638557,4331889675222562128,6127981157269970421,13480880832240637285,399788731730289119,16077320659663869214,16236981637607191715,1806420221494366538,11808295157059084571,436816036772597258,9833265768123597824,4917956152459008847,1399612844298429559,8607981267581695763,1089299050434726779,2158487047066332023,2407941064261675998,12691173097474219777,1056959512753937402,17428784828364036543,4662721714230033264,1373933337256658753,5789108677079292763,12504369468836540599,2051222427693107060,13067044449809102620,4832557013798029312,16143999780332240964,5787125589941989682,8866315580015842737,12731688586151702539,1203412604079333648,824353737736728593,144871700746515799,6116000447107981323,3766223495869724496,16472253303975162681,11759746570968587877,3692498575901098207,6791967129263682352,3667370877353066982,10584899904991474965,13717981937356329397,17368998317437006916,16076585924530753309,1005503789037558144,8041192496024123544,16080416864117071439,16105067869385046993,9098944563934169472,4556789863738569702,2878327305203228236,2160832678165607807,17887444760753464335,2158038474797893692,16406364895422837343,4148714327062033297,3905804184245909044,3615882930942063923,18066957227380042318,1304550904055969805,2488177755575136546,2932652233678320095,16081245597120050143,16081494310111620081,13831081860175625713,207038901841805866,16081989090017146816,12376769126703429874,18068213204135304978,12908428077841727533,2878326976852663850,12595052291546926,393951]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w0,w2,w14,w4,w5,w3],[w0,w2,w1,w4,w5,w3,w59],[w7,w0,w2,w1,w4,w5,w3],[w7,w0,w2,w1,w5,w3],[w0,w2,w1,w4,w135,w3],[w0,w2,w1,w4,w5,w3,w58],[w0,w2,w1,w4,w3,w58],[w537,w0,w2,w1,w4,w3],[w23,w0,w2,w1,w4,w5,w3],[w23,w0,w2,w1,w4,w3],[w77,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w3,w159],[w0,w2,w1,w4,w159],[w0,w2,w1,w17,w4,w3],[w0,w2,w1,w17,w4],[w13,w31,w0,w2,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 903 [9286295441795481823,12826850071213827068,2181907028646632951,14415451191637082754,4921184540661538376,2461220355040998626,15929020604212192549,12375959923069214496,2442226193093742466,7799658875408475172,8242258463068277647,5936420874220613055,13453535510365627749,3311408551671119354,7638913401699955408,7369055306117174338,16935338842991591277,7113931157893731872,7377573153287856742,803088937159099103,8563314513413156343,1359848567228285549,3310837530155557954,17458189553778443329,18154536773145059073,8206085707332526283,15480884948199986898,207007450520774262,1359843344548045432,16344674573175038547,18055457619747934774,2963846390893719069,4819427552058608411,4783458755283141218,16071112759612589538,13456662645477346545,8973359304067214122,18175954024818143784,16086338641231429106,5900520316028789522,6620329162214345205,3338828348046529326,16511636738952993625,6651621290186116596,13050122559617585966,7297333700290959697,6620385281520780373,2586506691925142302,16117164704898819301,16108469977131501842,2941940933676485138,11520258367460078783,16079151499576485152,10439146171794324977,16319741213246693921,16082550128605536883,10426925149726645522,16090265303201303628,17852212658279390994,11470189010619400749,12889058253446131493,2358689618006800636,14177527667726896204,2860384662868336820,12905939065490530482,5062947499971023665,11759746570968580838,16587659367486230751,2189288310091423283,5899748793023095264,2180115303379250768,6437946617273694315,15942168384736957723,7287437668288649188,1006559210126009685,17302338558199984185,17879822707107883821,4465007341921122573,17488619961180312285,3467193816435338048,17384508033490752479,2157419823191236157,16276001485560602393,3108312633111879158,10668775916189168655,3110651370150435627,3442793193324737551,7074582316116656308,7218817632909069090,17586322627854864270,16079279894170563189,3312085125347276834,4680000940032517810,13992105829628907307,12555459925831200242,16092562929658102500,3312382330187697619,5055144768875038467,7058494685320630084,16275914457376298738,2487341075171082872,467579]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w13,w0,w2,w1,w4,w3,w39],[w13,w7,w0,w2,w1,w4,w3],[w314,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w136,w3],[w0,w2,w14,w4,w3,w59],[w0,w2,w14,w1,w4,w3,w39],[w0,w2,w14,w1,w4,w39],[w7,w0,w2,w14,w1,w4,w3],[w7,w0,w2,w14,w1,w4],[w219,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w4,w3,w39],[w7,w0,w2,w1,w3,w39],[w79,w0,w2,w1,w4,w39],[w7,w0,w2,w1,w4,w3,w59],[w0,w2,w538,w1,w4,w3,w39],[w62,w0,w2,w1,w4,w3,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 851 [7399962512051057136,4819941746216870498,16125410810838471234,13921435012021089936,15613250991847937777,4774457384299275914,7383218820169463730,5479513318126724132,7090526372562480816,16071980523931902573,15602495706560755490,7382598412406826826,7092799320599629302,1960072090348887590,3665706043590161179,221541918019171125,3868379017604211507,11666045558068602419,11028737033148425758,9194395450400104235,8152396185247030816,12838398722810683871,1957819108415381090,3325598449785500343,2189987900209427423,136302078887871010,7718679263247000862,4923529911478879928,16538112777886055925,24046337629826546,13066827866614181973,5931911575983445686,4995972197071123423,384264742464987717,5042502020424064875,5773650044133580832,12856412109002945029,2748697067062520614,3023005581208331810,1085014696439129422,2757366940435153075,3310721063935811766,13975249233817903843,2158841650863017648,2373593514529393582,2752507661098463759,2460938878753384034,3368501078785207797,12700959141555728565,2477650643427991792,3368479358873182818,15077477479909351951,7125379480970719970,4115781958346076642,17529022619434725811,3742277930919867180,2158881268266373987,8815073492867670928,382821240684479199,2788487617050596608,432451144827518911,7112686527987802197,16607961668906517215,16604973084497878534,16623319500204147123,7224582417384697425,6221268672643065190,16527765460630922798,12817335065124347425,5919178329956989062,2842533698754391554,7301783101460655605,384741269171430741,7302680714559564651,1005751213249340962,6148016385824006904,8594759827532567890,3316428495080660564,8454707266259955797,170664126064905717]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w62,w0,w2,w1,w4,w3],[w539,w0,w2,w1,w4,w3],[w0,w2,w1,w128,w4,w3],[w0,w2,w1,w107,w3],[w0,w2,w313,w4,w3],[w79,w31,w0,w2,w4,w3],[w79,w7,w0,w2,w1,w4,w3],[w79,w7,w0,w2,w1,w4],[w184,w7,w0,w2,w1,w4,w3],[w7,w0,w69,w2,w1,w4,w3],[w318,w7,w0,w2,w1,w4,w3],[w7,w113,w0,w2,w1,w4,w3],[w109,w0,w2,w1,w4,w3],[w85,w7,w0,w2,w1,w4,w3],[w7,w0,w2,w1,w19,w4,w3],[w0,w2,w1,w19,w4,w3],[w23,w7,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 979 [7752718159240683312,9207401202291796763,4837674512178037324,14191058989644653652,8222992386134837599,2791193190585401856,17448833190331174763,10605398980732855003,5932738381604680277,3581235932333041255,7220174288445520275,16114780049220244318,11759834534367869840,382839410378532382,1004523778646999782,2307499832040382409,382839370874430210,3110801029364132642,12818963263305493394,16078384081269863766,2185413931804549331,10439203697743554114,16069376535988068109,16105468479083251778,351120552908000656,16793351281914631461,136830152056835568,16466662934620029013,4557068898754903655,351052407337386724,12856519554905751109,9705791001360343223,361874762893252715,4696676438226195125,5095971076900742741,6246586339306066978,2514456808423302837,5787227994253962738,7072096607615235435,16099079423831236358,10439180131917246352,9043302742548239,7721054784453746690,8210182191121378,1027629337345712028,252728773739470624,3674942990793287408,792757465898527243,49539643157738208,6562589086583902943,3310799794157252955,12735261310469726005,12880203610038648496,16135036006183846064,15632416430322884884,18150597145889494374,57153422987621165,8258523280574188336,793107471357968907,1564351493701634833,16999693360320001803,1058481155433264896,12589340926103532289,5617137585214062266,3111434013388365649,5971504081483333661,6153699402279420428,17299134507537858566,3458918446570393149,11039197011863877918,5616942300546593603,16375953643505136529,11023608927758796533,342469688743419835,16077333635957654251,3310347086516135474,1006696041575025429,811812200547224330,2855036212619375138,5617999939517942574,16514121541932271425,18156053140007155467,1058476406775726626,14030960758064406775,3313808059506143929,6967653761039890193,2748644269582939479,16103449529276155687,3969674525011737058,17444477741983290079,16275932216203501511,18166391247968649852,9209798771158948729,16079186725812696263,17807934633533383730,14192903335287378253,2603722041243596610,13740555198965477926,11244128298936765184,7124548424589075167,5616185903841747489,802099088476343121,812387300390288887,12749935848081990267,801836594776907255]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w7,w0,w2,w46,w1,w4,w3],[w7,w31,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 444) (nx := s13_x_6) (decHints s13_P 137 [17908389430750948855,17441073852039244301,9796069019695400493,3053967361786908336,2747804962035309611,5933037749958422002,8217730261134025314,2757368756199688994,814263679868194054,2473958384543550967,6467928486795012866,6967263661756451685,16154145728428450342,2676588937322920817,1317]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (((s13_d_7_0 ++ s13_d_7_1) ++ (s13_d_7_2 ++ (s13_d_7_3 ++ s13_d_7_4))) ++ ((s13_d_7_5 ++ s13_d_7_6) ++ (s13_d_7_7 ++ (s13_d_7_8 ++ s13_d_7_9))))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) (LevelN_append s13_l_7_2 (LevelN_append s13_l_7_3 s13_l_7_4))) (LevelN_append (LevelN_append s13_l_7_5 s13_l_7_6) (LevelN_append s13_l_7_7 (LevelN_append s13_l_7_8 s13_l_7_9))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 149 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w6,w0,w1,w4,w3],[w51,w0,w2,w1,w4,w3],[w0,w2,w1,w21,w4,w3],[w18,w0,w2,w1,w4,w3],[w117,w0,w2,w1,w4,w3],[w40,w0,w2,w1,w4,w3],[w0,w2,w1,w4,w3,w49],[w26,w0,w2,w1,w4,w3],[w92,w0,w2,w1,w4,w3],[w0,w2,w15,w1,w4,w3],[w0,w2,w1,w4,w5,w3],[w13,w0,w2,w1,w4,w3],[w0,w2,w14,w1,w4,w3],[w0,w2,w1,w4,w3,w59],[w79,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 149) (nx := s13_x_7) (decHints s13_P 933 [2159760765609381403,1144751518929517027,1086002886506307344,16641960698616758037,17770962194352632079,4746718111986598941,12990991982003491579,16488837092136927665,4940717365802588403,67858150557076212,2180077781972608020,16454769515009782081,1004831800771647222,6778731151906431322,16220586046689198356,5597768999827279350,1675076372970554943,12173533460141981462,6598167535600466239,10475110730355028383,1095324214853849567,17793919984285823226,1216428271775826931,6995885935138115999,6563533655662334817,16428902079484597777,17727434098546373622,1964049460598673363,4928139716105331860,4891216087720679924,6793083133095919918,6980405645731325938,6564871281835358489,17329644047936254235,8205386224686723909,16241774332647775735,3544667429154459122,12759086917013803313,1250612404429085461,15500823804849512283,1040859241351482463,10389770611930027504,5761790982720393649,5196579274624605680,2157577238009999681,17677615759152247144,9795717392464175366,2247742675659722225,13357922079159487990,17356762596408406449,12101945388145570868,18176312050084279860,5904528490311325271,17429319729525494547,1250617173006987737,17532358309881516379,10511165263953268732,1950535353739965777,17393254781194158481,1900764308486306077,10587997487910290174,2157230060134593615,14929465681489551241,1460364681704165248,17969114452611571188,5278698786036518885,9281778984090199067,1654022734768005860,3372103643961947716,8026687899107806831,17406445543510962938,8286447005705310114,2795834201994971439,4750384679847312585,5708018057826430820,7224963602508275526,2625519377821245919,3094447028920056959,5377824914302847791,16486603228066356041,11664074851536150001,8038203563184889341,17790341470430171389,9664236957364932561,7198033614698671471,9581039999523418852,4927205858776941471,14275834555135816724,17388334333567127332,4734571953187540928,9484444061396861470,16088094013086626788,16434183577240096352,7711481276728839457,4639820476406760911,10732083757087517424,17608219896337659157,13165524428421819228,5066340358864090518,18064465063811762767,17780182801596931947,10339127122259303197,2159015872871210480,5241983538290929570,13969970645668469577,17601406408834976498,17843506947498672220,4635613592065008745,5212190374014976542,17686231625281691518,26153757]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w7,w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 149) (nx := s13_x_7) (decHints s13_P 74 [1527247023763616399,15110096946806520239,3593670406706418097,5490415380489808633,7379324870730839471,2160108459304889885,18248555969458429878,134970483024459392,7053153911974257107,17715066812431268735,9723710382739066698,13969997140722036582,5]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := (s13_d_8_0 ++ s13_d_8_1)
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append s13_l_8_0 s13_l_8_1)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 16 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w0,w2,w1,w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 16) (nx := s13_x_8) (decHints s13_P 29 [9364970455483493915,17523474213788250127,18005870831815638864,11467277560542466022,430445560793600758,559]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def s14_T : Nat := 8570197050210152640
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,4,12),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18446462603027742720,10,[2,5,0,1,3],false) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(18446462603027742720,10,[2,5,0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,12,14,21,34,45,51,57],[2,4,5,15,17,20,25,41,56,59])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,4096,16384,2097152,17179869184,35184372088832,2251799813685248,144115188075855872]
def s14_QM : List Nat := [4,16,32,32768,131072,1048576,33554432,2199023255552,72057594037927936,576460752303423488]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_10 : List (List Nat) := [[w0,w2,w1,w4,w3,w540]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_10 : LevelN true s14_T 10 s14_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [200672]) s14_cfg (LevelN_nil true s14_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 11 := lowSearch s14_B s14_l_10 (by decide +kernel)

def T_raw : Nat := 8570197050210152640
def wit : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s14_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 38) (p3 := 47) (by decide +kernel) (by decide +kernel) s14_B (by change LowN true s14_R s14_T 11; exact s14_L) h hlt

end PEqualNP.Outside.V_meta_130278__k13

theorem PEqualNP.Outside.V_meta_130278__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8570197050210152640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8570197050210152640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130278__k13.upper, PEqualNP.Outside.V_meta_130278__k13.lower⟩
