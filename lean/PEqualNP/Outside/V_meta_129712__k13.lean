import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129712__k13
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
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744069414584320
def w5 : Nat := 17361641481138401520
def w6 : Nat := 18446462598732840960
def w7 : Nat := 3689348814741897216
def w8 : Nat := 18446744073709486080
def w9 : Nat := 18229723555195321596
def w10 : Nat := 1080880403494997760
def w11 : Nat := 18446687778714209484
def w12 : Nat := 18432388630850633676
def w13 : Nat := 281474976645120
def w14 : Nat := 6144129543616877892
def w15 : Nat := 3689292520605548544
def w16 : Nat := 4294901760
def w17 : Nat := 18422818335611355050
def w18 : Nat := 17294086455919964160
def w19 : Nat := 18446742978476179200
def w20 : Nat := 17216961135462248174
def w21 : Nat := 18216212550151634124
def w22 : Nat := 18446744072850558156
def w23 : Nat := 6148895926238069828
def w24 : Nat := 18446687779573189836
def w25 : Nat := 18158790778715962368
def w26 : Nat := 4919131752989213764
def w27 : Nat := 6124988953138320640
def w28 : Nat := 14973571339666640844
def w29 : Nat := 9838263505978427528
def w30 : Nat := 1084258154755919628
def w31 : Nat := 18446650248717314730
def w32 : Nat := 3689348813882916864
def w33 : Nat := 3674993371882992384
def w34 : Nat := 57421771435671756
def w35 : Nat := 3472328296227680304
def w36 : Nat := 217020518514229248
def w37 : Nat := 281255930036172
def w38 : Nat := 216176080698999552
def w39 : Nat := 12288259087233755784
def w40 : Nat := 71776995247915212
def w41 : Nat := 1083695196212432650
def w42 : Nat := 230531523557916672
def w43 : Nat := 225179981368524
def w44 : Nat := 280379743338240
def w45 : Nat := 56294995329024
def w46 : Nat := 14757395259826621644
def w47 : Nat := 14757170083281174528
def w48 : Nat := 12297791852476139656
def w49 : Nat := 18432388630850568192
def w50 : Nat := 262705969688302
def w51 : Nat := 3472328296227667968
def w52 : Nat := 17348130476094714048
def w53 : Nat := 18446462602168762368
def w54 : Nat := 4991190446555546948
def w55 : Nat := 18432107379212222412
def w56 : Nat := 3689292519746568192
def w57 : Nat := 18446650250148948650
def w58 : Nat := 71776119077928960
def w59 : Nat := 18432107379212156928
def w60 : Nat := 18085043209519168250
def w61 : Nat := 18389322302273814528
def w62 : Nat := 18446726485550100480
def w63 : Nat := 18446518893728169984
def w64 : Nat := 18446463474919538892
def w65 : Nat := 723401728380766730
def w66 : Nat := 187647121205930
def w67 : Nat := 18446744070273564672
def w68 : Nat := 4291624908
def w69 : Nat := 13527612320720289792
def w70 : Nat := 18446556058647287040
def w71 : Nat := 12297922842387480490
def w72 : Nat := 14355442858917888
def w73 : Nat := 18062524867779689130
def w74 : Nat := 17651002172490708212
def w75 : Nat := 18446743854662877132
def w76 : Nat := 18226345803934399728
def w77 : Nat := 14699973487531969536
def w78 : Nat := 6148820867675914240
def w79 : Nat := 2459565876494606882
def w80 : Nat := 1152657617789583360
def w81 : Nat := 18389322302273879808
def w82 : Nat := 14757451553962970316
def w83 : Nat := 17197820544983690922
def w84 : Nat := 3684563667122271010
def w85 : Nat := 14757395259823292364
def w86 : Nat := 71777149870080240
def w87 : Nat := 18446727516610621680
def w88 : Nat := 18446742978492890880
def w89 : Nat := 287953294993588224
def w90 : Nat := 12321567108377804800
def w91 : Nat := 225180840348876
def w92 : Nat := 14757451549668016128
def w93 : Nat := 67555025218437360
def w94 : Nat := 18446612720724707464
def w95 : Nat := 1085086035472220160
def w96 : Nat := 18158790778715963136
def w97 : Nat := 5711777382218878788
def w98 : Nat := 14974134298210127822
def w99 : Nat := 9982380893111093896
def w100 : Nat := 18441958926089912302
def w101 : Nat := 18394107449893519172
def w102 : Nat := 18446537658726630468
def w103 : Nat := 15982393049595305420
def w104 : Nat := 13892690936171643084
def w105 : Nat := 1085102528145657600
def w106 : Nat := 6148895926524396612
def w107 : Nat := 47851476196393130
def w108 : Nat := 18442521884633399280
def w109 : Nat := 13455272147882261178
def w110 : Nat := 768438411859724970
def w111 : Nat := 18206079296368868520
def w112 : Nat := 18374967735601659852
def w113 : Nat := 18446686902527511552
def w114 : Nat := 14916149568230969088
def w115 : Nat := 17365019232399323388
def w116 : Nat := 6076574518398440532
def w117 : Nat := 18432107374920597504
def w118 : Nat := 14355228107145216
def w119 : Nat := 18446462598736183296
def w120 : Nat := 13522827173100698538
def w121 : Nat := 12297641736783462400
def w122 : Nat := 4278255360
def w123 : Nat := 18432332555757604044
def w124 : Nat := 1085094865924982792
def w125 : Nat := 12321717517558778060
def w126 : Nat := 6148914618220959044
def w127 : Nat := 6148821158306512964
def w128 : Nat := 18446725308711104238
def w129 : Nat := 14699973487531982592
def w130 : Nat := 3674993371882979328
def w131 : Nat := 14757451334916308940
def w132 : Nat := 18374686483966525440
def w133 : Nat := 18446518897164091392
def w134 : Nat := 12658122850304700330
def w135 : Nat := 6144110851919201348
def w136 : Nat := 3746713415867891712
def w137 : Nat := 14757170082422194176
def w138 : Nat := 17365863605790044400
def w139 : Nat := 868082074056920076
def w140 : Nat := 5787213827046133840
def w141 : Nat := 18377781652132396810
def w142 : Nat := 71776703193481352
def w143 : Nat := 18446515582257868848
def w144 : Nat := 17197820544983695274
def w145 : Nat := 1081092389135503308
def w146 : Nat := 922126094231669964
def w147 : Nat := 17294104044079411200
def w148 : Nat := 17588159447040
def w149 : Nat := 13527612320720333482
def w150 : Nat := 1229782938247299072
def w151 : Nat := 18446687779569847500
def w152 : Nat := 278163506396412
def w153 : Nat := 3746770586177568768
def w154 : Nat := 18389322297992282112
def w155 : Nat := 57421775717204172
def w156 : Nat := 3689573991287291904
def w157 : Nat := 18374910783466294272
def w158 : Nat := 12288221703838402696
def w159 : Nat := 4291611852
def w160 : Nat := 18446462601596108800
def w161 : Nat := 18446462603011031040
def w162 : Nat := 12297829383899119530
def w163 : Nat := 18446462599591821312
def w164 : Nat := 13527593556008217258
def w165 : Nat := 3435973836
def w166 : Nat := 11574427654092267680
def w167 : Nat := 17940362863843014904
def w168 : Nat := 8608349214746279936
def w169 : Nat := 71776849222369450
def w170 : Nat := 71776995251257548
def w171 : Nat := 15987159432502824140
def w172 : Nat := 12321567397571199044
def w173 : Nat := 1098613597614833664
def w174 : Nat := 17351508227355635916
def w175 : Nat := 14916149568230981376
def w176 : Nat := 1138302174930669516
def w177 : Nat := 6124989245200553284
def w178 : Nat := 14974415764596772812
def w179 : Nat := 13455272147882257066
def w180 : Nat := 18229723555195309260
def w181 : Nat := 17524617979477880832
def w182 : Nat := 1152640029630136320
def w183 : Nat := 187649984473770
def w184 : Nat := 18229722472847047680
def w185 : Nat := 57171182026752
def w186 : Nat := 12297848147471477418
def w187 : Nat := 14974415777481870540
def w188 : Nat := 18446463697385423052
def w189 : Nat := 1081724828425326336
def w190 : Nat := 17197820545268907946
def w191 : Nat := 14757170083277832192
def w192 : Nat := 3435986892
def w193 : Nat := 18446744073706196172
def w194 : Nat := 14355224671223808
def w195 : Nat := 18446687778717551820
def w196 : Nat := 3689330049743462946
def w197 : Nat := 3689348595695235840
def w198 : Nat := 18374966855136706560
def w199 : Nat := 1085102528146640640
def w200 : Nat := 18389322083230547712
def w201 : Nat := 14699973488387620608
def w202 : Nat := 18374967950353367040
def w203 : Nat := 18432388629994982604
def w204 : Nat := 18374686483949813760
def w205 : Nat := 3038287259199220266
def w206 : Nat := 70369817935872250
def w207 : Nat := 17506321826814554866
def w208 : Nat := 66992066674950382
def w209 : Nat := 18413248040372076424
def w210 : Nat := 17364456273855836410
def w211 : Nat := 15914838024376868060
def w212 : Nat := 11719107999768421026
def w213 : Nat := 16204214169021509358
def w214 : Nat := 225176545447116
def w215 : Nat := 12297791853048793224
def w216 : Nat := 12297679264776069666
def w217 : Nat := 9838301035402668714
def w218 : Nat := 6148820866244280320
def w219 : Nat := 18350757296957095048
def w220 : Nat := 5136152271503443012
def w221 : Nat := 1095235846353911808
def w222 : Nat := 3732415143318651084
def w223 : Nat := 18446686902527524608
def w224 : Nat := 3529750067663339724
def w225 : Nat := 274442289949901004
def w226 : Nat := 17216923605465362158
def w227 : Nat := 18085032171284790010
def w228 : Nat := 6125175872967169280
def w229 : Nat := 17654379923751630080
def w230 : Nat := 17294100526447525068
def w231 : Nat := 18229723349033745612
def w232 : Nat := 9982943851654589098
def w233 : Nat := 4991471925827290180
def w234 : Nat := 13527556025724995720
def w235 : Nat := 795741901218840576
def w236 : Nat := 17339123139398922400
def w237 : Nat := 12297791853046565000
def w238 : Nat := 17307597460963590144
def w239 : Nat := 1081724841310224384
def w240 : Nat := 3458817291183992832
def w241 : Nat := 4554053137537892352
def w242 : Nat := 216176080698998784
def w243 : Nat := 3473172734042898432
def w244 : Nat := 12297923207465249450
def w245 : Nat := 12297641732488604330
def w246 : Nat := 12249977906276641280
def w247 : Nat := 12297848147471433728
def w248 : Nat := 12297791852476148394
def w249 : Nat := 17361429547038277632
def w250 : Nat := 1085089346689892352
def w251 : Nat := 17361640450330521600
def w252 : Nat := 795741901218843146
def w253 : Nat := 1081724841310228224
def w254 : Nat := 12302614530092673706
def w255 : Nat := 17362485918953631984
def w256 : Nat := 18226345803934400496
def w257 : Nat := 9982943851654580874
def w258 : Nat := 13527612317570695168
def w259 : Nat := 12321755120571187200
def w260 : Nat := 6124988956007159040
def w261 : Nat := 4919131756138808388
def w262 : Nat := 18446743708631760810
def w263 : Nat := 281109898919850
def w264 : Nat := 17221708680643202252
def w265 : Nat := 18446650245854003200
def w266 : Nat := 281251638476748
def w267 : Nat := 14699973488404319232
def w268 : Nat := 18446556350709519684
def w269 : Nat := 12302614530092630016
def w270 : Nat := 6144129546481259844
def w271 : Nat := 18446518674681508608
def w272 : Nat := 18446742974197923840
def w273 : Nat := 14757451334060670924
def w274 : Nat := 3689348818177818624
def w275 : Nat := 18446479091658919680
def w276 : Nat := 18432332551465992192
def w277 : Nat := 18432107378356518912
def w278 : Nat := 18446687779573202892
def w279 : Nat := 18432332555760946380
def w280 : Nat := 71776849216798890
def w281 : Nat := 56075948667648
def w282 : Nat := 17361654727019658492
def w283 : Nat := 6148914326158726400
def w284 : Nat := 14699973488387607552
def w285 : Nat := 18432388630853976012
def w286 : Nat := 57421771439014092
def w287 : Nat := 13527405908887011328
def w288 : Nat := 18422537230001766400
def w289 : Nat := 8589302374813881600
def w290 : Nat := 12297923203170304000
def w291 : Nat := 14700029562624999168
def w292 : Nat := 18432388626559008768
def w293 : Nat := 18389041707765399552
def w294 : Nat := 18432387754677305088
def w295 : Nat := 3689292524041469952
def w296 : Nat := 71776123356119040
def w297 : Nat := 18446462598749552640
def w298 : Nat := 14771750482783227084
def w299 : Nat := 18446744069414636748
def w300 : Nat := 18446518892869189632
def w301 : Nat := 18389322302270537472
def w302 : Nat := 3689292524028165888
def w303 : Nat := 3746714511071182848
def w304 : Nat := 18446744069431296000
def w305 : Nat := 18446744073692839680
def w306 : Nat := 5497853135693827148
def w307 : Nat := 18446550907555369040
def w308 : Nat := 70932776479359228
def w309 : Nat := 278159262022908
def w310 : Nat := 13511005043687472
def w311 : Nat := 14770906264011328764
def w312 : Nat := 3689345503322124336
def w313 : Nat := 12297917687000660730
def w314 : Nat := 264913582878960
def w315 : Nat := 1083132237668945672
def w316 : Nat := 18378907569219370766
def w317 : Nat := 1012762419733073422
def w318 : Nat := 18384537154654240546
def w319 : Nat := 112588272723558
def w320 : Nat := 18374836017531226112
def w321 : Nat := 9838376094251151086
def w322 : Nat := 18446575191300466278
def w323 : Nat := 17361517854799724672
def w324 : Nat := 7378697629483820646
def w325 : Nat := 8608386744170521122
def w326 : Nat := 8608472841084956784
def w327 : Nat := 10344636989198796936
def w328 : Nat := 17216945682169913568
def w329 : Nat := 4919319400110419694
def w330 : Nat := 13527600178847789232
def w331 : Nat := 3399973773903864354
def w332 : Nat := 13889326430589865164
def w333 : Nat := 150117696964744
def w334 : Nat := 18446500132451983906
def w335 : Nat := 12153149036796881064
def w336 : Nat := 2459715994191571626
def w337 : Nat := 1085097073538173450
def w338 : Nat := 14757432788391882478
def w339 : Nat := 14757245141270676548
def w340 : Nat := 12297818344407081120
def w341 : Nat := 11574438692158220970
def w342 : Nat := 12297641735351828480
def w343 : Nat := 4995975594175185988
def w344 : Nat := 228697613257932
def w345 : Nat := 845282253045694464
def w346 : Nat := 8391460049216881732
def w347 : Nat := 17601461820663854148
def w348 : Nat := 18225219886847425772
def w349 : Nat := 4393818587136
def w350 : Nat := 217021600862502912
def w351 : Nat := 18062522522691762312
def w352 : Nat := 1152643547262025728
def w353 : Nat := 3472553476209036492
def w354 : Nat := 217245698495597772
def w355 : Nat := 1152868727243394252
def w356 : Nat := 217020724675805184
def w357 : Nat := 14987926782525557964
def w358 : Nat := 18216216067783523532
def w359 : Nat := 3517631889408
def w360 : Nat := 206414982873088
def w361 : Nat := 12731870419501449216
def w362 : Nat := 4919338167972086852
def w363 : Nat := 12731870419501494448
def w364 : Nat := 18446462603027808204
def w365 : Nat := 65484
def w366 : Nat := 18229498375213953072
def w367 : Nat := 1248904763727413316
def w368 : Nat := 14700030658713996288
def w369 : Nat := 2497847057451721386
def w370 : Nat := 3526372316402430192
def w371 : Nat := 17221708680069434572
def w372 : Nat := 18216212550151621836
def w373 : Nat := 280598789947392
def w374 : Nat := 57702370225619148
def w375 : Nat := 17307597460963651632
def w376 : Nat := 230531523772612608
def w377 : Nat := 17365862574981181440
def w378 : Nat := 6158484768002884676
def w379 : Nat := 12302614311334545544
def w380 : Nat := 14411522240203980
def w381 : Nat := 3689292742225887180
def w382 : Nat := 18374967078461571072
def w383 : Nat := 17578661999652569088
def w384 : Nat := 71833071196582860
def w385 : Nat := 14974414888410074880
def w386 : Nat := 1085103623379025920
def w387 : Nat := 12731870419501490336
def w388 : Nat := 3458817291183980544
def w389 : Nat := 17307597460963651584
def w390 : Nat := 17348130476094714096
def w391 : Nat := 3526372316402417904
def w392 : Nat := 4919281872976757828
def w393 : Nat := 5787390438796185680
def w394 : Nat := 18422817605455773610
def w395 : Nat := 17361654727019655408
def w396 : Nat := 17361429547038339312
def w397 : Nat := 18229710309314067708
def w398 : Nat := 3472540230327742512
def w399 : Nat := 12297922842387458730
def w400 : Nat := 12297642462644185770
def w401 : Nat := 17294087486727843840
def w402 : Nat := 1080880467920490240
def w403 : Nat := 17361641545563894000
def w404 : Nat := 17361640450330521840
def w405 : Nat := 9838394860967528584
def w406 : Nat := 131354989101056
def w407 : Nat := 8102099357864587376
def w408 : Nat := 8574984534393648896
def w409 : Nat := 18446612718720419976
def w410 : Nat := 18446500128729735714
def w411 : Nat := 18446639210482933920
def w412 : Nat := 18446473636967221770
def w413 : Nat := 18446649518561733120
def w414 : Nat := 17316604797659443280
def w415 : Nat := 18446463328888422570
def w416 : Nat := 13889382725787304128
def w417 : Nat := 69540876582912
def w418 : Nat := 868350303152311308
def w419 : Nat := 268229095391232
def w420 : Nat := 14714328930390900480
def w421 : Nat := 3732359287268979660
def w422 : Nat := 281401961152494
def w423 : Nat := 18441958926089846784
def w424 : Nat := 18441677528422612974
def w425 : Nat := 23925669373136076
def w426 : Nat := 18427378598742196224
def w427 : Nat := 18446706470697098700
def w428 : Nat := 2464351024114237440
def w429 : Nat := 15982393050169073100
def w430 : Nat := 6124970264309517516
def w431 : Nat := 13546602501158928384
def w432 : Nat := 18446556060942357760
def w433 : Nat := 8589302374240113920
def w434 : Nat := 15982242640414332160
def w435 : Nat := 6125176965331703040
def w436 : Nat := 3689311211729457408
def w437 : Nat := 17221746283081878732
def w438 : Nat := 8589339977252558080
def w439 : Nat := 1224997791201431808
def w440 : Nat := 9857404097030752460
def w441 : Nat := 3746714291182239948
def w442 : Nat := 3746713414995542016
def w443 : Nat := 18446462600163360768
def w444 : Nat := 12302426807092641792
def w445 : Nat := 6144035795935100928
def w446 : Nat := 12302576927653988488
def w447 : Nat := 14355228107197644
def w448 : Nat := 14636694493986816
def w449 : Nat := 18446462817776173056
def w450 : Nat := 17348130476094652416
def w451 : Nat := 1084258154755915776
def w452 : Nat := 12297791853335120008
def w453 : Nat := 12297642464923615368
def w454 : Nat := 6148821232461807684
def w455 : Nat := 13527405908600684544
def w456 : Nat := 18389041707762057216
def w457 : Nat := 1081724841310031616
def w458 : Nat := 3746713415012253696
def w459 : Nat := 18446742975056904192
def w460 : Nat := 3472328299461476352
def w461 : Nat := 217020518716342272
def w462 : Nat := 4554053136477585408
def w463 : Nat := 18446674584373346508
def w464 : Nat := 13892690937231950028
def w465 : Nat := 12288259086663321736
def w466 : Nat := 6144129543331660868
def w467 : Nat := 18446743854666206412
def w468 : Nat := 14411517948592128
def w469 : Nat := 3689292738789900288
def w470 : Nat := 12297791852478367880
def w471 : Nat := 6148895926239183940
def w472 : Nat := 12288221703840630920
def w473 : Nat := 18446744070559908932
def w474 : Nat := 1085102579686051596
def w475 : Nat := 12297848074455923626
def w476 : Nat := 17365863657329455356
def w477 : Nat := 17578661999652630768
def w478 : Nat := 13889313184910733552
def w479 : Nat := 18446727516357980400
def w480 : Nat := 264917625139440
def w481 : Nat := 187649984430080
def w482 : Nat := 93824992215040
def w483 : Nat := 225179981316096
def w484 : Nat := 14757170078986325196
def w485 : Nat := 264917625077760
def w486 : Nat := 17361658038489968880
def w487 : Nat := 16557351567360
def w488 : Nat := 17361376563513323760
def w489 : Nat := 280379743272960
def w490 : Nat := 18374967954648334080
def w491 : Nat := 1095233372160
def w492 : Nat := 18374686479671688960
def w493 : Nat := 13889313184910721216
def w494 : Nat := 17197820545268903594
def w495 : Nat := 6144129543617992004
def w496 : Nat := 1084258154756116236
def w497 : Nat := 17365019232399519996
def w498 : Nat := 3674993371027354368
def w499 : Nat := 14738310889611001770
def w500 : Nat := 18422818331321958400
def w501 : Nat := 18441902704967994572
def w502 : Nat := 14762180333572836556
def w503 : Nat := 12321755117702348800
def w504 : Nat := 12321717518132545740
def w505 : Nat := 18446650249289959560
def w506 : Nat := 14757451551958674090
def w507 : Nat := 14757320200978148010
def w508 : Nat := 18446687779286863052
def w509 : Nat := 17216923606324333772
def w510 : Nat := 12297791854480444620
def w511 : Nat := 8608443037161553920
def w512 : Nat := 8608405508309975040
def w513 : Nat := 217017211338817536
def w514 : Nat := 18446462598783369216
def w515 : Nat := 18229722472863562752
def w516 : Nat := 18158790778732477692
def w517 : Nat := 18229723555195256832
def w518 : Nat := 3746770585305219072
def w519 : Nat := 18446744070286934016
def w520 : Nat := 14700030654419042304
def w521 : Nat := 18446556353573901636
def w522 : Nat := 12302426809957023744
def w523 : Nat := 12302614457078229674
def w524 : Nat := 14973359357260730112
def w525 : Nat := 18432332555744182272
def w526 : Nat := 14757170083277897472
def w527 : Nat := 18446744070846235716
def w528 : Nat := 12297848144321839104
def w529 : Nat := 6148914690950186052
def w530 : Nat := 71776999529499852
def w531 : Nat := 18446687779556477952
def w532 : Nat := 18374910784338644172
def w533 : Nat := 224304650321664
def w534 : Nat := 1080880406729641932
def w535 : Nat := 18374686483963235532
def w536 : Nat := 225180823650252
def w537 : Nat := 13527593552858578944
def w538 : Nat := 13527612320434006698
def w539 : Nat := 18389322078948950016
def w540 : Nat := 17197839236681367466
def w541 : Nat := 3746714510212202496
def w542 : Nat := 1085089346892005376
def w543 : Nat := 14757450457887342336
def w544 : Nat := 18389322079807930368
def w545 : Nat := 18389098001898405888
def w546 : Nat := 14757451553090633472
def w547 : Nat := 14757394383653306112
def w548 : Nat := 17365863670213570800
def w549 : Nat := 4553983649262010368
def w550 : Nat := 18446462598984499200
def w551 : Nat := 1080863914863820800
def w552 : Nat := 17365863670214492160
def w553 : Nat := 14771750483638865100
def w554 : Nat := 14974415764596969420
def w555 : Nat := 3689292519749910528
def w556 : Nat := 3473172721158008880
def w557 : Nat := 12321754755493440170
def w558 : Nat := 14771750482779884748
def w559 : Nat := 17216961135748574958
def w560 : Nat := 4919131753275540548
def w561 : Nat := 3674937296789975808
def w562 : Nat := 14757451553103989964
def w563 : Nat := 1229764173535182848
def w564 : Nat := 23925373025976320
def w565 : Nat := 3689330050029789730
def w566 : Nat := 18446744072277895850
def w567 : Nat := 18398892232440938240
def w568 : Nat := 18446744070846218240
def w569 : Nat := 6148914689804861440
def w570 : Nat := 18229445395933298688
def w571 : Nat := 4244438268
def w572 : Nat := 18446744072837188608
def w573 : Nat := 14355223815585792
def w574 : Nat := 14771525306237779968
def w575 : Nat := 18229710309516177648
def w576 : Nat := 17361641481340517628
def w577 : Nat := 18374966859428331468
def w578 : Nat := 280375465148160
def w579 : Nat := 18446479095702163200
def w580 : Nat := 17365598692207165440
def w581 : Nat := 18422724877122972330
def w582 : Nat := 6148914326164296960
def w583 : Nat := 3689348595698578176
def w584 : Nat := 12321754755499010730
def w585 : Nat := 71776119061217280
def w586 : Nat := 6148914691236495360
def w587 : Nat := 1085102592571146240
def w588 : Nat := 71777214294589440
def w589 : Nat := 12297829383904668330
def w590 : Nat := 18374966859431673600

def s0_T : Nat := 16918030148870662856
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s0_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 211109453807616750
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64,128,512]
def s1_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 12948046500200494
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 4095 4 12 4096 68736258049 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 264027556895392682
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,128,256,512]
def s4_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 2871555005232042
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[3,4,2,1],true),(3689348814741910323,4,[0,3,2,4],false),(16557098929935,3,[0,3,1],false),(17361641481138401520,4,[0,3,1,4],false),(1085102592571150095,4,[0,1,4,3],false)]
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
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,7,9,12,17,19],[0,2,4,11,14,16,21,23,25,28])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,128,512,4096,131072,524288]
def s5_QM : List Nat := [1,4,16,2048,16384,65536,2097152,8388608,33554432,268435456]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 5 5 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[5,0,1,3,4,6,2]]
def s5_d_3 : List (List Nat) := [[w107,w33,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w107,w2,w5,w0,w3],[w33,w1,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 2 [0]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 2 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 2) (nx := s5_x_4) (decHints s5_P 12 [57463010361617]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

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
def s6_d_2 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13599952493558414524
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128]
def s7_QM : List Nat := [1,2,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_1 : List (List Nat) := [[w306,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w29,w2,w5],[w26,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8,16,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w60,w9],[w65,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w1,w5,w9],[w65,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12306]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 497092393899001574
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[3,1,2],true),(14757395258967641292,3,[3,0,2],true),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(2,[]),(2,[(3,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,32,64,128,512,1024]
def s9_QM : List Nat := [1,8,16,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[4,0,1,6,7,3,2,5,8,10,11]]
def s9_d_2 : List (List Nat) := [[w205,w2,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 1 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w205,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 1) (nx := s9_x_2) (decHints s9_P 1 [3]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w29,w1,w2,w5,w0],[w166,w1,w2,w5,w0],[w65,w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 7 [117793825]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 18 [189874525965652499,1374]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 16928163402653428460
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,16,256,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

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
def s11_d_3 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 16918593107414149834
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 18369895679858244298
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (71777214294589695,5,[1,0,4,2],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (1095216660735,3,[1,0,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(56294136361779,3,[3,0,2],false),(71777214294589695,5,[1,0,4,2],false),(281470681808895,4,[0,2,1,3],false),(3689348814741910323,4,[0,3,2,4],false),(1095216660735,3,[1,0,2],false),(6148914691236517205,4,[1,2,3,4],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,6,7,9,11,12,13,14,21,26,28],[4,5,8,10,16,20,24])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,64,128,512,2048,4096,8192,16384,2097152,67108864,268435456]
def s13_QM : List Nat := [16,32,256,1024,65536,1048576,16777216]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 127 11 7 128 (ofL [72624976668147841,1032]) (ofL [1152921504606846975,131071]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,3,2,5,0,15,6,8,11,12,7,9,10,13,14,4],[16,17,18,19,20]]
def s13_d_4 : List (List Nat) := [[w1,w20,w5,w12,w3],[w50,w1,w2,w5,w0],[w93,w1,w2,w60,w3],[w206,w1,w2,w5,w3],[w1,w2,w5,w0,w307],[w93,w140,w1,w2,w3],[w1,w5,w9,w12,w3],[w308,w1,w2,w5,w3],[w309,w1,w2,w5,w0],[w310,w1,w2,w5,w3],[w1,w2,w52,w5,w3],[w1,w2,w311,w5,w3],[w312,w1,w5,w0,w3],[w86,w1,w2,w5,w3],[w313,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 4 [1028]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 15 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w1,w2,w20,w5,w0,w3],[w1,w2,w5,w60,w0,w3],[w140,w1,w2,w5,w0,w3],[w1,w2,w5,w0,w3,w57],[w1,w2,w5,w9,w0,w3],[w35,w1,w2,w5,w0,w3],[w1,w2,w5,w12,w3],[w93,w1,w2,w5,w3],[w1,w2,w5,w0,w3,w87],[w314,w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 15) (nx := s13_x_4) (decHints s13_P 40 [2499665063656323622,13068110212422324283,11208057284645552214,1203]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 10 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 10) (nx := s13_x_5) (decHints s13_P 38 [2525166856153797475,149762282212561329,527925487086366]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 4485090715960753726
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32]
def s14_QM : List Nat := [1,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3]]
def s14_d_1 : List (List Nat) := [[w2,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w2,w20,w5],[w65,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12321]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 569151087465334758
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(6148914691236517205,3,[1,3,2],false),(12297829382473034410,3,[3,1,2],true),(71777214294589695,4,[2,0,1],false),(3689348814741910323,3,[0,3,2],false),(14757395258967641292,3,[3,0,2],true)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(3,0,1)]),(4,[]),(5,[]),(0,[(1,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,32,64,128,256,512,1024]
def s15_QM : List Nat := [1,8,16,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0,3,2,5,6,4,10,12,8,9,11,19,30,13,14],[15,17,20,21,22,23,18,31,16,37,7,24,25,26]]
def s15_d_3 : List (List Nat) := [[w20,w5,w167,w0],[w315,w1,w2,w0],[w208,w29,w5,w0],[w1,w2,w5,w316],[w41,w1,w2,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 5 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w1,w2,w5,w167,w0],[w1,w2,w5,w0,w209],[w29,w20,w5,w0],[w29,w1,w5,w0,w12],[w65,w2,w20,w5,w0],[w317,w1,w2,w5,w0],[w208,w1,w2,w5,w0],[w1,w2,w5,w207,w0],[w1,w2,w5,w0,w318],[w79,w2,w5,w60,w0],[w107,w26,w2,w5,w0],[w107,w2,w5,w60,w0],[w206,w1,w2,w5,w0],[w1,w2,w5,w0,w141],[w1,w2,w5,w141],[w65,w2,w5,w0,w17],[w41,w1,w2,w5,w0],[w41,w1,w2,w0],[w1,w2,w5,w210,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 5) (nx := s15_x_3) (decHints s15_P 25 [7431133136245951001,448288663651]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 19 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w29,w1,w2,w5,w0],[w1,w2,w20,w5,w0],[w79,w1,w2,w5,w0],[w1,w2,w5,w60,w0],[w65,w1,w2,w5,w0],[w1,w2,w5,w0,w17],[w107,w1,w2,w5,w0],[w1,w2,w5,w0,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 168 [522453437209718784,584958276446913200,10330054469995344,4611722143951335728,3535608379482001515,77259598319531035,9376505113018958853,12336251500089118736,1378016081425342498,1442561592670751763,2450523052868374572,1234304131189190704]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 8 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 8) (nx := s15_x_5) (decHints s15_P 24 [2644653222531938217,1563076418912891313,2]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 465566715463730806
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(1,[]),(2,[]),(1,[(2,0,2)]),(3,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,32,64,512,1024]
def s16_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,0,5,6,3,7,1,4,11,10,8]]
def s16_d_2 : List (List Nat) := [[w1,w211,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 1 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w1,w211,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 1) (nx := s16_x_2) (decHints s16_P 1 [3]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w1,w2,w20,w5,w0],[w1,w2,w5,w60,w0],[w35,w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 7 [118833249]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 18 [732153662550384945,1118]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 30962719891783790
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64]
def s17_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2016]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 7957419012188434030
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64]
def s18_QM : List Nat := [1,16,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 5 3 8 4681 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,3,1]]
def s18_d_1 : List (List Nat) := [[w212,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w166,w1,w2],[w65,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 1) (nx := s18_x_1) (decHints s18_P 1 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 4 [12321]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3454313622836097008
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[2,3,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192]
def s19_QM : List Nat := [1,2,4,8,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2784]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 2083462865970918
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,5,[4,1,3,2],true) := mkSlice (w := 1) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (14757395258967641292,5,[4,0,3,2],true) := mkSlice (w := 2) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (281470681808895,5,[2,3,0,1],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (47851476196393130,3,[4,1,2],true) := mkSlice (w := 1) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (1095216660735,4,[2,0,1],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,5,[4,1,3,2],true),(361700864190383365,3,[1,4,3],false),(23925738098196565,3,[1,4,2],false),(17361641481138401520,5,[0,1,3,4],false),(4222189076152335,4,[4,0,1],false),(1080880403494997760,4,[0,1,4],false),(1085102592571150095,6,[0,1,4,3],false),(17294086455919964160,4,[0,1,4],false),(71777214294589695,7,[0,1,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(14757395258967641292,5,[4,0,3,2],true),(281470681808895,5,[2,3,0,1],false),(264913582878960,4,[0,1,3],false),(47851476196393130,3,[4,1,2],true),(3689348814741910323,4,[0,2,3,4],false),(1095216660735,4,[2,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_15
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(8,[(0,0,1),(1,4,3)]),(8,[(0,0,1),(1,0,1)]),(5,[(1,1,2)]),(8,[(0,0,1),(1,1,3)]),(8,[(1,0,1),(2,4,3)]),(8,[(2,0,1),(1,4,3)]),(5,[(2,0,2)]),(8,[(2,0,3),(3,0,1)]),(15,[]),(6,[(1,1,2)]),(6,[(1,0,2)]),(8,[(0,0,1)]),(8,[(1,0,1)]),(6,[(1,0,1)]),(8,[(2,0,1)]),(8,[(2,0,3)]),(8,[(1,0,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[0]],[1,2,5,6,7,9,10,13,14,16,17,18],[0,3,4,8,11,15,19,20,21,22,23,24,25,26,29])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,32,64,128,512,1024,8192,16384,65536,131072,262144]
def s20_QM : List Nat := [1,8,16,256,2048,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,536870912]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 32 32 32767 12 15 32768 (ofL [35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,10,6,3,11,12,5,9,8,23,1,2,4,14,7,42],[15,32,33,34,36,46,30,35,38,40,41,45,47,13,26,27],[31,37,39,43,48,16,29,44,19,51,50,57,25,61,17,18],[49,52,53,54,20,55,22,59,60,92,94,63,62,71,28,75],[21,88,58,24,93,95,89,91,72,79,82,83,84,86,87,56],[80,97,64,65,99,81]]
def s20_d_3 : List (List Nat) := [[w50,w124,w29,w0],[w50,w142,w29,w5],[w50,w29,w108,w88],[w50,w93,w58,w29],[w50,w86,w29,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 5 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w50,w29,w5,w0,w94],[w319,w29,w5,w0,w3],[w124,w29,w20,w0,w3],[w142,w29,w20,w5,w3],[w124,w1,w2,w320,w3],[w29,w321,w5,w0,w3],[w50,w168,w29,w5,w0],[w29,w5,w0,w3,w322],[w50,w29,w0,w108,w3],[w50,w93,w29,w0,w3],[w50,w29,w5,w0,w87],[w50,w95,w29,w5,w0],[w50,w29,w5,w0,w88],[w50,w58,w29,w5,w0],[w86,w29,w20,w5,w3],[w29,w213,w5,w0,w3],[w50,w86,w1,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 5) (nx := s20_x_3) (decHints s20_P 11 [10059857992593668971,10197963]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 17 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w29,w20,w5,w0,w3,w94],[w124,w29,w1,w2,w0,w3],[w142,w29,w1,w2,w5,w3],[w1,w2,w323,w0,w3,w94],[w124,w1,w2,w0,w3,w94],[w142,w1,w2,w5,w3,w94],[w168,w29,w20,w5,w0,w3],[w324,w29,w5,w0,w3],[w50,w29,w5,w0,w3],[w29,w20,w5,w0,w3,w87],[w95,w29,w20,w5,w0,w3],[w325,w29,w2,w5,w0,w3],[w29,w5,w0,w3,w57,w24],[w66,w29,w5,w0,w3,w24],[w66,w214,w29,w5,w0,w3],[w326,w1,w2,w5,w0,w3],[w86,w29,w1,w2,w5,w3],[w327,w1,w2,w5,w0,w3],[w50,w1,w2,w5,w0,w87],[w50,w95,w1,w2,w5,w0],[w1,w2,w328,w5,w0,w3],[w86,w1,w2,w20,w5,w3],[w1,w2,w213,w5,w0,w3],[w66,w329,w2,w5,w0,w3],[w1,w330,w2,w5,w0,w3],[w86,w79,w1,w2,w5,w3],[w331,w1,w2,w5,w0,w3],[w79,w1,w332,w5,w0,w3],[w215,w2,w5,w0,w3,w57],[w169,w1,w2,w5,w3,w24],[w216,w2,w5,w0,w3,w57],[w66,w170,w1,w2,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 17) (nx := s20_x_4) (decHints s20_P 73 [14667039861910253675,7783265257898795443,7827457412314169563,10109450778980319355,630997263669988556,2775249928715304976,3198059061233622091,950]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 32 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w29,w1,w2,w5,w0,w3,w94],[w1,w2,w5,w0,w3,w94],[w333,w1,w2,w5,w0,w3],[w168,w29,w1,w2,w5,w0,w3],[w29,w20,w5,w0,w3],[w29,w1,w5,w0,w3,w24],[w66,w29,w2,w5,w0,w3],[w29,w1,w2,w5,w0,w3,w87],[w95,w29,w1,w2,w5,w0,w3],[w50,w1,w2,w5,w0,w3],[w1,w2,w20,w5,w0,w3,w87],[w95,w1,w2,w20,w5,w0,w3],[w1,w2,w5,w0,w3,w334],[w66,w26,w2,w5,w0,w3],[w79,w1,w2,w5,w0,w3,w87],[w95,w79,w1,w2,w5,w0,w3],[w335,w1,w2,w5,w0,w3],[w212,w1,w2,w5,w0,w3],[w336,w1,w2,w5,w0,w3],[w1,w2,w5,w0,w3,w57,w24],[w66,w1,w2,w5,w0,w3,w24],[w215,w1,w2,w5,w0,w3],[w337,w1,w2,w0,w3],[w169,w1,w2,w5,w3],[w66,w1,w2,w338,w5,w0,w3],[w66,w1,w339,w2,w5,w0,w3],[w216,w1,w2,w5,w0,w3],[w66,w214,w1,w2,w5,w0,w3],[w1,w171,w5,w0,w3],[w217,w1,w2,w5,w0,w3],[w217,w2,w5,w0,w3],[w340,w1,w2,w5,w0,w3],[w86,w1,w2,w5,w3],[w341,w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 32) (nx := s20_x_5) (decHints s20_P 622 [13238895339080430711,72817013245311152,11183056672889615793,8533310191381624243,13094082223428217646,195866400094444448,7741889019377250428,14604237498803424695,13887624283414044858,13925398619983532314,12817611007597805772,5899839831631008786,4182624748170408117,3878615279367631730,2166759509310772999,16207065278463877938,13676815035300430097,15712846607154255,8104070431431084941,9449442458628788496,391813240777152134,6985419188022019343,1314155072714771723,6145274400936567297,158535511065178388,13206054418583196192,12684181870929597234,3130283320798229282,17081551718906632533,13335038483745833201,11560951420556476677,9381877706147237781,11580968032014108774,16409393343823229408,16194488925278641745,1665885052163661417,20115584407586603,3130020468799714084,8082571619199578383,6792996028344557739,326062523403014161,4692260331258503488,16221475377326973333,1257407975830475081,3675536007532589611,7053590698436834133,16406878252372701622,8350627115949039185,2306553740992326417,266631824131997943]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 34 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w29,w1,w2,w5,w0,w3],[w1,w2,w20,w5,w0,w3],[w79,w1,w2,w5,w0,w3],[w1,w2,w5,w60,w0,w3],[w65,w1,w2,w5,w0,w3],[w342,w1,w2,w5,w0,w3],[w1,w2,w5,w0,w3,w57],[w66,w1,w2,w5,w0,w3],[w15,w1,w2,w5,w0,w3],[w1,w2,w5,w0,w3,w87],[w95,w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 34) (nx := s20_x_6) (decHints s20_P 703 [9739657867044061457,13221279085922514443,8101976939494919352,3102337070428876912,13168854144689836721,11579821426963763442,1153977807802382972,9180991082979483,18155548323094576,3527094646448590768,1495974367111352139,9304737207828874177,1445968570910576993,8102099357864631809,13595183969096146448,13550130659785882123,2330014870946062816,1974295254545788958,36114709820350949,13122082282875682912,2314622820873806433,3698356357597201184,122197532448589635,13141980771954001158,1973055328662724177,4692541085317837894,595678326883042114,2543191954228992,16509705753478562884,16165072869592548753,2113627821032080834,2234948693186168265,4995706834453081603,11045306991240028192,12730838353076291588,943244772673602571,8506043135593621485,507788613472225430,16160054246657033557,15480169049755048513,10684038443957967180,1093548984758296905,1592042332819168785,4749360619059222545,8961676801433395486,1974295302934342475,16285916765495706964,3899893343105474993,4837489294880879409,17538005631183831478,4044003973977481841,7170613691227910451,11669328899571090227,16293532753451954658,2531619208117203505,8122409790]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 11 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 11) (nx := s20_x_7) (decHints s20_P 32 [16729109763745086315,9375556741687523009,18096563827953736734,2000050]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 17025095746485308
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,11,13,14,19,21],[0,6,9,15,17,27,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,2048,8192,16384,524288,2097152]
def s21_QM : List Nat := [1,64,512,32768,131072,134217728,536870912,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 6 8 256 1103823438081 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [135136]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 4070898853115510
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,7,[0,1,4,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[1,2,4,12,13,14,17,18,19],[0,3,8,15,16,20,23,25,26,27,29])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,16,4096,8192,16384,131072,262144,524288]
def s22_QM : List Nat := [1,8,256,32768,65536,1048576,8388608,33554432,67108864,134217728,536870912]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [110560]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 1688875630460934
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4]
def s23_QM : List Nat := [1,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 16383 2 14 16384 16385 268435455 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w1,w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [2784]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 472446402670
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,3,5,6],[0,7,9,10,13,17,18,21])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32,64]
def s24_QM : List Nat := [1,128,512,1024,8192,131072,262144,2097152]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 5 8 256 4311810305 1099511627775 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [16352]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 7103875909238
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,17,18,20,25])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,32,64,512,1024]
def s25_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,131072,262144,1048576,33554432]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 7035156432486
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s23_B s23_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,5,6,9,10],[0,3,4,11,13,14,17,22,25])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,32,64,512,1024]
def s26_QM : List Nat := [1,8,16,2048,8192,16384,131072,4194304,33554432]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 5 9 512 68853957121 35184372088831 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2784]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 72061403732049988
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,24,28),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (281470681808895,6,[5,0,2,1,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1229782938247303441,6,[4,5,3,2],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18446462603027742720,7,[5,1,3,2,0],true) := mkSlice (w := 16) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18446744069414584320,7,[4,1,3,2,0],true) := mkSlice (w := 32) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (361700864190383365,7,[4,5,3,1],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (67555025218437360,6,[4,5,1,0],false) := mkSlice (w := 4) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (2449995581255328256,4,[4,5,2],false) := mkSlice (w := 9) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (1407396358717445,4,[1,4,5],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (72340172838076673,4,[3,4,5],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (1085102592571150095,9,[4,5,3,0,1],false) := mkSlice (w := 0) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (4222189076152335,6,[4,5,1,0],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (3689348814741910323,7,[0,4,5,3,2],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (2314885530818453536,4,[4,5,3],false) := mkSlice (w := 5) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (2814792717434890,4,[4,5,1],false) := mkSlice (w := 1) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (6148914691236517205,8,[4,5,1,2,3],false) := mkSlice (w := 0) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (18374966859414961920,6,[4,5,0,1,2],false) := mkSlice (w := 8) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (17361641481138401520,7,[4,5,1,0,3],false) := mkSlice (w := 4) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (1157442765409226768,4,[4,5,3],false) := mkSlice (w := 4) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SliceProp true s27_R s27_T (720586935663331840,4,[4,5,1],false) := mkSlice (w := 9) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_19 : SliceProp true s27_R s27_T (12297829382473034410,6,[4,5,2,3,1],false) := mkSlice (w := 1) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_20 : SliceProp true s27_R s27_T (4294967295,6,[4,0,2,1,3],false) := mkSlice (w := 0) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_21 : SliceProp true s27_R s27_T (216176080698999552,4,[4,5,0],false) := mkSlice (w := 8) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_22 : SliceProp true s27_R s27_T (22518341739479120,4,[1,4,5],false) := mkSlice (w := 4) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_23 : SliceProp true s27_R s27_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(281470681808895,6,[5,0,2,1,3],false),(1229782938247303441,6,[4,5,3,2],false),(18446462603027742720,7,[5,1,3,2,0],true),(18446744069414584320,7,[4,1,3,2,0],true),(361700864190383365,7,[4,5,3,1],false),(67555025218437360,6,[4,5,1,0],false),(2449995581255328256,4,[4,5,2],false),(1407396358717445,4,[1,4,5],false),(72340172838076673,4,[3,4,5],false),(1085102592571150095,9,[4,5,3,0,1],false),(4222189076152335,6,[4,5,1,0],false),(3689348814741910323,7,[0,4,5,3,2],false),(2314885530818453536,4,[4,5,3],false),(2814792717434890,4,[4,5,1],false),(6148914691236517205,8,[4,5,1,2,3],false),(18374966859414961920,6,[4,5,0,1,2],false),(17361641481138401520,7,[4,5,1,0,3],false),(1157442765409226768,4,[4,5,3],false),(720586935663331840,4,[4,5,1],false),(12297829382473034410,6,[4,5,2,3,1],false),(4294967295,6,[4,0,2,1,3],false),(216176080698999552,4,[4,5,0],false),(22518341739479120,4,[1,4,5],false),(45036683478958240,4,[4,5,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_23
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3),(0,5,4)]),(1,[(0,0,1),(1,0,1)]),(2,[(0,2,3),(1,5,1)]),(2,[(1,1,2),(2,5,4)]),(3,[(1,0,1),(2,5,4)]),(0,[(2,0,3),(3,1,3)]),(2,[]),(2,[(1,1,3),(0,1,4)]),(4,[(0,0,1),(1,0,1)]),(0,[(0,2,4),(1,1,4)]),(5,[(0,0,1),(1,0,1)]),(0,[(1,1,4)]),(6,[]),(7,[]),(8,[]),(9,[(0,0,1),(1,0,1)]),(0,[(0,2,4),(1,5,3)]),(2,[(3,1,2),(0,5,3)]),(10,[(0,0,1),(1,0,1)]),(2,[(2,2,3),(1,5,1)]),(11,[(0,1,2),(1,1,2)]),(4,[]),(10,[]),(12,[]),(3,[(2,1,2),(1,1,3)]),(2,[(3,1,2),(2,5,3)]),(0,[(0,1,3)]),(0,[(2,1,4)]),(13,[]),(3,[(1,1,3),(3,0,1)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(3,[(1,1,3),(1,0,1)]),(0,[(0,1,3),(1,5,4)]),(0,[(0,2,4),(3,5,0)]),(11,[(0,1,2)]),(14,[]),(4,[(0,0,1),(1,4,3)]),(4,[(1,0,1),(2,4,3)]),(15,[]),(9,[]),(16,[]),(0,[]),(1,[(0,0,1)]),(0,[(3,1,3)]),(2,[(2,1,4)]),(17,[]),(11,[]),(10,[(0,0,1),(1,4,2)]),(3,[(2,1,4),(1,5,3)]),(18,[]),(2,[(2,2,3)]),(14,[(0,0,1),(1,0,1)]),(2,[(0,1,4)]),(3,[(1,1,4)]),(1,[]),(4,[(0,0,1)]),(4,[(1,0,1)]),(5,[]),(4,[(2,0,1)]),(5,[(0,0,1),(1,4,2)]),(2,[(1,2,4),(2,5,1)]),(19,[]),(3,[]),(2,[(1,2,4),(2,5,3)]),(3,[(1,2,4),(2,5,3)]),(20,[(1,0,3)]),(20,[(2,0,3)]),(5,[(0,0,1)]),(5,[(0,0,1),(3,4,2)]),(3,[(2,2,4),(1,5,0)]),(9,[(0,0,1),(1,1,4)]),(2,[(1,1,3),(1,1,2)]),(9,[(1,1,4),(0,5,0)]),(9,[(0,0,1),(2,5,4)]),(9,[(2,1,4),(3,5,0)]),(3,[(1,1,3),(1,1,2)]),(9,[(2,0,4),(0,0,1)]),(9,[(2,0,1),(2,1,4)]),(21,[]),(20,[(1,2,3),(0,5,4)]),(9,[(0,0,1),(1,5,4)]),(9,[(1,0,1),(2,5,4)]),(11,[(1,1,2),(0,5,3)]),(1,[(2,0,1)]),(9,[(2,0,1),(1,5,4)]),(9,[(0,0,1)]),(2,[(1,1,3),(1,0,1)]),(2,[(1,1,3),(3,0,1)]),(1,[(3,0,1)]),(2,[(1,1,3),(0,5,2)]),(3,[(1,1,3),(0,5,2)]),(3,[(3,1,2),(2,5,3)]),(9,[(1,0,1),(1,5,4)]),(10,[(1,0,1)]),(0,[(1,2,3)]),(3,[(0,1,2),(1,5,4)]),(3,[(0,1,2),(1,5,3)]),(3,[(0,1,2),(1,5,0)]),(20,[(3,1,3)]),(3,[(1,1,2),(2,5,4)]),(2,[(1,1,2),(2,5,3)]),(2,[(1,1,2)]),(3,[(1,1,2),(2,5,3)]),(3,[(2,1,2)]),(3,[(2,1,2),(1,5,3)]),(3,[(0,1,2)]),(2,[(1,0,1),(2,5,4)]),(2,[(2,2,3),(1,0,2)]),(2,[(3,0,2),(2,2,3)]),(20,[(0,1,3)]),(3,[(1,0,2),(2,5,3)]),(2,[(3,0,2),(1,5,4)]),(0,[(3,2,4)]),(20,[(1,1,4)]),(20,[]),(2,[(0,2,3)]),(3,[(2,2,3),(1,5,1)]),(4,[(0,0,1),(1,4,2)]),(20,[(3,2,4)]),(0,[(0,2,4)]),(22,[(1,0,2)]),(22,[(2,0,2)]),(3,[(1,0,1)]),(0,[(1,0,3)]),(3,[(2,0,1)]),(2,[(3,0,1),(1,5,3)]),(2,[(0,0,1)]),(2,[(3,1,4)]),(2,[(3,1,2)]),(3,[(1,0,4)]),(2,[(3,0,4)]),(2,[(3,0,1)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(0,[(2,2,3)]),(11,[(1,1,2)]),(9,[(1,0,1)]),(5,[(1,0,1)]),(9,[(2,0,1)]),(5,[(2,0,1)]),(1,[(1,0,1)]),(2,[(1,1,4)]),(10,[(0,0,1)]),(2,[(2,1,4),(1,5,3)]),(10,[(2,0,1)]),(3,[(2,2,3)]),(3,[(2,1,4)]),(4,[(2,0,1),(2,1,3)]),(14,[(0,0,1)]),(4,[(2,0,1),(1,4,3)]),(14,[(1,0,1)]),(14,[(2,0,1)]),(3,[(1,2,4),(2,5,1)]),(4,[(0,0,1),(1,1,3)]),(2,[(1,2,4)]),(4,[(1,1,3),(0,4,0)]),(7,[(1,0,1)]),(4,[(2,1,3),(0,4,0)]),(4,[(2,1,3),(3,4,0)]),(3,[(1,2,4)]),(4,[(2,0,3),(0,0,1)]),(2,[(2,2,4)]),(2,[(3,2,4)]),(1,[(2,0,2)]),(3,[(2,2,4),(3,5,0)]),(3,[(2,2,4)]),(14,[(2,0,4),(1,0,1)]),(4,[(1,0,3),(2,4,2)]),(2,[(2,0,1)]),(0,[(2,0,3)]),(2,[(2,2,4),(1,5,0)]),(14,[(0,0,1),(1,5,4)]),(14,[(1,0,1),(2,5,4)]),(14,[(2,0,1),(1,5,4)]),(2,[(2,2,4),(3,5,0)]),(3,[(1,1,3)]),(2,[(3,1,4),(1,1,3)]),(3,[(0,0,4),(1,5,1)]),(20,[(1,2,3)]),(3,[(0,0,4)]),(2,[(2,0,4)]),(9,[(1,0,4)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(9,[(2,0,4)]),(23,[]),(9,[(1,2,4),(2,5,3)]),(9,[(1,2,4),(0,5,0)]),(9,[(1,2,4),(2,5,1)]),(9,[(1,2,4),(0,0,1)]),(9,[(1,2,4),(1,0,1)]),(9,[(2,0,1),(1,2,4)]),(2,[(2,1,2),(1,1,3)]),(9,[(0,0,1),(0,5,4)]),(2,[(0,1,2),(1,5,4)]),(2,[(0,1,2),(1,5,3)]),(2,[(0,1,2)]),(3,[(0,1,2),(3,5,0)]),(10,[(3,0,1)]),(2,[(0,1,2),(1,5,0)]),(2,[(0,1,2),(3,5,0)]),(3,[(1,1,2),(0,5,4)]),(2,[(1,1,2),(0,5,4)]),(1,[(0,0,2)]),(10,[(0,0,2)]),(10,[(3,0,2)]),(10,[(2,1,2)]),(3,[(1,1,2)]),(9,[(3,2,4),(0,0,1)]),(9,[(3,2,4),(1,0,1)]),(9,[(2,0,1),(3,2,4)]),(2,[(2,1,2),(1,5,3)]),(2,[(2,1,2)]),(3,[(3,1,2)]),(9,[(2,0,4),(3,5,1)]),(10,[(0,1,2)]),(2,[(0,0,4)]),(2,[(1,0,1)]),(3,[(3,0,1)]),(3,[(0,0,2)]),(5,[(1,1,2)]),(2,[(0,0,2)]),(10,[(1,0,2)]),(10,[(1,1,2)]),(3,[(3,0,2)]),(3,[(2,0,2),(1,5,1)]),(14,[(2,0,4),(1,5,2)]),(3,[(2,0,2),(1,5,3)]),(1,[(3,1,2)]),(9,[(2,0,4),(1,5,1)]),(20,[(2,0,2)]),(5,[(2,1,2)]),(10,[(2,0,2)]),(2,[(2,0,2),(3,5,1)]),(2,[(2,0,2),(1,5,3)]),(9,[(0,0,1),(2,5,2)]),(22,[]),(5,[(0,0,2)]),(5,[(3,1,2)]),(3,[(3,1,4)]),(4,[(2,0,3)]),(4,[(1,0,3)]),(14,[(2,0,4)]),(2,[(1,0,4)]),(3,[(2,0,4)]),(9,[(1,2,4)]),(9,[(3,2,4)]),(9,[(3,2,4),(3,5,0)]),(9,[(0,1,4),(3,5,0)]),(9,[(1,0,4),(2,5,3)]),(9,[(1,0,4),(1,1,4)]),(9,[(2,0,4),(1,1,4)]),(9,[(1,0,4),(2,5,2)]),(14,[(1,1,4)]),(3,[(2,0,2)]),(9,[(3,0,4),(1,5,1)]),(9,[(3,1,4),(3,5,0)]),(10,[(3,1,2)]),(3,[(0,0,1)]),(9,[(2,0,4),(2,1,4)]),(9,[(2,0,2)]),(9,[(1,0,2)]),(9,[(1,1,2),(0,5,0)]),(9,[(2,0,2),(1,5,1)]),(9,[(2,0,2),(3,5,1)]),(9,[(2,1,2),(3,5,0)]),(9,[(0,0,1),(3,5,4)]),(9,[(0,0,1),(1,5,2)]),(9,[(0,0,4)]),(9,[(3,1,4)]),(14,[(1,0,4)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[4]],[2,6,16,17,18,20,21,22,24,25,32,33,34,36,37,38,40,41,56],[0,3,4,5,7,8,9,10,12,14,15,19,23,26,27,28,29,30,35,39,42,43,44,45,46,48,49,50,51,52,53,54,57,58,60])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,64,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,72057594037927936]
def s27_QM : List Nat := [1,8,16,32,128,256,512,1024,4096,16384,32768,524288,8388608,67108864,134217728,268435456,536870912,1073741824,34359738368,549755813888,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,144115188075855872,288230376151711744,1152921504606846976]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 274 274 34359738367 19 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,31]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[12,22,55,42,47,39,23,46,6,14,62,63,21,41,58,36],[115,40,35,50,84,13,51,20,43,30,138,145,18,113,148,94],[79,147,95,86,28,15,178,125,151,141,139,48,68,3,102,10],[52,123,154,56,8,1,19,153,140,186,44,59,67,57,81,142],[143,2,104,157,164,45,220,54,106,185,119,60,82,90,129,181],[171,187,100,101,124,11,25,31,136,210,64,69,72,279,184,32],[85,4,275,75,71,78,24,91,274,276,277,280,76,99,284,301],[304,73,74,77,89,135,162,226,0,16,344,49,103,149,168,172],[278,315,96,105,321,340,130,216,283,286,287,290,293,302,329,345],[347,369,396,37,97,117,281,285,288,297,299,308,311,318,319,322],[323,333,343,354,357,362,363,368,371,372,374,385,65,92,207,209],[222,257,282,289,294,300,303,313,316,317,324,330,331,335,338,341],[346,26,364,370,373,377,381,391,66,435,450,467,192,292,296,298],[309,310,312,320,325,327,328,332,336,337,342,350,353,355,358,359],[360,361,378,383,384,386,389,390,413,415,38,87,416,430,441,443],[452,461,614,199,215,291,295,305,306,314,326,334,339,366,367,376],[382,387,388,394,395,398,399,400,407,409,410]]
def s27_d_3 : List (List Nat) := [[w42,w20,w17,w6],[w172,w21,w3,w4],[w42,w26,w27,w6],[w13,w218,w21,w17],[w13,w27,w21,w31],[w42,w14,w0,w6],[w40,w89,w1,w6],[w40,w219,w3,w4],[w7,w14,w96,w6],[w42,w23,w0,w6],[w40,w42,w1,w6],[w42,w343,w0,w6],[w344,w42,w1,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 13 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w7,w20,w18,w17,w6],[w45,w20,w5,w0,w31],[w42,w1,w20,w0,w6],[w172,w2,w18,w3,w4],[w26,w125,w18,w3,w4],[w7,w26,w27,w18,w6],[w7,w97,w1,w0,w6],[w345,w1,w2,w0,w6],[w1,w69,w21,w0,w6],[w7,w346,w1,w0,w6],[w7,w220,w1,w0,w6],[w42,w26,w1,w0,w6],[w7,w1,w347,w0,w6],[w89,w1,w2,w17,w6],[w7,w1,w98,w0,w6],[w42,w1,w2,w17,w6],[w7,w1,w21,w17,w6],[w7,w1,w348,w0,w6],[w13,w1,w21,w17,w6],[w7,w1,w5,w12,w70],[w13,w27,w2,w18,w31],[w1,w125,w21,w3,w4],[w42,w27,w1,w2,w6],[w7,w27,w1,w21,w6],[w13,w27,w1,w21,w6],[w14,w2,w25,w6,w8],[w7,w14,w9,w0,w6],[w14,w21,w0,w6,w8],[w42,w14,w0,w3,w4],[w37,w13,w1,w9,w0],[w42,w1,w0,w12,w6],[w40,w1,w25,w6,w8],[w89,w1,w0,w6,w11],[w219,w0,w3,w11,w4],[w40,w48,w25,w3,w4],[w43,w89,w1,w0,w6],[w349,w89,w1,w2,w0],[w38,w1,w11,w19,w8],[w7,w23,w9,w0,w6],[w45,w23,w9,w0,w6],[w350,w1,w2,w0,w6],[w7,w109,w9,w0,w6],[w13,w1,w9,w0,w143],[w30,w7,w14,w0,w6],[w7,w14,w52,w0,w6],[w173,w14,w2,w0,w6],[w10,w7,w14,w0,w6],[w35,w7,w14,w0,w6],[w7,w14,w18,w0,w6],[w80,w14,w2,w0,w6],[w7,w14,w5,w6,w19],[w44,w7,w14,w5,w6],[w51,w7,w14,w0,w6],[w36,w7,w14,w0,w6],[w7,w14,w96,w3,w4],[w7,w1,w174,w0,w6],[w221,w1,w2,w0,w6],[w7,w71,w5,w12,w6],[w7,w126,w5,w0,w6],[w7,w1,w175,w12,w6],[w7,w1,w96,w12,w6],[w36,w1,w81,w12,w6],[w7,w144,w5,w12,w6],[w7,w222,w1,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 13) (nx := s27_x_3) (decHints s27_P 22 [18316107760826252591,3410630297069236178,18113396269761425634,4072530439548371]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w7,w1,w5,w12,w223],[w176,w7,w1,w0,w6],[w7,w127,w5,w0,w6],[w1,w21,w0,w61,w6],[w224,w7,w1,w0,w6],[w225,w7,w1,w0,w6],[w72,w34,w36,w1,w6],[w34,w42,w1,w0,w6],[w10,w7,w54,w0,w6],[w7,w99,w28,w0,w6],[w7,w54,w28,w0,w6],[w7,w1,w28,w6,w19],[w44,w7,w1,w28,w6],[w10,w7,w23,w0,w6],[w10,w48,w2,w19,w8],[w10,w7,w1,w11,w19],[w145,w7,w1,w0,w6],[w10,w7,w1,w2,w62],[w13,w10,w1,w2,w62],[w13,w226,w5,w0,w31],[w13,w2,w227,w0,w31],[w13,w228,w2,w5,w31],[w13,w2,w5,w229,w31],[w13,w1,w21,w0,w31],[w35,w7,w23,w0,w6],[w23,w21,w0,w6,w8],[w7,w23,w18,w0,w6],[w80,w23,w2,w0,w6],[w51,w7,w23,w0,w6],[w36,w7,w23,w0,w6],[w40,w1,w21,w6,w8],[w40,w7,w1,w18,w6],[w40,w80,w1,w2,w6],[w36,w1,w0,w63,w11],[w42,w1,w0,w6,w11],[w45,w1,w21,w0,w6],[w40,w2,w351,w3,w4],[w40,w48,w21,w3,w4],[w7,w177,w5,w0,w6],[w1,w21,w0,w6,w63],[w352,w1,w2,w0,w6],[w353,w7,w1,w0,w6],[w354,w7,w1,w0,w6],[w45,w43,w36,w1,w0],[w7,w1,w230,w0,w6],[w43,w42,w1,w0,w6],[w355,w1,w2,w0,w6],[w7,w1,w178,w0,w6],[w356,w1,w2,w0,w6],[w7,w1,w231,w0,w6],[w7,w179,w180,w0,w6],[w7,w232,w180,w0,w6],[w36,w7,w233,w0,w6],[w1,w181,w21,w0,w6],[w42,w2,w73,w0,w6],[w42,w110,w2,w0,w6],[w42,w146,w1,w0,w6],[w42,w1,w2,w0,w62],[w42,w182,w1,w2,w0],[w42,w1,w357,w0,w6],[w7,w73,w21,w0,w6],[w7,w2,w73,w0,w62],[w110,w7,w21,w0,w6],[w7,w1,w21,w0,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 13) (nx := s27_x_3) (decHints s27_P 10 [15344013790422562127,251745477718847]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w182,w7,w1,w21,w0],[w7,w54,w5,w0,w6],[w1,w82,w21,w0,w6],[w13,w109,w2,w0,w143],[w1,w147,w21,w0,w6],[w1,w2,w147,w0,w62],[w148,w2,w73,w0,w6],[w148,w1,w21,w0,w6],[w13,w73,w21,w0,w6],[w13,w2,w73,w0,w62],[w13,w110,w21,w0,w6],[w13,w1,w21,w0,w62],[w1,w21,w358,w0,w6],[w359,w1,w21,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 13) (nx := s27_x_3) (decHints s27_P 0 []) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := (s27_d_4_0 ++ (s27_d_4_1 ++ s27_d_4_2))
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append s27_l_4_0 (LevelN_append s27_l_4_1 s27_l_4_2))
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 142 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w7,w20,w5,w0,w17,w6],[w7,w1,w5,w0,w100,w6],[w10,w7,w1,w20,w0,w6],[w20,w5,w0,w31,w11,w8],[w7,w20,w5,w0,w6,w31],[w13,w2,w20,w5,w0,w31],[w45,w1,w20,w5,w0,w6],[w7,w1,w5,w0,w6,w128],[w7,w149,w20,w5,w0,w6],[w51,w7,w1,w20,w0,w6],[w36,w7,w1,w20,w0,w6],[w7,w1,w20,w18,w0,w6],[w1,w74,w0,w6,w11,w8],[w23,w74,w0,w3,w11,w4],[w13,w1,w2,w74,w0,w6],[w7,w1,w5,w0,w101,w6],[w7,w26,w90,w5,w0,w4],[w172,w2,w5,w0,w3,w4],[w26,w125,w5,w0,w3,w4],[w7,w26,w27,w5,w0,w6],[w97,w1,w2,w0,w6,w8],[w7,w97,w1,w0,w3,w4],[w10,w1,w69,w2,w0,w6],[w10,w7,w26,w1,w0,w6],[w7,w1,w5,w0,w6,w102],[w360,w1,w2,w5,w0,w6],[w1,w69,w5,w0,w6,w11],[w45,w26,w1,w5,w0,w6],[w23,w234,w5,w0,w3,w4],[w1,w361,w69,w2,w0,w6],[w235,w1,w69,w2,w0,w6],[w1,w69,w2,w18,w0,w6],[w150,w7,w26,w5,w0,w6],[w51,w7,w26,w1,w0,w6],[w36,w7,w26,w1,w0,w6],[w7,w26,w5,w60,w0,w6],[w7,w26,w1,w18,w0,w6],[w362,w1,w2,w5,w0,w6],[w13,w1,w363,w2,w0,w6],[w7,w220,w1,w0,w3,w4],[w37,w1,w9,w17,w3,w4],[w1,w9,w17,w12,w6,w8],[w1,w25,w17,w3,w11,w4],[w1,w2,w25,w17,w6,w8],[w89,w1,w2,w17,w3,w4],[w1,w111,w0,w3,w11,w4],[w1,w2,w111,w0,w6,w8],[w7,w1,w5,w17,w12,w6],[w1,w2,w98,w0,w6,w8],[w7,w1,w98,w0,w3,w4],[w41,w1,w2,w6,w19,w8],[w41,w7,w1,w2,w0,w6],[w13,w41,w1,w2,w0,w6],[w7,w1,w2,w18,w17,w6],[w7,w1,w2,w236,w0,w6],[w13,w1,w2,w18,w17,w6],[w13,w1,w2,w236,w0,w6],[w7,w1,w103,w5,w0,w6],[w1,w2,w5,w12,w70,w8],[w7,w27,w1,w5,w12,w6],[w7,w1,w2,w5,w0,w70],[w13,w27,w2,w5,w0,w31],[w1,w125,w2,w18,w3,w4],[w183,w27,w2,w5,w19,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 48 [16354310904666578223,6124666039125073199,17356942383257804589,5730689470328528738,18325083073456059389,18397192356770299682,12389507934613081813,16239783637694349535,2849641902086128]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w7,w27,w1,w2,w18,w6],[w13,w27,w1,w2,w18,w6],[w14,w2,w25,w6,w3,w4],[w14,w2,w25,w3,w4,w8],[w16,w14,w2,w25,w3,w4],[w14,w9,w0,w3,w11,w4],[w14,w2,w9,w0,w6,w8],[w7,w14,w9,w0,w3,w4],[w37,w1,w9,w0,w3,w22],[w1,w2,w25,w12,w6,w8],[w1,w2,w25,w49,w3,w4],[w1,w2,w25,w55,w3,w4],[w7,w1,w9,w0,w12,w6],[w39,w9,w0,w3,w364,w4],[w365,w39,w9,w0,w3,w4],[w37,w39,w9,w0,w3,w4],[w39,w9,w0,w12,w6,w8],[w39,w9,w0,w55,w3,w4],[w14,w21,w0,w6,w3,w4],[w37,w14,w9,w0,w3,w4],[w14,w9,w0,w12,w6,w8],[w14,w21,w0,w3,w4,w8],[w14,w9,w0,w49,w3,w4],[w16,w14,w21,w0,w3,w4],[w1,w9,w12,w6,w19,w8],[w1,w9,w0,w6,w75,w8],[w37,w1,w21,w0,w3,w4],[w37,w1,w9,w0,w6,w8],[w1,w21,w0,w12,w6,w8],[w13,w1,w9,w0,w12,w6],[w1,w21,w0,w49,w3,w4],[w1,w21,w0,w55,w3,w4],[w1,w9,w0,w6,w64,w8],[w127,w9,w0,w3,w64,w4],[w13,w34,w1,w9,w0,w6],[w1,w25,w0,w6,w24,w22],[w38,w1,w0,w6,w24,w22],[w91,w1,w9,w0,w11,w4],[w40,w1,w25,w6,w3,w4],[w1,w25,w0,w6,w11,w8],[w48,w25,w0,w3,w11,w4],[w23,w25,w0,w3,w11,w4],[w40,w1,w25,w3,w11,w4],[w43,w1,w25,w0,w6,w8],[w7,w1,w2,w25,w0,w6],[w89,w1,w2,w0,w6],[w13,w1,w2,w25,w0,w6],[w38,w1,w3,w11,w19,w4],[w38,w1,w0,w6,w11,w8],[w38,w48,w0,w3,w11,w4],[w38,w23,w0,w3,w11,w4],[w43,w38,w1,w0,w6,w8],[w38,w1,w2,w6,w19,w8],[w38,w7,w1,w2,w0,w6],[w13,w38,w1,w2,w0,w6],[w237,w9,w0,w3,w151,w4],[w1,w9,w0,w31,w11,w8],[w13,w1,w2,w9,w0,w31],[w23,w9,w0,w3,w11,w4],[w23,w2,w9,w0,w6,w8],[w7,w1,w9,w0,w6,w11],[w45,w1,w2,w9,w0,w6],[w48,w9,w0,w6,w11,w8],[w23,w9,w0,w6,w11,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 65 [17626974585325024159,6892758541019340789,17599973927521593343,15816550169063061827,17297059410895389689,3683377971084509131,1106194730039836783,11465145339864899830,4564958694334067958,1656549605714678782,900629189939929021]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w152,w1,w9,w0,w11,w8],[w1,w184,w0,w3,w11,w4],[w1,w9,w0,w11,w19,w8],[w40,w1,w9,w0,w6,w8],[w45,w1,w9,w0,w6,w11],[w48,w9,w0,w3,w75,w4],[w40,w48,w9,w0,w3,w4],[w126,w9,w0,w3,w11,w4],[w1,w9,w0,w112,w6,w8],[w1,w366,w9,w0,w6,w8],[w1,w2,w184,w0,w6,w8],[w35,w7,w1,w9,w0,w6],[w1,w2,w82,w9,w0,w6],[w13,w35,w1,w9,w0,w6],[w83,w5,w0,w6,w11,w8],[w367,w5,w0,w3,w11,w4],[w13,w2,w83,w5,w0,w6],[w1,w76,w0,w6,w11,w8],[w23,w76,w0,w3,w11,w4],[w13,w1,w2,w76,w0,w6],[w13,w1,w2,w5,w0,w113],[w185,w1,w2,w5,w0,w6],[w185,w1,w2,w5,w0,w113],[w153,w1,w5,w0,w6,w11],[w185,w153,w1,w2,w5,w0],[w1,w368,w2,w5,w0,w6],[w13,w369,w2,w5,w0,w6],[w13,w370,w1,w2,w0,w6],[w30,w39,w2,w0,w6,w8],[w7,w39,w5,w0,w12,w6],[w7,w14,w1,w5,w0,w6],[w30,w14,w2,w0,w6,w8],[w30,w7,w14,w0,w3,w4],[w14,w2,w52,w0,w6,w8],[w7,w14,w5,w0,w12,w6],[w7,w14,w52,w0,w3,w4],[w173,w14,w2,w0,w3,w4],[w14,w371,w5,w0,w3,w4],[w15,w32,w14,w5,w0,w6],[w10,w14,w2,w0,w6,w8],[w10,w7,w14,w0,w3,w4],[w35,w14,w2,w0,w6,w8],[w14,w2,w18,w0,w6,w8],[w14,w2,w5,w6,w19,w8],[w44,w14,w2,w5,w6,w8],[w7,w14,w2,w5,w0,w6],[w7,w14,w5,w0,w6],[w13,w14,w2,w5,w0,w6],[w35,w7,w14,w0,w3,w4],[w51,w7,w14,w0,w3,w4],[w36,w7,w14,w0,w3,w4],[w7,w14,w18,w0,w3,w4],[w80,w14,w2,w0,w3,w4],[w37,w15,w32,w1,w5,w0],[w1,w2,w174,w0,w6,w8],[w10,w7,w1,w0,w12,w6],[w7,w1,w174,w0,w3,w4],[w30,w7,w1,w0,w12,w6],[w30,w1,w2,w6,w19,w8],[w30,w7,w1,w2,w0,w6],[w13,w30,w1,w2,w0,w6],[w7,w1,w5,w12,w6,w19],[w71,w2,w5,w12,w6,w8],[w44,w7,w1,w5,w12,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 63 [8006212650893514480,15960586649724576752,3959349360235374578,17464720702399050351,4581560085040344374,12103881360858367732,17915115884942981455,11509511521025236983,18069971288699381242,9166505979270958901,11464178449262312414,9]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w126,w2,w5,w0,w6,w8],[w7,w1,w5,w0,w6,w75],[w37,w7,w1,w5,w0,w6],[w37,w13,w1,w2,w5,w0],[w37,w1,w2,w114,w3,w4],[w1,w2,w114,w12,w6,w8],[w35,w7,w1,w0,w12,w6],[w7,w1,w2,w52,w0,w6],[w51,w7,w1,w0,w12,w6],[w36,w7,w1,w0,w12,w6],[w7,w1,w5,w81,w12,w6],[w7,w1,w129,w5,w12,w6],[w7,w1,w18,w0,w12,w6],[w7,w1,w52,w0,w12,w6],[w176,w1,w2,w0,w6,w8],[w80,w1,w2,w0,w12,w6],[w173,w1,w2,w0,w12,w6],[w13,w39,w2,w5,w0,w6],[w13,w1,w2,w52,w0,w6],[w7,w1,w175,w12,w3,w4],[w7,w1,w96,w12,w3,w4],[w36,w1,w81,w12,w3,w4],[w7,w144,w5,w12,w3,w4],[w7,w222,w1,w5,w3,w4],[w42,w1,w0,w12,w3,w4],[w176,w7,w1,w0,w3,w4],[w1,w2,w114,w49,w3,w4],[w1,w372,w0,w49,w3,w4],[w13,w1,w2,w115,w0,w6],[w16,w1,w21,w0,w154,w3],[w10,w1,w2,w0,w61,w6],[w34,w10,w7,w1,w0,w6],[w127,w2,w5,w0,w6,w8],[w7,w1,w5,w0,w6,w64],[w373,w1,w2,w5,w0,w6],[w1,w21,w0,w3,w64,w4],[w1,w2,w18,w0,w61,w6],[w1,w2,w238,w0,w61,w6],[w239,w1,w2,w0,w61,w6],[w34,w51,w7,w1,w0,w6],[w34,w36,w7,w1,w0,w6],[w34,w130,w7,w1,w5,w6],[w72,w34,w7,w1,w5,w6],[w34,w7,w1,w18,w0,w6],[w34,w1,w21,w0,w6,w8],[w34,w80,w1,w2,w0,w6],[w374,w1,w2,w5,w0,w6],[w13,w1,w2,w375,w0,w6],[w1,w21,w0,w61,w3,w4],[w221,w1,w2,w0,w3,w4],[w224,w7,w1,w0,w3,w4],[w225,w7,w1,w0,w3,w4],[w72,w34,w36,w1,w3,w4],[w34,w42,w1,w0,w3,w4],[w155,w1,w21,w0,w3,w4],[w33,w1,w5,w11,w19,w8],[w240,w7,w1,w2,w0,w6],[w13,w240,w1,w2,w0,w6],[w1,w21,w0,w6,w24,w22],[w1,w21,w0,w53,w24,w4],[w1,w47,w21,w0,w24,w4],[w15,w1,w21,w0,w6,w22],[w91,w1,w21,w0,w6,w4],[w15,w32,w1,w28,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 80 [1122799127282449567,17352364948334797046,11518504220822245216,6048843678204508414,4564109966668788335,18131323866985200085,17464711551871258380,1991992152899571539,8068756386843234054,6860670255809688567,645720389704442100,17829744261374473311,4566920566823739379,3331586283626750]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w15,w32,w1,w21,w0,w6],[w376,w32,w1,w2,w0,w3],[w15,w156,w1,w21,w0,w4],[w10,w54,w2,w0,w6,w8],[w10,w7,w54,w0,w3,w4],[w10,w7,w1,w28,w0,w6],[w99,w2,w28,w0,w6,w8],[w7,w99,w28,w0,w3,w4],[w54,w2,w28,w0,w6,w8],[w7,w54,w28,w0,w3,w4],[w1,w2,w28,w6,w19,w8],[w44,w1,w2,w28,w6,w8],[w7,w1,w2,w28,w0,w6],[w7,w1,w28,w0,w6],[w13,w1,w2,w28,w0,w6],[w10,w241,w1,w2,w0,w6],[w10,w7,w1,w104,w0,w6],[w13,w10,w1,w2,w0,w31],[w10,w23,w2,w0,w6,w8],[w10,w1,w2,w11,w19,w8],[w10,w7,w1,w0,w6,w11],[w45,w10,w1,w2,w0,w6],[w44,w145,w1,w2,w3,w4],[w145,w1,w2,w0,w6,w8],[w10,w1,w2,w0,w6,w63],[w43,w10,w7,w1,w0,w6],[w10,w1,w2,w377,w6,w8],[w183,w10,w1,w2,w19,w8],[w10,w7,w1,w2,w6,w19],[w44,w10,w7,w1,w2,w6],[w242,w7,w1,w2,w0,w6],[w243,w7,w1,w2,w0,w6],[w10,w7,w1,w2,w18,w6],[w10,w1,w2,w82,w0,w6],[w13,w10,w1,w2,w18,w6],[w378,w2,w5,w0,w3,w4],[w379,w2,w5,w0,w3,w4],[w380,w1,w2,w5,w0,w3],[w381,w1,w2,w5,w0,w3],[w7,w1,w5,w0,w31,w11],[w45,w1,w2,w5,w0,w31],[w13,w244,w2,w5,w0,w31],[w13,w245,w2,w5,w0,w31],[w1,w2,w82,w5,w0,w31],[w13,w79,w2,w5,w0,w31],[w13,w2,w5,w60,w0,w31],[w13,w65,w2,w5,w0,w31],[w13,w246,w2,w5,w0,w31],[w13,w35,w1,w2,w0,w31],[w13,w1,w2,w18,w0,w31],[w7,w48,w5,w0,w6,w11],[w45,w48,w2,w5,w0,w6],[w1,w247,w2,w5,w0,w6],[w7,w23,w1,w5,w0,w6],[w7,w23,w5,w0,w6,w11],[w45,w23,w2,w5,w0,w6],[w35,w23,w2,w0,w6,w8],[w23,w21,w0,w6,w3,w4],[w23,w2,w18,w0,w6,w8],[w23,w247,w2,w5,w0,w6],[w7,w23,w2,w5,w0,w6],[w7,w23,w5,w0,w6],[w48,w2,w5,w0,w19,w8],[w7,w1,w5,w0,w11,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 58 [6193961377744918031,18253616802413957599,18253616802413502218,7052380827331575050,17901556727713569520,15037267356116036742,17811532145713197563,16094447313660129174,15433663259669429008,8717684335382087674,14928582221521314271,12611800788925118707,1]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w40,w1,w21,w6,w3,w4],[w40,w1,w2,w18,w6,w8],[w1,w2,w5,w0,w382,w6],[w40,w7,w1,w5,w0,w6],[w1,w5,w383,w0,w6,w11],[w35,w7,w1,w0,w6,w11],[w45,w35,w1,w2,w0,w6],[w51,w7,w1,w0,w6,w11],[w36,w7,w1,w0,w6,w11],[w7,w1,w5,w0,w63,w11],[w7,w1,w18,w0,w6,w11],[w1,w21,w0,w6,w11,w8],[w80,w1,w2,w0,w6,w11],[w45,w1,w2,w18,w0,w6],[w45,w186,w2,w5,w0,w6],[w45,w248,w2,w5,w0,w6],[w45,w1,w82,w5,w0,w6],[w45,w1,w2,w5,w0,w63],[w40,w48,w2,w18,w3,w4],[w23,w21,w0,w3,w11,w4],[w1,w21,w157,w3,w11,w4],[w384,w1,w2,w5,w3,w4],[w40,w1,w21,w3,w11,w4],[w177,w2,w5,w0,w6,w8],[w7,w1,w5,w0,w112,w6],[w1,w2,w18,w0,w6,w63],[w1,w2,w249,w0,w6,w63],[w250,w1,w2,w0,w6,w63],[w43,w51,w7,w1,w0,w6],[w43,w36,w7,w1,w0,w6],[w45,w43,w7,w1,w5,w0],[w43,w7,w1,w18,w0,w6],[w1,w2,w230,w0,w6,w8],[w43,w1,w21,w0,w6,w8],[w43,w80,w1,w2,w0,w6],[w1,w2,w178,w0,w6,w8],[w105,w7,w1,w2,w0,w6],[w1,w2,w114,w6,w19,w8],[w1,w2,w385,w0,w6,w8],[w7,w1,w2,w251,w0,w6],[w1,w21,w0,w6,w19,w8],[w80,w1,w2,w0,w6,w19],[w1,w231,w0,w6,w19,w8],[w386,w1,w2,w0,w6,w19],[w7,w71,w2,w5,w0,w6],[w7,w1,w131,w5,w0,w6],[w7,w1,w387,w2,w0,w6],[w252,w7,w1,w2,w0,w6],[w7,w179,w2,w5,w0,w6],[w36,w51,w1,w2,w0,w6],[w51,w7,w179,w2,w0,w6],[w51,w7,w232,w2,w0,w6],[w51,w7,w1,w180,w0,w6],[w388,w7,w1,w2,w0,w6],[w7,w1,w2,w175,w0,w6],[w51,w1,w2,w0,w6,w63],[w45,w51,w1,w2,w0,w6],[w36,w7,w1,w187,w0,w6],[w7,w1,w2,w96,w0,w6],[w36,w1,w2,w0,w81,w6],[w72,w36,w1,w2,w0,w6],[w36,w1,w2,w0,w6,w63],[w45,w36,w1,w2,w0,w6],[w7,w1,w2,w389,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 82 [17753058847867993199,8058896657216098214,18334073792208271614,2160002067189862342,2161569048956968150,536455063612955511,1215825640977921231,17922352283135712765,8860216181894008760,17847654241182217743,10334910874567868298,17856696621052591793,1006114425930125242,14943214111305248721,13329933565682460912,235]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w253,w7,w1,w2,w0,w6],[w7,w254,w2,w5,w0,w6],[w7,w1,w2,w255,w0,w6],[w7,w1,w2,w390,w0,w6],[w7,w2,w144,w5,w0,w6],[w7,w1,w2,w256,w0,w6],[w391,w7,w1,w2,w0,w6],[w7,w1,w2,w5,w0,w223],[w7,w1,w2,w249,w0,w6],[w250,w7,w1,w2,w0,w6],[w7,w186,w2,w5,w0,w6],[w7,w109,w2,w5,w0,w6],[w35,w7,w109,w2,w0,w6],[w7,w1,w2,w114,w0,w6],[w1,w2,w5,w181,w0,w6],[w42,w1,w2,w5,w0,w6],[w7,w2,w5,w73,w0,w6],[w7,w1,w5,w21,w0,w6],[w7,w1,w2,w5,w0,w62],[w1,w2,w18,w181,w0,w6],[w42,w7,w1,w2,w0,w6],[w42,w1,w2,w18,w0,w6],[w42,w1,w2,w0,w6],[w7,w2,w18,w73,w0,w6],[w110,w7,w2,w18,w0,w6],[w7,w1,w2,w21,w0,w6],[w7,w1,w18,w21,w0,w6],[w7,w1,w21,w0,w6],[w146,w7,w1,w18,w0,w6],[w7,w1,w2,w18,w0,w62],[w182,w7,w1,w2,w18,w0],[w7,w1,w28,w5,w0,w6],[w13,w1,w226,w5,w0,w6],[w13,w392,w1,w5,w0,w6],[w13,w1,w2,w227,w0,w6],[w13,w393,w1,w2,w0,w6],[w13,w1,w2,w5,w394,w6],[w13,w228,w1,w2,w5,w6],[w13,w1,w2,w395,w0,w6],[w13,w1,w2,w396,w0,w6],[w35,w1,w2,w82,w0,w6],[w1,w2,w82,w18,w0,w6],[w13,w186,w2,w5,w0,w6],[w13,w248,w2,w5,w0,w6],[w13,w1,w2,w397,w0,w6],[w13,w398,w1,w2,w0,w6],[w13,w399,w2,w5,w0,w6],[w13,w400,w2,w5,w0,w6],[w13,w1,w2,w401,w0,w6],[w13,w402,w1,w2,w0,w6],[w13,w1,w2,w403,w0,w6],[w13,w1,w2,w404,w0,w6],[w405,w1,w2,w5,w0,w6],[w406,w1,w2,w5,w0,w6],[w13,w1,w2,w167,w0,w6],[w13,w407,w1,w2,w0,w6],[w13,w1,w2,w5,w209,w6],[w13,w408,w1,w2,w5,w6],[w13,w1,w2,w5,w0,w409],[w13,w1,w2,w5,w0,w410],[w13,w1,w2,w5,w0,w411],[w13,w1,w2,w5,w141,w6],[w13,w1,w2,w5,w229,w6],[w13,w1,w2,w5,w0,w412]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 64 [2299994696654584863,18198811880348148988,17906839200856072032,8501053975969110045,14266892419851977183,18333949527678646399,2160548788064870282,1137429451823173528,10511147671892241654,430533195236073714,18144894016144080479,17478997326477334813,2158542789245090077,390592520009]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w13,w1,w2,w5,w0,w413],[w13,w1,w2,w210,w0,w6],[w13,w1,w2,w414,w0,w6],[w13,w1,w2,w5,w0,w415],[w1,w416,w2,w5,w0,w6],[w417,w1,w2,w5,w0,w6],[w418,w1,w2,w5,w0,w6],[w419,w1,w2,w5,w0,w6],[w13,w109,w2,w5,w0,w6],[w13,w257,w2,w5,w0,w6],[w13,w1,w2,w5,w0,w143],[w13,w35,w109,w2,w0,w6],[w13,w35,w257,w2,w0,w6],[w13,w1,w2,w114,w0,w6],[w13,w35,w1,w2,w0,w143],[w1,w2,w147,w5,w0,w6],[w148,w1,w2,w5,w0,w6],[w13,w2,w5,w73,w0,w6],[w13,w110,w2,w5,w0,w6],[w13,w1,w5,w21,w0,w6],[w13,w146,w1,w5,w0,w6],[w13,w1,w2,w5,w0,w62],[w1,w2,w18,w147,w0,w6],[w148,w1,w2,w18,w0,w6],[w13,w2,w18,w73,w0,w6],[w13,w110,w2,w18,w0,w6],[w13,w1,w2,w21,w0,w6],[w13,w1,w18,w21,w0,w6],[w13,w1,w21,w0,w6],[w13,w146,w1,w18,w0,w6],[w13,w1,w2,w18,w0,w62],[w36,w7,w233,w0,w3,w4],[w72,w1,w2,w96,w3,w4],[w1,w420,w2,w5,w3,w4],[w421,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 142) (nx := s27_x_4) (decHints s27_P 37 [15561504475907489151,2161111446588776927,17911342530385858441,10511341185917902844,18433212343604189428,18343688927563467037,7706959864987521002,12662184803280617023,466797075965]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (((s27_d_5_0 ++ s27_d_5_1) ++ (s27_d_5_2 ++ s27_d_5_3)) ++ ((s27_d_5_4 ++ s27_d_5_5) ++ (s27_d_5_6 ++ s27_d_5_7)))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 s27_l_5_1) (LevelN_append s27_l_5_2 s27_l_5_3)) (LevelN_append (LevelN_append s27_l_5_4 s27_l_5_5) (LevelN_append s27_l_5_6 s27_l_5_7)))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 483 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w20,w5,w0,w17,w3,w11,w4],[w2,w20,w5,w0,w17,w6,w8],[w7,w20,w5,w0,w17,w3,w4],[w14,w2,w5,w0,w6,w3,w4],[w422,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w100,w6,w8],[w7,w1,w5,w0,w100,w3,w4],[w1,w2,w5,w0,w423,w3,w4],[w1,w2,w5,w0,w424,w3,w4],[w10,w1,w20,w0,w3,w11,w4],[w10,w1,w2,w20,w0,w6,w8],[w10,w7,w1,w20,w0,w3,w4],[w20,w5,w0,w3,w31,w11,w4],[w2,w20,w5,w0,w6,w31,w8],[w1,w20,w5,w0,w6,w11,w8],[w23,w20,w5,w0,w3,w11,w4],[w1,w2,w5,w0,w6,w128,w8],[w7,w1,w20,w5,w0,w6],[w13,w1,w2,w20,w5,w0,w6],[w7,w149,w20,w5,w0,w3,w4],[w36,w7,w1,w20,w0,w3,w4],[w1,w74,w0,w6,w3,w11,w4],[w1,w74,w0,w3,w11,w4],[w1,w2,w74,w0,w6,w8],[w1,w2,w5,w0,w101,w6,w8],[w7,w1,w5,w0,w101,w3,w4],[w16,w10,w1,w258,w2,w0,w3],[w26,w90,w2,w5,w0,w4,w8],[w27,w2,w5,w0,w3,w102,w4],[w26,w27,w5,w0,w3,w11,w4],[w26,w27,w2,w5,w0,w6,w8],[w26,w259,w2,w5,w0,w3,w4],[w7,w26,w27,w5,w0,w3,w4],[w26,w260,w2,w5,w0,w3,w4],[w97,w1,w2,w0,w6,w3,w4],[w97,w1,w2,w0,w3,w4,w8],[w16,w97,w1,w2,w0,w3,w4],[w10,w1,w2,w0,w3,w102,w4],[w10,w26,w1,w0,w3,w11,w4],[w10,w26,w1,w2,w0,w6,w8],[w10,w1,w69,w2,w0,w3,w4],[w10,w7,w26,w1,w0,w3,w4],[w10,w261,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w6,w102,w8],[w23,w2,w5,w0,w3,w102,w4],[w26,w1,w5,w0,w6,w11,w8],[w1,w234,w5,w0,w3,w11,w4],[w26,w23,w5,w0,w3,w11,w4],[w1,w69,w2,w5,w0,w6],[w7,w26,w1,w5,w0,w6],[w13,w26,w1,w2,w5,w0,w6],[w235,w1,w69,w2,w0,w3,w4],[w150,w7,w26,w5,w0,w3,w4],[w36,w7,w26,w1,w0,w3,w4],[w1,w9,w17,w12,w6,w3,w4],[w1,w9,w17,w12,w3,w4,w8],[w16,w1,w9,w17,w12,w3,w4],[w1,w2,w25,w17,w6,w3,w4],[w1,w2,w25,w17,w3,w4,w8],[w16,w1,w2,w25,w17,w3,w4],[w1,w2,w111,w0,w6,w3,w4],[w1,w2,w111,w0,w3,w4,w8],[w16,w1,w2,w111,w0,w3,w4],[w1,w9,w0,w17,w3,w11,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 248 [12366264258799815547,8282914501482971055,1957776604467318188,17509765776137109039,15781725744007165263,18252958093379592189,15938181498373385523,12517186541470962938,8610639427815013471,15050836285553128439,2025510201292672688,9163986303036223567,6944547910765042376,18243384942652684991,17655200180864667999,10050204415980298234,1949330115556800873,12879836686966704511,9556636098516433400,4897066299376861023,13256491404813988447,13438683889962628415,12523194508220812284,4898984486317718975,11514446391870754763,18073331979156847796,17722069042155442189,6050234082239312959,2337209937001700344,17736952057218951382,15460874178339780896,2375260123573114872,18065792878263346929,13156871172550256896,140578986771652355,0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w1,w2,w9,w0,w17,w6,w8],[w37,w1,w2,w5,w17,w3,w4],[w1,w2,w5,w17,w12,w6,w8],[w7,w1,w5,w17,w12,w3,w4],[w1,w2,w5,w17,w49,w3,w4],[w33,w1,w5,w17,w3,w11,w4],[w33,w1,w2,w5,w17,w6,w8],[w84,w1,w5,w0,w6,w3,w22],[w84,w1,w5,w0,w3,w11,w4],[w84,w1,w2,w5,w0,w6,w8],[w84,w1,w46,w5,w0,w3,w4],[w41,w1,w2,w0,w6,w3,w22],[w41,w1,w2,w0,w53,w3,w4],[w425,w1,w2,w5,w0,w3,w4],[w41,w56,w1,w2,w0,w3,w4],[w41,w1,w47,w2,w0,w3,w4],[w41,w15,w1,w2,w0,w6,w4],[w16,w41,w32,w1,w2,w0,w3],[w1,w2,w5,w0,w426,w3,w4],[w10,w1,w2,w0,w17,w6,w8],[w41,w1,w2,w0,w17,w6,w8],[w1,w2,w98,w0,w6,w3,w4],[w1,w2,w98,w0,w3,w4,w8],[w16,w1,w2,w98,w0,w3,w4],[w41,w1,w2,w0,w3,w11,w4],[w41,w1,w2,w6,w3,w19,w4],[w41,w1,w2,w0,w6,w8],[w41,w7,w1,w2,w0,w3,w4],[w41,w1,w2,w46,w0,w3,w4],[w1,w2,w5,w17,w6,w19,w8],[w44,w1,w2,w5,w17,w6,w8],[w1,w2,w5,w0,w6,w262,w8],[w263,w1,w2,w5,w0,w6,w8],[w7,w1,w2,w5,w0,w17,w6],[w13,w1,w2,w5,w0,w17,w6],[w1,w2,w5,w0,w3,w427,w4],[w1,w2,w103,w5,w0,w6,w8],[w7,w1,w103,w5,w0,w3,w4],[w428,w1,w2,w5,w0,w3,w4],[w1,w2,w429,w5,w0,w3,w4],[w1,w264,w5,w0,w3,w4,w22],[w430,w1,w2,w5,w0,w3,w4],[w1,w431,w2,w5,w0,w3,w4],[w7,w1,w90,w2,w5,w0,w4],[w1,w2,w5,w12,w3,w70,w4],[w37,w27,w1,w2,w5,w3,w4],[w27,w1,w2,w5,w12,w6,w8],[w7,w27,w1,w5,w12,w3,w4],[w27,w1,w2,w5,w49,w3,w4],[w1,w2,w5,w0,w3,w70,w22],[w1,w2,w5,w0,w3,w432,w4],[w433,w1,w2,w5,w0,w3,w4],[w1,w2,w434,w5,w0,w3,w4],[w15,w1,w2,w5,w0,w70,w4],[w15,w435,w1,w2,w5,w0,w4],[w1,w2,w5,w0,w6,w70,w8],[w436,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w70,w8],[w27,w2,w5,w0,w6,w31,w8],[w1,w125,w2,w5,w0,w3,w4],[w27,w1,w2,w5,w6,w19,w8],[w7,w27,w1,w2,w5,w0,w6],[w13,w27,w1,w2,w5,w0,w6],[w1,w2,w437,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 157 [17002413335719179855,13352956693438592591,15765415632522119633,17948517903247805940,4254424908499955735,140860206131156079,11365763051929147931,16104760052583214237,11481638914853174260,12415682250874528249,14660053858281725773,17536913567502695071,17641391524690247432,17384926010710145048,14551641733465355480,15451653911746719563,1006062893745501113,7209684439635086692,16076834780844507343,10348484023590962752,140938366981633202,14973088847584247199,2950859853156782320,8696271]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w438,w1,w2,w5,w0,w3,w4],[w439,w1,w2,w5,w0,w3,w4],[w440,w1,w2,w5,w0,w3,w4],[w15,w1,w2,w5,w0,w265,w67],[w116,w1,w9,w0,w3,w11,w4],[w116,w1,w2,w9,w0,w6,w8],[w14,w2,w25,w3,w4],[w14,w2,w9,w0,w6,w3,w4],[w14,w2,w9,w0,w3,w4,w8],[w16,w14,w2,w9,w0,w3,w4],[w1,w9,w0,w12,w6,w3,w22],[w1,w9,w0,w12,w53,w3,w4],[w56,w1,w9,w0,w12,w3,w4],[w1,w47,w9,w0,w12,w3,w4],[w15,w1,w9,w0,w12,w6,w4],[w16,w32,w1,w9,w0,w12,w3],[w1,w2,w25,w59,w3,w4],[w1,w2,w25,w12,w6,w3,w4],[w1,w2,w25,w12,w3,w4,w8],[w16,w1,w2,w25,w12,w3,w4],[w1,w9,w0,w12,w3,w11,w4],[w37,w1,w2,w9,w0,w3,w4],[w1,w2,w9,w0,w12,w6,w8],[w7,w1,w9,w0,w12,w3,w4],[w1,w2,w9,w0,w49,w3,w4],[w1,w46,w9,w0,w12,w3,w4],[w1,w2,w9,w0,w55,w3,w4],[w68,w39,w9,w0,w3,w4],[w39,w9,w0,w12,w6,w3,w4],[w39,w9,w0,w12,w3,w4,w8],[w16,w39,w9,w0,w12,w3,w4],[w14,w9,w0,w12,w6,w3,w4],[w14,w9,w0,w12,w3,w4,w8],[w16,w14,w9,w0,w12,w3,w4],[w1,w9,w0,w117,w12,w3,w4],[w118,w1,w9,w0,w12,w3,w4],[w1,w9,w0,w12,w119,w3,w4],[w68,w266,w1,w9,w0,w3,w4],[w1,w9,w12,w6,w3,w19,w4],[w1,w9,w0,w6,w3,w75,w4],[w37,w1,w9,w0,w12,w3,w4],[w37,w1,w9,w0,w6,w3,w4],[w37,w1,w9,w0,w3,w4],[w1,w9,w0,w12,w6,w8],[w1,w9,w0,w49,w12,w3,w4],[w1,w9,w0,w55,w12,w3,w4],[w1,w9,w0,w6,w3,w64,w4],[w1,w9,w0,w3,w64,w4],[w34,w1,w9,w0,w6,w8],[w1,w25,w0,w3,w24,w4,w22],[w38,w1,w0,w3,w24,w4,w22],[w1,w9,w0,w6,w24,w22],[w1,w2,w25,w0,w6,w3,w22],[w1,w2,w25,w0,w53,w3,w4],[w38,w1,w2,w0,w6,w3,w22],[w38,w1,w2,w0,w53,w3,w4],[w1,w9,w0,w6,w3,w11,w22],[w91,w1,w2,w9,w0,w6,w4],[w56,w1,w2,w25,w0,w3,w4],[w38,w56,w1,w2,w0,w3,w4],[w1,w47,w2,w25,w0,w3,w4],[w38,w1,w47,w2,w0,w3,w4],[w15,w1,w2,w25,w0,w6,w4],[w16,w32,w1,w2,w25,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 299 [16815992310336269163,3737981044518088847,17506610782315640569,18284508882327080773,72167481570554002,17330961045148103665,8574872407014490274,5693972685214719580,14203777696255759354,18284507852715349488,16074474073044771446,1368178667025923379,6850040027566960815,2157564030476030452,2157596891690482117,2161536364961161429,8005975904982917126,607711200376594680,11242218180245341151,6554527784670041840,17307074862336916208,8002948227518054371,8005979686268238026,5304503546521024761,8020177497132887028,14964366779358198520,14684915753732983490,4394776424858573423,3822989212804378927,15956213386059313839,17644172932815065296,15337904753716677512,17429099551975781108,18281906250121153944,693395570360834827,10662361039121747440,964880960305731887,17643711023057139969,8583296514682234173,1156708154216354015,3386852038936112912,10]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w38,w15,w1,w2,w0,w6,w4],[w16,w38,w32,w1,w2,w0,w3],[w1,w2,w25,w132,w3,w4],[w1,w2,w25,w0,w3,w11,w4],[w1,w25,w0,w6,w3,w11,w4],[w1,w25,w0,w3,w11,w4],[w43,w1,w25,w0,w6,w3,w4],[w1,w2,w25,w0,w6,w8],[w7,w1,w2,w25,w0,w3,w4],[w89,w1,w2,w0,w3,w4],[w1,w2,w46,w25,w0,w3,w4],[w38,w1,w2,w0,w3,w11,w4],[w38,w1,w0,w6,w3,w11,w4],[w38,w1,w0,w3,w11,w4],[w43,w38,w1,w0,w6,w3,w4],[w38,w1,w2,w6,w3,w19,w4],[w38,w1,w2,w0,w6,w8],[w38,w7,w1,w2,w0,w3,w4],[w38,w1,w2,w46,w0,w3,w4],[w1,w9,w0,w3,w151,w4],[w1,w9,w0,w3,w31,w11,w4],[w1,w2,w9,w0,w6,w31,w8],[w23,w2,w9,w0,w6,w3,w4],[w1,w2,w9,w0,w6,w11,w8],[w23,w2,w9,w0,w3,w11,w4],[w48,w9,w0,w6,w3,w11,w4],[w23,w9,w0,w6,w3,w11,w4],[w152,w1,w9,w0,w3,w11,w4],[w1,w9,w0,w3,w11,w19,w4],[w40,w1,w9,w0,w6,w3,w4],[w1,w9,w0,w6,w11,w8],[w48,w9,w0,w3,w11,w4],[w1,w9,w0,w3,w11,w128,w4],[w23,w1,w9,w0,w3,w11,w4],[w23,w9,w0,w3,w11,w4],[w1,w9,w0,w3,w11,w75,w4],[w40,w1,w9,w0,w3,w11,w4],[w1,w9,w0,w112,w6,w3,w4],[w43,w1,w9,w0,w6,w8],[w152,w1,w2,w9,w0,w6,w8],[w1,w2,w184,w0,w6,w3,w4],[w1,w2,w9,w0,w6,w19,w8],[w7,w1,w2,w9,w0,w6],[w13,w1,w2,w9,w0,w6],[w83,w5,w0,w6,w3,w11,w4],[w83,w5,w0,w3,w11,w4],[w2,w83,w5,w0,w6,w8],[w1,w76,w0,w6,w3,w11,w4],[w1,w76,w0,w3,w11,w4],[w1,w2,w76,w0,w6,w8],[w1,w2,w5,w0,w6,w113,w8],[w1,w2,w5,w0,w113,w8],[w1,w77,w5,w0,w6,w11,w8],[w23,w77,w5,w0,w3,w11,w4],[w441,w1,w5,w0,w3,w11,w4],[w153,w1,w2,w5,w0,w6],[w13,w1,w77,w2,w5,w0,w6],[w442,w1,w267,w2,w5,w0,w4],[w30,w39,w2,w0,w6,w3,w4],[w30,w39,w2,w0,w3,w4,w8],[w16,w30,w39,w2,w0,w3,w4],[w39,w2,w5,w0,w117,w3,w4],[w118,w39,w2,w5,w0,w3,w4],[w39,w2,w5,w0,w119,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 405 [14042325232841140217,10399057640973927397,5547659641075085558,8858824004787349753,3892231985131999,16424716759947047391,16713352772171153165,14222275387405937692,14253648709981630689,2077269697381922017,77113913536868895,3103540142021603615,14010631322257542187,17446816297183736036,17946008845717679905,9004612703214177706,9210982391989931264,2237757663407173888,10354333750207300043,3148570851186363132,12682303805234068875,18000761235877791414,13655441482912233077,12834059365364220668,10859332217983454461,140616400475689439,17315483477529402864,18216915962594189057,10511257129095993629,5268635622917720002,8992417803172278140,17648963252367062063,1953274674458385269,15813811621846711759,44082156975283982,8779595245096399,896743028723486076,14698887368487669311,14662818563794637279,1007980444701659083,2160258654842879185,2157256741155212329,18211271878028980169,13978819977408536522,15779694705137142763,14480708650567250095,14542101119523262943,14397567366511706615,18280602680611019511,12807989722711136797,16101760395376705772,16130550390687330977,12811279345332049057,5552406240459103740,16106739099002839519,17421278926649210785,1006732499286173197,11105299687101546278,17455949175483113951,16126206422781794845,14635796963834854049,13411141080044904927,18204076540792644063,4857728123252202013,156492077674968523]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w37,w39,w2,w5,w0,w3,w4],[w39,w2,w5,w0,w12,w6,w8],[w7,w39,w5,w0,w12,w3,w4],[w39,w2,w5,w0,w49,w3,w4],[w39,w2,w5,w0,w55,w3,w4],[w1,w2,w5,w0,w3,w268,w4],[w14,w1,w2,w5,w0,w6,w8],[w1,w269,w2,w5,w0,w3,w4],[w7,w14,w1,w5,w0,w3,w4],[w270,w1,w2,w5,w0,w3,w4],[w30,w14,w2,w0,w6,w3,w4],[w30,w14,w2,w0,w3,w4,w8],[w16,w30,w14,w2,w0,w3,w4],[w14,w2,w5,w0,w117,w3,w4],[w118,w14,w2,w5,w0,w3,w4],[w14,w2,w5,w0,w119,w3,w4],[w14,w2,w52,w0,w6,w3,w4],[w37,w14,w2,w5,w0,w3,w4],[w14,w2,w5,w0,w12,w6,w8],[w7,w14,w5,w0,w12,w3,w4],[w14,w2,w52,w0,w3,w4,w8],[w14,w2,w5,w0,w49,w3,w4],[w14,w2,w5,w0,w55,w3,w4],[w16,w14,w2,w52,w0,w3,w4],[w14,w2,w5,w0,w443,w3,w4],[w14,w444,w2,w5,w0,w3,w4],[w445,w14,w2,w5,w0,w3,w4],[w446,w2,w5,w0,w3,w4],[w14,w2,w5,w0,w6,w3,w22],[w14,w2,w5,w0,w53,w3,w4],[w56,w14,w2,w5,w0,w3,w4],[w14,w47,w2,w5,w0,w3,w4],[w15,w32,w14,w5,w0,w3,w4],[w15,w14,w2,w5,w0,w6,w4],[w16,w32,w14,w2,w5,w0,w3],[w10,w14,w2,w0,w6,w3,w4],[w10,w14,w2,w0,w3,w4,w8],[w16,w10,w14,w2,w0,w3,w4],[w14,w2,w5,w0,w3,w268,w4],[w35,w14,w2,w0,w6,w3,w4],[w14,w2,w5,w0,w3,w11,w4],[w14,w2,w18,w0,w6,w3,w4],[w14,w2,w5,w6,w3,w19,w4],[w44,w14,w2,w5,w6,w3,w4],[w14,w2,w5,w0,w6,w8],[w14,w269,w2,w5,w0,w3,w4],[w35,w14,w2,w0,w3,w4,w8],[w7,w14,w2,w5,w0,w3,w4],[w7,w14,w5,w0,w3,w4],[w14,w2,w18,w0,w3,w4,w8],[w14,w270,w2,w5,w0,w3,w4],[w14,w2,w46,w5,w0,w3,w4],[w16,w35,w14,w2,w0,w3,w4],[w16,w14,w2,w18,w0,w3,w4],[w30,w1,w2,w0,w6,w3,w22],[w30,w1,w2,w0,w53,w3,w4],[w447,w1,w2,w5,w0,w3,w4],[w37,w1,w2,w5,w0,w3,w22],[w30,w56,w1,w2,w0,w3,w4],[w30,w1,w47,w2,w0,w3,w4],[w15,w32,w1,w5,w0,w12,w6],[w30,w15,w1,w2,w0,w6,w4],[w16,w30,w32,w1,w2,w0,w3],[w37,w15,w1,w2,w5,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 153 [18005287816664371631,17806100558274803499,6488312647922874922,3106911496235507612,6080386900330394079,17559356375174123435,18065656770882128669,12631222508094184221,16786800234917388180,8249220087802308015,3290815007643558489,5803765492013904351,13811165631295504299,16102328614514567939,2160246443425354849,3263983004952688091,16072254099150724909,18280637747598982321,10315374901113907997,12817236792977214463,16094772109627891199,15190854708554291889,7790657104456010482,6409891039242138079,10935266598669204757,33317388623]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w15,w1,w2,w5,w0,w55,w4],[w37,w10,w1,w2,w0,w3,w4],[w10,w1,w2,w0,w12,w6,w8],[w10,w7,w1,w0,w12,w3,w4],[w10,w1,w2,w0,w49,w3,w4],[w10,w1,w2,w0,w55,w3,w4],[w30,w1,w2,w0,w117,w3,w4],[w118,w30,w1,w2,w0,w3,w4],[w30,w1,w2,w0,w119,w3,w4],[w37,w30,w1,w2,w0,w3,w4],[w30,w1,w2,w0,w12,w6,w8],[w30,w7,w1,w0,w12,w3,w4],[w30,w1,w2,w0,w49,w3,w4],[w30,w1,w2,w0,w55,w3,w4],[w30,w1,w2,w0,w3,w11,w4],[w30,w1,w2,w6,w3,w19,w4],[w30,w1,w2,w0,w6,w8],[w30,w7,w1,w2,w0,w3,w4],[w30,w1,w2,w46,w0,w3,w4],[w1,w2,w52,w0,w117,w3,w4],[w37,w1,w2,w5,w0,w3,w4],[w118,w1,w2,w52,w0,w3,w4],[w68,w448,w1,w2,w5,w0,w3],[w1,w2,w52,w0,w119,w3,w4],[w68,w1,w2,w5,w0,w3,w449],[w1,w2,w5,w12,w6,w19,w8],[w71,w2,w5,w12,w6,w3,w4],[w44,w1,w2,w5,w12,w6,w8],[w126,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w6,w75,w8],[w37,w1,w2,w52,w0,w3,w4],[w37,w1,w2,w5,w0,w6,w8],[w37,w35,w1,w2,w0,w3,w4],[w37,w1,w2,w18,w0,w3,w4],[w35,w1,w2,w0,w12,w6,w8],[w7,w1,w2,w5,w0,w12,w6],[w7,w1,w5,w0,w12,w6],[w1,w2,w18,w0,w12,w6,w8],[w1,w2,w52,w0,w12,w6,w8],[w13,w1,w2,w5,w0,w12,w6],[w35,w7,w1,w0,w12,w3,w4],[w51,w7,w1,w0,w12,w3,w4],[w36,w7,w1,w0,w12,w3,w4],[w7,w1,w5,w81,w12,w3,w4],[w7,w1,w129,w5,w12,w3,w4],[w7,w1,w18,w0,w12,w3,w4],[w7,w1,w52,w0,w12,w3,w4],[w1,w2,w52,w0,w49,w3,w4],[w35,w1,w2,w0,w49,w3,w4],[w1,w2,w18,w0,w49,w3,w4],[w1,w2,w450,w0,w49,w3,w4],[w451,w1,w2,w0,w49,w3,w4],[w1,w2,w52,w0,w55,w3,w4],[w35,w1,w2,w0,w55,w3,w4],[w1,w2,w18,w0,w55,w3,w4],[w1,w2,w115,w0,w6,w8],[w16,w10,w1,w2,w0,w154,w3],[w16,w1,w2,w18,w0,w154,w3],[w10,w1,w2,w0,w3,w64,w4],[w34,w10,w1,w2,w0,w6,w8],[w10,w1,w2,w0,w61,w3,w4],[w34,w10,w7,w1,w0,w3,w4],[w155,w10,w1,w2,w0,w3,w4],[w127,w2,w5,w0,w6,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 210 [4321723644622144241,12816992484493738463,211969732144537082,13969914384567217180,12879100723641315611,12811576290215104726,16099234107173952203,12878078233441262785,16424679922857671640,18166951830206938687,2157454977708900831,5556630452790484749,18117749432636330463,16129112064572369929,7862704610675127505,12519352192533321615,18424753487039296703,13807225003857534730,14780246430919237110,2159035756986618335,17632119254972575738,16112786547104746525,2160803199439470545,15335283439978012668,16135585968643841529,3242186686731251937,16275778284537500127,16090831451630345715,10312068549658492609,2005757557956484607,17789745937715020255,15122907176053628768,10240619106038324731,1937075455529705951,18361703163405648351,18433760332241546781,8031814663759686598,7347256370709624508,18139035560148121183,16275873808586329476,16121494812869374175,16108015904867074289,16077602118849917169,753]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w1,w2,w5,w0,w6,w64,w8],[w127,w2,w5,w0,w3,w64,w4],[w1,w2,w18,w0,w3,w64,w4],[w1,w2,w5,w0,w61,w6],[w34,w7,w1,w5,w0,w6],[w34,w1,w2,w18,w0,w6,w8],[w13,w34,w1,w2,w5,w0,w6],[w1,w2,w18,w0,w61,w3,w4],[w1,w2,w238,w0,w61,w3,w4],[w239,w1,w2,w0,w61,w3,w4],[w34,w51,w7,w1,w0,w3,w4],[w34,w36,w7,w1,w0,w3,w4],[w34,w130,w7,w1,w5,w3,w4],[w72,w34,w7,w1,w5,w3,w4],[w34,w7,w1,w18,w0,w3,w4],[w155,w1,w2,w18,w0,w3,w4],[w1,w120,w5,w0,w3,w11,w4],[w1,w120,w2,w5,w0,w6,w8],[w33,w1,w5,w0,w6,w24,w22],[w1,w2,w5,w0,w6,w271,w8],[w33,w1,w5,w3,w11,w19,w4],[w33,w1,w5,w0,w6,w11,w8],[w33,w48,w5,w0,w3,w11,w4],[w33,w23,w5,w0,w3,w11,w4],[w40,w33,w1,w5,w3,w11,w4],[w43,w33,w1,w5,w0,w6,w8],[w33,w1,w2,w5,w6,w19,w8],[w33,w7,w1,w2,w5,w0,w6],[w13,w33,w1,w2,w5,w0,w6],[w452,w2,w5,w0,w3,w4],[w10,w1,w2,w0,w6,w24,w22],[w10,w1,w2,w0,w53,w24,w4],[w1,w5,w9,w0,w6,w24,w22],[w1,w2,w18,w0,w6,w24,w22],[w1,w2,w18,w0,w53,w24,w4],[w1,w47,w2,w18,w0,w24,w4],[w10,w1,w47,w2,w0,w24,w4],[w10,w15,w1,w2,w0,w6,w22],[w15,w1,w2,w18,w0,w6,w22],[w1,w2,w28,w0,w6,w3,w22],[w1,w2,w28,w0,w53,w3,w4],[w10,w1,w2,w6,w3,w19,w22],[w44,w10,w1,w2,w6,w3,w22],[w91,w10,w1,w2,w0,w6,w4],[w453,w2,w5,w0,w3,w188,w4],[w454,w2,w5,w0,w3,w188,w4],[w23,w2,w5,w0,w6,w3,w22],[w91,w1,w2,w5,w0,w11,w4],[w105,w1,w2,w0,w6,w3,w22],[w71,w2,w5,w0,w6,w3,w22],[w91,w35,w1,w2,w0,w6,w4],[w91,w1,w2,w18,w0,w6,w4],[w1,w455,w2,w5,w0,w133,w4],[w189,w1,w2,w0,w3,w4,w67],[w1,w2,w5,w0,w456,w133,w4],[w189,w1,w2,w92,w0,w3,w4],[w16,w457,w32,w1,w2,w0,w3],[w2,w190,w5,w0,w3,w133,w4],[w458,w1,w2,w5,w0,w133,w4],[w47,w2,w190,w5,w0,w3,w4],[w16,w32,w2,w190,w5,w0,w3],[w56,w1,w2,w28,w0,w3,w4],[w15,w1,w2,w5,w0,w272,w67],[w15,w1,w2,w5,w0,w459,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 149 [9507626067640311645,2158943681413181919,16100120146223084895,18210571035485270257,15126670707046174493,2160023439790775795,17428876810635042735,16096138579777887741,2161149340299425521,16275814568339628031,7719220332121304574,17490625732113793759,4624626110098538269,206972266279460667,13771437984084598262,12402347064613154296,17871092420732977887,9173177198315416577,10389227831061307216,14626476662895212239,13587254720025133791,6926088183955336700,13479115037452177152,3313808059242644191,1081672468110490080,12375153862185639869,17830278016004054859,1138011087541690328,4257920948935667190,4568863306997505]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w1,w47,w2,w28,w0,w3,w4],[w15,w32,w1,w28,w0,w3,w4],[w10,w15,w32,w1,w2,w0,w6],[w15,w32,w1,w2,w18,w0,w6],[w15,w1,w2,w28,w0,w6,w4],[w16,w32,w1,w2,w28,w0,w3],[w10,w15,w156,w1,w2,w0,w4],[w15,w1,w191,w85,w5,w0,w4],[w192,w32,w1,w273,w5,w0,w3],[w460,w32,w274,w1,w2,w0,w3],[w461,w32,w274,w1,w2,w0,w3],[w15,w156,w1,w2,w18,w0,w4],[w10,w1,w134,w2,w0,w6,w8],[w10,w54,w2,w0,w6,w3,w4],[w10,w54,w2,w0,w3,w4,w8],[w16,w10,w54,w2,w0,w3,w4],[w10,w1,w2,w28,w0,w6,w8],[w10,w7,w1,w28,w0,w3,w4],[w99,w2,w28,w0,w6,w3,w4],[w99,w2,w28,w0,w3,w4,w8],[w16,w99,w2,w28,w0,w3,w4],[w54,w2,w28,w0,w6,w3,w4],[w54,w2,w28,w0,w3,w4,w8],[w16,w54,w2,w28,w0,w3,w4],[w1,w2,w28,w0,w3,w11,w4],[w1,w2,w28,w6,w3,w19,w4],[w44,w1,w2,w28,w6,w3,w4],[w1,w2,w28,w0,w6,w8],[w7,w1,w2,w28,w0,w3,w4],[w7,w1,w28,w0,w3,w4],[w1,w2,w46,w28,w0,w3,w4],[w16,w10,w462,w1,w2,w0,w3],[w10,w1,w2,w0,w3,w463,w4],[w10,w1,w104,w2,w0,w6,w8],[w10,w241,w1,w2,w0,w3,w4],[w10,w7,w1,w104,w0,w3,w4],[w10,w1,w464,w2,w0,w3,w4],[w10,w1,w2,w0,w6,w275,w8],[w10,w1,w2,w0,w6,w31,w8],[w10,w23,w2,w0,w6,w3,w4],[w10,w1,w2,w3,w11,w19,w4],[w44,w10,w1,w2,w3,w11,w4],[w10,w1,w2,w0,w6,w11,w8],[w10,w48,w2,w0,w3,w11,w4],[w10,w23,w2,w0,w3,w11,w4],[w145,w1,w2,w0,w6,w3,w4],[w43,w44,w10,w1,w2,w3,w4],[w43,w10,w1,w2,w0,w6,w8],[w10,w1,w2,w0,w6,w19,w8],[w10,w1,w2,w6,w19,w8],[w44,w10,w1,w2,w6,w8],[w10,w7,w1,w2,w0,w6],[w13,w10,w1,w2,w0,w6],[w242,w7,w1,w2,w0,w3,w4],[w243,w7,w1,w2,w0,w3,w4],[w158,w2,w5,w0,w276,w3,w4],[w158,w2,w5,w0,w3,w4,w193],[w159,w158,w2,w5,w0,w3,w4],[w194,w465,w2,w5,w0,w3,w4],[w135,w2,w5,w0,w276,w3,w4],[w135,w2,w5,w0,w3,w4,w193],[w159,w135,w2,w5,w0,w3,w4],[w194,w466,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w277,w467,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 242 [11077466597463613373,11034151111994957577,17572770593503050335,16116983987695594998,1359912462543713554,13191851798278296005,12323839655940059826,16108101614188368607,17843593749317859346,966480813866070317,1360035607732104689,16122250178083237368,13667489121021189650,2512957112528854973,3110827555191700432,6898865015211876113,15427940057074445818,12836067157133210059,2512935109782272178,17996439284034486722,17492094262274114093,17999393269518037232,16096478544755924394,14944860502780261666,16109989360817865143,2512730411590490146,3313435061952164297,13920047842160861106,8133432954639797423,3310933392513961464,16124590852187283410,3226281519341555234,13964838769271905452,18257838999809934017,229117748568715821,18307941112409567967,3665686202609037613,18024214656084020722,17996911764854239789,16118996551482679069,3311046088469642786,9808259596055985010,14061046757751796447,2245892335208018146,10884628642949967355,7146643546394244891,5993717895190353119,660703]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w159,w468,w1,w2,w5,w0,w3],[w237,w2,w5,w0,w3,w151,w4],[w1,w191,w2,w5,w0,w278,w4],[w192,w469,w1,w2,w5,w0,w3],[w470,w2,w5,w0,w3,w195,w4],[w471,w2,w5,w0,w3,w195,w4],[w472,w2,w5,w0,w279,w3,w4],[w196,w1,w5,w0,w3,w11,w4],[w1,w2,w5,w0,w31,w11,w8],[w196,w1,w2,w5,w0,w6,w8],[w280,w1,w2,w5,w0,w6,w8],[w7,w1,w2,w5,w0,w6,w31],[w13,w1,w2,w5,w0,w31],[w48,w2,w5,w0,w6,w11,w8],[w23,w1,w2,w5,w0,w6,w8],[w23,w2,w5,w0,w6,w11,w8],[w23,w2,w5,w0,w6,w3,w473],[w35,w23,w2,w0,w6,w3,w4],[w23,w2,w5,w0,w3,w11,w4],[w23,w2,w18,w0,w6,w3,w4],[w23,w2,w5,w0,w6,w8],[w197,w1,w5,w0,w3,w11,w4],[w105,w1,w2,w0,w3,w11,w4],[w1,w2,w5,w0,w11,w19,w8],[w71,w2,w5,w0,w3,w11,w4],[w1,w131,w5,w0,w3,w11,w4],[w44,w40,w1,w2,w5,w3,w4],[w40,w1,w2,w18,w6,w3,w4],[w40,w1,w2,w5,w0,w6,w8],[w1,w5,w9,w0,w6,w11,w8],[w139,w1,w5,w0,w6,w11,w8],[w35,w1,w2,w0,w6,w11,w8],[w7,w1,w2,w5,w0,w6,w11],[w7,w1,w5,w0,w6,w11],[w1,w2,w18,w0,w6,w11,w8],[w45,w1,w2,w5,w0,w6,w11],[w45,w1,w2,w5,w0,w6],[w48,w2,w5,w0,w3,w75,w4],[w40,w48,w2,w5,w0,w3,w4],[w23,w5,w9,w0,w3,w11,w4],[w139,w23,w5,w0,w3,w11,w4],[w35,w23,w2,w0,w3,w11,w4],[w23,w2,w18,w0,w3,w11,w4],[w1,w2,w18,w157,w3,w11,w4],[w1,w2,w5,w157,w3,w75,w4],[w126,w2,w5,w0,w3,w11,w4],[w474,w1,w2,w0,w3,w11,w4],[w475,w2,w5,w0,w3,w11,w4],[w281,w40,w1,w2,w5,w3,w4],[w1,w2,w476,w0,w3,w11,w4],[w40,w1,w2,w18,w3,w11,w4],[w1,w2,w282,w0,w6,w8],[w177,w2,w5,w0,w6,w3,w4],[w44,w1,w2,w5,w112,w3,w4],[w1,w2,w5,w0,w112,w6,w8],[w43,w1,w131,w5,w0,w3,w4],[w1,w2,w5,w0,w6,w63],[w43,w1,w5,w9,w0,w6,w8],[w43,w7,w1,w5,w0,w6],[w43,w1,w2,w18,w0,w6,w8],[w283,w1,w2,w5,w0,w6,w8],[w197,w1,w2,w5,w0,w6,w8],[w105,w1,w2,w0,w6,w19,w8],[w1,w2,w178,w0,w6,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 279 [12776142054118339295,14984310190208725727,5564816224498691576,17956660220347473836,16123781647830076341,3310760939970493746,4818574721911283683,16079027120565856497,3313752112213390146,17744991245238775108,9524534395778462765,11830382480382096943,18177337010979037003,4818807749624389474,17739648343290635002,3405334829722498093,2263905394562523894,3311432013074790000,11730560011692334992,3310180065298403359,3312586973504528165,5971585286798434117,18075133688713853635,9596604245295997997,18072914715794135243,16110833805313406253,3312539430395181650,3313346697294319507,5971760109192404852,11461926389895278076,3312921653932273136,5971708432230834116,17667047458421469646,10677459959132502303,17393709928492208607,4544399630003873325,18144740090480378864,11273123391892063533,10511150251332713935,8500367947926482424,11289127634306276123,17074477104008091583,8515726489125548063,9668648159243500647,8133250362058190059,3312896597070169310,7124515643557791382,4273261451179982073,13127421722043009965,15952558872367604447,17802158816493972982,15905792917777599405,16073627870213582326,3313280292423069810,8277534948648266791,15763096168421600755,374433563332]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w105,w1,w2,w0,w6,w8],[w183,w1,w2,w5,w0,w19,w8],[w35,w1,w2,w0,w6,w19,w8],[w7,w1,w2,w5,w0,w6,w19],[w1,w2,w18,w0,w6,w19,w8],[w1,w2,w5,w108,w6,w19,w8],[w10,w1,w2,w5,w6,w19,w8],[w1,w2,w251,w0,w6,w19,w8],[w1,w71,w2,w5,w0,w6,w8],[w71,w2,w5,w0,w6,w8],[w1,w2,w131,w5,w0,w6,w8],[w44,w7,w1,w2,w5,w0,w6],[w7,w1,w149,w2,w5,w0,w6],[w150,w7,w1,w2,w5,w0,w6],[w51,w7,w1,w2,w5,w0,w6],[w51,w7,w1,w2,w0,w6],[w7,w1,w2,w5,w477,w0,w6],[w36,w7,w1,w2,w5,w0,w6],[w36,w7,w1,w2,w0,w6],[w7,w1,w478,w2,w5,w0,w6],[w130,w7,w1,w2,w5,w0,w6],[w7,w1,w2,w5,w0,w81,w6],[w72,w7,w1,w2,w5,w0,w6],[w7,w1,w129,w2,w5,w0,w6],[w7,w1,w2,w5,w0,w6,w63],[w45,w7,w1,w2,w5,w0,w6],[w7,w1,w2,w5,w60,w0,w6],[w7,w140,w1,w2,w5,w0,w6],[w7,w1,w2,w5,w9,w0,w6],[w35,w7,w1,w2,w5,w0,w6],[w35,w7,w1,w2,w0,w6],[w7,w1,w2,w18,w5,w0,w6],[w7,w1,w2,w18,w0,w6],[w7,w1,w2,w5,w0,w108,w6],[w93,w7,w1,w2,w5,w0,w6],[w10,w7,w1,w2,w5,w0,w6],[w7,w1,w2,w5,w0,w6,w479],[w480,w7,w1,w2,w5,w0,w6],[w481,w13,w1,w2,w5,w0,w6],[w13,w1,w244,w2,w5,w0,w6],[w482,w13,w1,w2,w5,w0,w6],[w13,w245,w1,w2,w5,w0,w6],[w483,w13,w1,w2,w5,w0,w6],[w13,w1,w2,w82,w5,w0,w6],[w1,w2,w82,w5,w0,w6],[w45,w13,w1,w2,w5,w0,w6],[w13,w1,w484,w2,w5,w0,w6],[w485,w13,w1,w2,w5,w0,w6],[w13,w1,w2,w5,w486,w0,w6],[w487,w13,w1,w2,w5,w0,w6],[w13,w1,w2,w488,w5,w0,w6],[w489,w13,w1,w2,w5,w0,w6],[w13,w1,w2,w5,w0,w490,w6],[w491,w13,w1,w2,w5,w0,w6],[w13,w1,w2,w5,w492,w0,w6],[w13,w29,w1,w2,w5,w0,w6],[w13,w79,w1,w2,w5,w0,w6],[w13,w166,w1,w2,w5,w0,w6],[w13,w1,w2,w5,w60,w0,w6],[w13,w65,w1,w2,w5,w0,w6],[w13,w140,w1,w2,w5,w0,w6],[w13,w246,w1,w2,w5,w0,w6],[w13,w107,w1,w2,w5,w0,w6],[w13,w1,w493,w2,w5,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 296 [1005669185257566943,16081341816688926710,3313843245912543072,16139808117505371255,3314124720370741586,3183102852494188439,16117305876528460511,2039522798615055474,8277342396602175967,2235771072053043662,3314494154163555834,2098110900620733927,9430433133762650847,16130750926646947312,9430317914935448194,3311696996501159603,9812771304584768360,12118616512818969631,2160269727843089743,2300185119833644959,16123435884379385340,16069738456275876738,9430493836796148866,8013012675635719678,11902445306957864432,17835062930681324255,16129692625545397037,10583205334553169105,5273138056096460274,18226595355241583327,17839566750269401389,15122824737830439213,16073628007647423997,10583196309721576290,18215614166230183418,16084093630479837229,12527094406099628146,18077047444742471087,2303923236190022618,16126173678243986620,11736322858093951185,3313192072853990896,3665667264593513274,11736231292747866354,9956886630091075061,7637084574756594399,4105769563566219999,18276416297270747871,16135585999565613613,3310553506505424369,13477916885808823075,3665871939298423007,4039152220000728306,17632400936375857887,4069897225845562157,12889173688089064159,10519620238606989017,12889276973387538285,16121529836578509306,1008158565857096498,16135040653601201992,3311976272720953266,17492789797889171212,2259731642297826349,10101001955606015485,18141308179600491231,16086227708831583277,16137292415461359154,16082867599757410242,16074523492450431042,16083993500737991634,13976871825618893584]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w13,w1,w2,w5,w9,w0,w6],[w13,w139,w1,w2,w5,w0,w6],[w13,w35,w1,w2,w5,w0,w6],[w13,w35,w1,w2,w0,w6],[w13,w1,w2,w18,w5,w0,w6],[w13,w1,w2,w18,w0,w6],[w13,w1,w2,w5,w0,w108,w6],[w13,w93,w1,w2,w5,w0,w6],[w13,w10,w1,w2,w5,w0,w6],[w252,w7,w1,w2,w0,w3,w4],[w36,w7,w1,w187,w0,w3,w4],[w7,w1,w2,w96,w0,w3,w4],[w36,w1,w2,w0,w81,w3,w4],[w72,w36,w1,w2,w0,w3,w4],[w130,w1,w2,w5,w81,w3,w4],[w253,w7,w1,w2,w0,w3,w4],[w7,w254,w2,w5,w0,w3,w4],[w7,w1,w2,w255,w0,w3,w4],[w72,w1,w129,w2,w5,w3,w4],[w7,w2,w144,w5,w0,w3,w4],[w7,w1,w2,w256,w0,w3,w4],[w2,w46,w494,w5,w0,w3,w4],[w1,w284,w2,w5,w285,w3,w4],[w495,w2,w46,w5,w0,w3,w4],[w496,w1,w2,w46,w0,w3,w4],[w1,w2,w46,w497,w0,w3,w4],[w286,w498,w1,w2,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 483) (nx := s27_x_5) (decHints s27_P 105 [18354933613913308847,17567748281040088365,14708621340541378538,16999679925115760122,17357682192330457823,16111643001073145869,3311239599227793890,16347906316056059726,5971697436961464119,12421202525096390143,2086116322822513375,18222372813442073311,16140388687293701677,17362185508845648642,4840798338166785805,16080973480239000363,16073663092573991410,14424456631513314034,1296336163040009713,16095915589702219307,18167357255323614850,3137664434967423277,88682481203843807,16081064993943511519,2204381182031762]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ (s27_d_6_3 ++ s27_d_6_4))) ++ ((s27_d_6_5 ++ (s27_d_6_6 ++ s27_d_6_7)) ++ (s27_d_6_8 ++ (s27_d_6_9 ++ s27_d_6_10))))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 (LevelN_append s27_l_6_3 s27_l_6_4))) (LevelN_append (LevelN_append s27_l_6_5 (LevelN_append s27_l_6_6 s27_l_6_7)) (LevelN_append s27_l_6_8 (LevelN_append s27_l_6_9 s27_l_6_10))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 667 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w2,w20,w5,w0,w17,w6,w3,w4],[w2,w20,w5,w0,w17,w3,w4,w8],[w16,w2,w20,w5,w0,w17,w3,w4],[w1,w2,w5,w0,w100,w6,w3,w4],[w1,w2,w5,w0,w100,w3,w4,w8],[w16,w1,w2,w5,w0,w100,w3,w4],[w10,w1,w2,w20,w0,w6,w3,w4],[w10,w1,w2,w20,w0,w3,w4,w8],[w16,w10,w1,w2,w20,w0,w3,w4],[w2,w20,w5,w0,w6,w3,w31,w4],[w1,w20,w5,w0,w6,w3,w11,w4],[w1,w20,w5,w0,w3,w11,w4],[w1,w2,w5,w0,w6,w3,w128,w4],[w1,w2,w20,w5,w0,w6,w8],[w7,w1,w20,w5,w0,w3,w4],[w1,w2,w74,w0,w6,w3,w4],[w1,w2,w74,w0,w3,w4,w8],[w16,w1,w2,w74,w0,w3,w4],[w1,w2,w5,w0,w101,w6,w3,w4],[w1,w2,w5,w0,w101,w3,w4,w8],[w16,w1,w2,w5,w0,w101,w3,w4],[w10,w1,w287,w2,w0,w3,w4],[w16,w1,w258,w2,w5,w0,w3],[w26,w90,w2,w5,w0,w3,w4],[w26,w27,w2,w5,w0,w6,w3,w4],[w26,w27,w2,w5,w0,w3,w4,w8],[w16,w26,w27,w2,w5,w0,w3,w4],[w26,w121,w2,w5,w0,w3,w4],[w97,w1,w2,w0,w3,w4],[w10,w26,w1,w2,w0,w6,w3,w4],[w10,w26,w1,w2,w0,w3,w4,w8],[w16,w10,w26,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w6,w3,w102,w4],[w1,w2,w5,w0,w3,w102,w4],[w26,w1,w5,w0,w6,w3,w11,w4],[w26,w1,w5,w0,w3,w11,w4],[w26,w1,w2,w5,w0,w6,w8],[w1,w69,w2,w5,w0,w3,w4],[w7,w26,w1,w5,w0,w3,w4],[w261,w1,w2,w5,w0,w3,w4],[w121,w2,w5,w0,w17,w3,w4],[w1,w9,w17,w12,w3,w4],[w1,w2,w25,w17,w3,w4],[w1,w2,w111,w0,w3,w4],[w1,w2,w9,w0,w17,w6,w3,w4],[w1,w2,w9,w0,w17,w3,w4,w8],[w16,w1,w2,w9,w0,w17,w3,w4],[w1,w2,w5,w17,w12,w6,w3,w4],[w1,w2,w5,w17,w12,w3,w4,w8],[w16,w1,w2,w5,w17,w12,w3,w4],[w33,w1,w2,w5,w17,w6,w3,w4],[w33,w1,w2,w5,w17,w3,w4,w8],[w16,w33,w1,w2,w5,w17,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1043 [12369893448889347375,1954837321239963439,3386981465486985911,3433237855312402639,13112122424441119442,6574675712872217224,11084750347942414111,14265586621778429590,3955560591690525033,4842455800935828282,15801965416705146207,3678838206523539275,17897123891478049611,1138019123535740372,1005955623750401210,13905670202465279240,15698082376078515215,428717919472114378,3745266524412244909,6866794205151296527,12631272628641550577,4562425904570800127,14267314606506004720,1135182807580053727,13797701910601114044,868119935194511867,12704377129277297337,5704105767199116793,13410357455268865520,5498045564869999777,4263744651451237625,18329374448280339376,358511501183569668,12878405671382133275,357948549738019730,5723068642072784123,3399941683547145456,5329337617233336522,11275287220626694701,17996583170531259784,10914239993602894961,13218548103498545017,17362436229816210705,2664626589247733913,9802941500898690139,7686140391495539611,12270984585896698026,4539740987402108925,13258555669175533524,16087969291607673042,1954841235810134211,8212933074225138359,7685967425004638205,6926084004330342262,3132695439590030592,10801720538137334455,8752629849259604345,10923366098530826134,17771021543822722967,3211470676786355517,10925558694246362299,13369908310917511856,11276843014208536475,4353971426631601535,16713060870369688191,6907355821935933451,2808640527052823986,3797461904522476986,5848886375295154271,4305305214647536465,8878552945396505395,940824861077371867,15818319427044080435,13023764433577148379,13231441505737741556,6889886946107965692,14648517142195780798,9948347070843187996,6758598225223994248,18437689867604172125,1138063789967151008,9195601646167236858,11869817325615030524,7740556313540999755,4707693942244220715,18086385408543507592,18018698640664624831,13784200143684296608,18140780476061381823,18082146810624696315,18018709684899345679,5737856748643045200,5452253453647566578,7722313725877357387,18274279645635614033,17460411742921137051,13020445357433906724,12278502466582621796,2460951089305485472,16312849714616918587,1946034304597048162,2460132956309664059,644964423942823524,10821752848779699167,10498191014335944238,12334913761983271358,16419956001603121638,7127336640812105368,16409211843695438745,16801538482126937746,16130190236615828405,1797756468194294755,4104656585119355087,13392905932337706523,12805485222563590163,1142214937267582570,14941454672630248996,2374680285618021617,10315113372906738609,2841597713126850800,4257625759674530485,15888191]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w84,w1,w5,w0,w3,w24,w4],[w84,w1,w2,w5,w0,w6,w3,w4],[w84,w1,w2,w5,w0,w3,w4,w8],[w16,w84,w1,w2,w5,w0,w3,w4],[w41,w1,w2,w0,w3,w24,w4],[w1,w2,w5,w0,w288,w3,w4,w22],[w1,w2,w5,w0,w17,w6,w3,w22],[w1,w2,w5,w0,w17,w53,w3,w4],[w15,w1,w499,w2,w5,w0,w3,w4],[w56,w1,w2,w5,w0,w17,w3,w4],[w1,w47,w2,w5,w0,w17,w3,w4],[w41,w15,w1,w2,w0,w3,w4],[w15,w1,w2,w5,w0,w500,w3,w4],[w15,w1,w2,w5,w0,w17,w6,w4],[w16,w32,w1,w2,w5,w0,w17,w3],[w10,w1,w2,w0,w17,w6,w3,w4],[w10,w1,w2,w0,w17,w3,w4,w8],[w16,w10,w1,w2,w0,w17,w3,w4],[w41,w1,w2,w0,w17,w6,w3,w4],[w41,w1,w2,w0,w17,w3,w4,w8],[w16,w41,w1,w2,w0,w17,w3,w4],[w1,w2,w98,w0,w3,w4],[w41,w1,w2,w0,w6,w3,w4],[w41,w1,w2,w0,w3,w4,w8],[w16,w41,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w501,w3,w4],[w1,w502,w5,w0,w3,w4],[w1,w2,w5,w0,w17,w3,w11,w4],[w1,w2,w5,w17,w6,w3,w19,w4],[w44,w1,w2,w5,w17,w6,w3,w4],[w1,w2,w5,w0,w6,w3,w262,w4],[w263,w1,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w17,w6,w8],[w7,w1,w2,w5,w0,w17,w3,w4],[w1,w2,w46,w5,w0,w17,w3,w4],[w1,w2,w103,w5,w0,w6,w3,w4],[w1,w2,w103,w5,w0,w3,w4,w8],[w16,w1,w2,w103,w5,w0,w3,w4],[w1,w2,w264,w5,w0,w3,w4],[w1,w90,w2,w5,w0,w24,w4],[w1,w90,w2,w5,w0,w3,w4,w22],[w15,w1,w503,w2,w5,w0,w3,w4],[w1,w90,w2,w5,w0,w4,w8],[w27,w1,w2,w5,w12,w6,w3,w4],[w27,w1,w2,w5,w12,w3,w4,w8],[w16,w27,w1,w2,w5,w12,w3,w4],[w1,w504,w2,w5,w0,w3,w4],[w27,w1,w2,w5,w0,w6,w3,w22],[w27,w1,w2,w5,w0,w53,w3,w4],[w15,w289,w1,w2,w5,w0,w3,w4],[w289,w1,w2,w5,w0,w3,w4],[w56,w27,w1,w2,w5,w0,w3,w4],[w27,w1,w47,w2,w5,w0,w3,w4],[w15,w27,w1,w2,w5,w0,w6,w4],[w16,w32,w27,w1,w2,w5,w0,w3],[w1,w2,w5,w0,w6,w3,w70,w4],[w1,w2,w5,w0,w3,w70,w4],[w27,w2,w5,w0,w6,w3,w31,w4],[w27,w1,w2,w5,w0,w3,w11,w4],[w27,w1,w2,w5,w6,w3,w19,w4],[w27,w1,w2,w5,w0,w6,w8],[w1,w259,w2,w5,w0,w3,w4],[w7,w27,w1,w2,w5,w0,w3,w4],[w260,w1,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1086 [445339844490978150,3521620561101148166,3591844525918850557,5040922022667827894,17764637700072536757,12733377460290376461,10439133924201668090,8607143235176439419,2276457917179868955,4465764423210835839,1729135550733950863,17343559368622915359,18199291585805856573,5440618512119881618,11751310855443647994,5217131056786487979,17339104493764172363,18066932400358809459,8266123035894815245,9160070584514091310,9158052670435038545,34324525941210609,12970153569750481007,9508120119746700165,17766945770029058159,12327867001536163746,10021088755150969525,13156973477719512603,14470082099622009521,17559441190851813816,12300766663119993888,18066940535460526763,2178466337115466752,2178350424648153465,1025531243342166393,17703451080164501355,10199559463846076266,13410484026543410317,17572770996835252641,5899502195088262904,17298071035086723951,17433855789952339697,13817623241131152815,11309094754039545298,15428762716111747611,17435561815615426897,3142558352554331934,5877618819829836315,7706239444320354069,1729030477630587919,12790207544796115631,3919093105510628020,2893610499875495966,16887103371165846064,5901437561363914799,3395210427257447230,17694497211970200765,12302333441599541125,4391349629978872351,2289784855997363676,12367102690954415274,16562504224823900703,1126456393349525953,13780914777680216312,15956113796159447804,12438287539072594409,16105145012814327709,1117170262282196384,1119286290864824120,5853302534974727928,12699949730766760619,12497442915064216319,18066940580954348363,15181404739027831053,15937666171338854193,17559901052385828338,4681244837982178294,11869882686761120230,13149089476979679334,12773354819103666870,17322642306560471221,15632948168451598992,17946581986191618918,3509909924889721357,4111665470910696203,12920646148080745146,5495510439654651957,14832903571013610060,17560573868761911540,2800137047976786832,3304755574556953885,11166018814760513663,11869535107724611453,13165203988064135755,12773357225862673074,12253714243210227893,1084400899448033126,9301596851525898009,12877678681874146484,13093239845354256050,1421714028054818992,3587945078639908026,14480004232777774367,17344247130191093603,1603527109642571601,11869882884598636767,10367653513689762845,2656962121057275724,6103141323725914306,16130220374376887627,15712485433455474240,5448239352524091576,9358226652952770399,6367822700270565373,14613926660301325105,15766171900009218289,9358229568245909977,17908862105404873977,17714295356948176272,10444350766944443765,17946722408109562831,10447453457153465516,5533797633566751307,3128670022409253964,12761091705563474731,2962789173601046704,2158653250356253903,17876158062381300599,13449080889177833435,12877678341921607492,1407432817036801714,14322346074001240456,7796379612336636150,116198166380]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w27,w1,w2,w46,w5,w0,w3,w4],[w1,w2,w9,w0,w160,w3,w4],[w15,w1,w2,w5,w0,w57,w4,w67],[w15,w1,w2,w92,w5,w0,w57,w4],[w15,w1,w2,w5,w0,w265,w4],[w1,w2,w5,w0,w160,w24,w4],[w1,w2,w5,w0,w3,w505,w4],[w15,w1,w2,w506,w5,w0,w3,w4],[w1,w507,w2,w5,w0,w3,w4],[w10,w1,w2,w0,w160,w3,w4],[w1,w2,w5,w0,w3,w508,w4],[w1,w171,w9,w0,w3,w4],[w1,w2,w509,w5,w0,w3,w4],[w121,w1,w2,w9,w0,w3,w4],[w121,w1,w2,w5,w0,w3,w22],[w15,w1,w290,w2,w5,w0,w4],[w10,w121,w1,w2,w0,w3,w4],[w510,w1,w2,w5,w0,w3,w4],[w15,w511,w1,w2,w5,w0,w3,w4],[w512,w1,w2,w5,w0,w3,w4],[w116,w1,w2,w9,w0,w6,w3,w4],[w116,w1,w2,w9,w0,w3,w4,w8],[w16,w116,w1,w2,w9,w0,w3,w4],[w14,w2,w9,w0,w3,w4],[w1,w9,w0,w12,w3,w24,w4],[w15,w1,w9,w0,w12,w3,w4],[w1,w2,w25,w12,w3,w4],[w1,w2,w9,w0,w59,w3,w4],[w1,w2,w9,w0,w12,w6,w3,w4],[w1,w2,w9,w0,w12,w3,w4,w8],[w16,w1,w2,w9,w0,w12,w3,w4],[w39,w9,w0,w12,w3,w4],[w14,w9,w0,w12,w3,w4],[w1,w9,w0,w59,w12,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 947 [5419272125505710321,6930584311343681018,84322342916744292,13600003476410885633,17879962882106324883,3679710902424340496,12927723493732401638,434143490258660013,15801844323206071859,411053817483016779,12733106691578705590,11869307978102649012,7728371249426577995,3797857289921833771,13126587626287417476,3344320086746209122,4376121268054151505,12007927341441037884,1348461636251411302,2885412648013313301,7753195669693539886,16581733097660660087,547072557069201553,4255329642793106526,6946420595304909670,13165793083951309619,9811730197888021170,4735079525005854210,13141785295742276710,6926079029267058625,4661423661645848678,7377500601858681119,27122045882578528,9827667385811120351,6946295551506122342,7040920888500693760,13958451113207697846,3170567537052204751,5407522106830864143,1536126781066265396,7378224969742042218,15632000911836669536,12991627408009834719,1536126781066264752,7208961955926345803,8753103166859403326,11371468879099196955,10914998106959493015,2173399764708762038,17337044509206390246,10923366093751290141,18127516252842712583,10416832406393873229,4256941343637696656,558974191868641348,4918757626103074576,1366900619607487711,1241651070264078655,4904959854434505184,11767326654609658335,10817374764379800098,5616481227117971856,10511125455121279427,11391592880412909208,16200377990120087024,6493615213810163185,39131736435606751,414339687205927956,1446422027090174431,18281271682880249348,16797850921768090604,5619526822484456671,558728691046277043,14938713338103177695,2159935476544262079,12730020229339216970,1439922486243352334,10511290979132115908,6493611915272780219,10883394772578495724,10408304111766966393,5618768447419160471,16081211714052481156,4497764377614483361,1004309339844263456,17350977313918968011,17783322879656909581,14631622116369681165,12816992880147046950,443076858999728370,1004403979766990272,5332495050539243,6115628745862356464,1241088]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w68,w1,w9,w0,w12,w3,w4],[w1,w9,w0,w12,w6,w3,w4],[w1,w9,w0,w12,w3,w4,w8],[w16,w1,w9,w0,w12,w3,w4],[w34,w1,w9,w0,w6,w3,w4],[w34,w1,w9,w0,w3,w4,w8],[w16,w34,w1,w9,w0,w3,w4],[w106,w2,w9,w0,w3,w4],[w1,w9,w0,w3,w24,w4,w22],[w1,w2,w25,w0,w3,w24,w4],[w38,w1,w2,w0,w3,w24,w4],[w1,w2,w9,w0,w6,w3,w22],[w1,w2,w9,w0,w53,w3,w4],[w56,w1,w2,w9,w0,w3,w4],[w15,w1,w2,w9,w0,w3,w4,w67],[w15,w1,w2,w92,w9,w0,w3,w4],[w1,w47,w2,w9,w0,w3,w4],[w15,w1,w2,w25,w0,w3,w4],[w38,w15,w1,w2,w0,w3,w4],[w15,w1,w2,w9,w0,w6,w4],[w16,w32,w1,w2,w9,w0,w3],[w58,w1,w2,w25,w3,w4],[w1,w2,w25,w0,w6,w3,w4],[w1,w2,w25,w0,w3,w4,w8],[w16,w1,w2,w25,w0,w3,w4],[w38,w1,w2,w0,w6,w3,w4],[w38,w1,w2,w0,w3,w4,w8],[w16,w38,w1,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1003 [89812789410473570,16171051808717992255,414331560869371379,1438814178613637343,1953984716000063488,11496577267666870882,13237127395255306433,16069156902325317655,5474883868420932785,16226259387328279007,17379131467377873904,7073780623485164853,13898104382149156194,10643625704464306113,16069127127198063931,16074456679201050289,7066979111063977393,89808116529740070,15930060712981122544,1146430751911243919,14033462645407938244,17379131450329583310,8881617094415826706,8883266822865994207,4292978331212735022,4556532289230536961,18099959185138257401,5743459496202288141,13381031548965511931,17298358953219799955,3456788894296436914,5417720069738181371,1818112374539066267,14537543934788432128,3417225632847821238,2747955482632106747,2442672978846513442,8748126868485448290,4477121969505532281,13779921894448701631,17595295412932075157,14136654382345706525,4752475467041161975,4918484685212020927,16792121129841986537,8760558864257589746,17374339872605704601,16111924599482024416,3396262109068259684,8266123433737658876,17976522973052893486,72339574741923761,17610446398311161753,15809564866243624881,17616895497961700284,2157434757715373085,2159126238047664988,14295796977147877772,1973067825601564347,8969841962855430070,16103600665342460687,84322343922300865,13600003654401375233,13164883158771656219,17855004237245100722,16103721207504796481,4754613477042814145,16953739017331178617,13351406754701122428,14971226834061071026,16072955553620400974,2203420739357245121,1288049203461853727,5619418949562261401,17985417141258938774,17086110331018254625,3130771832400846320,1707420025787881335,16080087623635931392,17295963453919820388,8883278514957004061,8891930917023271876,1043506647870994495,16933703017967964639,13546996198195051755,18027799270959856763,2799158492338717,16081793385287779846,279608022628437860,2293442853775991166,10117733538543485122,16195966666453847052,15122926049179066256,5619579601137295255,7268647199449407254,870004797771661515,17351594260322779393,3390684913327867149,5497806612126834172,14971319513123179679,2448003593276358596,5482219119735283193,2446804599821169857,152842017437396812,2171291175166865951,18217587817634209644,3429451600501186,7803649572427731308,14325606056112582508,2160653660224888318,3441584426655312925,13951884202042401276,14309789529521959104,16135586015923376320,5617888076738043857,7268682383855050550,9151609181157847069,3323078727590606530,14177825167236002431,12823369599918850740,17992436092416649564,16080097105129061917,14031843613234819809,17645630664958195141,14636430679663974695,17473718529165227716,11253637639733001]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w513,w1,w2,w9,w0,w3,w4],[w1,w2,w9,w0,w514,w3,w4],[w1,w2,w515,w0,w3,w4],[w1,w2,w9,w0,w161,w3,w4],[w1,w2,w516,w0,w3,w4],[w1,w2,w9,w132,w0,w3,w4],[w1,w2,w9,w0,w6,w3,w31,w4],[w1,w2,w9,w0,w6,w3,w11,w4],[w1,w2,w9,w0,w3,w11,w4],[w1,w9,w0,w6,w3,w11,w4],[w1,w9,w0,w3,w11,w4],[w43,w1,w9,w0,w6,w3,w4],[w152,w1,w2,w9,w0,w6,w3,w4],[w1,w2,w9,w0,w6,w3,w19,w4],[w1,w2,w9,w0,w6,w8],[w7,w1,w2,w9,w0,w3,w4],[w1,w2,w517,w0,w3,w4],[w1,w2,w46,w9,w0,w3,w4],[w2,w83,w5,w0,w6,w3,w4],[w2,w83,w5,w0,w3,w4,w8],[w16,w2,w83,w5,w0,w3,w4],[w1,w2,w76,w0,w6,w3,w4],[w1,w2,w76,w0,w3,w4,w8],[w16,w1,w2,w76,w0,w3,w4],[w136,w1,w2,w5,w0,w4,w8],[w16,w518,w1,w2,w5,w0,w3],[w136,w1,w2,w5,w0,w4,w519],[w136,w1,w520,w2,w5,w0,w4],[w1,w2,w5,w0,w6,w3,w113,w4],[w1,w2,w5,w0,w3,w113,w4],[w1,w77,w5,w0,w6,w3,w11,w4],[w1,w77,w5,w0,w3,w11,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 983 [10570715001060563227,11037175879608897537,17853893767371811164,14504225889567972161,10572583024079418103,10792243257314744619,6817266549577136329,16408506349352721979,4263517119527485075,16942043731810445630,13853082007438236446,10572567379389062647,13612993592422367531,11055068875366721980,16407373994937695083,14047888039571526320,5237793801401138223,16070464945897267264,17076541483564139729,7934769540061708289,13322175306545361334,13970021279243683767,8907590080209895930,2007228277707209707,12902667156426023350,862351502925766135,17848943430592068731,3128837486886903617,8883830180355844971,17856129178833513284,16099557214877892125,14397411932488847057,17852304030462101704,5167801166244994875,2268825022404763516,18068968905737444852,15810200942279646017,14821557321028451999,18280939778052324791,15799469396363001629,1009360272269374495,17852478938070110687,2268806170268363568,17347720912365879796,139716170635770881,17302621909640737247,4825545117777493057,4753466046775828348,8897845255437606779,2158954998433779580,3388896698404298637,4753483571226442752,17489948745038098911,2160023436877487645,2159392179517251467,2157507697320255262,12487828432072068031,16103831773950696911,12748214926255511521,17941423587194445308,14631946673423613005,14924351847275229663,3323076965766913869,14118423959827336572,16082050238499462647,18428362122128702961,7722314275102616337,5314164335637172225,13376217636665275663,16117571625633693375,16999908946125698017,10793323705811357673,16960094807963308446,13590563735295728414,8978941505762045851,1153320812739795900,15122887161448973467,12978947226671652348,13005076249225141751,12770819588550697703,17708399593595605011,17294631212488384403,13041089643783708532,1418999009683057199,8426252584137514299,5692600469207911920,5138496626553222391,1241651073620679579,16843382683390505216,6633229746823415491,5165849537237362511,5166790054189916027,84181569657122427,17960192646256877313,17969134012247010317,18108126362662497293,3104318576618327988,7786143282618028721,4581842383144876383,11187616752225457657,10804417054777218203,16840875244242165627,7786153519726642880,7089382640756603231,13928592389807864827,3463289819469265684,5312475312412152051,818347881593549745,7812790545846655755,7101066052134367715,5498045564869933922,1158478246073537729,16083361390867198768,10086162410993039552,10660918619274951444,1007048058322417983,4624617068330611750,4846972411299805195,13164785531022194611,1004501158363206930,3310815189851304998,5168069748308631376,3314352318199160644,13670116876900053776,207125431290109431,940824750306940855,6593320396357351347,23939724038863739]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w1,w77,w2,w5,w0,w6,w8],[w153,w1,w2,w5,w0,w3,w4],[w1,w267,w2,w5,w0,w3,w4],[w30,w39,w2,w0,w3,w4],[w39,w2,w5,w0,w59,w3,w4],[w68,w39,w2,w5,w0,w3,w4],[w39,w2,w5,w0,w12,w6,w3,w4],[w39,w2,w5,w0,w12,w3,w4,w8],[w16,w39,w2,w5,w0,w12,w3,w4],[w14,w1,w2,w5,w0,w6,w3,w4],[w14,w1,w2,w5,w0,w3,w4,w8],[w16,w14,w1,w2,w5,w0,w3,w4],[w30,w14,w2,w0,w3,w4],[w14,w2,w5,w0,w59,w3,w4],[w68,w14,w2,w5,w0,w3,w4],[w14,w2,w5,w0,w12,w6,w3,w4],[w14,w2,w5,w0,w12,w3,w4,w8],[w16,w14,w2,w5,w0,w12,w3,w4],[w14,w2,w5,w0,w3,w521,w4],[w14,w522,w2,w5,w0,w3,w4],[w14,w2,w5,w0,w3,w24,w4],[w15,w14,w2,w5,w0,w3,w4],[w10,w14,w2,w0,w3,w4],[w14,w2,w5,w0,w6,w3,w4],[w14,w2,w5,w0,w3,w4,w8],[w16,w14,w2,w5,w0,w3,w4],[w30,w1,w2,w0,w3,w24,w4],[w1,w2,w5,w0,w59,w24,w4],[w1,w2,w5,w0,w59,w3,w4,w22],[w1,w2,w5,w0,w12,w6,w3,w22],[w1,w2,w5,w0,w12,w53,w3,w4],[w15,w1,w291,w2,w5,w12,w3,w4],[w56,w1,w2,w5,w0,w12,w3,w4],[w1,w47,w2,w5,w0,w12,w3,w4],[w15,w32,w1,w5,w0,w12,w3,w4],[w30,w15,w1,w2,w0,w3,w4],[w15,w1,w2,w5,w0,w292,w3,w4],[w15,w1,w2,w5,w0,w12,w6,w4],[w16,w32,w1,w2,w5,w0,w12,w3],[w10,w1,w2,w0,w59,w3,w4],[w10,w1,w2,w0,w12,w6,w3,w4],[w10,w1,w2,w0,w12,w3,w4,w8],[w16,w10,w1,w2,w0,w12,w3,w4],[w30,w1,w2,w0,w59,w3,w4],[w68,w30,w1,w2,w0,w3,w4],[w30,w1,w2,w0,w12,w6,w3,w4],[w30,w1,w2,w0,w12,w3,w4,w8],[w16,w30,w1,w2,w0,w12,w3,w4],[w30,w1,w2,w0,w6,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1078 [15903846369891954013,16076948711296253109,3601959182170632962,13597777807792798899,1138153470278300476,14684861859841977853,2025718030863303391,11870661373458509071,15183524081233839290,9534034134221107901,851444986795034815,10084901861960171444,5463144591285681423,3110697893216167098,16088064802302243179,11188238386218679042,13898056760392707102,1970639819532521723,10893734611409548629,8753160521996801943,18231380258046993785,5405639351816151085,13194232991834054150,16136447981823272305,341047477904735424,2472959369348654262,14703687363264777717,2159671598386320095,13831383371463590106,17306764601574947026,16081563917865790965,206920340543057825,17711546781821433757,1967498390952423725,16153831385849526047,18065524297915510266,11719088807000834349,17345634715845078514,8536136218902769965,7451037801632982887,8534854962375915111,3313544176407574134,3038411657892257745,6311677573615067616,2265872544061870674,8727978973368897015,3310940497456014743,12817205087334061330,16112854802947517937,15286025633409228562,2512817474385944060,15380406214639824374,14186151299155943250,16225898960666556371,6945221766350559914,15403682548132510073,3290449774262448626,12260296371112141482,8957086948338115295,16081626849694081126,10922921047958105378,3286587530472128519,11991446925256344799,3310744225673876013,2768804334894784259,27060278007049506,8603959946451825375,8536140394875156086,7450957462789576550,3665740078566958951,3665827656868507126,2968681313309220776,11262922344406594271,18358044143595500255,6536860051211006765,6470884175835312863,3312150196706735903,17522936799080947683,17450642416539140047,3759927632950268973,7122328032745239263,16370011933838587307,17600876184204156461,8616074335316028017,15194915834355342009,16100920909907959282,8212088380841653298,3130768613726694701,2276453508326070135,5618685927817224056,1510992096158818110,14429990667118623,1063095634942448964,5616183018367177599,3443316367445449566,4446229265373212153,3311904785793474523,17105539246529139604,16069738463013179731,3312885996310494865,3452836844218831635,3313739476615048696,10513419626938031907,16111932581546530681,8614908836015569986,5620284385534771705,2254110657623224766,16442063618099248574,12777520494151596095,2158406057391443440,13081549564873944858,7040845353596401842,4335891468037134617,16108598572258103100,16092297012644500786,2375843747942679634,7290753108067889887,5617488212883626933,3665649677474163759,11004740488035389447,17502418685335279254,13039292102185289005,6131951718190199058,6508510160810349809,13890596624083013637,3310528437227105784,5531878250624447877,15072981716661124092,6349897709651308023,14624559446496137951,1872955247780822726,7605220272476294156,16124063113467001193,5618314064786486244,17659125761377784238,3310514124822417172,2180075302]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_6 : List (List Nat) := [[w30,w1,w2,w0,w3,w4,w8],[w16,w30,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w117,w12,w3,w4],[w118,w1,w2,w5,w0,w12,w3,w4],[w1,w2,w5,w0,w59,w292,w3,w4],[w68,w1,w2,w5,w0,w59,w3,w4],[w1,w2,w5,w0,w12,w119,w3,w4],[w68,w266,w1,w2,w5,w0,w3,w4],[w523,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w12,w3,w11,w4],[w1,w2,w5,w12,w6,w3,w19,w4],[w44,w1,w2,w5,w12,w6,w3,w4],[w1,w2,w5,w0,w6,w3,w75,w4],[w37,w1,w2,w5,w0,w12,w3,w4],[w37,w1,w2,w5,w0,w6,w3,w4],[w37,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w12,w6,w8],[w7,w1,w2,w5,w0,w12,w3,w4],[w7,w1,w5,w0,w12,w3,w4],[w1,w2,w5,w0,w49,w12,w3,w4],[w1,w2,w5,w0,w49,w3,w4],[w1,w2,w46,w5,w0,w12,w3,w4],[w1,w2,w5,w0,w55,w12,w3,w4],[w1,w2,w5,w0,w55,w3,w4],[w1,w2,w115,w0,w6,w3,w4],[w1,w2,w115,w0,w3,w4,w8],[w16,w1,w2,w115,w0,w3,w4],[w10,w1,w2,w0,w293,w3,w4],[w16,w1,w2,w5,w0,w154,w3],[w34,w10,w1,w2,w0,w6,w3,w4],[w34,w10,w1,w2,w0,w3,w4,w8],[w16,w34,w10,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w6,w3,w64,w4],[w1,w2,w5,w0,w3,w64,w4],[w34,w1,w2,w5,w0,w6,w8],[w1,w2,w5,w0,w61,w3,w4],[w34,w7,w1,w5,w0,w3,w4],[w155,w1,w2,w5,w0,w3,w4],[w1,w120,w2,w5,w0,w6,w3,w4],[w1,w120,w2,w5,w0,w3,w4,w8],[w16,w1,w120,w2,w5,w0,w3,w4],[w33,w1,w5,w0,w3,w24,w4,w22],[w33,w1,w2,w5,w0,w6,w3,w22],[w33,w1,w2,w5,w0,w53,w3,w4],[w33,w56,w1,w2,w5,w0,w3,w4],[w33,w1,w47,w2,w5,w0,w3,w4],[w33,w15,w1,w2,w5,w0,w6,w4],[w16,w33,w32,w1,w2,w5,w0,w3],[w1,w2,w5,w0,w6,w3,w271,w4],[w33,w1,w2,w5,w0,w3,w11,w4],[w33,w1,w5,w0,w6,w3,w11,w4],[w33,w1,w5,w0,w3,w11,w4],[w43,w33,w1,w5,w0,w6,w3,w4],[w33,w1,w2,w5,w6,w3,w19,w4],[w33,w1,w2,w5,w0,w6,w8],[w33,w7,w1,w2,w5,w0,w3,w4],[w33,w1,w2,w46,w5,w0,w3,w4],[w122,w1,w2,w5,w294,w3,w4],[w10,w295,w1,w2,w0,w3,w4],[w1,w2,w524,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_6 : LevelN true s27_T 7 s27_d_7_6 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1100 [13678205917357785311,7595755636876556466,2256674181430739449,1089451037911094520,10838241856579142132,5698550588049337849,14322221832718119377,2239679153430658766,1360069692601893368,9596596185998237183,1360054057031941908,8515732614726954480,809859608309486303,15241255032199045624,16073679089895934771,3312787712622063906,5791052254069069221,17344775997505633272,16574089574874064429,2176334963604135507,11758333142599881190,7124466946474631010,12817177666672465168,18114285925328891384,3683132863105320493,14105245643153695455,16083514678763581912,214679504431215122,16090224252219847391,13165166597597606258,9275304931409441458,8799462677940800267,2823176629493035055,1526147311602954287,17542329575726072543,1359908532695020845,3312418276480579027,16090668905088081730,14635796395621408177,6281945146334584604,5971622670208524093,5596933840312335044,1098101118337831647,16086122157010975927,17570938888836218722,17895072170510227245,8277504093522681680,6281944661226553274,4268224072040280799,1765726007636471281,17311627158199683320,16079027100494831917,3310289621835710322,2250967532925877205,17659422542989307390,16085469523773190701,11494119596532560258,18059961879325551359,1456085393209239597,16099072540999343892,6354001515785925762,5814346510733166635,815637645362388891,1359882775690154165,7506937293320629750,11664222679951430367,5971558787368627708,12877681751077957106,795788618810819254,16696105271105562147,17660042100312950978,15050911167971040132,15050894686872896758,14966863781865858598,13678198615167705039,3312484855735194898,11206355824013758360,3140305931320305743,13280969637053667627,9583324422891032271,13085059524875647055,1690850360324205426,14106051272035112727,6072652360888152307,795900849424134389,5881569894276498143,1097801591586325215,5890954432177328335,16111822610788906427,661455029126111106,14592471192163972412,13276824865432534470,11870842895372725744,16069397324629932619,3311064096742814145,1348461636360527689,15409141458963313941,5605764174785666234,15905248014700741343,8139991604863885107,15903779147499747464,8139991465214081268,17839566716803682251,1119476499365222445,17890637204612162743,12190671064461711661,9420284532779330411,11237619113218557317,18118252946204260111,830981334524558607,4312528643048005387,16077730681724264251,16100643270747353250,4952451846392313490,5816032449434749707,17994612283472621749,2814592470688406061,2495803067877939402,9997392807106633488,13405855145165828520,17446951275420633776,12721576003488270893,16096976807699603269,8355607845660531137,17883566524356155071,17595613350878772253,2129087693975126212,5898904016697044465,17660786433790534225,17585828865537994013,2158034366744197677,13093430123111873533,11109809234203473653,2157464614576918029,2160499524964987662,14568565380418056990,14110276612249542493,12406886943869815489,2247794992355282891,12809593928197208195,11736233491699642828,3598870666190729723,18348473146604909343,4475998721151631665,1516545590638498737,7376985585584779019,2163226684058518399,8761602628564376405,10472304509856477623,11058480093466706633,10923250681899647095,10572085327614678935,10923332975761789623,14258500284267850615,198364114]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_7 : List (List Nat) := [[w1,w2,w5,w0,w525,w3,w4],[w1,w526,w2,w5,w0,w3,w4],[w1,w137,w85,w5,w0,w3,w4],[w106,w2,w5,w0,w3,w4,w527],[w106,w528,w2,w5,w0,w3,w4],[w106,w2,w5,w0,w3,w4,w22],[w15,w529,w2,w5,w0,w3,w4],[w10,w106,w2,w0,w3,w4],[w10,w1,w2,w0,w3,w24,w4,w22],[w1,w2,w5,w0,w6,w24,w22],[w1,w2,w5,w0,w53,w24,w4],[w15,w1,w2,w92,w5,w0,w3,w22],[w1,w47,w2,w5,w0,w24,w4],[w10,w15,w1,w2,w0,w3,w4,w22],[w15,w1,w2,w5,w0,w6,w22],[w1,w2,w28,w0,w3,w24,w4],[w10,w1,w2,w0,w6,w3,w22],[w10,w1,w2,w0,w53,w3,w4],[w1,w2,w5,w132,w0,w3,w22],[w170,w1,w2,w5,w198,w3,w4],[w1,w2,w5,w0,w123,w3,w4,w22],[w296,w1,w2,w5,w0,w24,w4],[w530,w1,w2,w5,w0,w3,w4],[w199,w1,w2,w0,w3,w4,w22],[w1,w2,w5,w0,w161,w24,w4],[w1,w2,w5,w0,w3,w531,w4],[w162,w2,w5,w0,w3,w24,w4],[w1,w2,w85,w5,w0,w3,w24,w4],[w1,w2,w5,w0,w297,w24,w4],[w1,w2,w5,w0,w3,w188,w4],[w1,w298,w5,w0,w3,w4,w22],[w1,w2,w138,w0,w3,w4,w22],[w1,w2,w5,w532,w0,w3,w4],[w1,w2,w5,w0,w6,w3,w31,w22],[w1,w2,w5,w0,w6,w3,w11,w22],[w1,w2,w5,w0,w6,w3,w19,w22],[w44,w1,w2,w5,w0,w6,w3,w22],[w91,w1,w2,w5,w0,w6,w4],[w10,w1,w2,w0,w3,w299],[w10,w1,w2,w0,w163,w3,w4],[w122,w1,w2,w5,w0,w3,w300],[w10,w1,w2,w0,w163,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_7 : LevelN true s27_T 7 s27_d_7_7 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1059 [12817266615639128651,1004307684078826166,13092158411242754221,12877678144039570340,795804011382183602,1156927028971138564,12295355332603661313,10810369901914465839,9395339507475023767,7132189338682174082,9809368404566893226,16122057565600639650,16096699213796502480,10810379796596271685,15635848073639233431,8731178816273785487,4542736898147344535,14709367028005873250,8536405314219278432,7383218890285803126,8536140375297310311,8484534013074503286,18136473845432710774,13525378075838956637,8894006392343914429,16072919755701531359,13479128076545377442,17294019240943023831,830584831268871437,5167804774207619256,3675415443019789108,11184184118504818843,11212630993196565791,6582973125471952691,8913692056104591164,5168742293917347318,13143768159955760139,8897785887496584397,2233920852551983052,8603697692178021577,3132138905941932295,6187832642621174455,18147922915228515284,14496967322631117613,805574321409254853,13487700603575972575,9610105201957219824,12889226528071400252,10028218904550841850,14497361398568028971,4340433549952495090,396147701134890892,6560349378355872768,6339132036837089115,13308664711905080661,2292577447430150280,4915216146309887408,16203858013911380872,1008259919616064176,1241651959791825694,7729078885082159963,1459460433179781931,18306884055730182277,3141110167362179040,17730099400219194039,16937846131914051063,2884252933492608,830917795710513988,16155594940653128459,15385844451124623025,7386097694293625606,3344602679644458486,4257590982509359327,12747111503393457073,13275712365580964016,18307081895364933760,4314727784259001869,795880194468579387,3313043646830534475,12996064987419900667,4594784191991647733,1949971720168453820,595750633704829195,12889405547570323200,16077293996144417541,14515722965570784,16102304766871627239,5836712888683173600,8627555153592524625,7710219960012028491,396511071531920171,10365298431761908804,17348674849311405501,13570998542702455837,16110215562730590391,12953161373565956802,16720471038058749709,2030548124828442100,16094789735378914803,2202796339083382194,10923366098542695911,6775550841741350807,3346938870975897275,8753160913406768923,14468255670527424377,16097659616754381763,13094628869099630032,6043930811852968437,10801635843276109717,10923366098549577518,4349922508365338519,30]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_8 : List (List Nat) := [[w533,w1,w2,w5,w0,w3,w300],[w534,w1,w2,w0,w3,w4],[w1,w2,w5,w535,w0,w3,w4],[w536,w1,w2,w5,w0,w3,w4],[w1,w164,w2,w5,w0,w3,w4,w67],[w1,w164,w2,w92,w5,w0,w3,w4],[w15,w1,w537,w2,w5,w0,w3,w4],[w16,w32,w1,w538,w2,w5,w0,w3],[w1,w2,w5,w0,w200,w3,w4,w67],[w1,w47,w2,w5,w0,w301,w3,w4],[w189,w15,w1,w2,w0,w3,w4],[w15,w1,w2,w5,w0,w539,w3,w4],[w16,w32,w1,w2,w5,w0,w301,w3],[w1,w201,w2,w5,w0,w3,w133,w4],[w1,w201,w47,w2,w5,w0,w3,w4],[w15,w2,w540,w5,w0,w3,w4],[w15,w541,w1,w2,w5,w0,w3,w4],[w16,w32,w1,w201,w2,w5,w0,w3],[w10,w56,w1,w2,w0,w3,w4],[w15,w32,w1,w2,w5,w0,w3,w67],[w10,w15,w1,w2,w0,w3,w4,w67],[w542,w32,w1,w2,w0,w3,w4],[w15,w1,w2,w5,w0,w88,w4,w67],[w15,w32,w1,w47,w2,w5,w0,w4],[w10,w15,w1,w2,w92,w0,w3,w4],[w15,w1,w2,w92,w5,w0,w88,w4],[w10,w1,w47,w2,w0,w3,w4],[w10,w15,w32,w1,w2,w0,w3,w4],[w15,w32,w1,w2,w5,w0,w6],[w15,w1,w2,w28,w0,w3,w4],[w10,w15,w1,w2,w0,w6,w4],[w16,w10,w32,w1,w2,w0,w3],[w15,w1,w2,w543,w5,w0,w4],[w15,w1,w2,w5,w0,w272,w4],[w15,w1,w2,w5,w0,w202,w4],[w15,w1,w2,w5,w0,w544,w3,w4],[w1,w2,w5,w0,w545,w3,w4],[w15,w1,w2,w5,w0,w203,w3,w4],[w15,w1,w2,w546,w5,w0,w3,w4],[w1,w547,w2,w5,w0,w3,w4],[w199,w32,w1,w2,w0,w3,w4],[w15,w302,w1,w2,w5,w0,w3,w4],[w302,w1,w2,w5,w0,w3,w4],[w15,w162,w2,w5,w0,w3,w4],[w15,w1,w2,w85,w5,w0,w3,w4],[w15,w1,w85,w5,w0,w3,w4],[w15,w303,w1,w2,w5,w0,w3,w4],[w303,w1,w2,w5,w0,w3,w4],[w15,w1,w2,w548,w0,w3,w4],[w15,w156,w1,w2,w5,w0,w4],[w10,w1,w134,w2,w0,w6,w3,w4],[w10,w1,w134,w2,w0,w3,w4,w8],[w16,w10,w1,w134,w2,w0,w3,w4],[w10,w54,w2,w0,w3,w4],[w10,w1,w2,w28,w0,w6,w3,w4],[w10,w1,w2,w28,w0,w3,w4,w8],[w16,w10,w1,w2,w28,w0,w3,w4],[w99,w2,w28,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_8 : LevelN true s27_T 7 s27_d_7_8 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 1047 [4612849843129705986,15129998113967413113,8616993231095072176,13373275786664130457,8753160913297170038,8617489974632741241,4614583938925708768,9224135865493619009,1202656058808490052,7728371248977824512,830926312874650411,945525042560305924,5407451723878867486,14247736331603163034,4060864081797624380,10050959015331957606,859355432030170605,17617897112355419403,3130763836603621250,4275388785357197799,11253917983650557047,6223397166668498807,253806204131786451,13559769767965028528,1562898727807452431,1854852886112698683,7395457069904688512,17753471280079378090,7522664639308881825,18023124646587146030,6590558411736454749,11235405679382564739,16108016368947098911,7357601921997995970,1352580910881385499,3868789567036383937,8271371847848451188,2194518687186627515,1007364716050899167,17503048604625877918,11389034876418629133,949695290503460127,4343822195521344223,9299912351806991404,3255531552145322255,1973060625965760991,10575227446259104918,1093297648388533500,4376158237519326719,9275248292311842575,14126455800084953099,8891930696030373820,8881396740960477051,8615391390896827892,11029316773624904665,15446777585664508639,8345978764279743719,17471115989468841849,14429396810044763437,3212130021833160133,16081389763133443644,12694524474602420146,7365459017164245947,11492392397614874777,10068839045408989936,17370177055729528862,16073612958080958480,3593947271144730834,306251797741731843,13423902799158052992,810846154171408292,12877678643866236031,9608526749621940918,9314838550533944408,13423968299300774531,7722313725703664804,13105554648369141073,17730093284915096434,16081917524899353879,9274353444419239776,13165297439481312388,807420047387964082,12028531580310835979,77603193004023658,17502901349636662800,850278731655546637,829507572644894776,12731677330707581832,15589031957536567296,14847793806457048798,3128674099181276036,9260597174208654123,16198900234159065876,9070494971363004660,4349200798600835767,8752708552309037884,1094911343889154167,537581365591557729,15195106857405363264,1182027096515983576,8510548938200109791,17827061205469886070,16095303423520139008,6769441162558046162,16108684461308841159,3327580719438069714,3310725766476147532,16108101220638258958,10055256730733032162,8583458343404762823,16687973621581838231,8753160914246137745,12324863334457897399,16347871131596425904,1674490818037]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_9 : List (List Nat) := [[w54,w2,w28,w0,w3,w4],[w1,w2,w28,w0,w6,w3,w4],[w1,w2,w28,w0,w3,w4,w8],[w16,w1,w2,w28,w0,w3,w4],[w10,w549,w1,w2,w0,w3,w4],[w10,w1,w104,w2,w0,w6,w3,w4],[w10,w1,w104,w2,w0,w3,w4,w8],[w16,w10,w1,w104,w2,w0,w3,w4],[w10,w1,w2,w0,w550,w3,w4],[w551,w10,w1,w2,w0,w3,w4],[w10,w1,w2,w0,w161,w3,w4],[w10,w1,w2,w132,w0,w3,w4],[w10,w1,w2,w0,w6,w3,w275,w4],[w10,w1,w2,w0,w6,w3,w31,w4],[w10,w1,w2,w0,w6,w3,w11,w4],[w10,w1,w2,w0,w3,w11,w4],[w43,w10,w1,w2,w0,w6,w3,w4],[w10,w1,w2,w0,w6,w3,w19,w4],[w10,w1,w2,w6,w3,w19,w4],[w10,w1,w2,w3,w19,w4],[w44,w10,w1,w2,w6,w3,w4],[w10,w1,w2,w0,w6,w8],[w1,w2,w552,w0,w3,w4],[w10,w7,w1,w2,w0,w3,w4],[w10,w1,w2,w46,w0,w3,w4],[w158,w2,w5,w0,w123,w3,w4],[w135,w2,w5,w0,w123,w3,w4],[w135,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w277,w203,w3,w4],[w1,w2,w5,w0,w123,w3,w4,w193],[w159,w1,w2,w5,w0,w123,w3,w4],[w194,w1,w2,w5,w0,w203,w3,w4],[w1,w2,w553,w5,w0,w3,w4],[w1,w2,w554,w0,w3,w4],[w1,w2,w5,w0,w3,w151,w4],[w1,w191,w2,w85,w5,w0,w3,w4],[w1,w2,w85,w5,w0,w3,w278,w4],[w192,w1,w2,w273,w5,w0,w3,w4],[w555,w1,w2,w85,w5,w0,w3,w4],[w1,w2,w5,w0,w3,w195,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_9 : LevelN true s27_T 7 s27_d_7_9 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 919 [6775075248460046311,18006200061930234591,7601563750849529949,3312870513383967849,12889140702697873404,10049984382750907897,130091952550108929,18041154837920217695,16095352677992488493,15545741900523149538,18230058901441798043,1782256360385927164,16995990018956447760,3312844381797223921,1153335714333220623,3310639268276861535,16115552815147048814,6898878724843685842,8194151738470265530,14524483812122079671,3170702878091494338,3399647124105496031,16073611999821148873,13369827524667634674,3311820143091441563,3174467350324705599,13309764940372851820,13308349004543210168,13047743723450276705,12878256339680280920,12878246212125576114,12778147402214389345,13098916048806262968,17362160209115857384,12747635251614157568,1537155603524623201,13479709457751823628,10055178469756648508,40697440994113717,14218406066018931984,10100461857758048498,17418164590364253995,11470097461870038829,17500899289072602668,15831222458636876699,2161114152145137136,10028262012891631613,7043052432329932111,16339289069654504987,4356041959103525105,1084522183251295161,14487550018187414451,278941967955587778,278964843414228465,14461271579352247794,200534290491898032,17492173564542349535,3238364877746365789,1093513734955732012,16769118217861873151,136618725996858193,1005078857189025150,904251687266364614,1207260254785842190,17500755728390728460,17494045694548262395,17362158053466557229,11325475817359609644,3327581548807377631,17500757383130768095,3178555272339712707,11369330470020791995,11353343706280876399,3311362744227117868,1170369598242692312,4463846801097538348,3188616644746534688,5758058514016579259,13166473509073368512,17488018028941979880,279094721054994493,3314335824240048312,17374710538388496382,1536215360203004689,18185416289422130103,13527678782010482532,13525721313208646716,13308898731036192251,14275110874691860658,13931062753847591875,12953416562367449458,12393358551892888250,10370679383194067167,12333871858007587510,10393727547820863490,551092477469787103,12889525394419501995,6944667958190865674,16158349231143673856,6931016437708293087,15195098828477825534,1006736895161266911,16113947580907255823,12774460140620004867,3484478842899132435,12821994362048807903,4465566397839261168,13665574105197567936,3594118659888008100,12877679062424620531,13296228380791281330,4287001949478314229,6805470860790851358,16408275264380562235,11867851292810330613,2163383545459509835,9440308647607402979,579569638799619461,4465832360986671115,4701191547990487873,2237709027710273592,15595210411127526111,5431690746731552574,1008260576844948666,12877689159920247582,829800603937411766,2059]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_10 : List (List Nat) := [[w1,w2,w138,w0,w3,w4,w304],[w1,w2,w138,w0,w202,w3,w4],[w556,w1,w2,w0,w3,w4],[w557,w2,w5,w0,w3,w4],[w1,w558,w5,w0,w3,w4],[w1,w2,w5,w0,w279,w3,w4],[w1,w2,w5,w0,w3,w31,w11,w4],[w196,w1,w2,w5,w0,w6,w3,w4],[w280,w1,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w6,w31,w8],[w48,w2,w5,w0,w6,w3,w11,w4],[w23,w1,w2,w5,w0,w6,w3,w4],[w23,w2,w5,w0,w6,w3,w11,w4],[w23,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w3,w11,w19,w4],[w44,w1,w2,w5,w0,w3,w11,w4],[w40,w1,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w6,w11,w8],[w48,w2,w5,w0,w3,w11,w4],[w1,w2,w5,w0,w3,w11,w128,w4],[w23,w1,w2,w5,w0,w3,w11,w4],[w23,w2,w5,w0,w3,w11,w4],[w23,w2,w5,w0,w3,w4],[w1,w2,w5,w157,w0,w3,w11,w4],[w1,w2,w5,w0,w3,w11,w75,w4],[w281,w1,w2,w5,w0,w3,w11,w4],[w40,w1,w2,w5,w0,w3,w11,w4],[w1,w2,w282,w0,w6,w3,w4],[w1,w2,w5,w0,w112,w6,w3,w4],[w43,w44,w1,w2,w5,w0,w3,w4],[w43,w1,w2,w5,w0,w6,w8],[w283,w1,w2,w5,w0,w6,w3,w4],[w197,w1,w2,w5,w0,w6,w3,w4],[w105,w1,w2,w0,w6,w3,w19,w4],[w105,w1,w2,w0,w6,w3,w4],[w1,w2,w5,w0,w6,w19,w8],[w1,w71,w2,w5,w0,w6,w3,w4],[w71,w2,w5,w0,w6,w3,w4],[w1,w2,w131,w5,w0,w6,w3,w4],[w44,w1,w2,w5,w0,w6,w8],[w7,w1,w2,w5,w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_10 : LevelN true s27_T 7 s27_d_7_10 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 968 [10055224081705363303,3697826195453973169,506373927217738033,5875943155948410160,12963386492896499025,11418508397313765602,4277981918871887419,13661684844965453662,3702858179292442602,2176334894775776691,2185899614516092507,2175772149479223779,16509733469264617051,5450683844515274293,7722383634307484170,9825539668179441707,16275918679954748251,1431975052103875382,4464276020887530954,11265967582823184017,1432035119858577739,3990010451527070972,16275926569798809043,14629376813017463255,18004568736832099295,18108865991385321261,15258545121132485812,17909496171995025205,10333788328391867828,1431978645364542966,4056414757426429375,13845155616724310795,16096497351795809789,17348673984027155285,18292317655826627107,4465567379034874847,13068882989398488626,17664207508933369853,702733519987449645,2584824292784934653,17158135043399344086,17705659902782251743,363808872492674861,11690764177885438943,12356493400447639515,4463558909735477148,808418653115634626,4464705769335545691,4464034620536774594,15014822973384545185,7079079325663903221,17361904270004838879,16095915582202774333,16099644309748529058,17596653580242571827,7885043925028491053,17424254193710474207,17908579780571423293,17793078036718768957,17428796352774160957,13154974423095242161,16106559334386460925,8304068952287460850,3292864898227494827,17428721916916241394,9796652431567830514,10733188280719620431,4466130329657924605,3737885702238625683,17433391976131079675,14912227345828036387,18262044382608137321,16574089551478662134,15433833028356800543,952423496031085567,4464676594559824863,17527444259085349347,4463928638994510303,15786310700717301508,16073381827835536351,17379658434860495427,18060243124045775677,10115755620825383997,13334045990513521804,8978906637376629650,14394986410123183135,10103810230790782407,16093542149995230493,4890649372481505347,212958076173923095,6758686280747184175,13597849276277042227,2074897455102216908,9286364743998419915,4890851795999669748,4297242249102564859,4464334826145264587,9286158815089385412,1209858674655759860,15622498786378381899,17599487292290109489,16070318962266442796,12878239641177805139,16081360464901469816,6034558708123618645,17496219760100295995,14933077382751576048,16095132749778902842,3311363846473383491,18209058513318240182,16115004558644344365,4465129774502507859,14072957453214146437,16090706493272571386,3721092866252861523,17517940695572362012,12302334052853759907,12369904195924048459,4464770125898236378,16114440586485954210,1418928603932783554,16114432289672331579,13059861061046497904,4466202896649812511,14257362738526246036,15114585385526967793,12451077228269974997,9858928361742277660,7124444253044276511,17429437793021587917,17524002931737575485,16518634835883663313,17321934369335497695,16084111230467249725,4464865891460183139,17370267480695758710,16120140061309118013,13464284789134652979,4466124302003820284,17370310073434222038,16590694439705235773,8349662980261867999,18209868446885084336,3737724897286121773,1223927827203833330,17542610333174166495,1103450033126065981,1085639587237674481,4782136298388977]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_11 : List (List Nat) := [[w13,w1,w2,w5,w0,w6],[w7,w1,w149,w2,w5,w0,w3,w4],[w150,w7,w1,w2,w5,w0,w3,w4],[w36,w7,w1,w2,w0,w3,w4],[w130,w7,w1,w2,w5,w0,w3,w4],[w7,w1,w2,w5,w0,w81,w3,w4],[w72,w7,w1,w2,w5,w0,w3,w4],[w7,w1,w129,w2,w5,w0,w3,w4],[w1,w2,w187,w0,w3,w4],[w1,w2,w46,w559,w5,w0,w3,w4],[w560,w1,w2,w46,w5,w0,w3,w4],[w1,w284,w2,w46,w5,w0,w3,w4],[w1,w2,w46,w5,w0,w285,w3,w4],[w286,w1,w2,w46,w5,w0,w3,w4],[w561,w1,w2,w562,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_11 : LevelN true s27_T 7 s27_d_7_11 := levelStep_fast (nl := 667) (nx := s27_x_6) (decHints s27_P 223 [18047013972476457951,16129428744935814973,4464813117603184243,9502357985285103368,7511429700259429875,4465469149274407903,4467429715945365400,9502551499516141496,14918523403651005950,1818877228675363644,17551618322166092767,16113929999502756157,2179358350656797042,17911905854806201311,16384163590805887293,18122871283392336117,17635625411180097823,16139764840846198797,14501017615793782611,15653939475820706847,18344251155664303719,14683844467647838525,3313649730792816507,16122019961935490009,4463383054143894627,16802350811080536432,11808413200363709407,16073909714411188560,1092753966870950307,16107988230344749557,16138981268403478419,4464373309134428259,1294402125308432218,7196724914310660024,12745949899661213305,16650058172733485539,1007288023076168629,11203335165819177775,11175862656094124469,17390830142568899551,5979553108884447058,524351688959213045]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := (((s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2)) ++ (s27_d_7_3 ++ (s27_d_7_4 ++ s27_d_7_5))) ++ ((s27_d_7_6 ++ (s27_d_7_7 ++ s27_d_7_8)) ++ (s27_d_7_9 ++ (s27_d_7_10 ++ s27_d_7_11))))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2)) (LevelN_append s27_l_7_3 (LevelN_append s27_l_7_4 s27_l_7_5))) (LevelN_append (LevelN_append s27_l_7_6 (LevelN_append s27_l_7_7 s27_l_7_8)) (LevelN_append s27_l_7_9 (LevelN_append s27_l_7_10 s27_l_7_11))))
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 516 = s27_d_7.length := by decide +kernel
def s27_d_8_0 : List (List Nat) := [[w2,w20,w5,w0,w17,w3,w4],[w1,w2,w5,w0,w100,w3,w4],[w563,w1,w2,w5,w0,w3,w4],[w10,w1,w2,w20,w0,w3,w4],[w1,w2,w20,w5,w0,w6,w3,w4],[w1,w2,w20,w5,w0,w3,w4,w8],[w16,w1,w2,w20,w5,w0,w3,w4],[w1,w2,w74,w0,w3,w4],[w1,w2,w5,w0,w101,w3,w4],[w1,w287,w2,w5,w0,w3,w4],[w26,w27,w2,w5,w0,w3,w4],[w26,w78,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_0 : LevelN true s27_T 8 s27_d_8_0 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 730 [5629747689288306251,16302497792375661092,3039403237598970388,16265363699410254382,3446087051840119989,1007326546012136183,13420258371449119451,3144280461312420774,4205889410030991737,11581582198165899914,3104069909425943290,13414994836606591530,13450600765087654310,864175037227862944,2177375597698193161,10439826738268484064,1979661303231910375,13194169717833983758,8753160914558738865,7456016330569382265,17717274705200244601,17135655482702913283,18035751931392935856,15842780189299096276,13032093918504531163,17509354119995376365,3292885934608092379,15398001420427344442,770304041172009976,18162751254260341775,18090622191966883828,15729847254492642253,1102272798083054812,2377844939417784140,5499164866029536527,13903275102639437955,17442349065080834210,13904612549830056885,18162745777685465783,13902771340382572532,1124568100377464701,13405996461447056204,48162419387842800,1044216917395247019,13380449434385218971,13747712919965778169,818309894411854585,13906006757216312075,7711567857119695071,11397223871601646363,4466092012856106555,2644272559430034546,207969385806187294,16450317125884838626,6247947709457321559,4920067795264386347,816758286354560741,16111611582969368757,2180345517098871331,7724995954432020450,3834024768779793075,5022370313241052225,13544460701413212926,703462055710527971,18024017191269970076,2427916170412874509,12890054072016703003,3363730625564816353,16288986733775496159,5329412428854059451,9809438345534111583,16263091007406154370,16331708673915224608,3359936767366259122,16288986733774713823,18434887344502006203,168820128]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_1 : List (List Nat) := [[w10,w26,w1,w2,w0,w3,w4],[w26,w1,w2,w5,w0,w6,w3,w4],[w26,w1,w2,w5,w0,w3,w4,w8],[w16,w26,w1,w2,w5,w0,w3,w4],[w78,w2,w5,w0,w17,w3,w4],[w1,w2,w9,w0,w17,w3,w4],[w1,w2,w5,w17,w12,w3,w4],[w33,w1,w2,w5,w17,w3,w4],[w84,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w17,w3,w24,w4],[w15,w1,w2,w5,w0,w17,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_1 : LevelN true s27_T 8 s27_d_8_1 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 912 [10571966420503458489,16265065034725581239,10768548582645259888,8771876801442451829,8133988164755231687,10821617066125450779,9177781438292400023,15887383636178064379,14391173992259750926,12985017348740593864,4013968696423734263,13237683731625966387,14828028954995568864,5466326828883757277,2593457511935616186,8882680692332591995,8194048523991443380,1054114795445989547,14842633959504474703,18157112859882683406,9814697848673664252,10355177719967298995,18144183737011357768,14841046172416593357,13424048836934687247,18108891621032071076,13060193692304867252,12356205508722106609,11598632871502219952,11179328733877075230,17632799464440773759,11212631240238344740,2664635689520820660,13745240985097080796,13749148511947915513,11194603435873507321,15688240508358561291,15553884440022284247,14695262208236255199,12007200212945793615,9951287123300457258,3737757484307716266,7360678453712105918,7089341078484167202,5430808587040874011,17503955358750990350,2427924051410816929,1274995255983943195,2453928958471056923,16303631271696069554,4256198773030599447,3102482250179540539,1418930868306258747,7421384587157418299,7421384587894197750,11472623661056134646,2390887716272487928,3325396111924011595,2460142038524043814,4256945178387031332,1529846269822180117,12991516794187657531,5114206668168933924,2387553363810973039,1954018743203009099,16290331385772511778,7936506122584908386,6221254864204444385,12872481803572215679,8554225283141152292,5414495228741248811,6585221877699191986,2669788117045305526,2462136247119421230,5798799557851043081,17334132845598232656,2460696157335249981,2750118597340842854,17447694781020120094,10850562242970186368,12948325633143288566,9837608800616588209,12143543712064955958,4463672431886983078,12968131779641216789,1102153076875929615,7139701961665485608,17449959993320385123,7072151010117631961,2172466073178366434,17356601532706071588,2562380612878374547,14275552334401908738,640989941612]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_2 : List (List Nat) := [[w10,w1,w2,w0,w17,w3,w4],[w41,w1,w2,w0,w17,w3,w4],[w41,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w288,w3,w4],[w564,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w17,w6,w3,w4],[w1,w2,w5,w0,w17,w3,w4,w8],[w16,w1,w2,w5,w0,w17,w3,w4],[w1,w2,w103,w5,w0,w3,w4],[w1,w90,w2,w5,w0,w3,w4],[w27,w1,w2,w5,w12,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_2 : LevelN true s27_T 8 s27_d_8_2 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 820 [16262798838017891867,1951995660766764565,5842908261717750043,8536140393683046673,12345873688519827894,18419535195328394581,12762668927977209718,7754665356318454705,1951995677946633787,4258767093863919899,7451032867720336309,12770822819505989479,13450751986592529171,6870509923276139178,16080994302774558197,12889784482804186193,8159180149438669494,16104665419495731599,17559881377858131539,7196740238502253853,5420744102275344995,12302325283488576282,6245198549621303979,7197670323019531013,7303355042283613343,16369237413760250795,13079380585060461233,12296422763682551092,16869980297279615795,7756396931969362497,12012994264128236458,6602481612995406426,3702858179292442602,6796466330072850019,873377879609766371,2280152146337533148,8009385845970689194,8931473412880398546,1530658308395838367,17431420212479457871,6885313944895720697,15869307652654046708,5856401287753454044,12338449808438735787,17703844429641038394,17631508913445633459,17064719313131802547,4597472618005451969,18050702509294277819,6124818111988371254,2374996965095333883,13983672586669092638,12830503597285253375,14829574573031273393,4072195310885110001,12301599610803784539,4575932653274442632,5440620830777101051,7706304699987307327,1536038889118706495,837874775350815499,15568905102406892351,15474904675420857084,9942610411171337927,11178771827031207951,4548073724073734287,71705818701037263,4072236468009825631,1117168957116844891,2471101963578815480,2457525121722289654,12784336028012002066,12844901977753201426,6968857955913982820,13184972926313936395,5420826190321416079,16277691762968753834,3763509188385548855,1346975498063667679,1491115343946887467,12760301979867230993,4392754779864124947,7346268811689410038,2441305187917308723,12836580875489894690,6782770836820338212,6778956593931948465,8058901877637533776,8863230]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_3 : List (List Nat) := [[w27,w1,w2,w5,w0,w3,w24,w4],[w15,w27,w1,w2,w5,w0,w3,w4],[w27,w1,w2,w5,w0,w6,w3,w4],[w27,w1,w2,w5,w0,w3,w4,w8],[w16,w27,w1,w2,w5,w0,w3,w4],[w1,w2,w9,w0,w3,w57,w4],[w15,w1,w2,w5,w0,w57,w4],[w565,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w3,w57,w4,w22],[w15,w1,w2,w5,w0,w3,w4,w566],[w10,w1,w2,w0,w3,w57,w4],[w169,w1,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_3 : LevelN true s27_T 8 s27_d_8_3 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 897 [9827736845822338086,7530450003763721064,2554631046429210895,7082795187153282594,1004471007296048682,5836730105213970767,8349551639528415825,5544234129548087547,3037197536761981174,12948888734114559154,3815480698779817233,2988019752648012767,14336871190269298226,16071414751260992034,9502532670169977840,10122698498705834177,17348202064270626189,9814241618660208476,15873497387158779315,14175813176907324428,9160542160944997565,18190566279318318880,12803946946289197046,5840061143234884019,7850705499417203535,14659212171285689167,15915652978384555956,14246679151540456508,13931672097802739892,14956723504501246996,5462247652826938583,17459566190545183930,17416758835619230352,1421183903946447648,3817098690759315788,1205011405356463823,823045798253252363,5749111331131953516,5698550080906926883,10348002475072617923,16050845568897496775,13092868776606316503,9037736712596730032,3816464710395760509,10444779286580755343,12805423681852733711,2460229972930730849,11059003845807521316,7052770577789588151,17199495135312832097,12855169334468927329,3474869303437369892,16324690583974281856,2173066554326024841,3352815100525778697,3324978269137109728,13342884453124966475,13279853617518829926,2717371935168881796,657002078171949246,16149494398854915991,12847400167953014401,2171900632278125348,8194184717714533199,5742355765094909723,6967231211062704187,10196676999663782667,2644220358546909195,123692525957280946,7161667935442510366,4464946230341077771,8002318342400696889,2136995375759842,2911638964694466662,8133984056752857522,8536118683560015478,8206040223586181558,7455259991397004918,6203240189742446198,10655342908294672864,13051049869177546340,3122519926604059732,5421919120684922155,6579958115869426872,16765312230352135846,16725894465225099779,13162647887752332802,2096452855914]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_4 : List (List Nat) := [[w1,w2,w5,w0,w160,w3,w4],[w1,w2,w171,w5,w0,w3,w4],[w1,w2,w5,w0,w567,w3,w4],[w218,w1,w2,w5,w0,w3,w4],[w78,w1,w2,w5,w0,w3,w4,w568],[w78,w1,w290,w2,w5,w0,w3,w4],[w121,w1,w2,w5,w0,w3,w4],[w78,w1,w2,w9,w0,w3,w4],[w78,w1,w2,w5,w0,w24,w4],[w15,w78,w1,w2,w5,w0,w4],[w78,w1,w2,w5,w0,w3,w4,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_4 : LevelN true s27_T 8 s27_d_8_4 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 858 [11868006054902539942,2165011214712326970,3485901381670395750,3989941004392324916,7555298015182719795,12928482901476822880,5986219671279050290,5407498290451231203,2891956847145695243,2498057861960467019,2534999297654644578,1615546206748326174,5414492392031409750,10883330445446702518,16154415683637703527,7665268261864398641,9965158268061510250,462192949996332213,13603524343386214,6248018042146545718,4230624653658731819,5435373449154049707,815350936421893509,16886825091618173781,13414999234099964481,11793267893181508514,4028028552865031610,436386706299761507,16551259825080512998,750529293199220273,9155238259203914250,4227202909856534010,7089288577375816618,9562043472911211360,12006798851734153291,16116874126784112294,767446713591572464,1979080412930652842,245000485441155552,12901582279518924806,7724855557430916148,3834024768779793075,15441497561423391393,17003914795155433127,12095080535943260112,434035472337067878,7318876520342467043,17727858056036081499,3473220464911967196,1971220070189259571,2171458357949637046,438706425602480452,7380210556002309734,13127459800461382623,155340885009850801,10923366093748738786,2920843280109035015,9683590466585764388,7629829210121855874,2919661338610074146,16746519804816926910,2458545246175729553,2532344888287343796,2605482597568498466,10511223616601072163,7464444820143382054,8616549655571888505,819855635785998441,12734503040001399563,2747979990639370080,11971889745265549922,6953291684848202978,17356751965537810203,36190263]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_5 : List (List Nat) := [[w15,w569,w1,w2,w5,w0,w3,w4],[w10,w78,w1,w2,w0,w3,w4],[w116,w1,w2,w9,w0,w3,w4],[w1,w2,w9,w0,w12,w3,w4],[w1,w9,w0,w12,w3,w4],[w34,w1,w9,w0,w3,w4],[w1,w2,w9,w0,w3,w24,w4],[w15,w1,w2,w9,w0,w3,w4],[w1,w2,w25,w0,w3,w4],[w38,w1,w2,w0,w3,w4],[w1,w2,w570,w9,w0,w3,w4],[w571,w1,w2,w9,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_5 : LevelN true s27_T 8 s27_d_8_5 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 796 [7161824284794223267,1005627294114794410,6566844199381086843,10914827894938864395,7053262116793746950,135806238614249954,13215297921149366278,8536307129470006882,1974660655433522038,6221184636125934006,16097663621849291542,16264216908732152723,7383202332932971363,13525096599631456103,16264382502521647793,11067483458111214514,1955039115369486743,13127459905627433790,13322275665166951137,13339088029766300594,4918392449912312287,2459442702939603522,1460823145009127963,4922064150450148836,16088058139978777023,1025442056060474531,7715426708864318225,4257102719282254513,189677866277606321,13835174869534305024,2158528101542129675,4261445639594041178,145982017684710991,4255936970215629279,10308166373751186353,4919588517701565291,11664106515676730289,16072401348580335368,16121230778420890017,4270560216816155809,4256248247730709988,16085472146005143902,4268849092516117921,2459442704013337060,4908396592218448411,12992523069321134895,12817126084753355854,7752834031171893618,1060482893667340983,17294362429826797232,12961336930974363872,13551027380796190392,5671187715714116587,107078769032525497,17776234929022168350,17920350392923487005,2252926805082430269,17964382498160636998,8761640151628098333,15054690138694908281,18354366116205132814,1233281914973527101,1635205860622403849,17955308151302613777,7727607048975231773,2161412322167045625,18424752931660292587,3124440350037314589,6785537822380056382,16242064274944299495,8625483403866574707,4331899407824827359,11065822475576014271,5109648491486615835,16407379988603770553,3331278007702355603,4465769540823868081,10440110700301593500,16968696415414591019,7752587532204675513,10461363940217137993,1021028616527014809,3125095598569730537,3115131389903876793,138421795314383214]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_6 : List (List Nat) := [[w1,w2,w9,w0,w3,w88,w4],[w58,w1,w2,w9,w0,w3,w4],[w1,w2,w9,w0,w6,w3,w4],[w1,w2,w9,w0,w3,w4,w8],[w16,w1,w2,w9,w0,w3,w4],[w2,w83,w5,w0,w3,w4],[w1,w2,w76,w0,w3,w4],[w1,w2,w5,w0,w3,w572],[w136,w1,w2,w5,w0,w3,w4],[w136,w1,w2,w5,w0,w4],[w1,w77,w2,w5,w0,w6,w3,w4],[w1,w77,w2,w5,w0,w3,w4,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_6 : LevelN true s27_T 8 s27_d_8_6 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 756 [3314995925610639840,12817559025620115483,1432215051403530723,13969891044613141425,12876832232386507703,4268009130938143203,17302525276981377808,6925128902478187581,12818287074155278432,14114064644271485618,52917300205650877,4256433475964124656,16145936492229689659,1228985629324426007,4256940756063845947,13670604890562872241,15832718940445718461,13555256250490270319,8997044008173813174,17848021252315004123,15716990655544637981,2159123954767526685,4670759787812741100,10033455609848913788,2160540059506277499,16077019705010781003,12815411623294525361,12814925333813599730,17374075631247159774,16046836178591165725,13599817481781893057,13532121297654311916,5836582719483526846,3960088803807662045,18353593359768868111,16941223465557408848,18424489713199698166,15937112887720364573,13617685688466795515,15123064801468527867,13969900911680421332,15838557141783666355,12879685606731128509,15991118082607930782,1058871190652509675,12727098793419256285,13577158505151776238,14326477889425488310,1093038775917460427,846883524292887220,18224919306779235343,11501026839423299227,11204001409215297976,11664212048316505020,4683640119252098549,11222051747496979355,17420450303872982972,1147081963014655552,16951817345842609092,16988720995566601231,2153291261098978992,16108564392389313790,2441709544510716369,10250549454372029598,18073472374868717867,16433140246383672605,9083777920837328417,16306168522812235275,1346905140025509042,3689648836701131115,215647096826540811,2158124777335705572,2180272382859752413,4675263353384285665,13672308214187287070,7096508062390623735,15122819798510828386,4846092795507095482,5166805378647842683,6571732107586122619,1043528187131071355,16086327868736109324,1207179000556504289,13806858833673564475,13821817606871511272,13607857034024254680,13821476570468957407,18229722450317145295,2158345210385616123,16094733731087735773,18106802083896967651,18107864674796961039,1495560444781245691,5859548237858582843,17717688497671703823,15058274703560740816]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_7 : List (List Nat) := [[w16,w1,w77,w2,w5,w0,w3,w4],[w39,w2,w5,w0,w12,w3,w4],[w14,w1,w2,w5,w0,w3,w4],[w14,w2,w5,w0,w12,w3,w4],[w14,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w12,w3,w24,w4],[w15,w1,w2,w5,w0,w12,w3,w4],[w10,w1,w2,w0,w12,w3,w4],[w30,w1,w2,w0,w12,w3,w4],[w30,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w59,w12,w3,w4],[w1,w2,w5,w0,w59,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_7 : LevelN true s27_T 8 s27_d_8_7 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 931 [2159965369564604002,13381395825529916286,13623130835786117449,15122977165869306103,14537268757242951641,11235615323460541942,11194598041863172972,16843130413657034251,1139682039242012352,15784542603590994941,9090130881306032354,5887642111119086117,8753183610094558037,6476703404052871545,6765496622997823317,16122356655661899605,3035975766654188769,13414999234108597426,12270941347354143650,13405985439378737802,2461817710668582437,2461817710668554794,8753140965692210730,16275815884215318905,5709984824211414526,7256392284993103458,18208298510864900192,6148017269374089757,6468546761597256272,13975196679945433311,16510801637125037161,6160710939171560950,6142661356294192629,17794249202335019487,2475407949403696957,4466039339410726394,3355708812844464831,11465586318149094902,4463875637835144690,17428760536020917487,6469029892881934795,16127141731364357532,6782989348609326577,12636045048515862000,275912840521461326,2301866108257497232,5859531729186042171,15075941039915085904,5786550706506335507,5617068476675131088,1458354993737186672,1441960388220500795,17602345897874166065,3027791011223916589,2014732061564072030,206959165992862436,206892454646943751,3311139719844201544,17315771032548458640,6780715556025730273,5887642122853618151,7451134243899775829,8102102041706456935,6630107161388191856,14219272832832355157,3314089536084899155,13033704172595503088,1290103427559199667,10240611011561502011,7451037491852042981,506424151822807399,1418980319972493063,16092856885464772923,16092861292101326100,17515307234395246866,1005396422085787949,3128609945782463375,8536134642935392094,9219395589622142582,351125760724435679,3311185018339015452,1504045242780933969,6169401477751513179,622024011696693072,1535732975881508096,13069077641988124987,4404049930760675160,18311603065496491397,1359899431038996813,10018452948244422490,4194174666911274240,13839210769213873950,5830769504319839733,206940265705063173,15009917085376590640,13847997887095562123,12818136478360745651,6358714198065352184,17669861401272014900,6570948717018473783,483]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_8 : List (List Nat) := [[w68,w1,w2,w5,w0,w12,w3,w4],[w573,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w12,w6,w3,w4],[w1,w2,w5,w0,w12,w3,w4,w8],[w16,w1,w2,w5,w0,w12,w3,w4],[w1,w2,w115,w0,w3,w4],[w1,w2,w5,w0,w293,w3,w4],[w34,w10,w1,w2,w0,w3,w4],[w34,w1,w2,w5,w0,w6,w3,w4],[w34,w1,w2,w5,w0,w3,w4,w8],[w16,w34,w1,w2,w5,w0,w3,w4],[w1,w120,w2,w5,w0,w3,w4],[w1,w2,w574,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_8 : LevelN true s27_T 8 s27_d_8_8 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 910 [4689289210905241186,17569630797560684308,6548760867953295661,11105305692022371589,17693329020891254784,16506024641917483789,16282150023153659377,3313054257003933877,7732774342069954017,6248380899854592853,16166604025885971246,2175772424356961877,6796469163398156768,13699384679375106531,17428910895526784988,15249715426910739956,12738345367996341745,206971050355908807,2318784273410182645,17927988848868852959,17443249624757144601,5871422032871248173,16091662932102882015,2512817426825164818,9463000850298449395,16284487778506070840,16005619550374530621,14829823594861643507,17722192291197408591,18290421967458852637,13028827688953821725,2512801695935816911,3310639267288314839,16126791863941201120,12771388388602359293,5859741646634957587,2512827220089321603,6378179565749924825,16417347836589626685,12839186558397309425,798633653989101087,17344782003378109983,18311375835375132641,16104281784354422041,17361903767040548321,1106229639289728797,11181327316742184436,12695082333966736236,13898087491395829983,4696678335642664642,13092958323206460127,5629285395229683888,12990268404616014622,3128609945783344710,16085472146005143902,5616044672753204770,2644213638585508931,8456336093337347230,12928482901476061919,6161862738340027954,3766239461291406675,5616801666082999091,6292009780432163171,6177625121623186261,16092860950479318517,2166770035824923956,10453225345597929849,17524314695267751831,15894133225436431149,2124446111222234075,17850237883189699295,3665757670783333401,13297013359719512903,13094128920804307767,8924478536131421733,15050799586714324014,5859529545949064691,3312132606375081743,16119807817001930627,17450883268568137660,4072166640563583995,9870570644352731995,2749784982741300356,12991810681366765494,18028717934736898895,4257888552129350925,5859588771572413361,17884602746561058575,8140739079117934448,843068105789752331,13381362596324248475,13190785271558549833,11204282540103528695,11169822027066109083,12936658235102653595,2534952343164729781,7795339503571570587,1104276867430456219,6782740382418432247,5416192260563885601,12766322542622585570,5414648650340151987,839282147205986882,17316306486643302586,16132788855674749741,11766562449453351492,3760563077672482273,16155309285219479829,1237103081371560721,3535679206937684843,3499263217265478451,30]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_9 : List (List Nat) := [[w33,w1,w2,w5,w0,w3,w24,w4],[w33,w15,w1,w2,w5,w0,w3,w4],[w33,w1,w2,w5,w0,w6,w3,w4],[w33,w1,w2,w5,w0,w3,w4,w8],[w16,w33,w1,w2,w5,w0,w3,w4],[w1,w2,w575,w0,w3,w4],[w1,w2,w5,w0,w294,w3,w4],[w295,w1,w2,w5,w0,w3,w4],[w10,w1,w137,w2,w0,w3,w4],[w1,w137,w2,w5,w198,w0,w3,w4],[w122,w1,w137,w2,w5,w0,w3,w4],[w106,w1,w2,w5,w0,w3,w4],[w106,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_9 : LevelN true s27_T 8 s27_d_8_9 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 894 [16786894051554361826,9589025832236495945,2595991899743488024,17596112280251269262,4256940687682101041,16087984118140301568,5706611879006303300,6005692524234093052,5473851989463138786,14703922038813242441,77603192512126496,5702733555245700357,307403828576109820,4912848714050171972,15856262990363444447,17357093728438820620,4818571438346439928,13092958295127277830,2117362582656757936,8371615616792820492,11830380713435742943,4912851345169722868,12757585606816580319,1207258556954393363,16124277424168682741,15217096699656076354,5547586245389765964,9817776543034892046,9800197920177305011,2748543357392193665,2253154089077886422,12775609078433111875,17518810484833073939,2264217912694988740,792827101329428659,5756776750325567852,14722009144864518476,15478364904780214768,1039466114198927047,13092958323206964671,13169668171096240304,14214169410981705417,5498668590322480838,12990268404616014622,3883151687009672774,2460294577761727467,6247870427038212683,8298817677503411563,16095393739659901241,6175936495962382146,5414403436870415627,12910472900796265186,3766156436985572146,71531908751177779,16103038217113063396,3473220443259678802,8744633909804817203,3130374335734397335,10801635843275985591,10923250649730218267,6437642193784510359,17832350683867608855,8609118284508906829,842960048956143993,1156927029768249886,4631482584490066241,795830832648753424,3955974184632411,16156807714230532473,12836243440612161521,12685291246839133248,19472283147191296,16156807714240428356,3311554273541861397,12731875968857212404,984191976013829,13433011401770346632,9343462490639051682,13405996340241516619,11683078653098482592,3036035424954393122,16746519804816517246,7070231264603117457,16114416071530408490,801066953201395026,17446522882161172322,17356763860139406637,14311347291026317420,8585656968276073]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_10 : List (List Nat) := [[w1,w2,w5,w0,w3,w24,w4,w22],[w15,w1,w2,w5,w0,w3,w4,w22],[w10,w1,w2,w0,w3,w24,w4],[w58,w1,w2,w5,w0,w24,w4],[w170,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w204,w0,w3,w4,w22],[w1,w2,w5,w0,w3,w24,w4,w305],[w122,w1,w2,w5,w0,w3,w24,w4],[w58,w1,w2,w5,w0,w3,w4,w22],[w1,w2,w5,w0,w6,w3,w22],[w1,w2,w5,w0,w53,w3,w4],[w1,w2,w576,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_10 : LevelN true s27_T 8 s27_d_8_10 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 900 [6784482484357030466,2161148238039932781,12750892256231441435,17356711639885590772,34192034820861437,7858234892668046399,15482059263587710016,17901108732576623926,12733594452461837232,4038465593155843504,12750220803991669515,12991828297577494420,16094692086630104261,795791381260612196,4937403130190138568,17356816118968529140,1067881399005294078,14753901092615090380,4500301970866949180,17523326373764096735,14030784716278712114,6662450625125251253,12805816724178297575,5971697678138368443,13221362824627254905,17844719640549388523,124694217853974093,8578810893248240565,7268579706009418679,7160789084879776695,2197759917564298288,9935088447279596416,4264495295515844670,5902000305206730332,6147506214162244939,13065704665970469716,816656233615230646,137393142819934389,6392048239658591614,9360927436258144479,7070231287011603774,17341966564767498338,8931979464470928471,17617896957075833844,1419130845762517335,13564660661190594363,4547339159240700128,4542736815445786396,12752803315736074236,16093601264448770048,3316962943552321892,443079958812555839,18084811260968750,3670598372931222288,366216594413520791,11974491102571126893,11814543470485833784,9273105699657100784,15476107705921334656,10914833088569623078,16084281199660240749,9275311663547989602,12330296630293165784,1125004838527745311,14758842238337158654,266058853293030687,15478879409809986832,18689660527097270,8277458422161502943,882424111863664753,361795448060555355,5617817226132654859,11386772075188322407,4257526451282052735,1621032030559011761,592286158754743573,15821987406510143408,17707995247960504623,13479233439764199213,2159809702669292029,207019979058412363,5129024222394185650,13498096984345916539,17344963811506885111,3428072412894146194,13339575213639202233,7434862817082454496,13339575213639200859,9275178876052305376,18282289834862579211,16130500774181460835,2178111315930462065,8888731233009999371,17848612907070518847,17429848860372702253,3342781295820522797,12928482901476205279,5986219671279050290,810845894510424547,13106071036141756600,3143027330045460960,1654429517996721]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_11 : List (List Nat) := [[w1,w2,w5,w0,w577,w3,w4],[w1,w2,w5,w0,w3,w299],[w1,w2,w5,w0,w163,w3,w4],[w1,w2,w5,w0,w163,w4],[w165,w10,w1,w2,w0,w3,w4],[w165,w1,w2,w5,w204,w0,w3,w4],[w165,w578,w1,w2,w5,w0,w3,w4],[w15,w1,w164,w2,w5,w0,w3,w4],[w1,w164,w2,w5,w0,w3,w4],[w15,w1,w2,w5,w0,w200,w3,w4],[w1,w2,w5,w0,w200,w3,w4],[w15,w1,w291,w2,w5,w0,w3,w4],[w56,w1,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_11 : LevelN true s27_T 8 s27_d_8_11 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 837 [4477899789879353828,13072628452365180427,10921991244069808982,6044026298182000823,16293541731337001043,16109393339535269509,801227810675454465,2442110441111021598,2164962741954169710,16103028394522898404,3653381588230289778,3832899599018309427,12915889283280352561,829472362457219552,3450916249719137374,4283731908296302480,12900646826627085207,8779536539461588448,1988224412640029559,13220195165373831033,17974674767026277883,2195952840281143085,8753160885219783145,3348841360562682233,4251747701051744316,16086890786691551246,9237257842489052786,4613416839765241992,16068977032531402816,25626366279943169,17582579630718845407,12687731450020378701,614744739225338083,17754881539933949427,16111479507795460125,16166527430775800833,1127957200244210,3977299360611447330,16082498164470329401,3684549374259700098,2621201186820752482,2795717782921291912,2847646274642125602,16330864400898843298,12013997591808488098,1899017223341783595,839281699465769538,7464444807258742970,3593925294122678643,6642862434062121487,17524368374801250483,3486457467820525613,17334358278113083872,3473179673348249441,541240389337089075,12890812916279750860,6332113868299131476,216234717024112686,7733442982769386782,2200915208831718069,13061993101724561893,13779254770624957269,4259859017908301881,4432913391426810171,15183936716217943263,4844034354038638126,3313748614534367360,17095714745331215816,5616519816323870771,1095301847837881113,3546218754716429107,15842391745753068853,11518928005468511099,17848299350434446781,13204400140232810355,2175875097587363319,16422426562491522651,135985790448690609]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_12 : List (List Nat) := [[w15,w1,w2,w5,w0,w3,w4,w67],[w15,w1,w2,w92,w5,w0,w3,w4],[w1,w47,w2,w5,w0,w3,w4],[w15,w32,w1,w2,w5,w0,w3,w4],[w10,w15,w1,w2,w0,w3,w4],[w15,w1,w2,w5,w0,w88,w4],[w58,w15,w1,w2,w5,w0,w4],[w15,w1,w2,w5,w198,w0,w3,w4],[w15,w1,w2,w5,w0,w3,w4,w305],[w122,w15,w1,w2,w5,w0,w3,w4],[w58,w32,w1,w2,w5,w0,w3,w4],[w15,w1,w2,w5,w0,w6,w4],[w16,w32,w1,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_12 : LevelN true s27_T 8 s27_d_8_12 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 979 [16084275463828549107,3783832072328526048,14108663875561686239,2158955005688542652,16126334404692860795,10583333839995162498,10727517659464715408,2175462984064249333,16083261145317913804,14717606211310530946,17554202262523212555,4378312374637271117,16106143546916102707,16084957035041257649,66876117462416722,16083278413418480621,3329728987213461968,16841831702648795407,11234785314920432370,13042951578283897311,7724852806392493497,3834024768779793075,9437772647685692977,3312881515108086719,16514122810128309088,3412491911065613107,9436644184505053928,17654637596710909999,9465218084284092445,17429640533383002123,4935664025749394513,10727308281991001524,15670157032858957239,16107268742714413070,16088016909450294162,17603660841196209922,17604322486292275229,3130300004901773072,16086427641065212764,7058863947905989010,6662450423266657735,3673736293006598583,17494082251850580268,17564816728563640365,8536061247745902893,13218188560428328806,16104681912306990011,17081819185279059858,16121528475611689664,3726099257752567700,14496515523985235003,11386668720200015672,9081588382712226536,16105400597878260712,3545516261282581906,9836955887527388003,3713360708636635875,135973180240278331,12685146876582564606,3547494131772034554,15225067247347359505,818247848852319550,16203930570208729867,1012730393027338059,14766719859195514352,14042280733432533964,11813469660937915596,13091965581638974224,806338604068876464,2307994611779559179,289389305414026790,17328010916957805568,14757203119095974477,806338725675238147,14702962154108280780,7467776790341340171,11736251084069675724,4529716840654228681,12685144828393588940,1536030610406887930,16135553430965672704,1071536886794619872,16070351248469003456,6582860803564502692,814578726724707938,13092043212892338439,7490014336925761717,254507620377508624,17293924119813193582,9836392946449973329,12912738271998199779,8924968408748601520,13425190374158647259,14761448511526870525,13596894507897524187,8908170604910183415,14389902628902683359,9884821805938912764,1221007289753987135,1221376012748573900,16071952376110501068,16191599594519441844,17705254188176247616,3412336585677158445,17706045830833829306,4969822816118233133,10348043762268057243,4970202811141257652,18027799198790463387,6065778854740335522,17503854875022532507,4968912200724887853,75819583140943]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_13 : List (List Nat) := [[w10,w1,w134,w2,w0,w3,w4],[w10,w1,w2,w28,w0,w3,w4],[w1,w2,w28,w0,w3,w4],[w10,w1,w104,w2,w0,w3,w4],[w10,w1,w2,w0,w3,w579,w4],[w10,w1,w2,w580,w0,w3,w4],[w10,w1,w2,w0,w3,w88,w4],[w58,w10,w1,w2,w0,w3,w4],[w10,w1,w2,w0,w6,w3,w4],[w10,w1,w2,w0,w3,w4,w8],[w16,w10,w1,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_13 : LevelN true s27_T 8 s27_d_8_13 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 829 [13198690609963671067,12804215200842625250,7125171103222313394,3322366915408965147,8603976899383228267,16874413727128084839,13021277661744308959,3131658391750668514,3137617143553767211,10019994097184115470,8606862085071155943,1216734853590004447,8608264418999265086,13220188576412039051,16085501014490177048,6570174507691930802,7450949815685216119,17803134020526761831,6218898897741747757,13216682848969903607,72340767552015224,12889173688103132929,10308166968516759033,13357160909235490347,8727432822347503505,3321036449649359225,11147217732501993835,10656056913432231031,18136804244590139287,3106443595001875245,13309230574421642046,8205873470529647282,8536117584047339126,8600851049269894678,6662450424055303051,16335648123367372001,1047980051690286000,3326905848878041916,16337002135967968139,1612771790745925813,6668554959252317982,14365458555590118263,12889701349794280901,17359322404818576054,1995881553596595277,135512737777061950,1969570250378830110,3339229870760779877,4473500844808868576,6036324661773803195,6153354530674119957,2167664450836189621,4473698268350760277,2167885215402352144,3223218672186234848,17350347150359236027,16138914005172300589,3183467352585456562,917340740981034123,286223832060791852,10163654563829874573,15432740317169901339,17363861222810246072,3173968110000725772,7795156747366968823,7268734125147550407,17568277890690370486,930360555896317485,14042096292184468977,12737635614537486537,4391274360229511371,14682543184756337724,14961766244833539011,10028939894799999220,1079961408885612364,4344914040763235148,3120022277869742924,6854756546765360059,2375489515805417723,13983601118344777548,1111177111394853107,3314089533874352562,13239208773148167235,14678583322368241899,13480614834492197812,3311214158115706053,4335678620654549948,13956671924400241803,17566074958259829859,14212259568267619373,14680530561286630483,7782491463591330047,17707991673590821599,3201139507934845741,1114623381026389100,17780228869237754864,1097753451775900416,14209665996963627968,3310959101851972294,7799227592757439673,258213613116]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_14 : List (List Nat) := [[w1,w2,w5,w0,w581,w3,w4],[w1,w2,w5,w0,w123,w3,w4],[w296,w1,w2,w5,w0,w3,w4],[w582,w1,w2,w5,w0,w3,w4],[w583,w1,w2,w5,w0,w3,w4],[w199,w1,w2,w0,w3,w4],[w1,w2,w5,w0,w161,w3,w4],[w1,w162,w2,w5,w0,w3,w4],[w162,w2,w5,w0,w3,w4],[w1,w2,w85,w5,w0,w3,w4],[w1,w2,w5,w0,w297,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_14 : LevelN true s27_T 8 s27_d_8_14 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 756 [12300151070589084138,11865477196321329438,3104867872089007670,1735206949305915057,12296157716659167563,17546292059900525147,14042025362554216576,949689994664608959,770303804832862943,3475991310147599121,7732141408102366979,1448028306764665521,17668751898984715288,3310343444389129549,15221381387838753613,16083538115396062003,3103738166670210770,1229677868046030513,14607929748102546259,12365858984503238169,8515729878870069595,18308740518465876787,12279709284198179592,13433009234042600010,5417413328851608996,11432006922604165802,16745884136780327077,9360202438110363234,11574333513906802718,193772891291550896,9512135952819204784,12685233532860378756,2186744040695098885,10024590580943699584,2199169498791840604,13164552464925408811,12948163895330517218,9312101622181128211,16738241506475636510,626528244844280593,3797558454132211851,10096496145121091130,17528860018229508272,3721712658991516973,134979458937577651,3113873057265530201,6355107603821573811,9646909771344074805,12009594592001797643,840673029955182106,3104863926293776990,1246112472632070833,3317828063966431802,2164857464505962827,11988031481883703265,1288234739894182310,3312052476685718449,2166759976102398842,13455072036617477643,5623600313607789060,4984904786855934737,11109809234203468511,7715423910261505547,16085119399639466257,4382811196229651154,1288231671545508875,13387708420915596062,11766562449457551818,4849835499954680291,16586178961073843699,1346975746612048691,9300247739131670891,3317892750625571089,254136]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_15 : List (List Nat) := [[w1,w584,w2,w5,w0,w3,w4],[w1,w2,w298,w5,w0,w3,w4],[w58,w1,w2,w138,w0,w3,w4],[w1,w2,w138,w0,w3,w4],[w585,w1,w2,w5,w0,w3,w4],[w58,w1,w2,w5,w0,w3,w4,w304],[w58,w1,w2,w5,w0,w202,w3,w4],[w1,w2,w5,w132,w0,w3,w4],[w1,w2,w5,w0,w6,w3,w31,w4],[w1,w2,w5,w0,w3,w31,w4],[w1,w2,w5,w0,w6,w3,w11,w4],[w1,w2,w5,w0,w3,w11,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_15 : LevelN true s27_T 8 s27_d_8_15 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 976 [16095482070317031914,12013996777948227056,12153144715035982379,11941886274114820683,7365168035895753227,16588555568629933622,1096924704633324849,3317469232161836553,5621993297229656149,8277334859176935909,193702247667539456,86703468286752432,12685233532860183556,14462056056475701253,2248709108061817013,6149477645484760883,1420106588539540816,3311647578167530769,3547494079504965885,1419672933519974430,1419672997885849651,4256216361880052657,16653805308356047125,8319891492077429425,12948145994178147958,16100776446866993939,16336439186107314356,13489320176196336405,11897997818755505075,3327579948722113365,13054575590736413157,411326399462683986,6043864076628649310,16550829077845521182,16383622541394263632,3312596882480451665,6004804642260342253,411656425426324254,12770822657488585550,1734791957555926355,17921318598065804632,6150511775731547437,6149242345667737215,1408284264248981728,3842001582297536536,4194174002891791875,9152917406305264459,16107980320013026741,230866530403105793,5056967883945291861,12910472899924456880,17921331455305919286,6596437503209839661,3545834302943049091,7806344898632824888,14828345646986767925,12818268931126172413,5633426498982376885,17851793363573202742,3312632492634103341,4096244694413763388,7939266466066217408,9275175918924317491,9273114164055635379,11758512330775355882,7162521651839130462,7329157986403396170,11725802929350895110,11745446885688785515,839270444143061665,6573935168955589818,500813846775380618,10245123744977530355,16347959092747063260,16082632178952711674,16086327848783118017,9749714727653816386,1084904921514750691,10102435092036857331,16348011869125839901,17162638471578192957,8421591346091373363,18315565410892843912,9825462453640493107,15805936761514744699,18282485674520982287,3311480206206759687,16090195582322166543,6579528106386629362,1111248980896635757,17848014978913410547,8371619682379058717,12890282558389568223,3328430285446895029,3527357525499691743,12902649315414183787,12752803493204907442,3311675344114626035,13174952735686914431,15224331349454162741,9634461047060126518]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8_16 : List (List Nat) := [[w43,w1,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w6,w3,w19,w4],[w1,w2,w5,w0,w3,w19,w4],[w44,w1,w2,w5,w0,w6,w3,w4],[w1,w2,w5,w0,w6,w8],[w586,w1,w2,w5,w0,w3,w4],[w7,w1,w2,w5,w0,w3,w4],[w587,w1,w2,w0,w3,w4],[w588,w1,w2,w5,w0,w3,w4],[w1,w589,w2,w5,w0,w3,w4],[w1,w2,w46,w5,w0,w3,w4],[w1,w2,w5,w0,w590,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8_16 : LevelN true s27_T 8 s27_d_8_16 := levelStep_fast (nl := 516) (nx := s27_x_7) (decHints s27_P 861 [2124445803605646300,17850237883189424863,806412043115278125,16192613342806313083,17848651700327974320,3310400472738680861,12912799926315136164,14042170990178711477,12818299168450910006,12622168348757547829,15895170952737976378,18303155745480110815,928549918809719341,8872704757766508019,134926943836369631,2105647090912588014,10096380833837925259,14065586327495302941,879105406757196624,4464671971032652593,3338821542090388240,13426556110636253232,847608541458437,12682236628871496963,10032263909466170629,6247947709457322891,6004908781630305579,9586853335410236254,5815566967841727475,14052320591897218504,882773661215211712,5984214681459133563,7052497037975848971,3310358840978714820,4319761137948363794,16196552239395534047,13920972878950182385,6572356264374513200,11483603961512264671,6722455713775011286,13972477045257483983,17717687663161113290,17565214990680416813,4463885529148030509,12442385578671909984,3820142169792134787,12007900526164177640,12013962933876532394,13020724883677160865,11573871318694671536,16190977764912837608,2198285147841650785,279024512948248075,9837186564948746152,17487793374274646303,7715214486101286673,279042873618007007,811466279318970205,1141087529597067444,17658352408167317429,16769985608766787345,13029440465356841137,16100982194014458367,10178943999755139106,15865604111001848638,9808289264115429864,16086342397830881035,12819318403477192451,16725871066322207203,5902000344774336689,6147506214162244939,13065704665970469716,3338821393290528438,2184338041316515456,16190977489732940264,11592461051883110017,11808633842529509030,3144280461344680612,5450377706952828602,13261835041270047930,7362834769022706864,3459641972256611936,11534808584623447563,13055824960895798171,17566564909584175865,16092198973807500113,3312878215767897809,11191993997727865778,3121828749763283763,1302630369286337839,1576070838930838495,4662127880742843161,16081882527505102859,3594069667227844290,16527656344158860575,806148341768017074,3482502231907098654,7734568305744196352,13309028958040969909,6044026297931139896,13261835230326052947,992]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_d_8 : List (List Nat) := ((((s27_d_8_0 ++ s27_d_8_1) ++ (s27_d_8_2 ++ s27_d_8_3)) ++ ((s27_d_8_4 ++ s27_d_8_5) ++ (s27_d_8_6 ++ s27_d_8_7))) ++ (((s27_d_8_8 ++ s27_d_8_9) ++ (s27_d_8_10 ++ s27_d_8_11)) ++ ((s27_d_8_12 ++ s27_d_8_13) ++ (s27_d_8_14 ++ (s27_d_8_15 ++ s27_d_8_16)))))
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_8_0 s27_l_8_1) (LevelN_append s27_l_8_2 s27_l_8_3)) (LevelN_append (LevelN_append s27_l_8_4 s27_l_8_5) (LevelN_append s27_l_8_6 s27_l_8_7))) (LevelN_append (LevelN_append (LevelN_append s27_l_8_8 s27_l_8_9) (LevelN_append s27_l_8_10 s27_l_8_11)) (LevelN_append (LevelN_append s27_l_8_12 s27_l_8_13) (LevelN_append s27_l_8_14 (LevelN_append s27_l_8_15 s27_l_8_16)))))
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 203 = s27_d_8.length := by decide +kernel
def s27_d_9_0 : List (List Nat) := [[w1,w2,w20,w5,w0,w3,w4],[w26,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w17,w3,w4],[w27,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w3,w57,w4],[w78,w1,w2,w5,w0,w3,w4],[w1,w2,w9,w0,w3,w4],[w1,w77,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w12,w3,w4],[w34,w1,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_0 : LevelN true s27_T 9 s27_d_9_0 := levelStep_fast (nl := 203) (nx := s27_x_8) (decHints s27_P 769 [3404241126800244299,2598043866569106621,1975702703571215396,2455062623954299694,801836596578124418,16266772254170095090,6120563459296594373,5423657633951511087,1996767765665094430,1460424070178499358,4662427195657192516,3335831300062961476,14263714428349205275,1964046320131845707,6781265395756688398,18396933725688021148,3407900891674083285,5425455347587540157,16275778478097491121,11480253912132465085,17744871900969300258,3395136024806683287,12807779248076955122,17415902104835764662,1517964544251486025,12153960473459758357,13452457142082253887,6051570325369511840,14695599949324480991,5434488070648578577,12759221049623646478,4552659694970276624,4259028170567902387,17442761528885513755,3310989180155851270,11483640158928902912,18323792482873054966,1953188173093058560,13776089185651899519,3278381176716821646,3322291974726746847,1362407174760700779,1029927662643507944,13294828997208568552,4819690068933495684,5111614624702884635,9175796230109807610,5409155177587122367,4488687998677573422,1016592996435813560,17453123711946326530,13591632895556841992,4048907630755198433,7417906537556550072,2001834313472720667,1359835574951852703,15705222815282161330,13920050548736390203,12948607382263508468,3103593613646341362,8015048314354410207,17560136239249879991,3311657936662508077,5425801670405960802,4930067536944186548,4930151994977541931,2157757012974771777,4660956363908833269,1577581680026378014,12648062337521949156,2387948224592883186,16089992790814108149,10876275731769635937,12970932084432106415,1004649348937223411,17607654171903870095,17384789513434166378,1006186897331031821,17488522650060549007,12770822820260712374,7052444951183967299,14336516939906886909,4391209280422294239,8036944425931109643,5423532714120916477,12818624369484280292,4937146472710031030,4818645171002710260,5593254426767924800,17370840119977591166,5853293792619377142,10325900114103718225,4468218]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9_1 : List (List Nat) := [[w33,w1,w2,w5,w0,w3,w4],[w1,w137,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w3,w24,w4],[w165,w1,w2,w5,w0,w3,w4],[w15,w1,w2,w5,w0,w3,w4],[w10,w1,w2,w0,w3,w4],[w1,w2,w5,w204,w0,w3,w4],[w1,w2,w5,w0,w3,w88,w4],[w122,w1,w2,w5,w0,w3,w4],[w58,w1,w2,w5,w0,w3,w4],[w1,w2,w5,w0,w6,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_1 : LevelN true s27_T 9 s27_d_9_1 := levelStep_fast (nl := 203) (nx := s27_x_8) (decHints s27_P 948 [16073711150565364914,3103308994789316848,1736156435096214095,16073541731175068127,1581081370407618114,4877750378141065490,5508429290658677777,1748205102530775951,3312872012272043262,7936437980242425012,9163493093675295368,4948035715317046848,17601205631532876820,134991322642965549,4005832606830524799,5203963017606919048,3152276949543363618,9563476871764410479,17476251308372020104,11471499830366466093,2158450126290628430,17619805263328986311,17501884619781609501,3136396687593105564,3351108440612266799,14770627642520338911,16777366531159642847,5424727281226821106,3117734619793081380,17601311351484223967,7124555952115964189,811924594738798145,12695616692275782116,10925397866525613968,12734242342239854775,17571634599586112992,3126050867321811682,18343688031755694771,16083555012269503466,2157421082043085217,2746954027498659642,17003381758564967967,2252238718526250808,5093366804180646134,17621728290983398287,9469414095579994653,4069598165108924216,18059961833753190879,10205683659841714717,3168878211844202371,3106109287615638299,10316355224869927503,13723276391588164286,16497177119088389618,17416104871047618331,8155440277157256137,16113026035782493937,3314441378093462626,6565668913634266981,3310436194510904817,17563910032594165528,12889755869392881709,9814435725657104148,2167270570028812979,16084750371801841428,12774229444783829074,1766784529016630038,12759102493218605102,1767689758188833552,1241651070237901630,16106201062900138325,1157739496127462833,6131652950285053755,9550028727910346369,8277345991176139231,9633726342432415509,7746957080991906606,9489430897160585912,16740250930206686849,12734069476446186997,16194820135971762356,12952879242717476017,3101620096415252704,828909382435302155,12365946753661006008,16193196834506006940,13820699186352599313,16192658504395922935,5427647552521182737,312068080121159152,4281537914385908191,3115237627510899167,1231884493031218673,815356874397064693,4256429933908967903,6849398374569152827,1422925530182651376,4068430729163768287,11664043285936644575,1635333404205637404,1241607774194598840,18286928087576221832,14469441964083240020,17780012551864329725,4072194091022871581,14150183088672148315,14949450432074412264,2157454981448201269,15361206796083475485,2962788793240903480,2158043119082232587,3113879338836472699,16074291598008727683,2158091538063291089,818259900700853148,795832142334715918,136]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9_2 : List (List Nat) := [[w1,w2,w5,w0,w3,w4,w8],[w16,w1,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9_2 : LevelN true s27_T 9 s27_d_9_2 := levelStep_fast (nl := 203) (nx := s27_x_8) (decHints s27_P 167 [14842964790859673549,12819521614580272636,15122952001828913632,17901543520808718278,9358675637997719432,17505429980824504452,13288857927544245021,10168556399499946886,15122857207498060264,9274574494271322249,12745392356011494155,4674942923275190452,7713306113768909579,797384235624107531,9186503177930312715,9030834214016042968,18360825901664974751,18054885768959028309,17204523730986369946,4072131521614658546,2984787467]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_d_9 : List (List Nat) := (s27_d_9_0 ++ (s27_d_9_1 ++ s27_d_9_2))
theorem s27_l_9 : LevelN true s27_T 9 s27_d_9 := (LevelN_append s27_l_9_0 (LevelN_append s27_l_9_1 s27_l_9_2))
def s27_x_9 := toC16 s27_d_9
theorem s27_n_9 : 23 = s27_d_9.length := rfl
def s27_d_10 : List (List Nat) := [[w1,w2,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_10 : LevelN true s27_T 10 s27_d_10 := levelStep_fast (nl := 23) (nx := s27_x_9) (decHints s27_P 52 [5412881943622397771,17633087103656312367,7740322117492624162,15345874674695712831,18257427955364262719,17502872096231235334,17748593705370938247,9212098331482554133,236015565817]) s27_cfg s27_l_9 s27_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 11 := lowSearch s27_B s27_l_10 (by decide +kernel)

def T_raw : Nat := 18374682669977501627
def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s27_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 48) (p3 := 56) (by decide +kernel) (by decide +kernel) s27_B (by change LowN true s27_R s27_T 11; exact s27_L) h hlt

end PEqualNP.Outside.V_meta_129712__k13

theorem PEqualNP.Outside.V_meta_129712__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374682669977501627 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374682669977501627 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129712__k13.upper, PEqualNP.Outside.V_meta_129712__k13.lower⟩
