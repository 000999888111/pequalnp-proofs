import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130279__k13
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
def w3 : Nat := 18374966859414961920
def w4 : Nat := 17294086455919964160
def w5 : Nat := 71776119077928960
def w6 : Nat := 868082074056920076
def w7 : Nat := 1081144286285725440
def w8 : Nat := 1152640029898506240
def w9 : Nat := 18446462603027742720
def w10 : Nat := 17361376567555522560
def w11 : Nat := 18374686483949813760
def w12 : Nat := 18378908608601456640
def w13 : Nat := 67555025218437360
def w14 : Nat := 768438411859724970
def w15 : Nat := 12295014589755599520
def w16 : Nat := 1080880403494997760
def w17 : Nat := 18442521884633399280
def w18 : Nat := 720762857523816960
def w19 : Nat := 723578337436019370
def w20 : Nat := 13889313184910721216
def w21 : Nat := 17654204001891144960
def w22 : Nat := 3472328296227680304
def w23 : Nat := 1085086035472220160
def w24 : Nat := 57646071807790284
def w25 : Nat := 67818908009165040
def w26 : Nat := 6148820867675914240
def w27 : Nat := 17678035916428738560
def w28 : Nat := 18442505391958978800
def w29 : Nat := 18374742559042843392
def w30 : Nat := 13889326430589865164
def w31 : Nat := 17723071912712929280
def w32 : Nat := 17294102948594384640
def w33 : Nat := 18398611856975790080
def w34 : Nat := 17601471200872430796
def w35 : Nat := 1075811431551470796
def w36 : Nat := 12297641735351828480
def w37 : Nat := 13524365965393933104
def w38 : Nat := 4919281870686178508
def w39 : Nat := 18442240478376099840
def w40 : Nat := 768426686599004160
def w41 : Nat := 18216212550151634124
def w42 : Nat := 922126094231669964
def w43 : Nat := 1148435428713435120
def w44 : Nat := 17678299799219466240
def w45 : Nat := 17293822573129236480
def w46 : Nat := 12295091899166945520
def w47 : Nat := 14757170082422194176
def w48 : Nat := 18062249259728240640
def w49 : Nat := 18446726485818470400
def w50 : Nat := 225176545447116
def w51 : Nat := 18446727516610621680
def w52 : Nat := 280375465148160
def w53 : Nat := 768654208196595438
def w54 : Nat := 768707792208592810
def w55 : Nat := 17351521421495172300
def w56 : Nat := 4553195505583141680
def w57 : Nat := 4921533670500388044
def w58 : Nat := 12294826985584066560
def w59 : Nat := 12295003594639319200
def w60 : Nat := 13892704130311179468
def w61 : Nat := 18432332555757604044
def w62 : Nat := 13893548555241508044
def w63 : Nat := 768427416743444650
def w64 : Nat := 14974412466062085324
def w65 : Nat := 12295014632705272490
def w66 : Nat := 17298325073246027520
def w67 : Nat := 768614333720210090
def w68 : Nat := 1138509982628367564
def w69 : Nat := 17351468644937026764
def w70 : Nat := 1148682818829742320
def w71 : Nat := 6845471435196989440
def w72 : Nat := 6845575888801652480
def w73 : Nat := 11529495424217972480
def w74 : Nat := 6872211557990727680
def w75 : Nat := 18419899089289257120
def w76 : Nat := 11574427654092267680
def w77 : Nat := 17654379923751630080
def w78 : Nat := 17654110543402762240
def w79 : Nat := 792352059624980480
def w80 : Nat := 720856316012199680
def w81 : Nat := 18377512271783528970
def w82 : Nat := 723401728380766730
def w83 : Nat := 12249977906276641280
def w84 : Nat := 1082271285704458240
def w85 : Nat := 1130122031756410880
def w86 : Nat := 18443912766842859760
def w87 : Nat := 1130122761900851370
def w88 : Nat := 47851476196393130
def w89 : Nat := 17216923606038006988
def w90 : Nat := 18062513142518968320
def w91 : Nat := 1080863910820577280
def w92 : Nat := 4340410370284600380
def w93 : Nat := 17564306556793713600
def w94 : Nat := 17510262536618963712
def w95 : Nat := 18062524867779689130
def w96 : Nat := 384213343299502080
def w97 : Nat := 54268372086475980
def w98 : Nat := 14973568041131756748
def w99 : Nat := 18379188984066604800
def w100 : Nat := 4222124651642880
def w101 : Nat := 18062530365337829290
def w102 : Nat := 6147501797319659600
def w103 : Nat := 17072280789786094828
def w104 : Nat := 5497853135693827148
def w105 : Nat := 14766965554206919918
def w106 : Nat := 14719114078010526788
def w107 : Nat := 17364456273855836410
def w108 : Nat := 17316604797659443280
def w109 : Nat := 3038287259199220266
def w110 : Nat := 4539697694678990592
def w111 : Nat := 18229723555195321596
def w112 : Nat := 3674993371882992384
def w113 : Nat := 18432388630850633676
def w114 : Nat := 17348130476094714048
def w115 : Nat := 1084258154755919628
def w116 : Nat := 12259548201515919906
def w117 : Nat := 17365019232399323388
def w118 : Nat := 17307597460963651632
def w119 : Nat := 18389041707765399552
def w120 : Nat := 17577817561837401072
def w121 : Nat := 13902824189954408688
def w122 : Nat := 14754017507706719424
def w123 : Nat := 3688504376926679856
def w124 : Nat := 720586935663331840
def w125 : Nat := 864704322795998208
def w126 : Nat := 17365598692207165440
def w127 : Nat := 723390690314813440
def w128 : Nat := 11574438692158220970
def w129 : Nat := 12249790989299875840
def w130 : Nat := 48038393173158570
def w131 : Nat := 17365863605790044400
def w132 : Nat := 17294087486712115440
def w133 : Nat := 9838263505978427528
def w134 : Nat := 2459565876494606882
def w135 : Nat := 14699973487531969536
def w136 : Nat := 57421771435671756
def w137 : Nat := 3689292520605548544
def w138 : Nat := 18082139425079339520
def w139 : Nat := 2449995581255328256
def w140 : Nat := 9570295239278626
def w141 : Nat := 264913582878960
def w142 : Nat := 15914838024376868060
def w143 : Nat := 5787213827046133840
def w144 : Nat := 3689330050029789730
def w145 : Nat := 17361464872083148880
def w146 : Nat := 18446650250148948650
def w147 : Nat := 187647121205930
def w148 : Nat := 18377781652132396810
def w149 : Nat := 18374967589559402410
def w150 : Nat := 9259542123273814144
def w151 : Nat := 8102099357864587376
def w152 : Nat := 14178673876263027908
def w153 : Nat := 18446463633819894000
def w154 : Nat := 14757382013288497344
def w155 : Nat := 18374967890207113200
def w156 : Nat := 18446742978492890880
def w157 : Nat := 9838301035402668714
def w158 : Nat := 12970227068531867852
def w159 : Nat := 18446462598732840960
def w160 : Nat := 10655376859524464844
def w161 : Nat := 18446744069414584320
def w162 : Nat := 9280934547926319308
def w163 : Nat := 12948693356635160576
def w164 : Nat := 18446639207788052480
def w165 : Nat := 17361641477096079360
def w166 : Nat := 18067028536127584954
def w167 : Nat := 18446650245854003200
def w168 : Nat := 1085086039514480640
def w169 : Nat := 13527593556008217258
def w170 : Nat := 17361376563513262080
def w171 : Nat := 12297917687000660730
def w172 : Nat := 18446479155831767040
def w173 : Nat := 18446462598985482240
def w174 : Nat := 264917625139440
def w175 : Nat := 17578393771416158208
def w176 : Nat := 1085311216059927756
def w177 : Nat := 12970262063925403808
def w178 : Nat := 17361641480317366512
def w179 : Nat := 14699973488404319232
def w180 : Nat := 18085043209519168250
def w181 : Nat := 18226291995763067904
def w182 : Nat := 578988507134491386
def w183 : Nat := 3746713415867891712
def w184 : Nat := 14468034567615334600
def w185 : Nat := 4034943792086712320
def w186 : Nat := 14411738714206095360
def w187 : Nat := 14411738713266636800
def w188 : Nat := 14411794762589862650
def w189 : Nat := 3746770585305232122
def w190 : Nat := 17938057221497735168
def w191 : Nat := 778571665642490574
def w192 : Nat := 14699974363705298124
def w193 : Nat := 13455272147882261178
def w194 : Nat := 5692636791740321536
def w195 : Nat := 4919131752989213764
def w196 : Nat := 17072020291429597184
def w197 : Nat := 1374442311598145536
def w198 : Nat := 4294901760
def w199 : Nat := 5476460711041321984
def w200 : Nat := 18446639212082995360
def w201 : Nat := 16131837570565786828
def w202 : Nat := 14736002834315136128
def w203 : Nat := 18446546492328987724
def w204 : Nat := 18446546488034066432
def w205 : Nat := 742542318859323982
def w206 : Nat := 3689327842416599072
def w207 : Nat := 17072196900484849824
def w208 : Nat := 12948869965690413216
def w209 : Nat := 9165774122367803136
def w210 : Nat := 8084084684473004080
def w211 : Nat := 18446604216689459404
def w212 : Nat := 18446604212394524672
def w213 : Nat := 9165669668763140096
def w214 : Nat := 15987178196928613580
def w215 : Nat := 4042322160
def w216 : Nat := 18446687779573189836
def w217 : Nat := 18446687775278235648
def w218 : Nat := 281470681743360
def w219 : Nat := 14757448241684217084
def w220 : Nat := 18229723554386857164
def w221 : Nat := 868082077290777804
def w222 : Nat := 17361641477096141040
def w223 : Nat := 14757451553103989964
def w224 : Nat := 15987159432502824140
def w225 : Nat := 5476481601762254592
def w226 : Nat := 11600323746552643788
def w227 : Nat := 18446475848706936012
def w228 : Nat := 11601132781492469964
def w229 : Nat := 1085099285193673932
def w230 : Nat := 17361654722775272652
def w231 : Nat := 18446567056632405760
def w232 : Nat := 11600991167830753280
def w233 : Nat := 11595820078744772844
def w234 : Nat := 872349696
def w235 : Nat := 18446686903399861248
def w236 : Nat := 18446686902527511552
def w237 : Nat := 12970085454870151168
def w238 : Nat := 12970262390342918380
def w239 : Nat := 5208512312860236378
def w240 : Nat := 6655295900833565772
def w241 : Nat := 3978648796731473920
def w242 : Nat := 3746713414995542016
def w243 : Nat := 14699749188032200704
def w244 : Nat := 4034943791147253760
def w245 : Nat := 939458560
def w246 : Nat := 14411518811880488960
def w247 : Nat := 14411799186406178560
def w248 : Nat := 4034949310180229120
def w249 : Nat := 14411794763445107450
def w250 : Nat := 18446744072770091770
def w251 : Nat := 14411793688848038400
def w252 : Nat := 14468089757945101050
def w253 : Nat := 18014673391583296000
def w254 : Nat := 4323185205533346314
def w255 : Nat := 17723287416153883648
def w256 : Nat := 11740500424420926190
def w257 : Nat := 9799982325021313024
def w258 : Nat := 17361587672967069696
def w259 : Nat := 723401732423088890
def w260 : Nat := 18085043205476846090
def w261 : Nat := 12316969972951591662
def w262 : Nat := 8608349214746279936
def w263 : Nat := 18446612718720419976
def w264 : Nat := 9259665751498879216
def w265 : Nat := 9259542125160231152
def w266 : Nat := 18028747355170470450
def w267 : Nat := 13546696325004757128
def w268 : Nat := 17940362861956597896
def w269 : Nat := 17940239235617949832
def w270 : Nat := 289360692430259268
def w271 : Nat := 17361517852913336448
def w272 : Nat := 9838387134203492600
def w273 : Nat := 17216961135462248174
def w274 : Nat := 4629771061636907072
def w275 : Nat := 12731870419501494448
def w276 : Nat := 5714786453487026176
def w277 : Nat := 13599952493558414524
def w278 : Nat := 18208331130542816432
def w279 : Nat := 3746770585305219072
def w280 : Nat := 12753262844153999612
def w281 : Nat := 13835269165557018864
def w282 : Nat := 16126510436727971788
def w283 : Nat := 17050888365133589664
def w284 : Nat := 6872316418017198080
def w285 : Nat := 18420003542893920160
def w286 : Nat := 12948890935000825856
def w287 : Nat := 21392424652505164
def w288 : Nat := 18084954904991541930
def w289 : Nat := 18085043208171727530
def w290 : Nat := 9165809523649150976
def w291 : Nat := 6148914689804861440
def w292 : Nat := 3689348813882916864
def w293 : Nat := 4557361348983324672
def w294 : Nat := 9164965087968001840
def w295 : Nat := 14974187289516638208
def w296 : Nat := 18229670572478745804
def w297 : Nat := 18446727516610560000
def w298 : Nat := 9259626012575059148
def w299 : Nat := 6510615555426900570
def w300 : Nat := 9838338564826909900
def w301 : Nat := 16927600444109941482
def w302 : Nat := 13546733854428998314
def w303 : Nat := 11595643143272005632
def w304 : Nat := 6850819459755737088
def w305 : Nat := 578723590317804042
def w306 : Nat := 18425351567452667808
def w307 : Nat := 12460524401540771052
def w308 : Nat := 3978709505167851520
def w309 : Nat := 18446744072837188608
def w310 : Nat := 14700029562624999168
def w311 : Nat := 14699973488387620608
def w312 : Nat := 4035005359503441920
def w313 : Nat := 18446682505353349120
def w314 : Nat := 18446744072770078720
def w315 : Nat := 14411738714189397760
def w316 : Nat := 18084987160195942400
def w317 : Nat := 14467813806296268800
def w318 : Nat := 4323185206371486218
def w319 : Nat := 4611774324028756048
def w320 : Nat := 9857404096456984780
def w321 : Nat := 5479838462302243852
def w322 : Nat := 11596945995831746800
def w323 : Nat := 12321567108377804800
def w324 : Nat := 6704836252929907980
def w325 : Nat := 6124988953138320640
def w326 : Nat := 11719107999768421026
def w327 : Nat := 11574515958619894000
def w328 : Nat := 9151454082924314368
def w329 : Nat := 18446674533894045888
def w330 : Nat := 7668058320836127338
def w331 : Nat := 16861734294521965056
def w332 : Nat := 16871304589761243682
def w333 : Nat := 3093457196460944110
def w334 : Nat := 11745285172608606882
def w335 : Nat := 12321754755499010730
def w336 : Nat := 17578393774649966592
def w337 : Nat := 4611417790203497484
def w338 : Nat := 12749867157109645472
def w339 : Nat := 13835322972907303152
def w340 : Nat := 18226345803113352192
def w341 : Nat := 16909603706501790458
def w342 : Nat := 5692654383926370048
def w343 : Nat := 12951121808454295722
def w344 : Nat := 11577242446809702570
def w345 : Nat := 13892690936171643084
def w346 : Nat := 5495601301519879236
def w347 : Nat := 723578341478279850
def w348 : Nat := 8608480565726806016
def w349 : Nat := 9187061766998130688
def w350 : Nat := 8574984534393648896
def w351 : Nat := 18446612720724707464
def w352 : Nat := 18446744071705233544
def w353 : Nat := 8608349212741992448
def w354 : Nat := 9259665749612490992
def w355 : Nat := 9838113390285750272
def w356 : Nat := 7378697629483820646
def w357 : Nat := 17908837185407744136
def w358 : Nat := 17940239237504338056
def w359 : Nat := 5642533481369980494
def w360 : Nat := 17149969068787297792
def w361 : Nat := 16493559407081481444
def w362 : Nat := 2233819500556328704
def w363 : Nat := 16204198715729174752
def w364 : Nat := 1075813776603614958
def w365 : Nat := 16208139425533583598
def w366 : Nat := 15046755950319947984
def w367 : Nat := 15924971278159633664
def w368 : Nat := 16348879061405328098
def w369 : Nat := 17447774138291909154
def w370 : Nat := 17651002172490708212
def w371 : Nat := 17651002168381014016
def w372 : Nat := 18424507211241815984
def w373 : Nat := 12731941063123595504
def w374 : Nat := 13527405908887011328
def w375 : Nat := 17723342341202247680
def w376 : Nat := 17578661995559780352
def w377 : Nat := 17601461820663854148
def w378 : Nat := 5711777382218878788
def w379 : Nat := 17365863666171248640
def w380 : Nat := 17650807902529930308
def w381 : Nat := 5714861512335508548
def w382 : Nat := 17361658034195005440
def w383 : Nat := 17651002169526338628
def w384 : Nat := 723401731075648170
def w385 : Nat := 17005851681654631424
def w386 : Nat := 5497769246392582144
def w387 : Nat := 14916149568230969088
def w388 : Nat := 12943542831852598176
def w389 : Nat := 868294004923223244
def w390 : Nat := 56295854348697800
def w391 : Nat := 14757395255531667456
def w392 : Nat := 3963228146148325120
def w393 : Nat := 14468034564246732800
def w394 : Nat := 3673304496252531450
def w395 : Nat := 18084767257870336000
def w396 : Nat := 18085043205308416000
def w397 : Nat := 14482108531202509050
def w398 : Nat := 345656545701004492
def w399 : Nat := 18084767253659648000
def w400 : Nat := 4210688000
def w401 : Nat := 361695349368094720
def w402 : Nat := 275955859520250
def w403 : Nat := 4268005072857399296
def w404 : Nat := 723390694441287680
def w405 : Nat := 4254277713131092746
def w406 : Nat := 13522827173100698538
def w407 : Nat := 4268016110923352586
def w408 : Nat := 18446473636967221770
def w409 : Nat := 8318992938620354560
def w410 : Nat := 10127624197330734220
def w411 : Nat := 12695841072718327856
def w412 : Nat := 4957412933946328268
def w413 : Nat := 11529479962335703280
def w414 : Nat := 13889366167627297008
def w415 : Nat := 9277556796665397440
def w416 : Nat := 17941488780929988860
def w417 : Nat := 15402545749803718080
def w418 : Nat := 12176793295623334140
def w419 : Nat := 8444378152304670000
def w420 : Nat := 9982943851654580874
def w421 : Nat := 8589302374813881600
def w422 : Nat := 17721757996317431040
def w423 : Nat := 6849787018337015040
def w424 : Nat := 5787390436101386480
def w425 : Nat := 16927554084232937664
def w426 : Nat := 9259612766895915200
def w427 : Nat := 5497782492071726092
def w428 : Nat := 6845487927871409920
def w429 : Nat := 15408433634571829440
def w430 : Nat := 6727546665606908940
def w431 : Nat := 6869413300897386240
def w432 : Nat := 9187201948296675328
def w433 : Nat := 18429010879589711808
def w434 : Nat := 4611404544524353536
def w435 : Nat := 4611474907899887616
def w436 : Nat := 12587190073825341102
def w437 : Nat := 18157293974023023274
def w438 : Nat := 17578393770557177856
def w439 : Nat := 4092788736
def w440 : Nat := 868068832470564864
def w441 : Nat := 18446475844614097932
def w442 : Nat := 8430867147260982528
def w443 : Nat := 8463800220084338688
def w444 : Nat := 16186184042337591456
def w445 : Nat := 13835322972086268144
def w446 : Nat := 9800020438561106602
def w447 : Nat := 17582036387954159856
def w448 : Nat := 15010726603536781392
def w449 : Nat := 12150897202622933152
def w450 : Nat := 6075448601311466576
def w451 : Nat := 18226345799690747904
def w452 : Nat := 13473286821273844474
def w453 : Nat := 9946914504871414282
def w454 : Nat := 3526372315581382656
def w455 : Nat := 12659524727630441130
def w456 : Nat := 12727366751153598624
def w457 : Nat := 12731852758595969184
def w458 : Nat := 795740797412248074
def w459 : Nat := 8574947150998295808
def w460 : Nat := 8608443036302573568
def w461 : Nat := 4539644918120845056
def w462 : Nat := 17524614461899665408
def w463 : Nat := 4554000141936430848
def w464 : Nat := 225179981368524
def w465 : Nat := 14450019894223751304
def w466 : Nat := 14142644529479861316
def w467 : Nat := 12605204747216924398
def w468 : Nat := 11683078652985254434
def w469 : Nat := 16928726361196915438
def w470 : Nat := 1080863914863820800
def w471 : Nat := 18446479091658919680
def w472 : Nat := 14467963923993233544
def w473 : Nat := 4042260480
def w474 : Nat := 14178532589018825796
def w475 : Nat := 5497844305241064516
def w476 : Nat := 14468034566537382024
def w477 : Nat := 14178673874107122756
def w478 : Nat := 6076574518128952388
def w479 : Nat := 18158790777910643712
def w480 : Nat := 17361553175263355040
def w481 : Nat := 17361464869388308560
def w482 : Nat := 9838113388281462784
def w483 : Nat := 4919056694140731392
def w484 : Nat := 11574251045037015040
def w485 : Nat := 3617008641903833650
def w486 : Nat := 5787125522518507520
def w487 : Nat := 12659337080509235200
def w488 : Nat := 5832250510525092080
def w489 : Nat := 6196671613727866880
def w490 : Nat := 17723336826295808240
def w491 : Nat := 13835269164735971328
def w492 : Nat := 13889101254044418048
def w493 : Nat := 12153149036796881064
def w494 : Nat := 6076574518398440532
def w495 : Nat := 18158790778715962368
def w496 : Nat := 18229723550950883328
def w497 : Nat := 17197820544983690922
def w498 : Nat := 2497847057451721386
def w499 : Nat := 3526372316402430192
def w500 : Nat := 18226345803934399728
def w501 : Nat := 9847833801217706154
def w502 : Nat := 12658122850304700330
def w503 : Nat := 18446650248717314730
def w504 : Nat := 187649984473770
def w505 : Nat := 18446727516357980400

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

def s1_T : Nat := 3233633873789201632
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (43520,3,[1,2],false) := mkSlice (w := 9) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (17476,3,[2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(43520,3,[1,2],false),(17476,3,[2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,128,1024,2048,8192]
def s1_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_p_5 : List (List Nat) := [[0,1]]
set_option maxRecDepth 1000000 in
def s1_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_p_5 14 [72586862874595808,94]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 1000000 in
theorem s1_n_5 : 1 = s1_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 4385447053763558620
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (21760,3,[1,2],false) := mkSlice (w := 8) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (43520,3,[1,2],false) := mkSlice (w := 9) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (41120,3,[1,3],false) := mkSlice (w := 5) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(21760,3,[1,2],false),(43520,3,[1,2],false),(41120,3,[1,3],false)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192]
def s2_QM : List Nat := [1,2,32,256,512,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_p_5 : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 1000000 in
def s2_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_p_5 15 [3315178457165332992,7681]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 1000000 in
theorem s2_n_5 : 1 = s2_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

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
def s3_p_2 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_p_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 1000000 in
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1995125078117850032
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (8738,3,[2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(8738,3,[2,3],false),(65280,3,[2,1,0],true),(61680,3,[3,1,0],true)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,128,256,512,2048,4096]
def s4_QM : List Nat := [1,2,4,8,64,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_p_4 : List (List Nat) := [[1]]
set_option maxRecDepth 1000000 in
def s4_d_4 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_p_4 1 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 1000000 in
theorem s4_n_4 : 1 = s4_d_4.length := by decide +kernel
def s4_p_5 : List (List Nat) := [[0,1,3,2]]
set_option maxRecDepth 1000000 in
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 1) (nx := s4_x_4) (decHints s4_p_5 6 [13172232160]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 1000000 in
theorem s4_n_5 : 1 = s4_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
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

def s6_T : Nat := 9870352142957185274
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s6_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s6_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_p_3 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 1000000 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 861307931377007360
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (2290614272,3,[2,3],false) := mkSlice (w := 19) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (269488144,3,[3,4],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (2863311530,6,[1,3,4,2],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (538976288,3,[3,4],false) := mkSlice (w := 5) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (1077952576,3,[3,4],false) := mkSlice (w := 6) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (252645135,4,[3,0,4,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (1426085120,3,[4,1,2],true) := mkSlice (w := 8) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(2290614272,3,[2,3],false),(3435973836,6,[0,2,3,4],false),(269488144,3,[3,4],false),(2863311530,6,[1,3,4,2],false),(1431655765,6,[2,1,3,4],false),(538976288,3,[3,4],false),(1077952576,3,[3,4],false),(3422604288,3,[0,2,4],false),(252645135,4,[3,0,4,1],false),(1426085120,3,[4,1,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(4,[(0,2,3)]),(9,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[8,9,11,12,13,14,15,16,17,20,21,22,23,24,25,27],[0,1,2,3,4,5,6,7,10,18,19,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [256,512,2048,4096,8192,16384,32768,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s7_QM : List Nat := [1,2,4,8,16,32,64,128,1024,262144,524288,67108864,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 11 11 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s7_d_3 : List (List Nat) := [[w5,w6,w7,w0]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_p_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 1000000 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
def s7_p_4 : List (List Nat) := [[11,2]]
set_option maxRecDepth 1000000 in
def s7_d_4 : List (List Nat) := [[w6,w8,w0,w3,w9],[w6,w7,w0,w3,w9],[w5,w6,w0,w10,w3],[w5,w7,w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_p_4 5 [257]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 1000000 in
theorem s7_n_4 : 4 = s7_d_4.length := by decide +kernel
def s7_p_5 : List (List Nat) := [[2,0,8,13,5,11,12,14,7]]
set_option maxRecDepth 1000000 in
def s7_d_5 : List (List Nat) := [[w6,w0,w4,w3,w9],[w6,w0,w10,w3,w9],[w6,w0,w2,w11,w3,w9],[w5,w6,w0,w2,w3,w9],[w8,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w12,w9],[w7,w0,w1,w2,w3,w9],[w5,w0,w1,w10,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_p_5 44 [1176002727642169568,1162791846812848158,32387721331028480]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 1000000 in
theorem s7_n_5 : 8 = s7_d_5.length := by decide +kernel
def s7_p_6 : List (List Nat) := [[0,2,7,8,5,11,12,13,14,6,18,9,15,16,17,10]]
set_option maxRecDepth 1000000 in
def s7_d_6 : List (List Nat) := [[w6,w0,w2,w3,w9],[w0,w1,w4,w2,w3,w9],[w13,w0,w1,w2,w3,w9],[w0,w1,w10,w2,w3,w9],[w0,w1,w2,w11,w3,w9],[w5,w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 8) (nx := s7_x_5) (decHints s7_p_6 179 [1157475754247782417,2162854825120632846,16248995225155068241,648871156444627968,12682996447451349217,10511698415890538769,1346578548039487712,16145771904783946798,16168237127214043153,11533965017925493297,2163698193722814688,157065364910379795,5412766001992441345,60163784706]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 1000000 in
theorem s7_n_6 : 6 = s7_d_6.length := by decide +kernel
def s7_p_7 : List (List Nat) := [[0,1,2,3,4,11,12,13,14,15,16]]
set_option maxRecDepth 1000000 in
def s7_d_7 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 6) (nx := s7_x_6) (decHints s7_p_7 42 [2324424906081624080,16145422604471230512,2815376840880738]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 1000000 in
theorem s7_n_7 : 1 = s7_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 783638292533873376
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (8738,3,[2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (34952,3,[2,3],false) := mkSlice (w := 3) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(8738,3,[2,3],false),(34952,3,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s8_d_3 : List (List Nat) := [[w14,w1,w2,w3],[w15,w1,w2,w3],[w13,w16,w0,w1]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_p_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 1000000 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_p_4 : List (List Nat) := [[0,1,4,2,3]]
set_option maxRecDepth 1000000 in
def s8_d_4 : List (List Nat) := [[w0,w1,w4,w2,w3],[w0,w1,w2,w3,w17],[w13,w0,w1,w2,w3],[w16,w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 3) (nx := s8_x_3) (decHints s8_p_4 14 [9027059452215600]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 1000000 in
theorem s8_n_4 : 4 = s8_d_4.length := by decide +kernel
def s8_p_5 : List (List Nat) := [[0,1,2,3,4,5]]
set_option maxRecDepth 1000000 in
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_p_5 12 [6066927045480292320]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 1000000 in
theorem s8_n_5 : 1 = s8_d_5.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 774866251326480576
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (2290614272,3,[2,3],false) := mkSlice (w := 19) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (2863311530,6,[1,3,2,4],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (570434048,3,[2,4],false) := mkSlice (w := 9) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (2281736192,3,[2,4],false) := mkSlice (w := 11) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(2290614272,3,[2,3],false),(2863311530,6,[1,3,2,4],false),(4278255360,6,[0,1,2,4],false),(570434048,3,[2,4],false),(2694881440,3,[1,3,4],false),(2281736192,3,[2,4],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(0,2,3)]),(2,[(3,2,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[6,7,13,14,15,22,23,25,27],[0,1,2,3,4,5,8,9,10,11,12,16,17,18,19,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [64,128,8192,16384,32768,4194304,8388608,33554432,134217728]
def s9_QM : List Nat := [1,2,4,8,16,32,256,512,1024,2048,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 8 8 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s9_d_3 : List (List Nat) := [[w18,w1,w2,w11]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_p_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 1000000 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_p_4 : List (List Nat) := [[8]]
set_option maxRecDepth 1000000 in
def s9_d_4 : List (List Nat) := [[w19,w20,w2,w3,w9],[w18,w1,w2,w3,w9],[w1,w2,w21,w3,w9],[w19,w1,w2,w11,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_p_4 2 [0]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 1000000 in
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_p_5 : List (List Nat) := [[0,8,9,10,11]]
set_option maxRecDepth 1000000 in
def s9_d_5 : List (List Nat) := [[w0,w20,w10,w2,w3,w9],[w19,w1,w10,w2,w3,w9],[w19,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_p_5 10 [17199923216]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 1000000 in
theorem s9_n_5 : 3 = s9_d_5.length := by decide +kernel
def s9_p_6 : List (List Nat) := [[0,3,4,6,2,5,7,8,9,10]]
set_option maxRecDepth 1000000 in
def s9_d_6 : List (List Nat) := [[w0,w20,w2,w3,w9],[w22,w0,w2,w3,w9],[w0,w1,w10,w2,w3,w9],[w23,w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 3) (nx := s9_x_5) (decHints s9_p_6 92 [1157707747727302913,32898488187805712,409265981954720018,686482639772783966,2162348233694072323,172335253785403442,26004816390]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 1000000 in
theorem s9_n_6 : 4 = s9_d_6.length := by decide +kernel
def s9_p_7 : List (List Nat) := [[0,2,1,3,8,9,10,11]]
set_option maxRecDepth 1000000 in
def s9_d_7 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 4) (nx := s9_x_6) (decHints s9_p_7 37 [2162292974948458976,7052969073290784835,4563474176]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 1000000 in
theorem s9_n_7 : 1 = s9_d_7.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 628824693074954426
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,7,11],[0,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,128,2048]
def s10_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_p_4 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_p_4 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 1000000 in
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 783894547462681584
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,20,21),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (572653568,3,[2,3],false) := mkSlice (w := 17) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (2290614272,3,[2,3],false) := mkSlice (w := 19) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (2281736192,3,[2,4],false) := mkSlice (w := 11) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (1431655765,5,[2,1,3,4],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (251662080,3,[1,4,0],true) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(2863311530,6,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false),(572653568,3,[2,3],false),(2290614272,3,[2,3],false),(2281736192,3,[2,4],false),(1431655765,5,[2,1,3,4],false),(251662080,3,[1,4,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(1,[(2,2,3),(3,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,7,8,9,12,13,14,15,21,22,23,25,27],[0,1,2,3,10,11,16,17,18,19,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,64,128,256,512,4096,8192,16384,32768,2097152,4194304,8388608,33554432,134217728]
def s11_QM : List Nat := [1,2,4,8,1024,2048,65536,131072,262144,524288,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 12 12 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s11_d_3 : List (List Nat) := [[w24,w25,w16,w26],[w24,w2,w27,w3],[w1,w27,w3,w28],[w1,w2,w27,w29],[w30,w2,w27,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_p_3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 1000000 in
theorem s11_n_3 : 5 = s11_d_3.length := by decide +kernel
def s11_p_4 : List (List Nat) := [[12,13,14,16,2,15,3]]
set_option maxRecDepth 1000000 in
def s11_d_4 : List (List Nat) := [[w0,w1,w31,w3,w28],[w0,w1,w32,w2,w33],[w0,w2,w34,w3,w9],[w35,w36,w2,w3,w9],[w36,w2,w34,w3,w9],[w36,w37,w2,w3,w9],[w38,w36,w2,w3,w39],[w40,w2,w41,w3,w9],[w40,w42,w2,w3,w9],[w43,w36,w1,w2,w9],[w42,w2,w44,w3,w9],[w24,w16,w26,w2,w11],[w16,w26,w1,w11,w28],[w25,w16,w26,w1,w11],[w24,w26,w45,w2,w3],[w24,w25,w26,w2,w3],[w1,w2,w27,w11,w3],[w26,w1,w45,w3,w28],[w46,w1,w2,w11,w3],[w47,w1,w2,w27,w3],[w8,w1,w2,w48,w3],[w2,w27,w41,w3,w9],[w42,w2,w27,w3,w9],[w1,w2,w27,w3,w49],[w8,w1,w2,w27,w3],[w50,w1,w2,w27,w3],[w1,w2,w27,w3,w51],[w23,w1,w2,w27,w3],[w52,w1,w2,w27,w3],[w53,w1,w2,w3,w9],[w14,w1,w2,w29,w9],[w14,w30,w2,w3,w9],[w24,w14,w2,w3,w9],[w14,w1,w3,w28,w9],[w54,w1,w2,w3,w9],[w0,w55,w2,w3,w9],[w15,w30,w2,w3,w9],[w15,w1,w32,w2,w9],[w56,w0,w2,w3,w9],[w0,w30,w2,w3,w39],[w0,w1,w32,w2,w39],[w57,w58,w2,w3,w39],[w59,w1,w2,w3,w39],[w0,w60,w2,w3,w39],[w25,w16,w0,w61,w9],[w24,w25,w16,w0,w9],[w0,w62,w2,w3,w9],[w63,w64,w2,w3,w9],[w65,w30,w2,w3,w9],[w63,w30,w2,w3,w9],[w0,w1,w66,w2,w9],[w65,w1,w32,w2,w9],[w1,w32,w2,w27,w3],[w67,w2,w3,w61,w9],[w68,w0,w2,w3,w9],[w59,w2,w3,w61,w9],[w0,w69,w2,w3,w9],[w24,w67,w2,w3,w9],[w24,w59,w2,w3,w9],[w67,w1,w3,w28,w9],[w70,w0,w1,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 5) (nx := s11_x_3) (decHints s11_p_4 21 [149554824839696388,155958]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 1000000 in
theorem s11_n_4 : 61 = s11_d_4.length := by decide +kernel
def s11_p_5 : List (List Nat) := [[2,4,5,0,3,6,1,19,20,28,52,13,21,23,24,25],[26,27,29,32,36,39,51,56,57,12,18,22,31,33,34,35],[37,38,40,43,44,45,48,49,54,11,58,59,60,61,62,63],[65,66,67,68,69,70,71,72,14,15,16,17,10,30,7,41],[42,46,47,50,53,55,64]]
set_option maxRecDepth 1000000 in
def s11_d_5 : List (List Nat) := [[w71,w0,w1,w2,w3,w9],[w72,w0,w1,w2,w11,w9],[w73,w0,w1,w2,w3,w9],[w74,w0,w1,w2,w11,w3],[w0,w1,w2,w3,w75,w9],[w76,w0,w1,w3,w28,w9],[w16,w0,w1,w2,w77,w9],[w0,w1,w2,w78,w3,w9],[w79,w0,w1,w2,w3,w9],[w23,w0,w1,w2,w31,w3],[w80,w0,w1,w2,w3,w9],[w0,w1,w2,w31,w11,w3],[w0,w1,w2,w3,w81,w9],[w82,w0,w1,w3,w28,w9],[w25,w82,w0,w1,w3,w9],[w83,w0,w1,w32,w2,w9],[w84,w0,w1,w2,w3,w9],[w85,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w86,w9],[w23,w0,w1,w2,w3,w33],[w0,w1,w2,w3,w33,w86],[w84,w0,w1,w2,w3,w33],[w87,w0,w1,w2,w3,w9],[w88,w0,w1,w32,w2,w9],[w38,w0,w4,w2,w3,w9],[w16,w38,w0,w2,w3,w9],[w36,w89,w4,w2,w3,w9],[w16,w36,w89,w2,w3,w9],[w38,w36,w4,w2,w3,w9],[w38,w36,w2,w3,w17,w9],[w13,w38,w36,w2,w3,w9],[w16,w38,w36,w2,w3,w9],[w1,w4,w2,w90,w3,w9],[w40,w1,w4,w2,w3,w9],[w36,w4,w2,w41,w3,w9],[w42,w36,w4,w2,w3,w9],[w16,w36,w1,w4,w2,w9],[w36,w1,w4,w2,w17,w9],[w36,w1,w2,w3,w39],[w13,w16,w36,w1,w2,w9],[w1,w4,w2,w44,w3,w9],[w1,w2,w44,w3,w9],[w42,w26,w4,w2,w3,w9],[w16,w26,w1,w4,w2,w9],[w16,w26,w1,w2,w11],[w24,w26,w2,w11,w3],[w26,w1,w45,w2,w11,w3],[w26,w1,w2,w11,w3,w28],[w25,w26,w1,w2,w11,w3],[w91,w26,w1,w2,w11,w3],[w92,w0,w2,w3,w9],[w0,w2,w93,w3,w9],[w16,w0,w1,w2,w94,w9],[w14,w6,w1,w2,w3,w9],[w14,w47,w1,w2,w3,w9],[w8,w1,w2,w95,w3,w9],[w1,w4,w2,w48,w3,w9],[w14,w42,w0,w2,w3,w9],[w1,w4,w2,w27,w3,w9],[w14,w2,w41,w3,w9],[w14,w42,w1,w2,w3,w9],[w14,w42,w2,w3,w9],[w14,w1,w2,w3,w9,w49],[w14,w8,w1,w2,w3,w9],[w1,w2,w27,w3,w9],[w50,w14,w1,w2,w3,w9],[w14,w1,w2,w3,w9,w51],[w14,w23,w1,w2,w3,w9],[w14,w1,w2,w11,w3,w9],[w52,w14,w1,w2,w3,w9],[w8,w0,w2,w41,w3,w9],[w42,w8,w0,w2,w3,w9],[w16,w8,w0,w1,w2,w9],[w40,w8,w1,w2,w3,w9],[w96,w8,w1,w2,w3,w9],[w8,w0,w1,w2,w17,w9],[w8,w0,w1,w2,w11,w3],[w43,w0,w1,w2,w9],[w0,w30,w4,w2,w3,w9],[w24,w0,w4,w2,w3,w9],[w0,w1,w4,w3,w28,w9],[w15,w1,w2,w3,w9,w51],[w23,w15,w1,w2,w3,w9],[w0,w30,w2,w3,w17,w9],[w0,w1,w32,w2,w17,w9],[w23,w0,w1,w2,w3,w39],[w24,w0,w2,w11,w17,w9],[w58,w1,w2,w3,w39,w9],[w58,w1,w2,w3,w39],[w0,w1,w2,w3,w39,w28],[w91,w0,w1,w2,w3,w39],[w97,w0,w2,w3,w12,w9],[w16,w0,w1,w2,w12,w9],[w13,w0,w30,w2,w3,w9],[w16,w0,w60,w2,w3,w9],[w16,w0,w1,w3,w28,w9],[w16,w0,w1,w32,w2,w9],[w91,w0,w98,w2,w3,w9],[w91,w0,w60,w2,w3,w9],[w91,w0,w1,w3,w28,w9],[w91,w0,w1,w32,w2,w9],[w16,w0,w30,w2,w3,w9],[w24,w16,w0,w2,w3,w9],[w16,w0,w2,w11,w61,w9],[w24,w16,w0,w2,w11,w9],[w16,w0,w1,w11,w28,w9],[w25,w16,w0,w1,w11,w9],[w25,w16,w0,w1,w9],[w23,w0,w64,w10,w2,w3],[w23,w0,w30,w10,w2,w3],[w0,w10,w2,w11,w3,w61],[w24,w0,w10,w2,w11,w3],[w0,w1,w10,w11,w3,w28],[w91,w0,w64,w2,w3,w9],[w0,w64,w32,w2,w3,w9],[w91,w0,w30,w2,w3,w9],[w0,w30,w2,w3,w99,w9],[w100,w0,w30,w2,w3,w9],[w0,w30,w32,w2,w3,w9],[w91,w0,w1,w2,w99,w9],[w23,w65,w1,w2,w3,w9],[w100,w0,w1,w32,w2,w9],[w63,w23,w1,w2,w3,w9],[w1,w32,w2,w101,w3,w9],[w63,w1,w32,w2,w3,w9],[w0,w45,w2,w3,w61,w9],[w0,w2,w3,w61,w28,w9],[w25,w0,w2,w3,w61,w9],[w91,w0,w2,w3,w61,w9],[w24,w0,w45,w2,w3,w9],[w24,w0,w2,w3,w28,w9],[w24,w25,w0,w2,w3,w9],[w24,w91,w0,w2,w3,w9],[w67,w1,w2,w11,w3,w9],[w0,w1,w45,w3,w28,w9],[w59,w1,w2,w11,w3,w9],[w59,w1,w2,w3,w28,w9],[w102,w1,w2,w3,w28,w9],[w25,w91,w0,w1,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 61) (nx := s11_x_4) (decHints s11_p_5 364 [3676100674318328580,16947585284629999682,793761715492892739,819727747197706273,1139462177151782355,8079529178317254688,3683857750674376520,14128110963270619569,4263526078443754240,3104868777284657227,1083028914915510528,17313163760689723314,2307121956458324016,3204791359793973424,14533996864263508936,2598432477239756225,11007267059885953265,596581978558089665,79680599162038707,1237022874255950988,13887835644405531068,10444149907000111532,3697759489677712401,6034175548137157440,1225239598441679691,3245898795590930684,15760977248151261501,564873895580213968,780734415797865217,6618556257225370369,1359025886171331517,205]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 1000000 in
theorem s11_n_5 : 139 = s11_d_5.length := by decide +kernel
def s11_p_6 : List (List Nat) := [[2,4,3,6,1,0,5,10,7,8,9,48,55,111,112,12],[18,19,21,28,45,49,51,56,64,84,88,97,107,108,120,121],[13,15,17,23,25,26,27,31,35,36,37,38,39,40,41,42],[43,46,47,50,54,57,58,59,60,61,62,63,65,66,67,69],[71,72,73,75,79,80,82,83,87,89,90,91,92,94,95,96],[98,101,104,105,113,114,115,116,117,118,119,122,123,124,125,126],[127,128,129,130,131,133,137,138,139,140,141,142,143,144,146,150],[14,16,20,22,24,29,30,32,33,34,44,52,53,68,70,74],[76,77,78,81,85,86,93,99,100,102,103,11,106,109,110,132],[134,135,136,145,147,148,149]]
set_option maxRecDepth 1000000 in
def s11_d_6 : List (List Nat) := [[w0,w103,w2,w3,w9],[w104,w0,w2,w3,w9],[w72,w0,w1,w2,w3,w9],[w74,w0,w1,w2,w3,w9],[w23,w76,w0,w1,w2,w3,w9],[w76,w0,w1,w2,w11,w3,w9],[w0,w1,w2,w77,w3,w9],[w0,w1,w2,w31,w3,w9],[w82,w0,w1,w4,w2,w3,w9],[w82,w16,w0,w1,w2,w3,w9],[w82,w0,w1,w10,w2,w3,w9],[w82,w23,w0,w1,w2,w3,w9],[w82,w0,w1,w2,w11,w3,w9],[w83,w0,w1,w10,w2,w3,w9],[w23,w83,w0,w1,w2,w3,w9],[w0,w105,w2,w3,w9],[w0,w106,w2,w3,w9],[w0,w1,w2,w107,w3,w9],[w0,w1,w108,w2,w3,w9],[w0,w1,w2,w3,w33,w9],[w0,w1,w2,w3,w33],[w88,w23,w0,w1,w2,w3,w9],[w0,w89,w2,w3,w9],[w38,w0,w2,w3,w9],[w36,w0,w1,w4,w2,w3,w9],[w16,w36,w0,w1,w2,w3,w9],[w36,w89,w2,w3,w9],[w38,w36,w2,w3,w9],[w36,w1,w4,w2,w3,w9],[w36,w1,w2,w3,w17,w9],[w13,w36,w1,w2,w3,w9],[w16,w36,w1,w2,w3,w9],[w26,w1,w4,w2,w3,w9],[w16,w26,w1,w2,w3,w9],[w26,w1,w2,w11,w3],[w109,w1,w2,w3,w9],[w110,w0,w1,w2,w3,w9],[w0,w20,w2,w111,w3,w9],[w112,w0,w20,w2,w3,w9],[w0,w1,w2,w94,w3,w9],[w6,w22,w0,w2,w3,w9],[w6,w0,w2,w3,w113,w9],[w6,w0,w1,w4,w2,w3,w9],[w6,w16,w0,w1,w2,w3,w9],[w0,w1,w114,w2,w3,w9],[w115,w0,w1,w2,w3,w9],[w116,w1,w2,w3,w9],[w0,w1,w2,w117,w3,w9],[w0,w1,w118,w2,w3,w9],[w0,w1,w2,w3,w119],[w0,w1,w2,w120,w3,w9],[w0,w121,w1,w2,w3,w9],[w0,w47,w1,w4,w2,w3,w9],[w16,w0,w47,w1,w2,w3,w9],[w1,w4,w2,w95,w3,w9],[w14,w0,w1,w4,w2,w3,w9],[w14,w1,w4,w2,w3,w9],[w14,w1,w2,w3,w9],[w0,w4,w2,w41,w3,w9],[w0,w2,w41,w3,w9],[w42,w0,w1,w4,w2,w3,w9],[w42,w0,w4,w2,w3,w9],[w42,w0,w2,w3,w9],[w16,w0,w1,w4,w2,w9],[w16,w0,w1,w2,w3,w9],[w0,w1,w45,w2,w3,w9],[w8,w0,w1,w4,w2,w3,w9],[w8,w0,w1,w2,w3,w9],[w0,w1,w4,w2,w17,w9],[w23,w0,w1,w4,w2,w3,w9],[w0,w1,w4,w2,w11,w3,w9],[w15,w1,w2,w3,w9],[w0,w122,w2,w3,w9],[w123,w0,w2,w3,w9],[w23,w0,w1,w2,w3,w17,w9],[w0,w1,w2,w11,w17,w9],[w0,w1,w2,w3,w39,w9],[w0,w1,w2,w3,w39],[w0,w1,w4,w2,w3,w9],[w0,w1,w2,w3,w12,w9],[w13,w16,w0,w1,w2,w9],[w13,w23,w0,w1,w2,w3,w9],[w124,w16,w0,w1,w2,w3,w9],[w125,w16,w0,w1,w2,w3,w9],[w91,w16,w0,w1,w2,w3,w9],[w91,w0,w1,w2,w3,w9],[w0,w1,w2,w126,w3,w9],[w16,w23,w0,w1,w2,w3,w9],[w16,w0,w1,w2,w11,w3,w9],[w16,w0,w1,w2,w11,w9],[w5,w16,w0,w1,w2,w9],[w19,w0,w1,w10,w2,w3,w9],[w7,w0,w1,w2,w3,w9],[w23,w0,w1,w10,w2,w3],[w0,w1,w10,w2,w11,w3],[w127,w23,w0,w1,w2,w3,w9],[w23,w128,w0,w1,w2,w3,w9],[w23,w0,w64,w2,w3,w9],[w0,w64,w2,w3,w9],[w23,w0,w30,w2,w3,w9],[w0,w30,w2,w3,w9],[w91,w23,w0,w1,w2,w3,w9],[w23,w0,w1,w2,w3,w99,w9],[w100,w23,w0,w1,w2,w3,w9],[w23,w0,w1,w32,w2,w3,w9],[w0,w1,w32,w2,w3,w9],[w129,w0,w1,w2,w11,w3,w9],[w130,w0,w1,w2,w11,w3,w9],[w0,w2,w11,w3,w61,w9],[w0,w2,w3,w61,w9],[w24,w0,w2,w11,w3,w9],[w24,w0,w2,w3,w9],[w0,w1,w45,w2,w11,w3,w9],[w0,w1,w2,w11,w3,w28,w9],[w0,w1,w2,w3,w28,w9],[w25,w0,w1,w2,w11,w3,w9],[w25,w0,w1,w2,w3,w9],[w91,w0,w1,w2,w11,w3,w9],[w0,w1,w2,w131,w3,w9],[w0,w1,w132,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 139) (nx := s11_x_5) (decHints s11_p_6 2092 [2314870026018095618,2306654449032028192,936187972133331425,5774179137193259283,1375305652396713233,6072310272936141148,6980691574308933963,144680706426798848,1542135822184506358,6224279324390030338,6563175199049605601,6197058671504288534,6076585177098768464,1192335165101619120,6198736157183902309,7583886015311664208,1633852297607431275,3152803848579864086,144679376626130976,1297052223332814338,1211433252865180190,144507804157599774,1247931696760040978,1297601159129601382,1585577402840470798,80508441756456448,6110259037968003934,437131935929598292,2314867871002398737,4341243408784826400,183273466038918463,29239158369512644,17012063926462250497,6198649548171181073,18164800043626799446,1211503348306824705,6723097082501923281,11196216887418607072,1234123747273740550,4400211564259739403,2314867873685767702,15641442278770322209,9296028177553178952,7042255517089284321,8378807129714329088,1546735444233903389,1299321568393228367,1748664508578045186,1225577581216078606,13195003436309180699,76579889677730076,3084985544581648401,16279912103725367840,221011526093262002,4903859316875875694,15132708284546495200,2522279811591888927,361798704046285792,1302068138959962414,1140006659295337234,2310384954866794754,1220497352402272271,5931806799123579138,3522430695783945778,2383042061358260754,4909205146659062357,135403748894773986,4616788720862168430,16146213981459075076,76635965322551312,135457639927710462,3462743793811513950,1225578409289179650,2450488515455239200,2382652985102631456,9570295270739714,1396451312891204098,7282970618766618627,1384005541583450337,16361039850382512371,6995833031004210416,17380885466241361425,1238882359306281232,9579614873956339507,1015230011135889937,2525986192813535251,1180208007932347646,15019772217513751070,1241884090159929815,5842822592960724483,2212130753163768593,8305888068316037461,9611637309681230129,12914122723818615304,13551244383234356249,456452311142953790,17907218409964441634,1923339513878539216,1427909229321380145,11596771862015577886,18425483110228365345,13038768636493173521,135403748890583539,2240507958399066718,13979210575556910867,2387493976121348416,4905578991988454161,16252806408693007601,14092735838480892418,3450272917603041600,1519171157020254000,3535891964866168163,16259425201276077105,2237745921809060353,1095466804797781047,3485535084019127070,2139533172589207320,7302080110370615616,13342758552689845744,2339433459672888195,3707364371548345376,4932217374485255239,1306346380611097411,14659523775300690993,16281587919779658527,1308035189335867167,153233807478191169,3977653962314826004,2307042800900000828,3522153842209653490,167831529919295763,2306408185304844208,1018873647146922720,2314885530818453564,1297122592063095296,2315378111524373022,5513240676750667520,3602614796870271712,3402753286440351775,3414556671952769779,3391429331987232793,3403340534674763543,8500076314178744378,1459483078351961174,9814236674820159291,1180300452609197314,14049875216365126146,16149960705064500527,2314865743367250450,2166809772473458720,153124586590831330,18388106697729171488,3441301104383573763,2239131245508365825,197461254051328272,6859897006697151279,17488391064358210825,17770214849405661137,2315018826189002405,1446943640591122719,15943096248022668831,6214438912519306543,1460029620089921637,11813489257692803396,17488110547203490562,3594189299820613955,7139635973938299927,16437595494077825413,78869129108664624]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 1000000 in
theorem s11_n_6 : 120 = s11_d_6.length := by decide +kernel
def s11_p_7 : List (List Nat) := [[2,4,3,0,1,5,6,7,10,75,105,77,97,16,17,20],[21,22,23,24,25,26,33,36,37,40,41,42,43,44,45,46],[49,50,52,53,54,55,64,65,76,80,81,82,86,87,90,92],[93,99,100,101,102,106,12,13,14,15,18,19,27,28,29,30],[31,32,34,35,38,39,47,48,51,56,57,58,59,60,61,62],[63,66,67,68,69,70,71,72,73,74,78,79,83,84,85,8],[88,89,91,9,94,95,96,98,103,104,107,108,109,110,111,112],[113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],[129,130,131]]
set_option maxRecDepth 1000000 in
def s11_d_7 : List (List Nat) := [[w133,w0,w1,w2,w3,w9],[w134,w0,w1,w2,w3,w9],[w76,w0,w1,w2,w3,w9],[w82,w0,w1,w2,w3,w9],[w83,w0,w1,w2,w3,w9],[w88,w0,w1,w2,w3,w9],[w36,w0,w1,w2,w3,w9],[w36,w1,w2,w3,w9],[w26,w1,w2,w3,w9],[w0,w20,w1,w2,w3,w9],[w0,w1,w2,w111,w3,w9],[w6,w0,w1,w2,w3,w9],[w22,w0,w1,w2,w3,w9],[w0,w135,w1,w2,w3,w9],[w0,w1,w2,w3,w113,w9],[w136,w0,w1,w2,w3,w9],[w112,w0,w1,w2,w3,w9],[w0,w47,w1,w2,w3,w9],[w137,w0,w1,w2,w3,w9],[w0,w1,w4,w2,w3,w9],[w0,w1,w2,w3,w17,w9],[w13,w0,w1,w2,w3,w9],[w16,w0,w1,w2,w3,w9],[w0,w1,w10,w2,w3,w9],[w23,w0,w1,w2,w3,w9],[w0,w1,w2,w11,w3,w9],[w5,w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 120) (nx := s11_x_6) (decHints s11_p_7 1406 [1009384668472140547,2175243035481345538,16149373764167044656,2368929550980493365,16357918547539665120,1864523438013625174,3157676449586339870,15356735216543401218,16381249828086351197,144680345161360208,266468869413412354,5828502472133661456,1104512229741764117,3833503242175979056,1491219380218896414,1373607471373268401,1247744834792202243,3539320319196336355,144646599599317843,12684865405894918658,1221058241005420570,16226734307126808610,1442349253499502832,16362480549917315313,2162292978738127699,235049205171773921,1010222552704290606,3467261544210173445,3823051468820066318,2181396014861006094,40796304751399371,2309836780390603279,13893533046707068960,2314885531552669249,16450574407414497764,219285559712091649,868928650798564862,488324295861470222,2315413329690039870,144150522807648800,153173102400897550,152577992187453473,2595201355729736224,166073547914084366,289371725308494094,1857418788245080830,207781516105616065,4629737872844448270,144150510425989154,2315140204695912974,153124715473412098,1193418926800822304,5621622693074833632,2317629903113031681,144961962388758560,2306124659212550670,3318908700680388654,9585550963969838,3473152732175794658,17356892703018840288,17356943625191292961,1432169833103876145,2260282558814478366,4629737860547677732,144680346179469346,2306441309971341344,9536205546852354,220116790487810274,1009384668472468638,4782262054415371778,3521918592354074686,1009384668252078128,4488365070207815170,4747126335751455232,7058008551152566574,12782087790522626547,1180718747355917844,2292878401240801778,16244972237088711198,18383489474898020705,16124705902700708098,1373055900933035792,81384686934424339,15870155959250907425,4472868144723275617,3666286412558431535,4400299552716939569,1210027333692507105,16239250384073065470,1198790256704721649,13488067123688268306,6563466613342110817,12400164698086814433,1499946710680257249,16185119130818893446,481994036793771361,2449995581729300635,1588474224532529184,11809597540484183574,4553192408642112212,17303432240934551632,4547320542847561779,334554966751919894,16432421914006268702,2160635190081356291,12698776589255863645,85668719872327432,2306408178659877889,3404690463469323250,794024615304241666,13064736855820661071,16477906703383072977,4838057556894741,5696515107464413666,1157442773197069895,16438703926856924736,813719749471761]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 1000000 in
theorem s11_n_7 : 27 = s11_d_7.length := by decide +kernel
def s11_p_8 : List (List Nat) := [[0,1,12,13,14,15,16,17,18,19,20,21,22,23,24,25],[26,27,28,29,30,31,32,33,34,35,36,37,38]]
set_option maxRecDepth 1000000 in
def s11_d_8 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 27) (nx := s11_x_7) (decHints s11_p_8 42 [1195713423502213890,7735859502437305248,15837958860293901179,30859557802475]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_x_8 := toC16 s11_d_8
set_option maxRecDepth 1000000 in
theorem s11_n_8 : 1 = s11_d_8.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 166072770328658510
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (255,3,[1,0,2],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,64,512]
def s12_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s12_d_3 : List (List Nat) := [[w82,w0,w1,w3],[w136,w0,w1,w2]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_p_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 1000000 in
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_p_4 : List (List Nat) := [[0,2,1,3]]
set_option maxRecDepth 1000000 in
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_p_4 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 1000000 in
theorem s12_n_4 : 1 = s12_d_4.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9838914906488494330
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4026593280,3,[4,0,1],true) := mkSlice (w := 12) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(13107,3,[2,0,3],false),(858993459,5,[0,2,3,4],false),(4026593280,3,[4,0,1],true),(3342387,3,[0,2,4],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,2)]),(1,[(2,1,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,11,12,14,15,17,19,23,27,31],[0,2,8,9,10,13,16,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,2048,4096,16384,32768,131072,524288,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,4,256,512,1024,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w138]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_p_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 1000000 in
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
def s13_p_4 : List (List Nat) := [[4,3,6]]
set_option maxRecDepth 1000000 in
def s13_d_4 : List (List Nat) := [[w139,w134,w0,w2,w9],[w140,w134,w0,w2,w9],[w134,w83,w0,w2,w9],[w88,w134,w0,w2,w9],[w134,w0,w10,w2,w3],[w141,w134,w0,w2,w3],[w141,w76,w0,w1,w3],[w0,w142,w2,w3,w9],[w143,w0,w1,w10,w3],[w83,w0,w1,w10,w2],[w141,w83,w0,w1,w2],[w144,w0,w2,w3,w9],[w0,w1,w145,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_p_4 3 [528]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 1000000 in
theorem s13_n_4 : 13 = s13_d_4.length := by decide +kernel
def s13_p_5 : List (List Nat) := [[2,0,3,5,8,9,10,11,12,14,15,16,4,6,7,13],[17,18]]
set_option maxRecDepth 1000000 in
def s13_d_5 : List (List Nat) := [[w134,w0,w2,w3,w9],[w76,w0,w1,w2,w3,w9],[w143,w0,w1,w2,w3,w9],[w83,w0,w1,w2,w9],[w88,w0,w1,w2,w9],[w0,w1,w2,w3,w9,w146],[w147,w0,w1,w2,w3,w9],[w0,w1,w10,w2,w3],[w141,w0,w1,w2,w3,w9],[w141,w0,w1,w2,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 13) (nx := s13_x_4) (decHints s13_p_5 58 [2311675327106722577,12689771609419816969,10403714262579085393,49688248494121226,12336]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 1000000 in
theorem s13_n_5 : 10 = s13_d_5.length := by decide +kernel
def s13_p_6 : List (List Nat) := [[0,2,1,3,6,7,8,9,10,11,12,13,14,15]]
set_option maxRecDepth 1000000 in
def s13_d_6 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 10) (nx := s13_x_5) (decHints s13_p_6 43 [4040137201529654816,16150473550705199760,3530869503102557713,0]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 1000000 in
theorem s13_n_6 : 1 = s13_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 36186619895648138
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (11141290,3,[4,2,1],true) := mkSlice (w := 1) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (65535,4,[0,1,3,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(3435973836,5,[0,2,3,4],false),(11141290,3,[4,2,1],true),(65535,4,[0,1,3,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,8,9,10,11,15,23],[0,2,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,256,512,1024,2048,32768,8388608]
def s14_QM : List Nat := [1,4,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 3 3 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s14_d_3 : List (List Nat) := [[w133,w2,w148,w9],[w133,w2,w149,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_p_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 1000000 in
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_p_4 : List (List Nat) := [[0,3,4]]
set_option maxRecDepth 1000000 in
def s14_d_4 : List (List Nat) := [[w150,w0,w2,w3,w9],[w151,w0,w2,w3,w9],[w82,w133,w2,w3,w9],[w147,w133,w2,w3,w9],[w0,w152,w2,w3,w9],[w0,w1,w2,w148,w9],[w0,w1,w2,w149,w9],[w109,w0,w2,w3,w9],[w0,w20,w3,w9,w51],[w141,w0,w20,w3,w9],[w0,w122,w2,w3,w9],[w0,w1,w2,w3,w153],[w0,w154,w2,w3,w9],[w0,w1,w2,w155,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_p_4 6 [2171136]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 1000000 in
theorem s14_n_4 : 14 = s14_d_4.length := by decide +kernel
def s14_p_5 : List (List Nat) := [[0,1,3,5,6,11,12,4,7,8,9,10,13,14,2,15],[16]]
set_option maxRecDepth 1000000 in
def s14_d_5 : List (List Nat) := [[w133,w0,w2,w3,w9],[w76,w0,w1,w2,w3,w9],[w82,w0,w1,w2,w3,w9],[w147,w0,w1,w2,w3,w9],[w0,w20,w2,w3,w9],[w0,w1,w2,w3,w17,w9],[w13,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w51],[w141,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w156]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 14) (nx := s14_x_4) (decHints s14_p_5 35 [1837471125646438912,3098958473332933027,418138862907]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 1000000 in
theorem s14_n_5 : 10 = s14_d_5.length := by decide +kernel
def s14_p_6 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12]]
set_option maxRecDepth 1000000 in
def s14_d_6 : List (List Nat) := [[w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 10) (nx := s14_x_5) (decHints s14_p_6 29 [99399017905119280,1950634379445378567,33]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 1000000 in
theorem s14_n_6 : 1 = s14_d_6.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 8678570838317890098
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17),(5,20,52)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,8,[5,4,1,2,0],false) := mkSlice (w := 8) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18446462603027742720,8,[3,5,2,1,0],false) := mkSlice (w := 16) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18446744069414584320,9,[3,4,2,0,1],false) := mkSlice (w := 32) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (5787213827046133840,5,[1,4,3,5],true) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (14757395255531667456,6,[3,4,2,0],false) := mkSlice (w := 34) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (17361641481138401520,7,[1,0,4,3,5],true) := mkSlice (w := 4) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (71777214294589695,7,[2,5,4,0,1],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (14757170082422194176,6,[3,5,2,0],false) := mkSlice (w := 18) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (4278255360,6,[1,4,0,2],false) := mkSlice (w := 8) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (12249790986447749120,3,[1,2],false) := mkSlice (w := 57) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (52224,3,[0,2],false) := mkSlice (w := 10) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (18374686483949813760,6,[5,1,2,0],false) := mkSlice (w := 24) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (71777214277877760,5,[2,4,0,1],false) := mkSlice (w := 32) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (224300372066304,3,[0,2],false) := mkSlice (w := 42) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (22518341739479120,3,[1,4,5],true) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (14355442858917939,4,[2,5,0,4],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (3674993371882992384,4,[2,5,0,4],false) := mkSlice (w := 8) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (168430090,3,[4,1,3],true) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SliceProp true s15_R s15_T (3422552064,3,[0,2],false) := mkSlice (w := 26) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_19 : SliceProp true s15_R s15_T (1347440720,3,[4,1,3],true) := mkSlice (w := 4) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_20 : SliceProp true s15_R s15_T (14699749183737298944,3,[0,2],false) := mkSlice (w := 58) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_21 : SliceProp true s15_R s15_T (723401728212336640,3,[4,1,3],true) := mkSlice (w := 33) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_22 : SliceProp true s15_R s15_T (4026593280,3,[0,4,1],true) := mkSlice (w := 12) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_23 : SliceProp true s15_R s15_T (17293822573129236480,3,[5,1,0],false) := mkSlice (w := 28) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,8,[5,4,1,2,0],false),(18446462603027742720,8,[3,5,2,1,0],false),(18446744069414584320,9,[3,4,2,0,1],false),(5787213827046133840,5,[1,4,3,5],true),(14757395255531667456,6,[3,4,2,0],false),(17361641481138401520,7,[1,0,4,3,5],true),(71777214294589695,7,[2,5,4,0,1],false),(14757170082422194176,6,[3,5,2,0],false),(4278255360,6,[1,4,0,2],false),(12249790986447749120,3,[1,2],false),(52224,3,[0,2],false),(18374686483949813760,6,[5,1,2,0],false),(71777214277877760,5,[2,4,0,1],false),(224300372066304,3,[0,2],false),(22518341739479120,3,[1,4,5],true),(14355442858917939,4,[2,5,0,4],false),(3674993371882992384,4,[2,5,0,4],false),(168430090,3,[4,1,3],true),(3422552064,3,[0,2],false),(1347440720,3,[4,1,3],true),(14699749183737298944,3,[0,2],false),(723401728212336640,3,[4,1,3],true),(4026593280,3,[0,4,1],true),(17293822573129236480,3,[5,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_23
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,3,4)]),(5,[]),(6,[]),(0,[(0,2,4)]),(7,[]),(8,[]),(2,[(0,3,4)]),(9,[]),(10,[]),(2,[(2,2,3)]),(0,[(0,3,4)]),(1,[(0,2,4)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(0,[(3,3,4)]),(1,[(3,2,4)]),(2,[(3,2,3)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(0,[(0,2,3)]),(2,[(0,2,4)]),(0,[(2,2,3)]),(2,[(3,2,4)]),(2,[(0,0,4)]),(2,[(3,0,4)]),(2,[(0,1,4)]),(0,[(2,1,2)]),(11,[]),(12,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(13,[]),(2,[(0,1,2)]),(1,[(0,1,2)]),(2,[(0,0,1)]),(14,[]),(15,[]),(4,[(0,2,3)]),(16,[]),(17,[]),(4,[(2,2,3)]),(7,[(2,2,3)]),(18,[]),(2,[(0,3,4),(2,0,5)]),(2,[(0,3,4),(2,1,5)]),(7,[(1,2,3)]),(19,[]),(2,[(1,2,3),(0,3,4)]),(5,[(2,0,1)]),(4,[(3,2,3)]),(0,[(0,2,4),(3,3,4)]),(7,[(3,2,3)]),(2,[(3,2,3),(0,3,4)]),(2,[(0,2,4),(0,3,4)]),(5,[(0,0,3)]),(3,[(2,0,2)]),(5,[(2,0,3)]),(2,[(0,0,2),(0,3,4)]),(6,[(0,0,1)]),(5,[(0,2,4)]),(6,[(0,1,2)]),(20,[]),(7,[(0,2,3)]),(2,[(3,2,3),(3,3,4)]),(2,[(0,2,3),(2,4,5)]),(2,[(0,2,3),(1,0,5)]),(8,[(0,2,3)]),(2,[(0,2,3),(2,0,5)]),(1,[(0,2,4),(2,0,5)]),(21,[]),(2,[(0,2,3),(2,1,5)]),(6,[(2,0,4)]),(2,[(0,0,4),(0,2,3)]),(2,[(0,0,4),(2,2,3)]),(2,[(3,0,4),(0,2,3)]),(5,[(0,0,2)]),(2,[(0,1,4),(0,2,3)]),(5,[(3,0,2)]),(6,[(2,2,4)]),(0,[(2,1,2),(0,3,4)]),(6,[(0,0,2)]),(1,[(0,1,2),(0,2,4)]),(2,[(0,0,4),(1,2,3)]),(2,[(0,0,4),(3,2,3)]),(2,[(3,0,4),(3,2,3)]),(0,[(2,1,2),(3,3,4)]),(2,[(0,0,3),(0,2,4)]),(2,[(2,0,3),(3,2,4)]),(2,[(0,2,4),(2,0,5)]),(2,[(0,0,4),(1,1,5)]),(2,[(0,0,4),(2,1,5)]),(22,[]),(23,[]),(1,[(3,1,2)]),(5,[(1,0,4)]),(5,[(2,0,4)]),(5,[(2,2,4)]),(4,[(2,2,3),(3,2,3)]),(7,[(2,2,3),(3,2,3)]),(3,[(2,1,3)]),(0,[(2,1,2),(0,2,4)]),(6,[(1,3,4)]),(5,[(2,0,1),(0,0,3)]),(5,[(2,0,1),(2,0,3)]),(5,[(2,0,1),(2,2,4)]),(5,[(2,0,1),(0,3,5)]),(5,[(2,0,1),(3,3,5)]),(5,[(2,0,1),(0,2,4)]),(6,[(2,2,3)]),(2,[(0,0,4),(0,2,3),(2,1,6)]),(2,[(3,0,4),(0,2,3),(2,1,6)]),(2,[(0,0,4),(2,1,5),(0,2,3)]),(5,[(0,0,3),(0,2,4)]),(5,[(3,0,2),(0,2,4)]),(6,[(0,1,2),(2,2,4)]),(2,[(0,0,4),(2,1,5),(1,2,3)]),(2,[(0,0,4),(2,1,5),(3,2,3)]),(2,[(0,0,4),(2,1,5),(2,2,3)]),(0,[(2,1,2),(0,2,3)]),(5,[(0,0,3),(2,2,4)]),(5,[(0,0,2),(2,2,4)]),(6,[(1,2,4)]),(6,[(0,1,2),(1,2,4)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,4,5,9,11,12,13,14,27,30,33,36,37,41,43,44,45,46,52,53,54,59,60,61,62],[0,2,3,6,7,8,10,15,16,17,18,19,20,21,22,23,24,25,26,28,29,31,32,34,35,38,39,40,42,47,48,49,50,51,55,56,57,58,63])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,16,32,512,2048,4096,8192,16384,134217728,1073741824,8589934592,68719476736,137438953472,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,4503599627370496,9007199254740992,18014398509481984,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def s15_QM : List Nat := [1,4,8,64,128,256,1024,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,2147483648,4294967296,17179869184,34359738368,274877906944,549755813888,1099511627776,4398046511104,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,36028797018963968,72057594037927936,144115188075855872,288230376151711744,9223372036854775808]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 130 130 549755813887 25 39 549755813888 (ofL [549755813889,144115188076118016,68719476736,18014398509514752,8589934592,2251799813689344,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,144115188076118016,68719476736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_p_3 : List (List Nat) := []
set_option maxRecDepth 1000000 in
def s15_d_3 : List (List Nat) := [[w157,w158,w2,w159]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_p_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 1000000 in
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
def s15_p_4 : List (List Nat) := [[130]]
set_option maxRecDepth 1000000 in
def s15_d_4 : List (List Nat) := [[w160,w0,w2,w9,w161],[w162,w0,w163,w2,w159],[w137,w162,w0,w2,w164],[w162,w1,w165,w166,w9],[w137,w162,w0,w2,w167],[w168,w162,w0,w47,w2],[w157,w158,w2,w9,w161],[w137,w0,w158,w2,w159],[w137,w162,w169,w2,w159],[w137,w162,w157,w2,w159],[w137,w162,w0,w170,w2],[w137,w162,w171,w2,w161],[w137,w162,w0,w2,w172],[w137,w162,w0,w2,w173],[w174,w137,w162,w0,w2],[w162,w0,w165,w2,w175],[w176,w72,w0,w1,w2],[w0,w177,w1,w178,w3],[w0,w177,w179,w1,w2],[w0,w177,w135,w1,w178],[w76,w1,w180,w181,w9],[w182,w76,w1,w165,w3],[w183,w0,w184,w179,w2],[w183,w0,w184,w135,w178],[w185,w0,w186,w184,w2],[w185,w0,w187,w184,w178],[w0,w188,w179,w1,w2],[w0,w188,w135,w1,w178],[w189,w0,w188,w1,w2],[w0,w184,w2,w181,w9],[w0,w1,w2,w190,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_p_4 2 [224]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 1000000 in
theorem s15_n_4 : 31 = s15_d_4.length := by decide +kernel
def s15_p_5 : List (List Nat) := [[12,121,140,131,13,135,138,139,143,144,152,154,130,132,133,134],[129,136,137,141,142,145,146,148,150,151,156,157,10,160,68,147],[149,7,153,155,158,159,49]]
set_option maxRecDepth 1000000 in
def s15_d_5 : List (List Nat) := [[w136,w191,w151,w1,w9,w161],[w82,w151,w192,w3,w9,w161],[w162,w193,w1,w2,w9,w161],[w168,w194,w0,w1,w2,w9],[w195,w188,w135,w1,w2,w161],[w162,w0,w196,w2,w9,w161],[w197,w162,w0,w2,w9,w161],[w162,w0,w103,w2,w159,w9],[w198,w162,w0,w103,w2,w9],[w198,w199,w0,w1,w2,w200],[w199,w0,w1,w2,w9,w164],[w199,w0,w201,w2,w9,w161],[w198,w199,w74,w0,w1,w2],[w162,w0,w163,w2,w9,w161],[w72,w0,w163,w1,w2,w159],[w104,w0,w202,w2,w159,w9],[w198,w104,w0,w202,w2,w9],[w104,w162,w0,w2,w159,w9],[w198,w104,w162,w0,w2,w9],[w199,w0,w1,w2,w159,w203],[w199,w0,w1,w2,w9,w204],[w199,w169,w1,w2,w9,w161],[w199,w0,w163,w1,w2,w159],[w199,w0,w1,w170,w2,w9],[w168,w199,w0,w1,w2,w9],[w174,w199,w0,w1,w2,w9],[w205,w162,w1,w2,w9,w161],[w137,w162,w0,w2,w200,w161],[w206,w162,w0,w2,w9,w161],[w198,w162,w0,w1,w2,w200],[w162,w0,w1,w2,w9,w164],[w137,w74,w162,w0,w2,w161],[w198,w74,w162,w0,w1,w2],[w162,w0,w207,w2,w9,w161],[w162,w0,w208,w2,w9,w161],[w137,w162,w76,w0,w2,w159],[w74,w209,w0,w1,w2,w161],[w209,w0,w1,w2,w200,w161],[w162,w1,w2,w166,w9,w161],[w210,w162,w0,w1,w165,w9],[w162,w0,w1,w2,w159,w211],[w162,w0,w1,w2,w9,w212],[w213,w162,w0,w1,w2,w159],[w137,w162,w0,w2,w146,w161],[w144,w162,w0,w2,w9,w161],[w162,w0,w1,w2,w9,w167],[w137,w26,w162,w0,w2,w161],[w162,w0,w214,w2,w9,w161],[w162,w0,w47,w165,w2,w9],[w215,w162,w0,w47,w2,w9],[w162,w0,w47,w2,w159,w9],[w198,w162,w0,w47,w2,w9],[w162,w0,w1,w2,w159,w216],[w162,w0,w1,w2,w9,w217],[w162,w169,w1,w2,w9,w161],[w137,w162,w0,w1,w2,w159],[w137,w0,w158,w2,w9,w161],[w137,w162,w169,w2,w9,w161],[w137,w162,w157,w2,w9,w161],[w137,w162,w0,w10,w2,w161],[w141,w137,w162,w0,w2,w161],[w137,w162,w0,w165,w2,w9],[w215,w137,w162,w0,w2,w9],[w137,w162,w0,w2,w159,w9],[w137,w162,w0,w2,w159,w161],[w137,w162,w0,w2,w159],[w198,w137,w162,w0,w2,w9],[w218,w137,w162,w0,w2,w161],[w162,w0,w1,w170,w2,w9],[w162,w171,w1,w2,w9,w161],[w162,w0,w219,w2,w9,w161],[w162,w0,w1,w2,w9,w172],[w162,w0,w2,w220,w9,w161],[w162,w0,w165,w2,w220,w9],[w221,w162,w0,w165,w2,w9],[w168,w162,w0,w1,w2,w9],[w162,w0,w1,w2,w173,w9],[w174,w162,w0,w1,w2,w9],[w162,w0,w1,w222,w2,w9],[w162,w0,w223,w2,w9,w161],[w199,w0,w224,w2,w9,w161],[w168,w72,w0,w47,w1,w2],[w209,w169,w1,w2,w9,w161],[w209,w157,w1,w2,w9,w161],[w137,w209,w0,w1,w2,w159],[w209,w0,w1,w165,w2,w9],[w215,w209,w0,w1,w2,w9],[w209,w0,w1,w2,w159,w9],[w198,w209,w0,w1,w2,w9],[w225,w169,w1,w2,w9,w161],[w137,w72,w169,w1,w2,w159],[w137,w72,w157,w1,w2,w159],[w137,w72,w0,w1,w170,w2],[w137,w72,w0,w1,w2,w173],[w174,w137,w72,w0,w1,w2],[w72,w0,w1,w170,w2,w216],[w226,w0,w1,w165,w2,w9],[w72,w0,w1,w165,w2,w227],[w72,w0,w1,w165,w2,w175],[w228,w0,w1,w165,w2,w9],[w229,w72,w0,w1,w2,w9],[w72,w0,w1,w2,w230,w9],[w50,w168,w72,w0,w1,w2],[w168,w72,w0,w1,w2,w231],[w168,w72,w232,w0,w1,w2],[w198,w74,w233,w0,w1,w2],[w198,w0,w177,w1,w2,w3],[w234,w0,w177,w1,w2,w3],[w0,w177,w1,w2,w235,w161],[w198,w0,w177,w135,w1,w2],[w183,w76,w0,w1,w2,w236],[w234,w0,w177,w135,w1,w2],[w76,w0,w1,w2,w181,w9],[w233,w0,w237,w1,w2,w161],[w0,w238,w1,w2,w9,w161],[w137,w233,w0,w1,w2,w159],[w168,w233,w0,w1,w2,w9],[w233,w0,w1,w222,w2,w9],[w239,w1,w2,w3,w9,w161],[w208,w1,w165,w180,w3,w9],[w240,w1,w165,w180,w3,w9],[w76,w1,w165,w175,w180,w3],[w241,w0,w187,w1,w2,w159],[w137,w0,w187,w184,w2,w159],[w241,w0,w184,w135,w2,w159],[w242,w183,w0,w184,w2,w3],[w242,w0,w184,w135,w2,w9],[w183,w0,w184,w135,w2,w159],[w198,w183,w0,w184,w135,w2],[w242,w183,w0,w184,w135,w2],[w234,w183,w0,w184,w135,w2],[w0,w184,w243,w135,w2,w9],[w0,w184,w135,w179,w2,w9],[w244,w185,w0,w184,w2,w3],[w244,w0,w187,w184,w2,w9],[w185,w0,w187,w184,w2,w159],[w198,w185,w0,w187,w184,w2],[w244,w185,w0,w187,w184,w2],[w245,w185,w0,w187,w184,w2],[w0,w246,w187,w184,w2,w9],[w241,w0,w187,w184,w2,w159],[w0,w187,w186,w184,w2,w9],[w241,w157,w184,w2,w3,w159],[w241,w0,w247,w184,w2,w159],[w242,w0,w188,w1,w2,w3],[w248,w0,w188,w1,w2,w3],[w183,w0,w249,w1,w2,w3],[w0,w188,w135,w1,w2,w159],[w198,w0,w188,w135,w1,w2],[w0,w249,w135,w1,w2,w9],[w242,w0,w188,w135,w1,w2],[w234,w0,w188,w135,w1,w2],[w0,w188,w135,w1,w2,w250],[w248,w0,w188,w135,w1,w2],[w183,w0,w249,w135,w1,w2],[w0,w251,w252,w1,w2,w159],[w137,w157,w1,w2,w253,w159],[w183,w254,w0,w1,w2,w3],[w254,w0,w135,w1,w2,w9],[w82,w183,w0,w1,w2,w236],[w183,w254,w0,w135,w1,w2],[w0,w135,w1,w2,w255,w9],[w143,w0,w1,w2,w181,w9],[w256,w0,w1,w2,w159,w9],[w198,w256,w0,w1,w2,w9],[w0,w1,w2,w180,w181,w9],[w82,w0,w1,w2,w181,w9],[w257,w0,w1,w258,w2,w9],[w125,w0,w1,w258,w2,w9],[w0,w184,w165,w2,w175,w3],[w259,w0,w1,w2,w175,w3],[w182,w0,w1,w165,w2,w3],[w0,w1,w165,w2,w175,w253],[w0,w1,w2,w175,w260,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 31) (nx := s15_x_4) (decHints s15_p_5 99 [12876850182338321179,12745561555476919218,9411268847742727861,13382642081272847227,13455552281677502554,16939953229108393163,13884609790851719648,908615497261517576,14682934097615723520,963010]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 1000000 in
theorem s15_n_5 : 174 = s15_d_5.length := by decide +kernel
def s15_p_6 : List (List Nat) := [[12,13,42,35,10,46,7,62,43,3,9,4,49,0,76,121],[104,1,68,85,120,105,73,38,222,52,53,112,132,136,142,145],[146,147,148,198,106,240,256,289,109,137,138,143,144,151,152,153],[154,155,75,161,162,164,165,45,176,178,179,184,185,189,191,192],[194,195,67,211,224,118,119,126,252,253,254,257,264,270,131,134],[135,139,141,149,157,159,163,166,169,170,172,173,180,181,182,128],[187,188,190,193,196,197,203,204,205,207,212,213,214,215,216,219],[220,221,225,228,232,235,2,238,242,245,246,249,251,255,258,259],[261,265,266,272,273,274,277,280,285,286,123,292,298,130,133,140],[150,113,110,114,111,156,158,160,167,168,171,174,175,177,183,186],[199,200,201,202,206,208,209,210,217,218,223,226,227,229,230,231],[233,234,236,237,239,241,243,244,247,127,248,250,260,262,263,267],[268,269,271,275,276,278,279,281,282,283,284,287,288,290,291,293],[294,295,296,297,99,40,299,300,301,302,303]]
set_option maxRecDepth 1000000 in
def s15_d_6 : List (List Nat) := [[w82,w151,w135,w1,w9,w161],[w136,w82,w151,w1,w3,w9,w161],[w136,w82,w151,w1,w9,w161],[w5,w82,w151,w1,w3,w9,w161],[w82,w151,w1,w3,w159,w9],[w198,w82,w151,w1,w3,w9],[w136,w210,w0,w1,w2,w9,w161],[w136,w151,w261,w1,w2,w9,w161],[w136,w151,w0,w1,w118,w9,w161],[w151,w0,w192,w2,w3,w9,w161],[w262,w0,w1,w2,w3,w263],[w174,w262,w0,w1,w2,w3],[w262,w264,w0,w1,w2,w3],[w136,w262,w0,w20,w2,w161],[w265,w0,w135,w1,w2,w9],[w133,w1,w2,w266,w9,w161],[w0,w267,w135,w1,w2,w161],[w0,w135,w1,w2,w268,w9],[w136,w0,w1,w2,w268,w9],[w0,w1,w2,w269,w3,w9],[w270,w0,w1,w2,w268,w3,w9],[w0,w1,w271,w2,w3,w9],[w272,w0,w1,w2,w3,w9],[w162,w0,w1,w273,w2,w9,w161],[w274,w0,w135,w1,w165,w2,w9],[w194,w193,w1,w2,w9,w161],[w199,w0,w275,w1,w2,w9,w161],[w0,w275,w202,w1,w2,w9,w161],[w162,w0,w275,w1,w2,w9,w161],[w194,w276,w0,w1,w2,w9,w161],[w0,w275,w277,w1,w3,w9,w161],[w183,w0,w275,w1,w2,w3,w161],[w0,w275,w1,w2,w278,w9,w161],[w183,w0,w275,w135,w1,w2,w161],[w279,w0,w275,w135,w1,w2,w9],[w0,w275,w135,w1,w165,w2,w9],[w0,w275,w280,w1,w2,w9,w161],[w0,w280,w1,w2,w9,w161],[w136,w0,w275,w1,w165,w2,w9],[w168,w0,w275,w1,w2,w3,w9],[w183,w195,w135,w1,w2,w180,w161],[w279,w195,w135,w1,w2,w180,w9],[w82,w183,w195,w1,w2,w3,w161],[w82,w183,w195,w135,w1,w2,w161],[w82,w279,w195,w135,w1,w2,w9],[w195,w0,w281,w135,w1,w2,w9],[w162,w0,w103,w2,w3,w9,w161],[w199,w0,w1,w103,w2,w9,w161],[w72,w0,w282,w103,w2,w9,w161],[w72,w162,w0,w103,w2,w9,w161],[w162,w0,w1,w103,w2,w9,w161],[w162,w0,w103,w2,w9,w161],[w233,w0,w1,w103,w2,w9,w161],[w72,w0,w1,w196,w2,w9,w161],[w197,w72,w0,w1,w2,w9,w161],[w72,w0,w1,w103,w2,w159,w9],[w198,w72,w0,w1,w103,w2,w9],[w104,w0,w1,w283,w2,w9,w161],[w199,w0,w1,w2,w9,w200,w161],[w199,w74,w0,w1,w2,w9,w161],[w199,w284,w0,w1,w2,w9,w161],[w199,w76,w0,w1,w2,w159,w9],[w198,w199,w76,w0,w1,w2,w9],[w104,w233,w0,w1,w2,w9,w161],[w72,w0,w163,w1,w2,w9,w161],[w76,w0,w163,w1,w2,w3,w159],[w104,w0,w202,w2,w9,w161],[w104,w0,w1,w2,w285,w159,w9],[w198,w104,w0,w1,w2,w285,w9],[w104,w162,w0,w2,w9,w161],[w104,w72,w0,w1,w2,w159,w9],[w198,w104,w72,w0,w1,w2,w9],[w198,w104,w74,w0,w1,w2,w3],[w199,w0,w1,w2,w9,w203,w161],[w199,w0,w163,w1,w2,w9,w161],[w199,w0,w286,w1,w2,w9,w161],[w22,w199,w104,w0,w2,w9,w161],[w199,w104,w0,w1,w165,w2,w9],[w215,w199,w104,w0,w1,w2,w9],[w199,w104,w0,w1,w2,w159,w9],[w198,w199,w104,w0,w1,w2,w9],[w287,w22,w104,w0,w2,w9,w161],[w287,w104,w0,w1,w165,w2,w9],[w215,w287,w104,w0,w1,w2,w9],[w287,w104,w0,w1,w2,w159,w9],[w198,w287,w104,w0,w1,w2,w9],[w104,w0,w163,w1,w2,w3,w159],[w104,w0,w135,w1,w165,w2,w9],[w136,w104,w0,w1,w165,w2,w9],[w104,w1,w2,w288,w3,w9,w161],[w104,w0,w1,w170,w2,w3,w9],[w104,w1,w165,w2,w289,w3,w9],[w168,w104,w0,w1,w2,w3,w9],[w174,w104,w0,w1,w2,w3,w9],[w76,w0,w202,w1,w2,w159,w9],[w198,w76,w0,w202,w1,w2,w9],[w0,w208,w1,w2,w285,w9,w161],[w137,w76,w0,w1,w2,w285,w159],[w198,w72,w74,w0,w1,w2,w3],[w162,w233,w0,w1,w2,w9,w161],[w162,w76,w261,w1,w2,w9,w161],[w162,w0,w1,w2,w9,w200,w161],[w74,w162,w0,w1,w2,w9,w161],[w284,w162,w0,w1,w2,w9,w161],[w162,w76,w0,w47,w2,w9,w161],[w137,w162,w76,w0,w2,w9,w161],[w162,w76,w0,w1,w2,w159,w9],[w198,w162,w76,w0,w1,w2,w9],[w72,w74,w232,w0,w1,w2,w161],[w72,w0,w1,w201,w2,w9,w161],[w137,w72,w74,w0,w1,w2,w161],[w198,w72,w74,w0,w1,w2],[w72,w0,w1,w207,w2,w9,w161],[w209,w76,w0,w1,w2,w9,w161],[w72,w0,w208,w1,w2,w9,w161],[w137,w72,w76,w0,w1,w2,w159],[w162,w0,w261,w1,w2,w9,w161],[w210,w162,w0,w1,w2,w9,w161],[w162,w0,w1,w2,w9,w211,w161],[w213,w162,w0,w1,w2,w9,w161],[w290,w162,w0,w1,w2,w9,w161],[w162,w0,w1,w2,w9,w146,w161],[w26,w162,w0,w1,w2,w9,w161],[w291,w162,w0,w1,w2,w9,w161],[w22,w162,w0,w1,w2,w9,w161],[w162,w0,w47,w2,w9,w161],[w162,w0,w1,w2,w9,w216,w161],[w137,w162,w0,w1,w2,w9,w161],[w137,w162,w0,w2,w9,w161],[w292,w162,w0,w1,w2,w9,w161],[w162,w0,w1,w10,w2,w9,w161],[w141,w162,w0,w1,w2,w9,w161],[w162,w0,w1,w165,w2,w9,w161],[w162,w0,w1,w165,w2,w9],[w215,w162,w0,w1,w2,w9],[w162,w0,w1,w2,w159,w9,w161],[w162,w0,w1,w2,w159,w9],[w198,w162,w0,w1,w2,w9],[w218,w162,w0,w1,w2,w9,w161],[w72,w0,w1,w224,w2,w9,w161],[w137,w26,w72,w0,w1,w2,w161],[w293,w72,w0,w1,w2,w9,w161],[w294,w0,w1,w2,w9,w161],[w72,w193,w1,w2,w9,w161],[w72,w0,w1,w295,w2,w9,w161],[w72,w0,w47,w1,w165,w2,w9],[w215,w72,w0,w47,w1,w2,w9],[w137,w209,w0,w1,w2,w9,w161],[w209,w0,w1,w2,w9,w161],[w137,w72,w169,w1,w2,w9,w161],[w72,w169,w1,w2,w9,w161],[w137,w72,w157,w1,w2,w9,w161],[w137,w72,w0,w1,w10,w2,w161],[w137,w72,w0,w1,w165,w2,w9],[w215,w137,w72,w0,w1,w2,w9],[w137,w72,w0,w1,w2,w159,w161],[w137,w72,w0,w1,w2,w159],[w72,w0,w1,w2,w296,w9,w161],[w72,w0,w1,w170,w2,w9],[w72,w0,w1,w165,w2,w220,w9],[w221,w72,w0,w1,w165,w2,w9],[w72,w0,w1,w165,w2,w9,w216],[w50,w72,w0,w1,w165,w2,w9],[w72,w0,w1,w165,w2,w9,w297],[w168,w72,w0,w1,w165,w2,w9],[w168,w72,w0,w1,w2,w9],[w174,w72,w0,w1,w2,w9],[w298,w76,w0,w135,w2,w9,w161],[w74,w233,w0,w1,w2,w9,w161],[w299,w0,w135,w1,w9,w161],[w300,w76,w0,w135,w2,w9,w161],[w76,w135,w1,w301,w2,w9,w161],[w233,w0,w20,w1,w2,w9,w161],[w0,w177,w1,w2,w3,w9,w161],[w183,w76,w0,w1,w2,w3,w159],[w198,w183,w76,w0,w1,w2,w3],[w183,w0,w177,w1,w2,w3,w161],[w183,w76,w302,w1,w2,w3,w161],[w242,w183,w76,w0,w1,w2,w3],[w234,w183,w76,w0,w1,w2,w3],[w76,w0,w243,w1,w2,w3,w9],[w76,w0,w1,w283,w2,w159,w9],[w198,w76,w0,w1,w283,w2,w9],[w0,w177,w135,w1,w2,w9,w161],[w76,w302,w135,w1,w2,w9,w161],[w242,w76,w0,w135,w1,w2,w9],[w183,w76,w0,w135,w1,w2,w159],[w183,w0,w177,w135,w1,w2,w161],[w183,w76,w302,w135,w1,w2,w161],[w242,w183,w76,w0,w135,w1,w2],[w76,w0,w243,w135,w1,w2,w9],[w76,w135,w1,w2,w288,w9,w161],[w76,w0,w135,w1,w170,w2,w9],[w76,w135,w1,w165,w2,w289,w9],[w168,w76,w0,w135,w1,w2,w9],[w76,w0,w135,w1,w2,w9,w236],[w174,w76,w0,w135,w1,w2,w9],[w76,w233,w0,w1,w2,w159,w9],[w198,w76,w233,w0,w1,w2,w9],[w199,w233,w0,w1,w2,w9,w161],[w303,w233,w0,w1,w2,w9,w161],[w304,w233,w0,w1,w2,w9,w161],[w22,w233,w0,w1,w2,w9,w161],[w233,w0,w47,w1,w2,w9,w161],[w137,w233,w0,w1,w2,w9,w161],[w233,w0,w1,w10,w2,w9,w161],[w233,w0,w1,w165,w2,w9],[w215,w233,w0,w1,w2,w9],[w233,w0,w1,w2,w159,w9],[w198,w233,w0,w1,w2,w9],[w136,w168,w76,w0,w1,w2,w9],[w168,w76,w0,w47,w1,w2,w3],[w82,w208,w1,w2,w3,w9,w161],[w305,w208,w1,w2,w3,w9,w161],[w208,w1,w2,w180,w3,w9,w161],[w0,w208,w1,w2,w306,w9,w161],[w225,w0,w208,w1,w2,w9,w161],[w0,w208,w1,w10,w2,w3,w161],[w0,w208,w1,w165,w2,w3,w9],[w137,w76,w1,w2,w288,w3,w161],[w137,w76,w0,w1,w170,w2,w3],[w174,w137,w76,w0,w1,w2,w3],[w0,w307,w1,w2,w3,w9,w161],[w76,w1,w2,w289,w220,w3,w9],[w168,w76,w1,w2,w289,w3,w9],[w240,w0,w1,w165,w2,w3,w9],[w76,w0,w1,w165,w2,w175,w3],[w168,w72,w0,w1,w2,w3,w9],[w241,w0,w187,w1,w2,w9,w161],[w308,w0,w187,w1,w2,w9,w161],[w137,w0,w187,w184,w2,w9,w161],[w292,w0,w187,w184,w2,w9,w161],[w0,w187,w184,w1,w2,w159,w9],[w198,w0,w187,w184,w1,w2,w9],[w241,w0,w184,w135,w2,w9,w161],[w241,w0,w184,w1,w2,w3,w159],[w308,w0,w184,w135,w2,w9,w161],[w183,w0,w184,w2,w3,w161],[w279,w0,w184,w2,w3,w9],[w0,w184,w135,w2,w235,w161],[w183,w0,w184,w135,w2,w9,w161],[w183,w0,w184,w135,w2,w161],[w0,w184,w135,w2,w9,w309],[w279,w0,w184,w135,w2,w9,w161],[w279,w0,w184,w135,w2,w9],[w0,w184,w135,w2,w159,w9],[w198,w0,w184,w135,w2,w9],[w0,w184,w310,w2,w9,w161],[w137,w0,w184,w2,w3,w159],[w0,w184,w311,w2,w9,w161],[w185,w0,w184,w2,w3,w161],[w312,w0,w184,w2,w3,w9],[w0,w187,w184,w2,w313,w161],[w185,w0,w187,w184,w2,w9,w161],[w185,w0,w187,w184,w2,w161],[w0,w187,w184,w2,w9,w314],[w312,w0,w187,w184,w2,w9,w161],[w312,w0,w187,w184,w2,w9],[w241,w0,w187,w184,w2,w9,w161],[w308,w0,w187,w184,w2,w9,w161],[w0,w187,w184,w2,w159,w9],[w198,w0,w187,w184,w2,w9],[w241,w157,w184,w2,w3,w9,w161],[w241,w0,w247,w184,w2,w9,w161],[w0,w247,w184,w2,w9,w161],[w241,w0,w184,w2,w3,w159],[w0,w315,w184,w2,w9,w161],[w183,w0,w188,w1,w2,w3,w161],[w0,w188,w1,w2,w3,w161],[w242,w183,w0,w1,w2,w180,w3],[w0,w135,w1,w2,w316,w161],[w0,w188,w135,w1,w2,w9,w161],[w242,w0,w135,w1,w2,w180,w9],[w183,w0,w135,w1,w2,w180,w159],[w183,w0,w188,w135,w1,w2,w161],[w0,w188,w135,w1,w2,w161],[w242,w183,w0,w135,w1,w2,w180],[w0,w243,w135,w1,w2,w180,w9],[w0,w251,w252,w1,w2,w9,w161],[w0,w317,w252,w1,w2,w3,w161],[w0,w252,w1,w2,w3,w159],[w137,w157,w1,w2,w253,w9,w161],[w137,w0,w1,w2,w253,w159],[w82,w300,w0,w135,w2,w9,w161],[w82,w183,w0,w1,w2,w3,w159],[w198,w82,w183,w0,w1,w2,w3],[w183,w318,w0,w1,w2,w3,w161],[w82,w242,w183,w0,w1,w2,w3],[w234,w82,w183,w0,w1,w2,w3],[w82,w0,w243,w1,w2,w3,w9],[w318,w0,w135,w1,w2,w9,w161],[w82,w242,w0,w135,w1,w2,w9],[w82,w183,w0,w135,w1,w2,w159],[w183,w318,w0,w135,w1,w2,w161],[w82,w242,w183,w0,w135,w1,w2],[w82,w0,w243,w135,w1,w2,w9],[w82,w0,w135,w1,w2,w9,w236],[w143,w0,w20,w135,w1,w165,w9],[w136,w143,w0,w20,w1,w165,w9],[w168,w143,w0,w20,w1,w3,w9],[w242,w183,w143,w0,w1,w2,w3],[w242,w143,w0,w135,w1,w2,w9],[w183,w143,w0,w135,w1,w2,w159],[w183,w319,w0,w135,w1,w2,w161],[w183,w143,w302,w135,w1,w2,w161],[w242,w183,w143,w0,w135,w1,w2],[w143,w0,w243,w135,w1,w2,w9],[w143,w0,w135,w1,w170,w2,w9],[w143,w135,w1,w165,w2,w289,w9],[w168,w143,w0,w135,w1,w2,w9],[w168,w143,w0,w47,w1,w2,w3],[w137,w143,w0,w1,w170,w2,w3],[w42,w143,w0,w1,w165,w3,w9],[w143,w1,w2,w289,w220,w3,w9],[w143,w0,w1,w165,w2,w175,w3],[w137,w320,w0,w2,w3,w159],[w321,w0,w1,w2,w3,w159,w9],[w198,w321,w0,w1,w2,w3,w9],[w137,w322,w0,w1,w2,w3,w159],[w168,w322,w0,w1,w2,w3,w9],[w0,w323,w1,w222,w2,w3],[w324,w0,w1,w2,w3,w159,w9],[w198,w324,w0,w1,w2,w3,w9],[w325,w326,w1,w2,w3,w159,w9],[w198,w325,w326,w1,w2,w3,w9],[w168,w327,w0,w1,w2,w3],[w328,w0,w1,w2,w9,w329,w161],[w293,w328,w0,w1,w2,w9,w161],[w330,w1,w2,w3,w9,w161],[w293,w0,w1,w331,w2,w9,w161],[w0,w20,w1,w332,w2,w9,w161],[w183,w0,w135,w1,w301,w2,w161],[w279,w0,w135,w1,w301,w2,w9],[w0,w135,w1,w301,w165,w2,w9],[w136,w333,w0,w1,w2,w9,w161],[w109,w0,w192,w2,w3,w9,w161],[w174,w293,w0,w1,w2,w3],[w0,w281,w20,w135,w1,w2,w9],[w326,w261,w1,w2,w3,w9,w161],[w136,w256,w0,w1,w2,w9,w161],[w256,w0,w1,w2,w9,w161],[w136,w326,w261,w1,w2,w9,w161],[w334,w0,w1,w2,w3,w9,w161],[w326,w335,w1,w2,w3,w9,w161],[w0,w1,w222,w336,w3],[w337,w0,w1,w2,w3,w161],[w337,w0,w135,w1,w2,w161],[w183,w0,w338,w1,w2,w3,w161],[w183,w0,w339,w1,w2,w3],[w0,w1,w258,w2,w3,w9],[w0,w1,w2,w340,w235],[w0,w338,w135,w1,w2,w9,w161],[w0,w339,w135,w1,w2,w9],[w183,w0,w1,w2,w236],[w183,w0,w338,w135,w1,w2,w161],[w183,w0,w135,w1,w341,w2,w161],[w183,w0,w339,w135,w1,w2],[w0,w1,w2,w181,w9],[w0,w135,w1,w258,w2,w9],[w342,w169,w1,w2,w9,w161],[w14,w137,w0,w1,w2,w3,w159],[w0,w343,w1,w2,w3,w9,w161],[w137,w344,w0,w1,w2,w3,w159],[w137,w0,w345,w2,w3,w159],[w8,w0,w1,w222,w2,w3],[w346,w0,w1,w2,w3,w159,w9],[w198,w346,w0,w1,w2,w3,w9],[w347,w0,w1,w2,w3,w9],[w168,w0,w1,w2,w288,w3],[w0,w1,w165,w2,w175,w180,w3],[w82,w0,w1,w165,w2,w175,w3]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 174) (nx := s15_x_5) (decHints s15_p_6 1655 [6177455128428311778,13094976671829876521,13453348514624525754,12948891150744663482,5364960847304111541,18086476857070387999,1157442356582152960,12254764000499269648,8466519046495409,1288156899580080247,1244138093356966058,1202656211762875154,1274766200894841169,360376895256165120,12684306234488865806,13911061797896195111,12147255051068530944,2143913605519270240,16150612116026436355,2238348337126356000,10882774436076560804,9209517583766588966,18159617798632919542,8210983469013186051,6955294212861531080,16285063716743008269,7333044096869975237,303930035986238854,17879026897653034013,14358161970061706069,8249543212955092800,13097330060769517347,4960538195210212310,7896481491924311824,1178838163180949764,2272733601986339504,15188456124744163209,10201201584003742168,9006144537154568381,11249936236990290463,4268015876942674829,7114596515056431600,13154204714251649197,18383562520278327800,9398974151731378178,18437412178826260928,3706237062181170962,17613315327272219695,15925557212730437442,17883584057991950863,13983459344012152656,3420188725755604792,3420433301036893943,15202115166267097851,17586553467922772195,3392053981763134288,4480954502365516019,3396544486795013902,15476332251171043065,2021055265547607452,17797523134399644137,17455782916674043890,17961480320087584563,4543574575695609682,15789894717264818208,17797578180946899519,4562410322757956415,1029949951965394097,5794179828867461391,61770494613439696,9507519960485919173,9167065444874402863,3412977758769856340,4575926945463621629,17357707287137748313,1009371646961713296,18104266464374555138,1632694709494165623,235033396455092480,9206466720872641329,7685388639533084953,17640900676204282161,2021854230308798384,17339966890351336131,560689840168612023,12889429061560170679,1080919987555726331,15560465285129494583,1274536627091288832,5762338890144776433,10398542451220592128,4828625224733667636,13527423587987689615,1013030700553535520,9012563414151172,16208719839077252879,9044591273725729,52932697911340546,1304060712266821663,16149945664393044480,4621326821273354787,12749724680427991104,292184284392387296,12817281931716808452,11172883183155482126,2314912821005132256,2449994344271315488,32921916462461152,2453900917143565455,2307689166313611296,5692865617718084098,16174942909533134598,9579719859661488369,2162326096670158880,16150453661499000911,742849710068206000,182659676322795686,1374248406147985666,822576397707907552,13552379064634527492,1874042887393581841,2243138327350145147,2309941820958314020,4967818174495920158,3107959922941434641,698316390670356224,16207063134352639664,16205342225290103216,72228078548419760,5696858986452681137,14706421131707179359,11457492922464902961,1238661520311762115,1288064685065307632,4625219580104212496,11276194003079508331,306644117197218049,3841869567563468801,167200214665973125,1224997932916679010,3123796782300554795,12763167388411499193,1314519690638986780,16221412670297214129,22519099005341696,1203693721244017121,1153203452369769536,16198333779764379726,2528226932798008850,17771155683176196118,215629505762451321,1243379706013685919,14988280486777721183,1717572462734999794,12682500811383217934,3535326673871810841,16145651298625139051,12245305051489243152,11465213692360324160,4193380861]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 1000000 in
theorem s15_n_6 : 371 = s15_d_6.length := by decide +kernel
def s15_p_7 : List (List Nat) := [[12,13,3,4,10,42,9,46,43,7,0,1,35,2,62,53],[44,38,56,49,68,76,69,106,58,99,52,47,15,67,61,75],[120,73,40,103,45,85,65,63,8,109,119,84,19,48,66,98],[110,121,88,97,108,154,78,322,350,437,441,156,55,177,189,191],[220,288,315,82,402,421,427,428,431,21,130,104,132,105,134,136],[140,143,165,168,170,171,172,173,174,182,184,187,112,193,113,196],[197,199,200,114,115,217,218,87,227,240,245,270,275,282,283,286],[299,300,20,301,304,316,321,323,324,326,340,341,349,351,353,354],[375,378,403,412,413,16,414,422,429,432,433,438,439,440,442,443],[445,448,453,463,483,490,492,493,498,131,133,135,141,144,145,57],[107,147,148,153,155,159,161,163,164,169,175,176,178,179,180,181],[185,194,195,204,206,207,209,211,212,214,216,219,221,222,223,224],[226,229,232,234,235,236,238,244,252,254,255,257,258,260,263,266],[271,273,280,289,290,294,295,296,297,298,302,307,308,86,310,311],[314,118,318,319,320,325,327,335,336,338,342,347,348,356,17,358],[359,360,361,362,363,364,365,366,367,368,369,370,371,374,376,377],[388,389,390,391,395,399,122,406,407,410,417]]
set_option maxRecDepth 1000000 in
def s15_d_7 : List (List Nat) := [[w195,w262,w0,w1,w2,w3,w161],[w195,w348,w0,w1,w2,w3,w9],[w195,w133,w0,w135,w2,w9,w161],[w104,w0,w1,w2,w3,w9,w161],[w349,w0,w1,w2,w3,w161],[w150,w0,w135,w1,w2,w9,w161],[w136,w150,w0,w1,w2,w9,w161],[w150,w0,w1,w2,w3,w159,w9],[w198,w150,w0,w1,w2,w3,w9],[w82,w151,w1,w3,w9,w161],[w151,w0,w20,w1,w3,w9,w161],[w151,w0,w135,w1,w2,w9,w161],[w136,w151,w0,w1,w2,w3,w9,w161],[w136,w151,w0,w1,w2,w9,w161],[w151,w0,w1,w4,w3,w9,w161],[w5,w151,w0,w1,w2,w3,w9,w161],[w151,w0,w1,w2,w3,w159,w9],[w198,w151,w0,w1,w2,w3,w9],[w350,w0,w1,w2,w3,w351,w161],[w350,w262,w0,w1,w2,w3,w161],[w350,w348,w0,w1,w2,w3,w9],[w350,w133,w0,w1,w2,w3,w159,w9],[w262,w0,w1,w2,w3,w161],[w0,w1,w2,w3,w351,w352],[w348,w0,w1,w2,w3,w351],[w353,w133,w0,w1,w2,w3,w9],[w262,w133,w0,w1,w2,w3,w159],[w353,w262,w133,w0,w1,w2,w3],[w262,w348,w0,w1,w2,w3],[w262,w133,w0,w135,w1,w2,w161],[w136,w262,w133,w0,w1,w2,w161],[w354,w0,w1,w2,w3,w9,w161],[w262,w0,w1,w2,w3,w159],[w262,w157,w1,w2,w3,w161],[w262,w354,w0,w1,w2,w3,w161],[w353,w262,w0,w1,w2,w3],[w325,w262,w0,w1,w2,w3,w161],[w262,w0,w20,w1,w2,w3,w161],[w262,w0,w135,w1,w2,w161],[w136,w262,w0,w1,w2,w161],[w262,w0,w1,w4,w2,w3,w161],[w262,w0,w1,w165,w2,w3],[w355,w133,w0,w1,w2,w3,w9],[w348,w133,w0,w135,w1,w2,w9],[w136,w348,w133,w0,w1,w2,w9],[w265,w0,w1,w2,w3,w9],[w355,w0,w1,w2,w3,w9],[w348,w0,w20,w1,w2,w3,w9],[w348,w0,w135,w1,w2,w9],[w356,w0,w2,w3,w9,w161],[w133,w135,w1,w2,w180,w9,w161],[w136,w133,w1,w2,w180,w9,w161],[w133,w1,w2,w180,w3,w159,w9],[w82,w133,w135,w1,w2,w9,w161],[w136,w82,w133,w1,w2,w9,w161],[w82,w133,w1,w2,w3,w159,w9],[w133,w1,w301,w2,w3,w9,w161],[w133,w0,w20,w135,w2,w9,w161],[w136,w133,w0,w20,w2,w9,w161],[w133,w20,w301,w2,w3,w9,w161],[w293,w133,w0,w20,w2,w3,w9,w161],[w133,w0,w20,w2,w3,w159,w9],[w133,w193,w2,w3,w9,w161],[w183,w133,w0,w1,w2,w3,w161],[w279,w133,w0,w1,w2,w3,w9],[w183,w133,w0,w135,w1,w2,w161],[w279,w133,w0,w135,w1,w2,w9],[w133,w0,w135,w1,w165,w2,w9],[w136,w133,w0,w1,w165,w2,w9],[w0,w1,w2,w357,w3,w9,w161],[w133,w1,w2,w95,w3,w9,w161],[w133,w0,w1,w4,w2,w3,w159,w9],[w0,w1,w2,w358,w3,w9,w161],[w133,w1,w2,w288,w3,w9,w161],[w133,w0,w1,w170,w2,w3,w9],[w0,w1,w165,w2,w268,w3,w9],[w0,w1,w2,w268,w3,w9],[w133,w1,w165,w2,w289,w3,w9],[w168,w133,w0,w1,w2,w3,w9],[w133,w0,w1,w2,w3,w9,w263],[w0,w1,w2,w3,w9,w263],[w174,w133,w0,w1,w2,w3,w9],[w359,w0,w1,w2,w3,w9,w161],[w72,w0,w1,w273,w2,w9,w161],[w76,w0,w1,w360,w2,w9,w161],[w0,w1,w361,w2,w3,w9,w161],[w82,w0,w1,w360,w2,w9,w161],[w362,w0,w1,w363,w2,w3,w9,w161],[w0,w1,w363,w165,w2,w3,w9],[w0,w1,w360,w165,w2,w9],[w364,w0,w1,w2,w3,w9,w161],[w0,w1,w365,w2,w3,w9,w161],[w0,w1,w366,w165,w3,w9],[w0,w1,w367,w165,w2,w9],[w0,w20,w368,w2,w3,w9,w161],[w0,w1,w2,w369,w3,w9,w161],[w0,w275,w1,w2,w3,w9,w161],[w274,w0,w135,w1,w2,w9,w161],[w274,w0,w1,w165,w2,w3,w9],[w195,w0,w135,w1,w2,w370,w9,w161],[w195,w0,w1,w2,w371,w3,w9],[w195,w194,w0,w1,w2,w9,w161],[w195,w0,w275,w135,w1,w2,w9,w161],[w275,w193,w1,w2,w3,w9,w161],[w104,w0,w275,w1,w2,w3,w9,w161],[w0,w275,w1,w2,w372,w9,w161],[w194,w0,w275,w1,w2,w3,w9,w161],[w194,w0,w275,w1,w2,w9,w161],[w276,w0,w275,w1,w2,w3,w9,w161],[w0,w275,w20,w1,w3,w9,w161],[w6,w0,w275,w1,w3,w9,w161],[w0,w275,w135,w1,w2,w3,w9,w161],[w0,w275,w135,w1,w2,w9,w161],[w136,w0,w275,w1,w2,w9,w161],[w0,w275,w1,w165,w2,w3,w9],[w215,w0,w275,w1,w2,w3,w9],[w0,w275,w1,w2,w3,w159,w9],[w198,w0,w275,w1,w2,w3,w9],[w0,w373,w1,w2,w3,w9,w161],[w0,w374,w1,w2,w3,w159],[w195,w72,w0,w1,w2,w9,w161],[w195,w76,w0,w135,w1,w2,w9,w161],[w195,w135,w1,w2,w180,w9,w161],[w195,w0,w1,w2,w375,w3,w9],[w82,w195,w0,w135,w1,w2,w9,w161],[w195,w359,w1,w2,w3,w9,w161],[w82,w195,w135,w1,w2,w3,w9,w161],[w82,w195,w135,w1,w2,w9,w161],[w136,w82,w195,w1,w2,w9,w161],[w82,w195,w1,w2,w3,w159,w9],[w109,w195,w1,w2,w3,w9,w161],[w195,w326,w1,w2,w3,w9,w161],[w195,w0,w1,w2,w336,w3,w161],[w195,w0,w1,w2,w376,w3,w9],[w183,w195,w0,w1,w2,w3,w161],[w279,w195,w0,w1,w2,w3,w9],[w183,w195,w0,w135,w1,w2,w161],[w279,w195,w0,w135,w1,w2,w9],[w195,w0,w135,w1,w165,w2,w9],[w136,w195,w0,w1,w165,w2,w9],[w0,w1,w2,w377,w3,w9,w161],[w14,w195,w1,w2,w3,w9,w161],[w378,w0,w1,w2,w3,w9,w161],[w195,w0,w1,w2,w379,w3,w9],[w0,w1,w2,w380,w3,w9,w161],[w19,w195,w1,w2,w3,w9,w161],[w195,w0,w1,w170,w2,w3,w9],[w381,w0,w1,w2,w3,w9,w161],[w195,w128,w1,w2,w3,w9,w161],[w195,w0,w1,w2,w382,w3,w9],[w0,w1,w165,w2,w383,w3,w9],[w270,w0,w1,w165,w2,w3,w9],[w195,w1,w165,w2,w289,w3,w9],[w384,w195,w1,w165,w2,w3,w9],[w168,w195,w0,w1,w2,w3,w9],[w72,w0,w1,w103,w2,w3,w9,w161],[w72,w0,w1,w103,w2,w9,w161],[w76,w0,w1,w385,w2,w9,w161],[w199,w104,w76,w0,w1,w2,w9,w161],[w199,w76,w0,w1,w2,w9,w161],[w287,w104,w76,w0,w1,w2,w9,w161],[w386,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w163,w1,w2,w3,w9,w161],[w104,w0,w1,w2,w285,w9,w161],[w104,w72,w0,w1,w2,w9,w161],[w104,w74,w0,w1,w2,w3,w9,w161],[w104,w76,w0,w135,w1,w2,w9,w161],[w136,w104,w76,w0,w1,w2,w9,w161],[w104,w76,w0,w1,w2,w3,w159,w9],[w199,w104,w0,w1,w2,w9,w161],[w287,w104,w0,w1,w2,w9,w161],[w104,w0,w163,w1,w2,w3,w9,w161],[w104,w26,w0,w1,w2,w3,w9,w161],[w104,w0,w20,w2,w3,w9,w161],[w22,w104,w0,w2,w3,w9,w161],[w104,w0,w135,w1,w2,w9,w161],[w136,w104,w0,w1,w2,w9,w161],[w104,w0,w1,w10,w2,w3,w9,w161],[w104,w0,w1,w165,w2,w3,w9],[w104,w0,w1,w2,w3,w159,w9],[w143,w76,w0,w135,w1,w9,w161],[w76,w0,w202,w1,w2,w9,w161],[w76,w0,w47,w1,w2,w285,w9,w161],[w137,w76,w0,w1,w2,w285,w9,w161],[w76,w0,w1,w2,w285,w159,w9],[w162,w76,w0,w1,w2,w3,w9,w161],[w76,w232,w0,w1,w2,w3,w9,w161],[w72,w74,w0,w1,w2,w3,w9,w161],[w72,w76,w0,w1,w2,w3,w159,w9],[w72,w76,w0,w1,w282,w2,w9,w161],[w72,w162,w76,w0,w1,w2,w9,w161],[w162,w76,w0,w1,w2,w9,w161],[w72,w76,w232,w0,w1,w2,w9,w161],[w72,w74,w0,w1,w2,w9,w161],[w72,w76,w0,w47,w1,w2,w9,w161],[w137,w72,w76,w0,w1,w2,w9,w161],[w72,w76,w0,w1,w2,w159,w9],[w162,w0,w1,w2,w9,w161],[w26,w72,w0,w1,w2,w9,w161],[w72,w0,w20,w1,w2,w9,w161],[w22,w72,w0,w1,w2,w9,w161],[w72,w0,w47,w1,w2,w9,w161],[w137,w72,w0,w1,w2,w9,w161],[w72,w0,w1,w10,w2,w9,w161],[w72,w0,w1,w165,w2,w9],[w72,w0,w1,w2,w159,w9],[w298,w76,w0,w1,w2,w3,w9,w161],[w74,w76,w0,w135,w1,w2,w9,w161],[w136,w74,w76,w0,w1,w2,w9,w161],[w137,w74,w76,w0,w1,w2,w3,w161],[w299,w0,w1,w3,w9,w161],[w76,w0,w135,w1,w180,w9,w161],[w320,w76,w0,w1,w2,w3,w9,w161],[w300,w76,w0,w1,w2,w3,w9,w161],[w26,w76,w0,w135,w1,w2,w9,w161],[w137,w26,w76,w0,w1,w2,w3,w161],[w76,w1,w301,w2,w3,w9,w161],[w293,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w20,w135,w1,w2,w9,w161],[w136,w76,w0,w20,w1,w2,w9,w161],[w76,w193,w1,w2,w3,w9,w161],[w76,w0,w1,w387,w2,w9,w161],[w183,w76,w0,w1,w2,w3,w9,w161],[w183,w76,w0,w1,w2,w3,w161],[w279,w76,w0,w1,w2,w3,w9],[w76,w0,w135,w1,w2,w3,w159,w9],[w76,w0,w1,w283,w2,w9,w161],[w0,w1,w283,w2,w9,w161],[w76,w0,w135,w1,w2,w235,w161],[w183,w76,w0,w135,w1,w2,w9,w161],[w183,w76,w0,w135,w1,w2,w161],[w279,w76,w0,w135,w1,w2,w9],[w76,w0,w135,w1,w10,w2,w9,w161],[w76,w0,w135,w1,w165,w2,w9],[w76,w0,w135,w1,w2,w159,w9],[w76,w233,w0,w1,w2,w9,w161],[w233,w0,w1,w2,w9,w161],[w136,w76,w0,w1,w10,w2,w9,w161],[w136,w76,w0,w1,w165,w2,w9],[w136,w76,w0,w1,w2,w159,w9],[w0,w388,w1,w2,w3,w9,w161],[w76,w0,w47,w1,w165,w2,w3,w9],[w76,w0,w208,w1,w2,w3,w9,w161],[w0,w208,w1,w2,w3,w9,w161],[w76,w169,w1,w2,w3,w9,w161],[w76,w0,w310,w1,w2,w9,w161],[w137,w76,w0,w1,w10,w2,w3,w161],[w137,w76,w0,w1,w165,w2,w3,w9],[w137,w76,w0,w1,w2,w3,w159],[w76,w1,w2,w95,w3,w9,w161],[w42,w76,w0,w1,w2,w3,w9,w161],[w8,w76,w0,w1,w2,w3,w9,w161],[w76,w1,w2,w288,w3,w9,w161],[w389,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w1,w170,w2,w3,w9],[w76,w1,w165,w2,w289,w3,w9],[w76,w0,w1,w165,w2,w220,w3,w9],[w221,w76,w0,w1,w165,w2,w3,w9],[w168,w76,w0,w1,w165,w2,w3,w9],[w168,w76,w0,w1,w2,w3,w9],[w174,w76,w0,w1,w2,w3,w9],[w0,w187,w184,w1,w2,w9,w161],[w390,w0,w184,w1,w2,w9,w161],[w241,w0,w184,w1,w2,w3,w9,w161],[w308,w0,w184,w1,w2,w3,w9,w161],[w0,w184,w135,w1,w2,w9,w161],[w0,w184,w135,w2,w3,w9,w161],[w0,w184,w135,w2,w9,w161],[w136,w0,w184,w1,w2,w9,w161],[w136,w0,w184,w2,w9,w161],[w112,w0,w184,w2,w3,w9,w161],[w0,w184,w47,w2,w3,w9,w161],[w137,w0,w184,w2,w3,w9,w161],[w0,w184,w391,w2,w3,w9,w161],[w292,w0,w184,w2,w3,w9,w161],[w0,w184,w1,w2,w3,w159,w9],[w198,w0,w184,w1,w2,w3,w9],[w0,w187,w184,w2,w3,w9,w161],[w0,w187,w184,w2,w9,w161],[w390,w0,w184,w2,w9,w161],[w392,w0,w184,w2,w3,w9,w161],[w0,w317,w184,w2,w3,w9,w161],[w241,w0,w184,w2,w3,w9,w161],[w0,w393,w184,w2,w3,w9,w161],[w308,w0,w184,w2,w3,w9,w161],[w0,w184,w2,w3,w159,w9],[w198,w0,w184,w2,w3,w9],[w183,w0,w1,w2,w180,w3,w161],[w279,w0,w1,w2,w180,w3,w9],[w394,w0,w1,w2,w9,w161],[w0,w135,w1,w2,w180,w235,w161],[w183,w0,w135,w1,w2,w180,w9,w161],[w183,w0,w135,w1,w2,w180,w161],[w279,w0,w135,w1,w2,w180,w9],[w0,w135,w1,w2,w395,w161],[w0,w135,w1,w2,w396,w9],[w0,w135,w1,w2,w180,w159,w9],[w0,w1,w2,w266,w9,w161],[w136,w0,w1,w2,w395,w161],[w0,w397,w1,w2,w3,w9,w161],[w0,w47,w1,w2,w253,w9,w161],[w0,w252,w1,w2,w3,w9,w161],[w0,w310,w1,w2,w180,w9,w161],[w137,w0,w1,w2,w253,w9,w161],[w137,w0,w1,w2,w180,w3,w159],[w398,w0,w1,w2,w9,w161],[w0,w391,w1,w2,w253,w9,w161],[w292,w0,w1,w2,w253,w9,w161],[w0,w1,w2,w253,w159,w9],[w198,w0,w1,w2,w253,w9],[w0,w1,w2,w395,w3,w159],[w198,w0,w1,w2,w395,w3],[w0,w1,w2,w399,w395,w3],[w400,w0,w1,w2,w395,w3],[w401,w0,w1,w2,w3,w9],[w402,w0,w1,w2,w3,w9],[w403,w0,w152,w1,w2,w3,w9,w161],[w0,w152,w135,w1,w2,w9,w161],[w136,w0,w152,w1,w2,w9,w161],[w0,w152,w1,w2,w3,w159,w9],[w198,w0,w152,w1,w2,w3,w9],[w0,w135,w1,w2,w375,w9],[w404,w0,w1,w2,w3,w9],[w82,w143,w0,w135,w1,w9,w161],[w82,w320,w0,w1,w2,w3,w9,w161],[w82,w300,w0,w1,w2,w3,w9,w161],[w82,w26,w0,w135,w1,w2,w9,w161],[w82,w137,w26,w0,w1,w2,w3,w161],[w82,w183,w0,w1,w2,w3,w9,w161],[w82,w183,w0,w1,w2,w3,w161],[w82,w279,w0,w1,w2,w3,w9],[w82,w0,w135,w1,w2,w3,w159,w9],[w82,w0,w135,w1,w2,w235,w161],[w82,w183,w0,w135,w1,w2,w9,w161],[w82,w183,w0,w135,w1,w2,w161],[w82,w279,w0,w135,w1,w2,w9],[w82,w0,w135,w1,w2,w159,w9],[w136,w82,w0,w1,w2,w159,w9],[w405,w0,w1,w2,w3,w9,w161],[w82,w406,w1,w2,w3,w9,w161],[w407,w0,w1,w2,w3,w9,w161],[w82,w169,w1,w2,w3,w9,w161],[w82,w0,w310,w1,w2,w9,w161],[w82,w137,w0,w1,w2,w3,w159],[w0,w1,w2,w3,w9,w408],[w409,w0,w1,w2,w3,w161],[w410,w0,w135,w1,w2,w9,w161],[w136,w410,w0,w1,w2,w9,w161],[w410,w0,w1,w2,w3,w159,w9],[w198,w410,w0,w1,w2,w3,w9],[w293,w143,w0,w1,w2,w3,w9,w161],[w143,w0,w20,w135,w1,w2,w9,w161],[w136,w143,w0,w20,w1,w2,w9,w161],[w143,w0,w20,w1,w165,w3,w9],[w143,w0,w1,w387,w2,w9,w161],[w183,w143,w0,w1,w2,w3,w161],[w279,w143,w0,w1,w2,w3,w9],[w143,w0,w135,w1,w2,w235,w161],[w183,w143,w0,w135,w1,w2,w9,w161],[w183,w143,w0,w135,w1,w2,w161],[w279,w143,w0,w135,w1,w2,w9],[w143,w0,w135,w1,w10,w2,w9,w161],[w143,w0,w135,w1,w165,w2,w9],[w143,w0,w135,w1,w2,w159,w9],[w136,w143,w0,w1,w165,w2,w9],[w143,w0,w47,w1,w165,w2,w3,w9],[w143,w0,w310,w1,w2,w9,w161],[w137,w143,w0,w1,w10,w2,w3,w161],[w137,w143,w0,w1,w165,w2,w3,w9],[w137,w143,w0,w1,w2,w3,w159],[w42,w143,w0,w1,w2,w3,w9,w161],[w143,w0,w1,w4,w165,w3,w9],[w389,w143,w0,w1,w2,w3,w9,w161],[w143,w0,w1,w170,w2,w3,w9],[w143,w1,w165,w2,w289,w3,w9],[w143,w0,w1,w165,w2,w220,w3,w9],[w221,w143,w0,w1,w165,w2,w3,w9],[w168,w143,w0,w1,w165,w2,w3,w9],[w168,w143,w0,w1,w2,w3,w9],[w0,w411,w1,w2,w3,w9,w161],[w412,w0,w1,w165,w2,w3,w9],[w413,w0,w1,w2,w3,w9,w161],[w83,w0,w20,w1,w2,w3,w159,w9],[w83,w0,w414,w1,w2,w3,w9,w161],[w137,w83,w0,w1,w2,w3,w159],[w168,w83,w0,w1,w2,w3,w9],[w415,w0,w1,w2,w3,w9,w161],[w320,w0,w1,w2,w416,w3,w9,w161],[w210,w320,w0,w1,w2,w3,w9,w161],[w210,w0,w1,w2,w3,w9,w161],[w320,w0,w20,w2,w3,w9,w161],[w22,w320,w0,w2,w3,w9,w161],[w320,w0,w47,w2,w3,w9,w161],[w137,w320,w0,w2,w3,w9,w161],[w320,w0,w1,w165,w2,w3,w9],[w215,w320,w0,w1,w2,w3,w9],[w320,w0,w1,w2,w3,w159,w9],[w198,w320,w0,w1,w2,w3,w9],[w321,w0,w1,w2,w3,w9,w161],[w322,w0,w47,w1,w2,w3,w9,w161],[w137,w322,w0,w1,w2,w3,w9,w161],[w322,w0,w1,w165,w2,w3,w9],[w215,w322,w0,w1,w2,w3,w9],[w322,w0,w1,w2,w3,w159,w9],[w198,w322,w0,w1,w2,w3,w9],[w198,w0,w323,w1,w2,w3],[w0,w1,w417,w2,w3,w9,w161],[w418,w0,w1,w2,w3,w9,w161],[w324,w0,w1,w2,w3,w9,w161],[w325,w326,w1,w2,w3,w9,w161],[w325,w0,w1,w2,w336,w3,w161],[w6,w325,w0,w1,w2,w3,w159,w9],[w419,w0,w1,w2,w3,w9,w161],[w325,w420,w1,w2,w3,w9,w161],[w421,w0,w1,w2,w3,w9,w161],[w325,w157,w1,w2,w3,w9,w161],[w137,w325,w0,w1,w2,w3,w159],[w0,w1,w2,w422,w3,w9,w161],[w423,w0,w1,w2,w3,w9,w161],[w325,w128,w1,w2,w3,w9,w161],[w168,w325,w0,w1,w2,w3,w9],[w424,w0,w135,w1,w2,w9,w161],[w0,w20,w1,w425,w2,w3,w9,w161],[w426,w0,w1,w2,w3,w9,w161],[w300,w0,w20,w2,w3,w9,w161],[w300,w0,w135,w2,w9,w161],[w427,w327,w0,w1,w2,w3,w9,w161],[w427,w0,w1,w2,w3,w9,w161],[w428,w327,w0,w1,w2,w3,w9,w161],[w327,w0,w135,w1,w2,w9,w161],[w136,w327,w0,w1,w2,w9,w161],[w137,w327,w0,w1,w2,w3,w161],[w327,w0,w1,w165,w2,w3,w9],[w215,w327,w0,w1,w2,w3,w9],[w0,w1,w429,w2,w3,w9,w161],[w430,w0,w1,w2,w3,w9,w161],[w0,w1,w2,w44,w3,w9,w161],[w431,w0,w1,w2,w3,w9,w161],[w168,w26,w0,w1,w2,w3],[w328,w0,w20,w1,w2,w9,w161],[w349,w0,w20,w1,w2,w3,w161],[w432,w0,w20,w1,w2,w3,w9],[w150,w1,w301,w2,w3,w9,w161],[w293,w150,w0,w1,w2,w3,w9,w161],[w110,w0,w1,w301,w2,w3,w9,w161],[w293,w0,w1,w301,w2,w3,w9,w161],[w0,w20,w135,w1,w301,w2,w9,w161],[w136,w0,w20,w1,w301,w2,w9,w161],[w0,w20,w1,w331,w2,w9,w161],[w0,w135,w1,w301,w2,w9,w161],[w0,w1,w301,w165,w2,w3,w9],[w109,w274,w1,w2,w3,w9,w161],[w109,w0,w1,w2,w3,w433,w9,w161],[w109,w293,w0,w1,w2,w3,w9,w161],[w109,w0,w20,w135,w1,w2,w9,w161],[w136,w109,w0,w20,w1,w2,w9,w161],[w109,w0,w135,w1,w2,w9,w161],[w136,w109,w0,w1,w2,w3,w9,w161],[w136,w109,w0,w1,w2,w9,w161],[w5,w109,w0,w1,w2,w3,w9,w161],[w109,w0,w1,w2,w3,w159,w9],[w198,w109,w0,w1,w2,w3,w9],[w293,w274,w0,w1,w2,w3,w9,w161],[w42,w0,w20,w2,w3,w9,w161],[w434,w0,w20,w1,w2,w3,w161],[w435,w0,w20,w1,w2,w3,w9],[w110,w0,w20,w1,w165,w2,w3,w9],[w110,w0,w20,w1,w2,w3,w159,w9],[w389,w0,w20,w2,w3,w9,w161],[w293,w0,w20,w1,w2,w3,w159],[w293,w0,w1,w2,w3,w159],[w183,w0,w20,w1,w2,w3,w161],[w279,w0,w20,w1,w2,w3,w9],[w183,w0,w20,w135,w1,w2,w161],[w279,w0,w20,w135,w1,w2,w9],[w0,w20,w135,w1,w165,w2,w9],[w136,w0,w20,w1,w165,w2,w9],[w0,w20,w1,w170,w2,w3,w9],[w0,w20,w165,w2,w220,w3,w9],[w221,w0,w20,w165,w2,w3,w9],[w168,w0,w20,w1,w2,w3,w9],[w174,w0,w20,w1,w2,w3,w9],[w0,w436,w135,w1,w2,w9,w161],[w326,w0,w135,w1,w2,w9,w161],[w136,w326,w0,w1,w2,w3,w9,w161],[w136,w326,w0,w1,w2,w9,w161],[w5,w326,w0,w1,w2,w3,w9,w161],[w326,w0,w1,w2,w3,w159,w9],[w198,w326,w0,w1,w2,w3,w9],[w0,w1,w2,w336,w3,w159],[w198,w0,w1,w2,w336,w3],[w0,w1,w2,w336,w437,w3,w161],[w0,w135,w1,w2,w336,w161],[w136,w0,w1,w2,w336,w161],[w0,w1,w2,w438,w336,w3],[w439,w0,w1,w2,w336,w3],[w0,w135,w1,w2,w376,w9],[w440,w0,w1,w2,w3,w9],[w6,w183,w0,w1,w2,w3,w161],[w6,w279,w0,w1,w2,w3,w9],[w6,w183,w0,w135,w1,w2,w161],[w6,w279,w0,w135,w1,w2,w9],[w0,w1,w2,w3,w9,w441],[w0,w193,w1,w165,w2,w3,w9],[w193,w1,w4,w2,w3,w9,w161],[w193,w1,w165,w2,w3,w9],[w442,w420,w1,w2,w3,w9,w161],[w443,w420,w1,w2,w3,w9],[w420,w1,w4,w2,w3,w9,w161],[w420,w1,w165,w2,w3,w9],[w0,w1,w387,w165,w2,w9],[w42,w22,w0,w2,w3,w9,w161],[w0,w1,w444,w2,w3,w9,w161],[w0,w445,w1,w2,w3,w9,w161],[w183,w0,w1,w2,w3,w159],[w198,w183,w0,w1,w2,w3],[w183,w0,w302,w1,w2,w3,w161],[w183,w446,w0,w1,w2,w3,w161],[w183,w0,w1,w2,w447,w3,w161],[w183,w0,w445,w1,w2,w3,w161],[w242,w183,w0,w1,w2,w3],[w234,w183,w0,w1,w2,w3],[w183,w0,w1,w165,w2,w3],[w215,w183,w0,w1,w2,w3],[w0,w281,w1,w2,w3,w9],[w0,w243,w1,w2,w3,w9],[w0,w1,w2,w340,w3,w9],[w0,w1,w2,w3,w9,w236],[w0,w135,w1,w444,w2,w9,w161],[w0,w135,w1,w448,w2,w9,w161],[w449,w0,w135,w1,w2,w9,w161],[w450,w0,w135,w1,w2,w9,w161],[w0,w135,w1,w2,w451,w9],[w0,w452,w135,w1,w2,w9,w161],[w453,w0,w135,w1,w2,w9,w161],[w454,w0,w135,w1,w2,w9],[w0,w135,w1,w165,w2,w235],[w0,w302,w135,w1,w2,w9,w161],[w446,w0,w135,w1,w2,w9,w161],[w0,w445,w135,w1,w2,w9,w161],[w242,w0,w135,w1,w2,w9],[w183,w0,w135,w1,w2,w159],[w183,w0,w302,w135,w1,w2,w161],[w183,w446,w0,w135,w1,w2,w161],[w183,w0,w135,w1,w2,w447,w161],[w183,w0,w445,w135,w1,w2,w161],[w242,w183,w0,w135,w1,w2],[w183,w0,w135,w1,w165,w2],[w0,w281,w135,w1,w2,w9],[w0,w243,w135,w1,w2,w9],[w0,w135,w1,w2,w288,w9,w161],[w19,w0,w135,w1,w2,w9,w161],[w0,w135,w1,w170,w2,w9],[w0,w455,w135,w1,w2,w9,w161],[w128,w0,w135,w1,w2,w9,w161],[w0,w30,w135,w2,w9,w161],[w0,w135,w1,w2,w382,w9],[w0,w135,w1,w165,w2,w289,w9],[w384,w0,w135,w1,w165,w2,w9],[w0,w135,w1,w2,w340,w9],[w168,w0,w135,w1,w2,w9],[w0,w135,w1,w2,w9,w236],[w174,w0,w135,w1,w2,w9],[w136,w19,w0,w1,w2,w9,w161],[w136,w128,w0,w1,w2,w9,w161],[w136,w168,w0,w1,w2,w9],[w174,w136,w0,w1,w2,w9],[w0,w456,w1,w2,w3,w9,w161],[w0,w406,w1,w165,w2,w3,w9],[w0,w121,w1,w165,w2,w3,w9],[w14,w0,w47,w1,w2,w3,w9,w161],[w344,w0,w47,w1,w2,w3,w9,w161],[w0,w345,w47,w2,w3,w9,w161],[w168,w0,w47,w1,w2,w3],[w0,w457,w1,w2,w3,w9,w161],[w0,w169,w1,w165,w2,w3,w9],[w457,w169,w1,w2,w3,w9,w161],[w458,w169,w1,w2,w3,w9,w161],[w169,w1,w4,w2,w3,w9,w161],[w16,w169,w1,w2,w3,w9,w161],[w169,w1,w165,w2,w3,w9],[w459,w157,w1,w2,w3,w9,w161],[w460,w157,w1,w2,w3,w9],[w157,w1,w4,w2,w3,w9,w161],[w157,w1,w10,w2,w3,w161],[w157,w1,w165,w2,w3,w9],[w461,w0,w414,w1,w2,w3,w9,w161],[w0,w414,w1,w165,w2,w3,w9],[w0,w414,w1,w165,w3,w9],[w0,w310,w1,w165,w2,w9],[w0,w1,w2,w462,w3,w9,w161],[w14,w137,w0,w1,w2,w3,w9,w161],[w137,w0,w1,w4,w2,w3,w159],[w463,w0,w1,w2,w3,w9,w161],[w137,w344,w0,w1,w2,w3,w9,w161],[w137,w0,w345,w2,w3,w9,w161],[w16,w137,w0,w1,w2,w3,w159],[w137,w0,w1,w2,w288,w3,w161],[w137,w0,w1,w170,w2,w3],[w464,w137,w0,w2,w3,w159],[w174,w137,w0,w1,w2,w3],[w0,w465,w1,w2,w3,w9,w161],[w0,w1,w165,w2,w95,w3,w9],[w0,w466,w1,w2,w3,w9,w161],[w14,w0,w1,w2,w3,w159,w9],[w198,w14,w0,w1,w2,w3,w9],[w42,w0,w467,w1,w2,w3,w9,w161],[w42,w468,w0,w1,w2,w3,w9,w161],[w42,w0,w1,w165,w2,w3,w9],[w215,w42,w0,w1,w2,w3,w9],[w42,w0,w1,w2,w3,w159,w9],[w198,w42,w0,w1,w2,w3,w9],[w198,w8,w0,w1,w2,w3],[w168,w0,w1,w4,w2,w3,w9],[w174,w0,w1,w4,w2,w3,w9],[w346,w0,w1,w2,w3,w9,w161],[w344,w0,w1,w2,w3,w159,w9],[w198,w344,w0,w1,w2,w3,w9],[w0,w345,w1,w469,w2,w3,w9,w161],[w0,w345,w1,w2,w3,w159,w9],[w198,w0,w345,w1,w2,w3,w9],[w470,w0,w1,w2,w3,w9],[w0,w1,w2,w3,w9,w471],[w0,w1,w170,w2,w288,w3,w9],[w0,w472,w1,w2,w3,w9,w161],[w0,w1,w165,w2,w288,w3,w9],[w19,w0,w1,w170,w2,w3,w9],[w473,w19,w0,w1,w2,w3,w9],[w0,w474,w1,w2,w3,w9,w161],[w168,w0,w1,w10,w2,w3],[w475,w0,w1,w2,w3,w9,w161],[w0,w1,w2,w289,w220,w3,w9],[w0,w476,w1,w165,w2,w3,w9],[w168,w0,w1,w2,w289,w3,w9],[w0,w477,w1,w165,w2,w3,w9],[w384,w168,w0,w1,w2,w3,w9],[w478,w0,w1,w165,w2,w3,w9],[w0,w1,w165,w2,w479,w9],[w0,w1,w165,w2,w175,w3],[w0,w1,w480,w2,w3,w159,w9],[w0,w1,w481,w2,w3,w159,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 371) (nx := s15_x_6) (decHints s15_p_7 17135 [2310454798535500518,4633679425540857382,135725914926558724,3919554228090707506,3823104188740886531,11144343750344663893,9503231498997772465,2171264014967616040,16248468352970663905,1538077769477756241,6072275294466936421,11942338227993466894,16752129854247840137,1024640486803509440,13500449572210848840,8134751859806103387,824515458378247195,8481891888133117710,12878248424016033207,13239095658053743285,12325871357195367866,12761706973375830811,17362808119695358650,140208971689881631,2446996914898596383,13453131109369247221,16298775790695679738,23376134839526017,7354630198854259509,6849726905240994897,14039218470017819916,3790528090652254880,1005463404880092767,4267865293148470168,1612719688850279424,2242294824244036667,2360678693598320769,3325097068340505102,14012847619687220613,8355848869018865136,12988864492833289984,8145616531564282993,13189930663692934942,14028926931216109172,3678315730931518320,12761868853377172272,12817456122984861872,793726476357610682,2162257807722864651,89545764595959393,4747375847053271312,5596596597040179,4765109753048076833,2188998329990447131,18311935155826069986,503877456385009154,135879897030461872,12684583032787443984,1778931409163790520,12758716771144437768,1459576073757933076,5404618680414439601,3703660277046645067,1153236288672248113,12686183719919092913,16234087004511474868,10019968979462911152,13033732104405639563,2441248008485868004,16230447357846741278,6994906188385213985,7715199859121610977,1252297912008709809,6935088095209894245,482232072025433617,7510661678616154219,795749597802049798,1018007795035443729,2513327742785861300,3320854285228839214,2189078242319720704,857373884176183371,2162034516177256470,5756301897596035682,16289768471076699744,1612603268941352464,3319270601856647457,14979508982172868898,2312141016080180400,4787471260980832,16213629231796716002,76562457964896608,16582924466156266000,2184781067006131731,12817629814729040353,438555610197266454,1225047371010670849,7358709031348974054,16311494766401425758,2377919166118499859,1288731054358848002,1314507804104319518,194502718195375634,4692411063132008673,76576657880166676,16216953054540450763,1289495229420998992,1013561765321083669,3328689269986513171,4288473787341552401,12947864531786838145,2643919874448130323,3450339474583708708,16455627339217399616,16468307108679450641,16149416554632581140,2180023771464998417,1234570224790147073,1018095064918930914,17502147247202387171,16221492944007521318,2441286753745712177,936223031890665566,424745869614395878,5765543434611134800,16163696119520843310,4251411496770221811,12817297535361332144,15524999069268196103,12899207046637072386,11190887279297764879,3823926495844655200,1089404577144770131,13068803676976131679,1024486814498879421,4286131621552421691,13237132298200955648,13237117277066212275,5404446234798946237,8409547616551635376,12686004320960033567,11394142412090947511,9598015378596831752,375239549759063356,7151098035321245784,9596752318627668246,9685135825092215608,7366546523196449270,2814225726255097395,12353978963600484446,8408344131502738727,7054615520181963534,16299128694354477878,7773809106457854063,7197066672973472542,10378860171075065441,16501441982759634609,4674814140692307552,2185093753515348289,1022564542847226953,10439151594243167568,10455500220516417042,16590717530982704485,7716444164050718288,3536754184638543124,1779292518477284499,3823891301780218686,7417802648205734675,3738422088305034257,3827517684519605518,3536203204000822035,4270557549205078787,63910283928187166,16362486824246655761,3038387340631220496,12876935585631709790,10439907856909815106,1945667593479336930,1171008158376348493,2355911677177636016,2369089296022037003,2383577568267420690,1383135119163788832,5422335127644414208,8409547907184266737,1156880279188608065,207572270280544513,3472594300290866704,1309178281241485537,17387000673962299716,16246437784440629517,1518090078786824994,2612336283134507185,16285318833572552974,3738422595315441936,4741142430693203475,76576657628508436,4475646849315490763,13177565817392390539,337771072639540996,5404489979752303390,93196462067822640,545181493492113563,16089987090617478062,5436091123274483856,103306487061022539,11169098011287158800,12252774476386722304,1018986880450628361,8042584655677894176,2309820767884316824,3697543264226786848,3460559881442025624,11394353691919453699,49733774209851515,9454468490867159732,5828517763305476105,11592353526571140368,1311439380685709833,2175274982035165508,18316949270014464480,1216866906166853888,2491053685624147969,12731723015985439401,8070747405801403392,12210008594604756481,4806101667415104160,12838604781922550242,3472243143781526306,16221440158593049214,3904096951651607329,16330792304251363858,12876935585631178404,11570322359254651202,3110650383803455246,696529484211663492,13898182340789689093,4675332395086908942,153931919980243755,12899912283841024226,16160045766409323287,9571386697588770,9646833892084191369,5827781093319641096,410705148444880901,2320198671270872910,148063538184724992,16179353245904273650,8073196123385421938,1007057835349106832,11664481848299385049,8030014531462623247,38092612293691225,12747307285041573895,530205404730228922,9928240492533653640,2351124257342720034,13478862196290821672,823887885150266203,383910003455761415,1084825042397752556,3693345388463610256,17910093733093421060,11591994962530229105,217773714169269750,590957113539517699,16177484583170762254,2382138289342870048,1028820865249358910,2265858654691115447,3117249615874716168,9198664637481476,410490700479623396,12913798281996283952,288303770446863883,530018187449731851,3472522084388711182,6571696382755748528,16190442518692643296,27692303710751408,49733774207881761,72075190003217076,6968770009305179662,1360296407713626080,9646796303591314912,8897705549468934184,217070997449540993,3677786169736757534,3316444141285571376,2315659741151446242,1394708655649071134,13141627829437587973,13866778897578592005,6829627883417310654,2268620132635823813,6735993094073204429,6703520483949675312,461405670247293021,1010911884972421195,13196259589937308546,2919004232186258055,16312774612824210354,1244368097446879761,3684259106423653396,7350268285768700194,7124852981898432608,8143656022443159566,10685195080621555763,7197089756487758560,8022466028335685910,6972127609927056924,2265050239860125921,2121007972141536049,3463780460617676094,12484281860253365009,17010392889392832341,4630002996865929708,12700173146431435232,6701638696233869059,590589692307583744,49733293054569002,2742167714616488628,3073392285925808430,3116503084174453144,16288958972558189611,16285612227679224132,2531906035893932545,3002370508766359571,4806097452229856011,72143519390827008,4643334636335980578,1157671467324546564,16285316282075644016,49733774210019510,16149380574979732148,2311016083410136608,306315230615494686,2162326032804348462,1432163588789842482,72076578098193073,16160044327021641998,297851110965512129,1167277910662606912,2463785664647405792,1297338114576089632,12687167998310486273,13898127005465865998,626017256937168391,4220012698740461584,9162557495224893584,16281015168966150131,9160040695610597916,1034333537734633216,7355884063100868659,13525805137575097105,2184579112825270021,17358426715363556177,1004779583648942861,3409436983019431403,13092669332011544914,8643817266269909296,4683767434678994914,17448497670195651584,11099152727370948434,2199727520650135522,115983045707572783,13897973970347553547,3409318926967637306,9151385856773575554,9982354971455619831,6345106357718901496,13296869911406575861,1364924207880597937,18122217779250567160,37206505128733965,4612829514833102907,15563454613694903224,17345562149928685791,13184279783681823111,2173086947446289285,1020098473299029546,13092668776398072503,6589297078331973157,3482859936031462197,14899407521342428595,11942338648166059662,9825503287007881640,15400132816786228016,413123606392571349,1090028411671474278,2171917286952882417,1275729803579865727,16289784706070880512,2951281785539896049,13510520913829507915,1441224123425440449,17632913189896063931,17705263924988358530,5767453083650199376,6133146250038347088,4825695929461199073,1010301927290831104,2441196502481109477,14195911267044561547,23346029308080388,5255828172125252615,144854201094975232,793295013547608050,10451178019119761674,4255903521780398336,126762428238299519,2025609348960428482,4275388765124672008,9490127298292332603,10320981569390753327,2178508627490485175,1007274951236450447,2435197580139569374,13327496615111463369,4479095910711656930,13970978534942994439,17476482370180395236,14479728045956673293,18315942429286936351,9155389848179441906,5476507990645747573,4674470877651011440,4287683287132987274,1006711806883728888,9725715869730977951,10321053037680113723,9491581465665844157,718324269407243919,3022761832639857055,11484211982345822011,134891935288635827,2160322503998392825,937275397303814592,1021630551768972840,16760304352064635424,8072801219525500448,2160557505751711970,9503274653730830081,18146973713438802034,9910640964920271592,9737487044429451054,2157575515617101900,16117346355630591041,509433602653210129,2481485770097887135,11459955617972648071,4541889037287998657,2158574498548544706,10565377607363477457,5510419255111067536,12713768363933958719,1954039725679452785,13529292254234787004,18314945321784959601,1437178768103438080,1955476216411791839,11504998655156686706,3182949045582372395,7724825176910875,8102058213190402487,344244408881477344,11457264067143843916,793226287227340668,11482892206751182882,1053638963099799325,3391406105091239958,5805105095818673710,5789623956595019344,2710542521833956832,13670183540173578886,17326458413142598645,9508191800685764611,11462329692202205728,6358945788998283621,2315888710139781023,2782945431232076579,153222572276916262,6455083304364478032,5772522156480095765,5909319891401684766,2159827569067790343,13497480846245753107,605186958999624437,6125177078074639760,13065422023198682960,6413270115403102037,14196841430031880420,504882827489251766,6437054476789811519,13971598392897669909,6188371527666193665,7714664074627703070,7375089752520086753,382823567951548424,2157712108829783310,1807552101949067667,3593615971291214182,7708103570666222877,6162724849264449877,4748248604845650353,11166410355330102299,6161827647776184661,14047102635867199665,6615009790275225185,3700764502184500053,4545692322623605295,6565777325978029660,1490440633336462549,843083194188435214,16212109841564696640,6583035581835487984,1025589286541344717,17294861470738398751,376959987072646121,4746718088126282555,4315004147157959112,4746512653010682335,4281797812600827914,18012111778701116336,59705664336771899,57129249903886815,4257341939607628859,913952899548113648,7800353317700634208,6032223929765834555,3797364827131134901,14100835768608030787,13470353619279545276,346790029906955951,459437547928105915,2531269746570054926,1055408163436242259,6064988881542650261,4544458245501834587,10329274004473348337,8439167589214913036,147223712255778291,5899450157264506914,12982517909183732122,13525912492912145845,11459213563255959669,506006384513410567,9454631565391385870,2019108051303686400,802310058619387472,2013915031643766544,1712281644577204003,6557256842357234957,410731052179128411,4570576309739255504,411428851701317652,10439907859044302288,2379622412697083993,644766332168591632,1508718240394772706,9326992628477985762,8574924558831784167,536209925381845220,8074347024504353751,8134135216809868558,8134071351292153634,16081002158338483279,6152162509590578017,11093540125503728492,4901803298311790815,34002071998417567,2071302573767198897,18208304857394194673,14629873558103217693,18248435120242339857,290137786022907891,256442878396927492,17326439349351408670,5787213825737425123,14220115954433564896,6162541674074407043,4358340983372384316,272478225433149244,296676290582154688,2165323090152896576,17298409697287610546,9232381622969467051,217026057881273791,5980950319978775813,3350924702004961589,4394106478563752789,766243064967330620,16164864188836611370,426698828467138643,361700864199361872,6161100257263709701,16558592374992799995,16070282665933127426,16937931291690097,23908140538119109,4359652229071373263,7350877017069519616,14726225118716244800,13262254294909884384,2306544552575564675,744747861791614208,49735309509845082,514122888484258315,2162306198868461598,1131213237308629755,12685373976577344719,144226182379667664,12684426490522836994,16172573460921877170,517358851683647520,558180306843824607,5621340256112149176,4901090710565207987,1205822173068132416,13537913873863327671,193702123170844431,13813470256917679166,792708318841388855,14920354916483117067,383409935251303939,16070301476326409534,6404212130038287729,3339947234221379664,9358470258666970608,16080135386560327760,602620368323445633,13836117731092229360,4345420375618547795,14748739883816243168,13859021155328862176,144693552902135299,16177739659889223694,9358231544873357185,9358249158876594728,9249536979945774857,44177140471615712,9261054989660193282,2810281360676585952,9358700056589557874,9214488947129643232,14964907197560736624,18305092821939203593,16180572526020897541,16072645439933911087,2163135542520516225,361701256565997320,1949496790643247504,360763076254909776,3476426003960889424,41728981246215472,1197958600669728257,2166233486648547854,1153732317207138320,102175476944015361,651154996704841729,6948982792479117337,6958588150571468128,1216001646351222368,14916362393030352640,851027436003287392,10511213040795718928,17549439775263989,7047949064307546457,1953244684363326821,1968552541356904449,10377390450169149711,5993435157067043221,1264257317882188627,3321932835707686928,1225064929540575248,1159307471915847936,361696448896631040,4702916968777122276,1153236256470139150,18091773410492498996,72105979862383616,3841306287149747969,4900193530559868976,2163522640731025632,12951452993792639855,14700309973557644483,16149363798800625632,3029271083294908442,12731846161406964259,1010229107171177472,617003534852686338,18095710147297806382,12835786759685014018,11063406889700297472,792827706096593418,16211568550143016971,360548498074829008,360571165578879056,16163510335038091397,16155259659327243792,2810284345945874464,12415870678817704306,9579965703823351936,17364525771779977440,2163346369632252140,1013225266704871675,1216118069481178943,65634288730640608,921796242738514686,10378952332611289726,2369025474269577696,10498419146099786240,8133641780719001097,16153293983440732128,10092283107360146682,1948579515176345568,1166435602528301024,18303385361325235936,287671825333259264,135410345948611041,10093408995910943086,9214385591386398688,16455595466479764144,4746827272875482625,4674814341604827166,15999512850443973600,16184650673780208823,12201717269194125945,4842520106008532378,8924862586469831656,9834598776418376346,9834528102286438403,16660846351583267963,18494067755201712,15842387030997776148,12878239636482653051,12356658258341731960,12731987600880960379,2185901114630306576,4702916968777126372,3765926148543340814,12695101996401958420,630521629745287426,4819133673265578219,77093430308707905,5766107189582502064,1297125000973668576,2748603289544786306,844793296627763304,1329161168196270001,16119787900585907809,7353904648297586577,1247526805489881096,6566057636930581979,16263981892114535680,10685072154374259792,8447096999246106625,4733759372949540869,1825377658016629172,368651289431008657,15804538869796392987,2157747430640956672,8908385161580713290,8799455015467765723,5860738260876743957,17915846386152443419,14199272268784580365,1825440338143429093,6318929270844634513,16560287347094720270,12804034713664967890,18161241569801122621,18158791718761554244,13569305686736756480,18093253032134583,4615542270656839899,5552287867822461408,11683236894121374176,1202656378329637674,395038420747072180,361733073787224115,795767627408608773,4686852042072990258,16680060946964818731,460739847358805936,8105079797269455630,1155229762060636384,394998543199572326,13237059911345511760,13837225432049474615,1250885449566048261,8897706019145153403,6655194879697354844,12714986346095970736,9080383070281625097,1153170072083824683,16289801387573845537,9088545583408418863,3697465922286531040,4975973191933388053,3266517372357660676,3459609286116284940,4686011217771444224,56359926729543216,3706465792680803102,12683337981344367623,3276169777454035168,13596414614239756768,3459609810631852728,796578857220266752,13892123468437179150,375262250740622080,13903650553511063797,2821262321326895842,18090809435127424814,10455479511340611520,5765140868601635157,2158637094304532254,16181443701793480938,361783588196517204,6146860731569877806,7351287902548103392,2163135539702683104,5692943626384244757,12817232381816016382,6180924353901690962,1274994844659912985,7672066229666277,10455481791031349077,8533908103516984,13065203447225540693,6143811848737239313,4490092011158866769,75999755221621519,6935548627403354139,16496915168043474438,368736634953191616,3315687553360409390,2513074291980951611,374653096317574944,5827747941187610117,4598187322260718928,14122580436259569698,3687885973255618608,1009023783084027916,2548853843129704701,154285679827623950,1010273018034790914,16172461592472997922,16160049076795387920,1139427012498219123,1018990148414633742,1017813924469563179,17450076589425303776,17302832116367755077,1443038651884227357,16172672658532249724,76002918734278673,10147999806277057550,2453906603714216287,691037150632272432,851888600470522635,8483837153771554,16193819589063226115,1382922503833387040,12876953177841903904,1945570569894306370,1914065167807349168,3679968733621654275,491138756831348432,1289155462322785793,8939086712367001616,14628044593076375776,12116799912551923732,4806101736134615690,8253603775605410248,1805978762879277115,516744360037485020,8136441607691510384,9760473757193538322,16326158547043875800,10455607912486283408,1923291619705035144,79254007181271061,1255122284834397728,16145598934227673273,1255943003405129489,797326310200905879,6858420389227135152,2482628261201584133,12682418103818331063,1153451177390050835,2162077477381028654,3472868439750616130,3315124432534888483,3203383933042705179,1011902816220033072,1432193064698249473,3099233970018080240,13452255678354207712,792689622424141502,12889331825091207179,6528347139969515553,16336034782042083738,16941963341283542096,2338304446764659167,3706992895760354448,2377924663728352069,12808764510735615262,16149943734613249569,2441054490962894369,3706537263908264734,300623264270430687,6845520009694851136,12106382701522950,18094886311235423751,49733225940271584,4612932871875730222,2166495166857082592,4072137152075784208,3116784559302779682,10608557275390833707,12975064801425400802,11678148436131201714,797878913056585002,16322485565166141707,2905477901258071537,8498823032920402478,16221439630108967391,1288611281411904033,13213280154859466782,2491090558220517441,12732000565339890297,7716704756146811920,1253711407974785249,1233459709846626611,2484028813795764738,4614794349275684903,1160450965569284907,28714717143900640,279787355918442547,16374526454823661872,9081050176945516800,3544793198409620993,3072019135757750273,3110582940839489714,795766262401212420,3110650383803001378,16289555999686136356,76807751096508417,17359970292468023312,76006768689290269,4900421345630748900,6922053726565392390,72075267295884294,12290571331741360654,16336442756734957609,16285615583899239440,1289718403788054784,11606874012168623713,16213241314192265376,280922261769093376,6994107887285035294,9305349843205493022,1849449072717620769,16250160820234805432,1809714895879476915,4842520105199022481,11574557492033638656,16146302992518222304,72078348447385184,795748451413528846,16315149536979968017,4904987527615689489,16077307519040577057,145288653438064577,306280419457441312,12829385375613367778,3002373876657365792,1255119096794712843,12290853430127276210,2606224372383396393,1203036287127380254,12258818675397628691,2307016373912144674,12291073392614968075,2171908385091029801,1441504884152209409,1157426070605926416,2157506865003565180,506374586976436348,10993568225786323246,17909722769811972328,2486235972249361437,16311494785581849271,16289838796808261136,2369190421944603157,9378895631619061544,1629210086305374876,2450403678312493419,9755108787346022411,9262991697443390848,9872050796013893755,1046806038640001159,9507627131586115669,13969885675358556384,3472332214824460045,603274765815263696,3496472136279712270,4901249003177631984,2173762935862600672,12261237689043288616,3821065784301856808,6417793643728864645,4842520106033494067,6186673883373954437,16115456892968008667,253099778483396817,4268154894081745200,3060895079347223515,248600366928748411,12732028007934597936,8626572233665891088,12819367883468143374,4734127872526497210,13454424382815015348,3037997314304620474,14522016538269590041,1550774556295227273,12817618242740227605,5861530920813674822,1445115886888587489,3037152488153891099,12781530618901439078,16606511742650621542,7053042798117150224,12766365819601641654,16266550921661638162,7016855621927247349,40785655035351318,8133239133043752985,365129605554924317,1153366021075449093,5827955206344553779,16598317239075979743,6224504473771191824,4403941212320721686,10685130440221521169,3698354562292321845,1949843364913897297,1386566823916556612,1243347407611311411,1138341637815251219,4265774231512298428,16651785874376286995,13866886996540003344,8175125636427604231,2441286410137645607,3756760967588942387,16230470887065854478,12739294881977000193,16279131481534745356,16937501363869193281,3537423592866280673,12990370664235954291,8580150996188923673,10736669816196819377,459370674204662032,6128841985410220852,3682962861510951001,1033591869281494544,16080838754624202075,15122988079862326481,16085630515173782453,3677245233207424977,12746234248323753488,12164749971416265653,3707787102622916082,13020157533954977979,13020200139912921793,6610082999850558651,3124138437885250395,6592121188477852507,12746536162243402547,13093566152638050748,1034609020259581630,6968166615051710950,3124957000778014902,17925699937532717841,16586216541987646749,1145706615853201601,6989606493990575632,1635206328989389153,16240373748825450030,1591615746446843501,7838055632412468926,16221485981473300958,15122960091228393775,5756036743653264922,3761034683901877809,1144826972549169633,12745516240918027792,5246340316669234754,2180271214684397854,16266190351400583649,7717200058815676497,1361865093882642864,6124988131670316139,2166384274780229859,15122829244600750901,1217758681247325724,16240228085005398379,4688723663201035857,12777009241110683220,5900050731120139800,12687960925810852067,9080383070281625097,2525995061392498731,144680349434249778,3315845723849770210,3552779496264360739,229690590953865521,3522410848217735170,2586031566564163854,2441232533409615410,1382922973345878304,2171052998588240866,4477109244601164305,16239461162305857505,6993563422918016545,16289816862644187414,1311249194230362191,16527667349656298110,1217025300515462673,1267796365042390398,660095201736464281,5830482623337668894,1514382839461382921,16216067068370362592,13013450949410794128,12889674735974146742,1588469630005943830,7001707822565287454,2010415278517206814,72339179341668608,85113058003796240,1153220576073682961,16180598759583781350,2162024693840838242,7355187479031373841,1155567549415235056,72354466489282784,1830310711413498193,7732141055948206187,1589858981064560865,12686105128666353174,4473497288573000454,12796530900445758725,2161412722440280838,18229110156351758829,1153202996731879903,15623286234910097680,5624997034382594056,16180598725927637008,1296491338690215442,12755849025727369701,16144861162098397441,7716549491967066129,5787143573372693249,7710192323683332832,2186235191783063985,5638982897992405476,4734432297088654097,1289181030502228254,4187767364450783248,10028971016981585472,4683763283753047268,1289469930501046558,16434449083072177182,16482120389496614417,1289223639896694289,4747178844438683140,3315430958569627201,16429945096936346079,10502763778492345089,5828037309879945501,4842520105200989153,10489188442889590449,3693345517495078416,14506623895700450836,3693345390894777149,4473514881765940756,991689738404499819,1157498994958539929,6188242760711200848,4908379215823496222,4846402194198564417,77370515359929396,4453427335811120645,7351581073056793392,73482579143246848,233563832978563089,1216934252950134025,16434034773238866244,2186182257922008083,16221492036477272545,9084235986666135032,10838279764561694944,11024899978084496348,1216045773704173062,15895007456821055504,7730870104126017587,2167662237064630499,1175528660649828608,1613855338381534869,1553201191133295769,16099877453528394542,1121667952858645217,6967034599916556538,3320016269119546158,2184180910770090470,16581718775415838238,1216061311509274133,10838212855127846766,16281908297766737505,5866798401481021105,7357024243023012177,1537382354277965393,1289455909292043086,12889690677237606686,16235847268080234006,11479488403793371474,16220583436151560550,16275848633596647098,11664266928373366294,16221492861113933304,8003267833798701151,12903676810741489247,1953173616324579761,1954018740529062929,13059899144290638609,17987904526869311000,5240467242862332701,679492958996652350,15422031773144453145,3473471607225245713,437748088045633603,4904670044004685341,9085645977705075985,16437609636561736164,16464616960779219986,1153732139339251217,13849440838020825104,1216045790114350689,1383046097425793296,2167413676650292764,9085644267786867029,6800894637534765541,12817559433096619489,16221475361216783894,9084011224062037569,4747149442436436452,4638641595367874862,6054017886771560734,3687907418048779028,6144128417229255761,16265944211186073924,2169539912555109969,4935400803941617892,1014166427446358753,18334400184481549891,16433099239101294349,76609647523855888,7929328073268199681,16213241100618305764,1013327706196317680,1155421652599706688,12754497472802390785,12902253284833296649,1135157726307614985,698077300091053102,12756921009166727601,1157707269107876121,1022387922344632627,724517749756269633,28711766449004042,72122465562869862,16212987125977845249,4539911060132528898,21972677696744207,16455592167636730337,568750144670794496,4470300780715416478,158505939913289778,4614794378954580112,1161419493886667563,2473619971844989008,144678267731845632,2381896996016566869,1324689495535124754,9371440141335794274,1261317486050741121,16252327858067071339,6915011143612171508,3660885623525056018,10376912705826288176,3116503084173823648,1158519178551211051,8363257295490019440,8497171892797474,2157352728462056199,6559226789141831838,7268936481596563568,1010814095376715270,8133521899740229755,5620899017677366784,16361021505787663153,1009103214752043024,18318075307897131491,1153168894959026435,1432728728921706497,16289869634892665190,2873646352504660243,11394636464175383806,3537121270641537329,6949021313472143891,16320502313873695262,3594468645979430423,11105339992687391358,3112606513169039889,6787243570975793963,12962377952164476897,71525307434347314,1433022168641180131,10496767041222796254,12802628330403707147,12732004629602265880,806832701711758352,1374442387077136897,3537243968467959822,76562386623926577,2355578455667185088,12732127774905023139,1211779192089392144,144743979326445233,12763783171897603273,1781948677746692654,1779221816415031724,6643111892404527467,14263282710882246400,207457711956253696,1178817277308436752,80504184131132176,792916169057042704,15929792701678878987,9086487580337069148,575898214190678787,16144869958191419547,11173677634431856657,74795038851209649,1268635976093925967,2966095385281101979,693740800334446089,4975961934744576176,16285594618586730068,297243280012272128,16293472467657220340,3110651483316136601,8301453646037657732,12731746532571758596,11957060038091098880,1945678195871911431,19144697716096688,121844215195896587,1420921541537018376,2397097256388919897,1153241673786672146,16265926630805037004,12876120162636272048,12804296832598520081,81969361215300161,13164269885681507088,3751978632662333105,12772213023698922563,13898514359070548152,3103737817116454418,13596383428818285025,12759596256251294737,16220573990708252848,72389664002081200,80518206612111585,72356664975568400,1013314181833339051,4907545974501540096,5035434273839952075,16215140686954710033,6775353408173575744,5135399919193534836,12220656264892269024,2606224367722109352,17428928487512770622,4904386867984269744,12700155536288792800,6845519941042438320,13835814704737726587,68080882929479688,12731705840709460036,144590293567451136,12703252334765023266,3543264469498118420,1216174970812764977,4451231955158125342,12817573373766876433,12762269830198925496,1382940553490141617,2166707641119715505,12758745035705422107,16433266205680291394,1153236245210537473,2181396152513991140,136282547672045024,13709485161251380014,94020343142810288,140138258814206224,16160049061587972113,10818317969648640016,3110650408862747050,16285594600333119876,2310347915333263872,6845753874680382468,16158375474018393645,8578811937008221298,140138736058893281,504858361231052807,795757979677884686,1485644860360436545,16221527023095243073,9089074668368281679,4806101736134646441,5040459398529487330,1459470505073578564,4675092732843131700,1216617526931374609,8277897664240230963,1153222840067031265,4901129161342586882,16933652252043772160,6783619369323848705,16212977642589270035,16232114383423070499,558570728643801089,14632552397194396129,3617310177314805707,306310685768290851,3459295579816866606,287726667190887454,16081211189050097988,18310705757644780529,2162858121505106700,2164455091173825335,12700397533772411108,3976119937281753264,4674906840118293323,16144009401282610948,254064]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 1000000 in
theorem s15_n_7 : 641 = s15_d_7.length := by decide +kernel
def s15_p_8 : List (List Nat) := [[3,12,13,4,9,10,7,42,0,1,46,6,43,2,44,61],[8,56,53,15,66,49,35,16,38,40,26,63,19,84,68,62],[67,20,47,69,55,52,65,58,28,45,74,82,34,79,76,85],[51,71,80,73,75,100,48,90,103,132,226,310,133,135,136,137],[204,227,228,276,17,384,89,503,607,682,728,130,131,140,155,180],[181,182,183,57,184,185,187,188,191,192,197,198,201,5,239,251],[252,254,256,257,258,259,268,269,281,289,291,303,341,344,345,348],[349,355,362,363,364,367,368,369,371,376,377,378,88,426,434,453],[456,457,461,466,467,473,481,482,483,491,492,493,494,495,497,498],[499,501,512,514,516,541,546,553,593,598,605,606,665,670,97,722],[726,759,139,141,143,144,146,148,149,150,151,152,154,156,158,159],[160,162,163,166,167,168,169,170,171,173,174,177,178,179,186,189],[190,193,194,195,196,200,203,207,208,211,212,213,214,215,216,218],[219,222,223,229,232,233,234,240,241,242,243,244,246,249,250,253],[260,261,262,263,264,265,266,267,271,273,275,278,279,282,283,284],[285,286,293,294,295,296,297,298,302,304,305,306,307,308,309,312],[313,314,317,318,323,324,325,326,328,329,330]]
set_option maxRecDepth 1000000 in
def s15_d_8 : List (List Nat) := [[w195,w133,w0,w1,w2,w3,w9,w161],[w195,w133,w0,w2,w3,w9,w161],[w150,w0,w1,w2,w3,w9,w161],[w151,w0,w1,w2,w3,w9,w161],[w350,w133,w0,w1,w2,w3,w9,w161],[w482,w0,w1,w2,w3,w9,w161],[w133,w0,w1,w2,w3,w351,w161],[w262,w133,w0,w1,w2,w3,w9,w161],[w262,w133,w0,w1,w2,w3,w161],[w262,w0,w1,w2,w3,w9,w161],[w262,w0,w1,w2,w3,w161],[w348,w133,w0,w1,w2,w3,w9],[w348,w0,w1,w2,w3,w9],[w133,w0,w273,w2,w3,w9,w161],[w133,w1,w2,w180,w3,w9,w161],[w82,w133,w1,w2,w3,w9,w161],[w325,w133,w0,w1,w2,w3,w9,w161],[w26,w133,w0,w1,w2,w3,w9,w161],[w133,w0,w20,w1,w2,w3,w9,w161],[w133,w0,w20,w2,w3,w9,w161],[w22,w133,w0,w2,w3,w9,w161],[w133,w0,w135,w1,w2,w3,w9,w161],[w133,w0,w135,w1,w2,w9,w161],[w136,w133,w0,w1,w2,w9,w161],[w133,w0,w1,w4,w2,w3,w9,w161],[w133,w0,w1,w10,w2,w3,w9,w161],[w133,w0,w1,w165,w2,w3,w9],[w133,w0,w1,w2,w11,w3,w9,w161],[w133,w0,w1,w2,w3,w159,w9],[w76,w0,w1,w273,w2,w3,w9,w161],[w82,w0,w1,w273,w2,w3,w9,w161],[w0,w1,w363,w2,w3,w9,w161],[w0,w1,w360,w2,w9,w161],[w0,w1,w273,w4,w2,w3,w9,w161],[w16,w0,w1,w273,w2,w3,w9,w161],[w0,w1,w273,w165,w2,w3,w9],[w0,w1,w366,w2,w3,w9,w161],[w0,w1,w367,w2,w9,w161],[w134,w195,w0,w2,w3,w9,w161],[w134,w325,w0,w1,w2,w3,w9,w161],[w134,w0,w20,w2,w3,w9,w161],[w134,w0,w1,w4,w2,w3,w9,w161],[w134,w0,w1,w165,w2,w3,w9],[w274,w0,w1,w2,w3,w9,w161],[w195,w0,w1,w2,w370,w3,w9,w161],[w195,w0,w275,w1,w2,w3,w9,w161],[w0,w275,w1,w2,w3,w9,w161],[w483,w0,w1,w2,w3,w9,w161],[w0,w374,w1,w2,w3,w9,w161],[w195,w76,w0,w1,w2,w3,w9,w161],[w195,w1,w2,w180,w3,w9,w161],[w82,w195,w0,w1,w2,w3,w9,w161],[w82,w195,w1,w2,w3,w9,w161],[w195,w0,w20,w1,w2,w3,w9,w161],[w6,w195,w0,w1,w2,w3,w9,w161],[w195,w0,w135,w1,w2,w3,w9,w161],[w195,w0,w135,w1,w2,w9,w161],[w136,w195,w0,w1,w2,w9,w161],[w195,w0,w1,w4,w2,w3,w9,w161],[w16,w195,w0,w1,w2,w3,w9,w161],[w195,w0,w1,w10,w2,w3,w9,w161],[w23,w195,w0,w1,w2,w3,w9,w161],[w195,w0,w1,w165,w2,w3,w9],[w195,w0,w1,w2,w3,w159,w9],[w76,w0,w1,w103,w2,w3,w9,w161],[w104,w76,w0,w1,w2,w3,w9,w161],[w104,w0,w1,w2,w3,w9,w161],[w143,w76,w0,w1,w3,w9,w161],[w76,w0,w1,w2,w285,w9,w161],[w72,w76,w0,w1,w2,w3,w9,w161],[w72,w76,w0,w1,w2,w9,w161],[w72,w0,w1,w2,w9,w161],[w484,w0,w1,w2,w3,w9,w161],[w74,w76,w0,w1,w2,w3,w9,w161],[w74,w0,w1,w2,w3,w9,w161],[w76,w0,w1,w180,w3,w9,w161],[w325,w76,w0,w1,w2,w3,w9,w161],[w26,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w20,w1,w2,w3,w9,w161],[w22,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w135,w1,w2,w3,w9,w161],[w76,w0,w135,w1,w2,w9,w161],[w136,w76,w0,w1,w2,w9,w161],[w112,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w47,w1,w2,w3,w9,w161],[w137,w76,w0,w1,w2,w3,w9,w161],[w76,w0,w1,w4,w2,w3,w9,w161],[w76,w0,w1,w10,w2,w3,w9,w161],[w76,w0,w1,w165,w2,w3,w9],[w76,w0,w1,w2,w11,w3,w9,w161],[w76,w0,w1,w2,w3,w159,w9],[w0,w184,w1,w2,w3,w9,w161],[w0,w184,w2,w3,w9,w161],[w485,w0,w2,w3,w9,w161],[w0,w135,w1,w2,w180,w3,w9,w161],[w0,w135,w1,w2,w180,w9,w161],[w136,w0,w1,w2,w180,w9,w161],[w112,w0,w1,w2,w180,w3,w9,w161],[w0,w47,w1,w2,w180,w3,w9,w161],[w137,w0,w1,w2,w180,w3,w9,w161],[w0,w1,w2,w253,w9,w161],[w0,w1,w2,w395,w3,w9,w161],[w0,w1,w2,w395,w3,w161],[w0,w1,w2,w396,w3,w9],[w0,w1,w2,w180,w3,w159,w9],[w0,w152,w1,w2,w3,w9,w161],[w0,w1,w2,w31,w3,w9,w161],[w0,w1,w2,w375,w3,w9],[w82,w143,w0,w1,w3,w9,w161],[w82,w325,w0,w1,w2,w3,w9,w161],[w82,w26,w0,w1,w2,w3,w9,w161],[w82,w0,w135,w1,w2,w3,w9,w161],[w82,w0,w135,w1,w2,w9,w161],[w136,w82,w0,w1,w2,w9,w161],[w82,w112,w0,w1,w2,w3,w9,w161],[w82,w0,w47,w1,w2,w3,w9,w161],[w82,w137,w0,w1,w2,w3,w9,w161],[w82,w0,w1,w2,w11,w3,w9,w161],[w82,w0,w1,w2,w3,w159,w9],[w410,w0,w1,w2,w3,w9,w161],[w486,w0,w1,w2,w3,w9,w161],[w0,w487,w1,w2,w3,w9,w161],[w143,w0,w20,w1,w2,w3,w9,w161],[w22,w143,w0,w1,w2,w3,w9,w161],[w143,w0,w135,w1,w2,w3,w9,w161],[w143,w0,w135,w1,w2,w9,w161],[w136,w143,w0,w1,w2,w9,w161],[w112,w143,w0,w1,w2,w3,w9,w161],[w143,w0,w47,w1,w2,w3,w9,w161],[w137,w143,w0,w1,w2,w3,w9,w161],[w143,w0,w1,w4,w2,w3,w9,w161],[w143,w0,w1,w10,w2,w3,w9,w161],[w143,w0,w1,w165,w2,w3,w9],[w143,w0,w1,w2,w3,w159,w9],[w412,w0,w1,w2,w3,w9,w161],[w488,w0,w1,w2,w3,w9,w161],[w489,w0,w1,w2,w3,w9,w161],[w83,w0,w20,w1,w2,w3,w9,w161],[w22,w83,w0,w1,w2,w3,w9,w161],[w83,w0,w47,w1,w2,w3,w9,w161],[w137,w83,w0,w1,w2,w3,w9,w161],[w83,w0,w1,w10,w2,w3,w9,w161],[w83,w0,w1,w165,w2,w3,w9],[w83,w0,w1,w2,w3,w159,w9],[w320,w0,w1,w2,w3,w9,w161],[w322,w0,w1,w2,w3,w9,w161],[w0,w323,w1,w2,w3,w9,w161],[w325,w0,w20,w1,w2,w3,w9,w161],[w325,w0,w1,w2,w111,w3,w9,w161],[w6,w325,w0,w1,w2,w3,w9,w161],[w22,w325,w0,w1,w2,w3,w9,w161],[w325,w0,w47,w1,w2,w3,w9,w161],[w137,w325,w0,w1,w2,w3,w9,w161],[w325,w0,w1,w10,w2,w3,w9,w161],[w23,w325,w0,w1,w2,w3,w9,w161],[w325,w0,w1,w165,w2,w3,w9],[w325,w0,w1,w2,w3,w159,w9],[w38,w0,w1,w2,w3,w9,w161],[w424,w0,w1,w2,w3,w9,w161],[w26,w36,w0,w1,w2,w3,w161],[w36,w0,w20,w1,w2,w3,w9,w161],[w36,w0,w135,w1,w2,w9,w161],[w136,w36,w0,w1,w2,w9,w161],[w36,w0,w1,w4,w2,w3,w9,w161],[w36,w0,w1,w10,w2,w3,w161],[w36,w0,w1,w165,w2,w3,w9],[w300,w0,w1,w2,w3,w9,w161],[w26,w0,w1,w2,w490,w3,w9,w161],[w26,w327,w0,w1,w2,w3,w9,w161],[w327,w0,w1,w2,w3,w9,w161],[w26,w0,w20,w1,w2,w3,w9,w161],[w6,w26,w0,w1,w2,w3,w9,w161],[w26,w0,w135,w1,w2,w9,w161],[w136,w26,w0,w1,w2,w9,w161],[w137,w26,w0,w1,w2,w3,w161],[w26,w0,w1,w4,w2,w3,w9,w161],[w16,w26,w0,w1,w2,w3,w9,w161],[w26,w0,w1,w165,w2,w3,w9],[w150,w0,w20,w1,w2,w3,w9,w161],[w0,w20,w1,w301,w2,w3,w9,w161],[w0,w1,w301,w2,w3,w9,w161],[w109,w0,w20,w1,w2,w3,w9,w161],[w109,w0,w1,w2,w3,w9,w161],[w274,w0,w20,w1,w2,w3,w9,w161],[w0,w491,w20,w1,w2,w3,w9,w161],[w110,w0,w20,w1,w2,w3,w9,w161],[w0,w492,w20,w1,w2,w3,w9,w161],[w0,w492,w1,w2,w3,w9,w161],[w293,w0,w20,w1,w2,w3,w9,w161],[w293,w0,w1,w2,w3,w9,w161],[w0,w20,w135,w1,w2,w3,w9,w161],[w0,w20,w135,w1,w2,w9,w161],[w136,w0,w20,w1,w2,w9,w161],[w0,w20,w1,w4,w2,w3,w9,w161],[w0,w20,w1,w10,w2,w3,w9,w161],[w0,w20,w1,w165,w2,w3,w9],[w0,w20,w1,w2,w11,w3,w9,w161],[w0,w20,w1,w2,w3,w159,w9],[w493,w0,w1,w2,w3,w9,w161],[w494,w0,w1,w2,w3,w9,w161],[w0,w1,w2,w495,w9,w161],[w0,w1,w2,w496,w3,w9],[w0,w436,w1,w2,w3,w9,w161],[w326,w0,w1,w2,w3,w9,w161],[w0,w1,w2,w336,w3,w9,w161],[w0,w1,w2,w336,w3,w161],[w0,w1,w2,w376,w3,w9],[w6,w0,w135,w1,w2,w3,w9,w161],[w6,w0,w135,w1,w2,w9,w161],[w136,w6,w0,w1,w2,w9,w161],[w6,w0,w1,w2,w11,w3,w9,w161],[w6,w0,w1,w2,w3,w159,w9],[w0,w193,w1,w2,w3,w9,w161],[w193,w1,w2,w3,w9,w161],[w420,w0,w1,w2,w3,w9,w161],[w420,w1,w2,w3,w9,w161],[w0,w1,w387,w2,w9,w161],[w22,w0,w1,w4,w2,w3,w9,w161],[w22,w0,w1,w165,w2,w3,w9],[w0,w1,w497,w2,w3,w9,w161],[w498,w0,w1,w2,w3,w9,w161],[w499,w0,w1,w2,w3,w9,w161],[w183,w0,w1,w2,w3,w9,w161],[w183,w0,w1,w2,w3,w161],[w279,w0,w1,w2,w3,w9],[w0,w135,w1,w165,w2,w3,w9],[w0,w135,w1,w2,w3,w159,w9],[w0,w135,w1,w497,w2,w9,w161],[w498,w0,w135,w1,w2,w9,w161],[w0,w135,w1,w2,w500,w9,w161],[w499,w0,w135,w1,w2,w9,w161],[w0,w135,w1,w2,w235,w161],[w183,w0,w135,w1,w2,w9,w161],[w183,w0,w135,w1,w2,w161],[w279,w0,w135,w1,w2,w9],[w0,w135,w1,w10,w2,w9,w161],[w23,w0,w135,w1,w2,w9,w161],[w0,w135,w1,w165,w2,w9],[w0,w135,w1,w2,w159,w9],[w136,w0,w1,w10,w2,w9,w161],[w136,w23,w0,w1,w2,w9,w161],[w136,w0,w1,w165,w2,w9],[w136,w0,w1,w2,w159,w9],[w0,w406,w1,w2,w3,w9,w161],[w501,w0,w1,w2,w3,w9,w161],[w0,w121,w1,w2,w3,w9,w161],[w112,w0,w1,w165,w2,w3,w9],[w0,w47,w1,w4,w2,w3,w9,w161],[w16,w0,w47,w1,w2,w3,w9,w161],[w0,w47,w1,w165,w2,w3,w9],[w0,w169,w1,w2,w3,w9,w161],[w169,w1,w2,w3,w9,w161],[w157,w0,w1,w2,w3,w9,w161],[w157,w1,w2,w3,w9,w161],[w0,w414,w1,w2,w3,w9,w161],[w0,w310,w1,w2,w9,w161],[w137,w0,w1,w4,w2,w3,w9,w161],[w16,w137,w0,w1,w2,w3,w9,w161],[w137,w0,w1,w10,w2,w3,w161],[w137,w0,w1,w165,w2,w3,w9],[w137,w0,w1,w2,w3,w159],[w0,w1,w2,w95,w3,w9,w161],[w14,w0,w1,w2,w3,w9,w161],[w42,w0,w1,w2,w3,w9,w161],[w8,w0,w1,w2,w3,w9,w161],[w0,w1,w4,w10,w2,w3,w9,w161],[w0,w1,w4,w165,w2,w3,w9],[w0,w1,w4,w2,w3,w159,w9],[w0,w502,w1,w2,w3,w9,w161],[w344,w0,w1,w2,w3,w9,w161],[w0,w345,w1,w2,w3,w9,w161],[w0,w1,w2,w126,w3,w9,w161],[w0,w1,w2,w379,w3,w9],[w16,w0,w1,w2,w3,w159,w9],[w0,w1,w10,w2,w288,w3,w9,w161],[w0,w1,w2,w288,w3,w9,w161],[w19,w0,w1,w10,w2,w3,w9,w161],[w19,w0,w1,w2,w3,w9,w161],[w389,w0,w1,w2,w3,w9,w161],[w0,w1,w170,w10,w2,w3,w9],[w0,w1,w170,w2,w3,w9],[w0,w1,w10,w165,w2,w3,w9],[w0,w455,w1,w2,w3,w9,w161],[w128,w0,w1,w2,w3,w9,w161],[w0,w30,w1,w2,w3,w9,w161],[w0,w1,w2,w382,w3,w9],[w0,w1,w165,w2,w289,w3,w9],[w384,w0,w1,w165,w2,w3,w9],[w0,w1,w165,w2,w220,w3,w9],[w221,w0,w1,w165,w2,w3,w9],[w168,w0,w1,w165,w2,w3,w9],[w168,w0,w1,w2,w3,w9],[w0,w1,w165,w2,w11,w3,w9],[w0,w1,w2,w3,w159,w9,w503],[w504,w0,w1,w2,w3,w159,w9],[w464,w0,w1,w2,w3,w159,w9],[w0,w1,w2,w3,w159,w9,w505],[w174,w0,w1,w2,w3,w159,w9],[w174,w0,w1,w2,w3,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 641) (nx := s15_x_7) (decHints s15_p_8 19538 [3595022272653296387,306245879239737374,80836108564307776,1386775751717740595,9236940011116704817,86431802378739760,3536523092795068926,16145671709103689235,10419392225628129412,194413311306887680,12830597626648133675,12948327979530908081,17041277658936226737,16085515644357604279,16154658223639538304,16181591932022063203,18077496367951578449,14442887737457238134,13653996499546672631,8926318013985573500,8046375381253355453,578072881397221323,3613085635209015582,17378834286480777251,2309133851121811654,6589013280927387247,301180634019590624,2161867734093662350,341716462927358763,16437595364087555214,895950250710412803,16183982065174216512,12539391371269110449,352439733042678756,2441024889155748873,3684843836108069723,4908362847970659842,4890979710111781600,2604279318647684612,4614223710006821503,1005114285371957472,10232212635854381785,16167319159450832386,9160444651008917281,16320486652912333380,10440522890080436225,2423181936112583828,12778156961361827862,3315779645755011602,72695311289549057,162147316745371713,16439279593705178176,15140616509149274402,2469141922158216261,2711412364953050880,17303639017241191890,9161448194579476615,2362124965651149386,3467244350601002784,16190455998565974704,909972376540622371,1040065455965937454,15747334407170846,17455529010689465859,5981310673532167159,6890752964582257488,3314964898478350190,17667621952902857989,145528276108268312,18303349284258336939,16482624755891831556,1440590030823501361,1929601061218120451,4903291941465602753,7137626061770986720,10233495582509571585,2265398438054453404,14730091826837059255,2268653657998981995,11670998957763862392,6566274349452454763,3679797222697546512,1154759923716918785,382807136700141569,411813288391421441,16159817338559140126,1009143935342959377,162145598240271876,2162904315794030864,16144009650226856420,2237726824525205937,10949376886104064514,10311835810231497472,13187399545253998083,3472521732993349045,4846930867819061107,16144009650210079459,8085615331093573855,3682634926403296027,18080883223537630730,3521868012399309777,4602887933393953264,16375900914138996801,3559559495805502979,7383798616637727463,2454553206221710052,8481879979689447456,4768822937466919748,12818220421332481679,12984570098986726837,13269418572970679109,8410227075420743557,12102377224372942667,3971654909512120035,16462661546480758078,10317256855681445427,3773518543078764088,2176415368567972910,3739595569721882715,1088518015641039707,16471621795874653379,6050576082299803638,1810249490050585571,9093944383323911140,16149402686778716644,7358327366133866512,580412874069946592,56279602666931848,12175233111647325105,6588769670265484768,12682755722893647963,4674740871138053637,16150504245238374880,12754233731040944146,16192958670940807181,2318861240899788868,3684877920968530779,157395107784441858,5899975056691355422,13741011036377812485,10321690698137607694,4468453879396945420,3472893445186777586,6777230305176530464,1013415600071131618,2371501894417129488,509203923762812196,3761709946414082833,3534863092801349044,1445150004415781651,11203719451687498287,17795152685913829243,3246516013494260316,5280912447936524817,8868729183614747263,13924090022027026929,4831873408779478035,3401136035038770228,4821368473850982673,220114407252943134,17365898983948357691,1157671464364687369,11461975517268284128,1009105413247536657,4616208173017139715,1157671536576102416,1233424907020394652,76568757573391263,1153220576333201456,16357922686782996736,1630338124976692738,5280767734514055192,4616369056204394036,16365588683776012352,1413868183125091138,6803500339819327972,16375901170542985699,3611325055019057665,15050925712433287730,7530447803379234364,1244136993895567841,229121597948100915,995540785517764098,148622292413579534,7354906034890146062,1216061050530990104,3616124625173352704,16145422325345423376,16366331021064416816,16382391331036613104,1310039578162115921,72621647295745569,3315544341329347041,292179856381054179,5621248983693134089,16365591627528617476,3316344785610072898,14499501209486340,289389480014538467,1153452856539380211,4747161257100837519,3328692344055784222,4467867723014086196,94593253355421928,86431801939075889,2306125643849269518,16144857050962271745,135985704620536223,1216005108852188350,16169644505536885216,360571648591531651,81627958837379598,1009087942672794126,16163665494437716002,16164859451305492658,4468149182293057313,218392962409946627,1215987369365080034,1805404793361276881,1154349431631711769,1157442738297241856,1589517781241434128,1226965985145131182,14993010994100358672,14320116213784095,9940288918529249436,16073351472443629057,16230412173022594784,4164144185779224832,12898324837857210384,1244145651644255761,63509552316920115,1153794242022863632,72349791871303936,17526635364503060737,13694867479708372921,7412377416454078856,12779578435975614762,13591582419376024338,10104945002932066803,720868664164432657,16214630874254866945,1289181716636834550,1592287309113331220,3103738055757273112,16437597561500591185,16437595557999808559,4941632091573198353,4630511093186371139,1589225379717204297,3103738055757273112,1289195104873997393,3094329383656365586,711935983006782180,1153222633807088064,4467853417741812655,76807557285687041,1374460109918048513,17371245986338310814,1157442772052599122,1225278238839839760,13695465163099214144,1216001599324786448,5400097647238332432,85006602773548545,7129480788927643918,4183827422046654465,11818589601777388080,43928653253352464,9437063908597569994,1271898681929969425,11245660480831754410,3558984934707129872,1976518045357644563,2457614071436980251,1945866270040777755,3675012793677911471,16357124638424895771,2162025905256612768,16154529446161866769,553731666187759632,123251098884506416,216703976272460959,1023443234414527518,8156307033747363425,7356772412800752113,3535923902211305956,122463888056971534,2514023390350947104,1950370011178838771,9394823506865284146,9941149805725490049,16383618941810159947,3399723844953575861,3739140182427119380,13471080268791755054,12894683460795036387,1592037964817580771,3557335611496141630,16383620038974816481,3739141280783065878,2176415355951506654,2162254603547115537,7354633375367390750,63334073163141601,12905927851561037595,3679797206063323953,2157538685621375233,16148504384988372993,16929312693306802192,5900111892346654209,1009117483656873233,2157820225603571713,4908389231486951713,16214088964559343849,3522945249808413184,4039467182488544308,1288104337599370033,16145651028245942751,4616208173390367728,16234918224771166976,4630228457900775745,1215987516965129732,1086824565370380197,1519150965234212359,3674974589650280892,13835405432974279424,12324857948122684425,17382539014147613473,1090452897018356674,1157460360089772312,1016037672457659166,3320575783965954479,1453242199009992261,16469129677010845923,3761688987832693812,2180271638570939203,12698846932204667361,13788878576073838835,4268213987713352710,12770835329962979808,16625969717677176,152550504654388108,3420678677077287671,11241161804067238175,12684317897154343136,15004597299605179377,15906433216261611014,79708009285267462,7400010061866311454,13122232306581485595,1958258657082313761,4251493511162147765,1062860234915060480,13173093840284336155,18154501301445067761,12804773542278142747,17360252534898536883,7870887863670849564,13957695103003705776,16180427662399698654,647973053307805824,7544339148725822432,5827676472627695840,10020917218439634912,16186247522230259595,1262149124691553819,16191318033018511488,1011640291408417139,1288182410908468671,13310210615660281072,13225797460417568888,17806678810091621624,2157296649677955042,14349627262044856340,630237894996265599,842420094979054910,11357423983698967566,14770256513574153167,4746563523835465468,265431586053685351,14986866514231074094,18003662061367521294,4746790415514780701,14677482003096444173,14973267816241691663,9261738404419419663,193702123140048384,2382652766092197381,1234288036999602450,5899499165543686288,16186247124945935872,9002697930919637024,4468135008683297231,5899657397155221983,955008574336736771,1306926860441557264,7098096749027854593,73503113248841952,72339137750969857,2387204812663029793,914514536065798414,2455045010808836130,16160355788343034079,1242733875287822543,1157918570476200094,16167381566796722491,1181632949167173664,8074955497696923664,1418916920981265921,2166233487148274143,1153222637043859680,16145405767956630991,1225036209131028496,229684796975166432,1945831161934901680,16113881678673612495,1272004593489676881,4556250884424290783,15004601993220084724,1031850996606709823,17814859900479617854,4256248595612431645,2441210429897388512,145258473541464066,266751280058073603,144721044782398368,9851174558088001127,5995738346519300280,1258959192361865232,16100873444496207879,8183306016706654305,8614005863099014650,8698574555786480523,17827300437390671755,16354583822642333213,13811400358500562790,16088908193875365759,16668617662721892689,5437165536233354162,15509115358715248887,8530344962383997106,8274158727065985503,10104801322766294829,15531920328136297531,13348437791750980594,2159679122153067443,10055280917399855062,1779252868274031377,3527657441817125259,13898404200426222395,1534639308059787556,868653430340113171,4272855378294803532,1891295313713107340,13929878914583811265,13815423482740500,1228927681969643383,13913639650804658448,1232635486782820728,3698093175753050294,4290935492917163797,3387837530196962317,5544407305848730159,11036987738299363617,16216632199913550626,1273590393492603040,16128502632560511178,8205341918297371472,12745252038696705524,4256183376621461267,2159259523586161152,7794670000275143543,1303175597102150459,1052912968283773903,3182939047133925855,4547704398418279601,13137246177016937662,12691390915819140028,9358592212378066433,8071859015250239502,14347891957291512287,15500810573800639351,1009890495142338839,1227671360743001860,4746641234993484256,11529779104661278733,4296961858378559967,18210937810469220831,1877906488510841315,14684846407440469786,193901267601339360,16121793774327189547,17573081896388005441,2160212697132570653,15582298445355015976,1509075121958287576,1128055873203015487,396843743018882298,1275722760936019806,9299483534574028289,8148438142955185934,8075078888082964737,11784865769229888737,14922055102172744691,2158856788189189462,10489214165739199220,11216690829422211787,1819282701945646049,2067657596735374321,1270290501402120139,17789723280381739487,1224997790627711888,1157442765456412928,1959261414353854480,9836388355701965279,10961190954162938296,6521739111499387314,2157699969432161035,17357392062164623288,10511150807774259229,2160252143810769328,16117290235852692265,12685233531517973649,10511241070489829552,3314931906291560725,12682331168545243393,2157532711285759472,16073832083471064985,13732002006579412113,49733157203741440,17374766276228942603,16357129925511154205,12899158172962467340,3461913562378668800,1157458313696371715,99473918487785751,2157633108605796448,17373526295605076250,1281043278469515293,1765842158605529367,3545829429060178278,1662988734502003027,1491055916198360367,2406248411635469181,2157632835560351585,17399272191054180682,14372314216716628400,2126226015400096954,12398880591480376083,13191340500889705231,11664081904498447540,16092682124939432984,2661998135497398689,9332832041367703313,17789704640848298209,5524804922060824913,3600660826901311916,882162122890490081,16232117931211617505,1170396125334803793,85910342933153566,1491111085822378032,10511139510995195742,1256816617857298736,1244141529405593702,1927823219653546837,18597827038810321,1958532307962904577,2169260657224523249,2207290543892950188,3606848464581693966,1225168343763129137,1927543939369508874,801062030552310239,12411378243666633132,12401439010611338737,16072804741009555681,1842414311701352881,77492677904511502,72340194399748353,7183768202196811953,12816992879933039071,792827097237025044,16573440898869428400,106711937478418197,72366561522745601,49822174952886273,3319736826495897776,10425843080716496402,792645676301290240,6989780891825012747,3104476651067638145,10024446390256216849,16145422331926147809,3113885918826514,16073780406282949131,792827096263175329,16213152928679788720,3322444721748123122,1175527808661721104,11105299321711495952,3101575726299685349,7948865439890342064,12961748890773402079,2157690117182062105,4697502016096563545,4473975713130685681,6129770088334156187,1521567821230068193,12545217773991747342,1945730974222400000,11574427651851338464,13122135479802704096,1989678558250277761,12804501550624611833,12816992799081674146,7717792125285413311,792838161341049627,795730518028779696,13960808919933567408,3178968176520191918,1193736000040403210,3113885917839376,16289838920524423691,12684682062110790160,792645631998623888,9323014937478105856,2390027469733257857,2310928417481173803,12704742854730205936,13969935493211664906,3101575726296604243,7948865439890342064,4980401608313848287,18308345370604834784,3315124455974047752,5764906594509162504,1432263557363994645,1661846817075105886,721717287958155744,1153220578631549198,1288165961474183186,72389650876006430,10047829862922671344,12913903088269684832,7460244153656832273,73560687490778150,1665237259939950449,17804630894178664561,1215716244714400797,13915016519791650581,8198552563734398833,8274440508444624668,12930796926964757110,5531111611894013428,12930736914443684679,13195316507927598260,17819464682146508662,15522629524918848324,9133827587329548748,8995578572684902879,13602761436346572749,13022101649154817222,7740426606044998516,2025635890147216589,1279334644357120481,12928440678187027550,1318444256047598646,3545190617281774612,17396025607863995404,891168201156349074,1255214645341015147,869489450014542955,3466453257194631500,13201018560385513328,2612765658850210680,6709784484623999861,8408721263246246001,8579769296171289617,2362997186128974273,1959940098367702176,3517919966425848593,994393987104247054,7741995210557689105,7715067263524608620,16099137422803864845,7767350582576875217,10863329987320179507,2462358724323453966,1225096848694253232,16102252251908120586,14318836650246322385,13911174380374901010,5827495650403298326,5122682315037128396,7422214627351663028,6156949906169169934,1689156692996921111,13239661216535085319,12745499335512798121,1851360275779099063,1327530117078634975,17400530307788491033,8910901394070420130,14741672567005051515,12272146354598093082,1255564974235482897,1720494153037963628,651212014009485536,12694287382721191712,14780241187273265154,1980476745908870929,2220801755277458449,1234321876075748849,1517959783813046731,85006546858324267,1297072980878168065,1157442765912698386,16181680373410828546,16181592753172394143,12694255372137955458,16275456965891458306,12745243149419089419,4620728518790286849,1660313142470651936,16186247183680477809,959161213768126368,720868676810784160,2159371437377994241,16185948131782892110,3467842219805958192,16188127016822813920,63334096178347168,1765804785148309766,73521393049166216,8350086027949470177,7934763594206289393,5425603999616692961,3546409821511165793,4693081768877432311,1663887859059335489,12992731753561397015,16075565743133396500,17857191537891211489,13914952725458562589,17858762522467833799,1716170933606879732,215636048129089921,1015756457605272339,9085188795968394260,16247945654410010892,13518706854401530,15093533161756360929,4713164941991054871,1661291086130394388,1959927993603211358,72395219692035249,8943614500008940001,1013977852797506273,16213206049455850259,8948118099636258753,1712271525896199665,16227333231595479499,3886854401511461569,72076654882670065,445302761287213057,1009093293378502888,11562132085535137809,4521217064042775,1154048504310556145,72340366255233281,16145701536575389929,2183976056436784295,13903069454599796209,17428949309768729569,3099233354989494384,1009384681357689824,11533684076006727915,958996992891679199,1323901468607313694,2022018451049039345,459099919995575793,1291721589875269982,5972143509532107211,15753056832732631265,16237159875928500155,221547195485241586,7922358487388065288,1808492214771345438,4509177467311374,72340195908136449,7341261103241888177,1076887046000219654,589417413991096337,1011066939247889921,193702084687235329,16168026111142660862,1731943122635677291,2157538686434218766,1517959805371737855,445294517047963947,7061680503912402950,1180050721951801630,279643602940989456,1946400679933319998,5621058592104755936,7534443450293427714,18094092075696202002,148070478747398624,6927627011718393905,365163278405602946,216740139475534606,2162326918073028098,1013380577230852386,1268077831416124210,9703849980493627699,1275114708517851752,16150773639799836178,206884249884827152,1518083774696292705,1050149242574811937,15051347871929668113,1009114588581597716,3314950454778921220,2162059877961275649,5908837635863941858,16145701537061346837,16163666380236841011,148071990590693456,6612724621355386302,207005399103115806,16226805203949944323,1649748003861173696,1289458744695527694,1577768753786478366,2167662870489751342,6928888656457046501,121685348326513422,7521124009702195935,5828380920304273499,17370965796639675057,6565792423739483421,17445581574347906582,206926326134116397,7359410840948121882,2018420920424654427,16153832826134867441,36452109515939601,16573578643557029370,10489211317211635200,1157520946743040551,1157530683121336576,16098312472121446416,7395220792926081298,3543763364186424832,1359829690144186128,1808222812824793365,1374462712673099288,7523369147519996430,7053289211854672174,2386452472133673246,3311519558948430561,3310622596795605361,12806371585432860289,123852147008409137,1157463802497859744,1049257495347863776,2306495110358132251,3683983875375168283,1359813575459610114,157065455646023689,605256970963836960,2310628448891052168,459895619834027522,16211563459329786126,3310708749092028546,12913793020604776641,16149946962014256641,5827558901118955553,7075786215334753854,2310085882885837318,1522518378875987707,12178541714083013201,1009425488749267456,2511636410690183682,1234573738898757137,16073577555981111523,72395219689935122,1247820939094140129,3904868411752177957,16214754372282933010,1630305337450819617,3594243128563212520,3310475695617941774,16227333746814214433,17501306068962189604,3310732960424190389,1225155025372059186,72340176598274281,1045223318752206849,1216061927627687522,298045793226330625,5921653930208552478,1224997139669590048,11030406358674527488,1153253561950339809,3313456437966999121,1359930822531343808,1162468695891578371,1175445360547483664,2442565433302312208,387923064925803025,1373057910191554640,17357324923797954323,1808492216861413677,3053205381101983102,14043831067792528837,5260624729883090517,1302068131141321539,1461779879712790550,288300766684326677,4684029761507361070,148689431595770880,16181501913812844561,9259510648417554578,193743709405188320,11391612123909972011,16825705210509791968,4105444314399760,4702111040661487108,108699866470684640,144728732794428190,1298195596427002628,1027067147685827617,16456450049932411360,16073950363241428016,1319890253682722594,2166862821515715602,2455044687935710228,16441992506035677924,2167379715035109395,2397098299143098852,1374465487258329313,12556846368571858501,1216040352060874306,9430649898766819344,4755824160151703656,12975959724593730,12961430100226682369,4774622655305089200,1050486758493528544,2168448182521831698,5827694064813749216,71496843659335904,16289838839451753986,2382652766059241744,4632314232059297282,9322699726921265729,6720014173012779649,4995093081036104018,16247894478535127342,4488438320906452546,4760625996211826162,4747108754717221406,80502947701653822,10417072357830156747,72093956304928784,1153502087833780494,1013892717733744897,689083800817111056,73431541256102978,1805944417498042657,13992106949703868425,16105296034956911327,12776961257678859810,1153203048576854802,725097200928952336,2320162026219762208,11678151811124022034,158434274050187280,14632700337882082801,1302722128295105601,3311307786507645362,158505604357292706,1235182583798432001,18596187297715266,3665685868814476004,2310593186672745989,2449976889591261440,3602912832741651460,16429164701979525155,3761383400352654866,2455783554616783908,5850511616005579487,4707652647193416210,3333193969136905794,1234550339884097826,5035447564401263323,4845383784008376641,229104005426320451,16221478856061948948,2378180162155856193,4615697336728699361,2586208148726386734,2387208187672601108,5697967352743596561,12758946307719327254,3312985082308124973,1045233137134723427,1009088912784623201,1153222844413649153,2161975348978442649,301179401372118513,1153220578631552514,29420861019787282,16150209530219745557,3544933150446649360,2440987634661740834,2162313951332938463,1153204276680524033,1018113553615167490,2381877614354768161,1161946468699803169,284201841529462288,16076444373402918656,734895017818065202,16076455607948804912,13194169701623532594,1962192656472848577,1946639157725695498,5256175830149378783,17370641246235713968,11608858368145023789,16113891294537890315,17418287298590404674,2469135602925315117,5505255744643635,72354506500670177,1202754743143825665,16227645873118129667,9302209636521336890,3104403019099149848,16073364731260637873,117340697229591618,121635535592489742,4818600010725917188,4818693966861639173,138050479418288038,11531821848621611534,616430958672076861,3102419431134725640,359731270185714352,3313315478212193783,7740463714284652484,7745420461785726474,4818688237443611303,1959903782771497903,1950097336915073826,12685127244899621633,5971510439032462241,16865447341826576816,13218548309650179024,1021577260513243057,3310738424116476699,3831985055978336805,12854992078055875191,1956658095273943482,2011987329343552507,12804578374709183008,9093576279191602223,7357512311205754651,13524909716697460658,16139524454918615595,1005801213629690962,16436761682432270581,3621705601431585424,2603612877648829219,163496429394543662,4747390637866877458,9404186854003171870,4981740036201653346,3292661422166770430,10682584512323264996,3685121122957833008,8371627876320226802,1027597263799603935,4811042741364605666,8443671242974839342,10706186621106127428,2893038608300851380,5920864284388247080,16275776148869083620,2319323219924098592,3333467596671689758,1670352032569246434,12804333745157971991,16388705181912577647,5071537526165365168,16285209971487007518,3330784518258705200,18095994861790617394,16365591907912496179,3310219252215165761,1088644252285722420,4548137678854562230,1954054146683614388,16437633634992138278,4765285738557959733,4346781980022726446,17518513144381786910,3437085588602414069,12844181954696822712,1954054147875221439,16110552280460030735,6048866196681505858,3513620378571181068,16375337888452568094,136025956592852549,8048460415825215745,18113673647230191670,13047299829080895720,50619254876347199,2469133683080764192,277546468943528499,4746970693781815553,1300206875040125710,3756303510583985185,12962485675770192948,2536156675367247392,16113884142620393648,720628747264328770,11538456372591985162,3148312960978395296,3311593971006714547,1021959686810942533,217041593633746419,3616512701019337486,3310395113173294642,12731869707879058214,8217385355371995658,7066459050609090788,8378121736839137294,4961595286653977412,4682129670662206018,3734033962401397274,4803698280040098372,17664566663182588718,16452241089091097901,5971570052175579537,4847056562293064504,17481604462919500611,2171267336003103440,16154658376784949732,16159074414919450760,346217520697115312,3759997597411697582,9252891934957101086,12695894261057511552,4098360186700311298,136025956984545470,217303105940620035,51478598484426803,229695881966825483,16154464769660563942,3459679583720190002,12685233532057955294,136267098189990656,76002152158200158,74600824663705742,3310460207962794766,233637294853710150,459375994757737742,193702123140614414,797945885088493061,17753998126989834174,208213158547387949,13203279098618103742,7124478262632118199,1297056750247348154,2314889792027893792,16469915148246253579,49549538759847951,12682330820647628811,2893604679651623088,12876392433933487622,16079050108825650466,4631044217481612130,2315085701305105136,12682332322545085936,3310794862628185120,49551693551248630,3323668666883551243,207754018915644127,361700864878489347,16092297509473034411,193851747474944626,49551693482492595,509313462156785381,8134475538997215750,4768826465911865958,2819947167248166450,4768822932661994099,8463072056399131359,2180629673503630307,13206293497456574947,3924931220896669556,16586181607484941131,3972863658990810851,2827630421779539742,17501946023938105970,5418363263563036461,14424411440983261923,14826480834678997613,872324152468233261,880280963367678284,16426367217084285411,3595031714821648582,3328374659499625518,8097487830014959156,16808674612079497233,505900753730479136,12828224555544863858,12988959952778568781,10821577821287594423,13052884963926690228,13290930751873033673,13012193578671780375,2515177049310814025,4157636265253185010,3693870075559863326,8897876083595653940,280100870142444187,2157239820886089520,16213206053108584677,16357323439574410240,1013838768700075520,3767622888926484502,2081507513755446030,3677596873637511184,16420672774263217728,18316672046144268785,17518520694239059716,16375900914166511405,578868695888248321,3110612970309750278,220116790539190960,292187599551726222,16365521454626636814,3467266136132075019,4629919417053143088,14857379393419019056,3310994566308328159,6788101330167869687,16275810367947272678,16622285068561489476,16359376168631545397,151559839875720002,9815738557100094175,1325783321749956194,723848777941718305,12692014760609391392,3684582349383721472,12732275039802624770,8277500863739593248,16361031482325795643,5900572251852059312,16366330670134468149,2513043914689282080,1009056051214950432,12685235023803769603,7052954904709234864,1760369110994247950,7932547473705277459,7149008180114260703,5828099444233896296,16217006400284070577,584909268090741026,229692414099983875,193702123140614414,2442813598884572677,1578192819898683686,2891347386928537874,7387735600971391776,3108981151332622899,16581816094879853346,16599747203581224481,16311583594699154976,2902932009479430404,9539577849441165326,3104477819396384390,440774301485574945,2514174204885868017,16617796923891270113,16586107688747680321,16449448157524157505,2775025667291668257,2919140846754824927,9430292318132994783,12629334646735106602,13555256130989858297,16081153268145054175,1004837373539731794,14424451393880598034,3337701882001865659,1036078500638090547,12318250497272050405,18213083740047040991,3310897427567242781,2546282439616885669,2442686829235692323,8207004596764151328,4490619601324590366,2318160006107815762,16081842665218257440,3337417063937563778,6612738791405924915,2689227674217499438,1603073883271991644,4748302736209286991,16366814480883139886,16446672580457401936,4847142994358913425,3761688983836180707,13971674773064069955,16577246533348615251,8174286353641661985,3235315586373674721,1234568137708933912,2387271887195660066,1319890253680558401,6998895168104500769,12745893047519306270,2604222030477725220,1036406691792626958,2514739660960199650,2766585501388253670,2635414068669587686,4495267932612517678,2892199701877499490,4747598154527301155,3612773738335035970,16072827631899125027,16609893568213051538,3609341661188197920,16653790399102595874,16343107911694048801,16077360177169150031,2161378035949762145,16593058435531138174,13522389877290952259,16072823582834614203,9539869288740826002,16072824462265037876,2464074780405296530,17825774121156760115,2634075816364825117,16592490712443790052,4912779453039570502,2613054400171159026,4784056056330363615,17454313823940768292,9867921298408229421,17771731371702333252,7114485824919375133,17633050458779160054,13088268813410264877,1025613156299766715,3313441766009807669,16607637094665745770,16111097688072886513,12333918877889984417,17565496464373080747,16333336640990967597,3310860605990248002,2658518737061094042,2742171159781843428,3522994565632156734,2534980485723983844,16441994499376620338,11736114734529711651,2608766289273824812,3613334004026715636,16437626967015170851,2171900632135638641,2171548843216085732,4548561006040597211,5814956334494626547,3078970060408404031,13553289653701779941,3310755486366573746,2531950151064499546,2500306093923586531,17596484869226146731,4340432512060903315,16079299561298144837,17955274351116100530,17668539654597784628,3595091529774677216,2486306407842963726,2180271234596606497,1891249451829432610,4831871885346226444,3554785147758723854,15785413716227535649,4747113420250234434,2458422118112698690,4846733320792252897,6134519738104169022,4747108748023349732,4486389045448819374,3675777210629616613,1580975448376892463,878324201653189298,2860594103369016099,16455682808721091499,16508312891842311250,3761424069954842177,11399143201460657747,3739182178519347681,1851787670443274286,1028624361027866640,18316899631972501833,16405256589835101698,593914276450868833,652465627588330248,3459611894410511369,13694289291042122720,510884909035696614,16365590552520024855,7523278986810721156,12910428374518271558,3311023428018175538,208083551023915963,16380685862635777523,3727623638329910096,16366330776266018293,13704983760916127313,16509670552070606389,1953633009516216577,7368137762205475090,3625702412536684546,11034411797394285106,12839113942024467234,306719904800567569,16946467170881298948,2369978770571533073,12321884940371234830,2382653040753797254,3076522469786460443,940640937320844832,2309824539017486943,2369775565866707744,2369775427660227363,11398525855398552334,15122821563295930595,4123380183743102487,1589225379695091475,1023523593440860184,2180271097594950443,4819729294548545011,16229897670988002787,1246421707030470210,16387523666302583519,665971870488796737,656969227215700745,3099235970627485705,2945407895751119616,2162926151678161120,856561352599342596,3472308522164806878,17583249747252093664,3459763067729162359,12406840838066462670,16430029450360587328,1876340825511964209,16474766683091673571,9397339172743237169,4941734001883930498,2495082030664167651,14042010070342165548,16581748251034922558,16071972643806322225,4048227970628581585,2182525508300728334,1297568044091715059,3538073245344645855,7359764755566088758,1522891915524481026,2100033249516539217,2504248924905349922,13912220896053858770,154370462643789090,3683979942325005315,3174529921080824108,16797619757827042802,17374902896819904032,7115689683285269549,5558868359587696258,2098995374496801309,3332736452799638962,795745431122095600,3310759133413827588,2548804485429387901,17789797545072125022,16083202191140774640,14041944239448650178,3508337322941890107,2179393536421393200,16366995576994259797,16304704944479346209,2369773218971922099,4482457031007997774,5705553523037319401,17449301579123340528,11325985590882845365,14109512811027777267,1160397096557030899,4047362623397633,725097201187291238,16587005031349088672,27030462718154257,1228588653854330886,16213099432004073056,5848789093846192528,3310392239527433702,12718307049451061469,12694255376578186752,11386944897277625602,3310458755671507430,3310531018517191197,3310175549613085165,2370584327773860110,14305128313827213352,16326034268856477837,2457648369438014288,5700977414175317787,13524919612292841958,1742315658330184491,16635283678157456358,13525122078934280992,5633425196099448315,2315379082786955042,7505575437349888782,3104423690547783776,17426430204613829297,16581732526832297485,2189331121238517281,16586107688746553634,1159363402071675415,4774411544795549712,10847348676039324130,2371458702075068809,7359137041215525150,75160119802155520,721141229759238320,363608151923285872,5766015335736061957,16347992098478956704,5911819691954688802,3121751989820712380,16981704263467338581,16108901655656983483,12685233121980844002,12763503649083797680,11646624002400654795,3628981137644543057,14207082913285201756,2185493907193880149,4490696966097266075,5913549078300583323,16156910366379482494,6953701725400260624,3099233969981395168,13692598049327669328,3310392239527433702,36173797270806686,193901214445920358,10024566233227087915,1708222014199377398,1937356074883352497,130091948084964849,13127431819291005360,16150113881194259983,7502542930297499824,16326034268862449915,16144087637016951632,16946467496980799665,49735181685092578,49733157203741451,2512496161108003595,77651978191037151,72339137835172112,7137681003013734577,801940771800506910,792827097865304073,49733157376756480,1536326571051614438,1303763857733001515,361745985673756961,16504285307222033926,793390762424606305,6920626008483737643,13524845135337284894,3007202659774701081,6463199682670211875,1307140170225916702,1707281051387308313,8874820121144967909,6265089621607406674,11408199659302050229,63508758023639581,1234287844380512289,1293341311413129440,810104778746562862,2139457355129620747,16653730952919969806,4785143593963744,3399638413644664849,17789651933014843697,72217025688206637,76630660214751489,10451459529521594721,3103308988789295360,1225546506973565227,13371346585948033033,2513043922488070144,2306424788687666690,170905824532573682,16072787684990443536,578727984706946802,12876319147629809158,16211536853986192130,3310455388413222956,16266441176718058075,149201537837635270,2893045166565311524,795769979722024488,4995093085331071570,6980357381195685662,4747390225522564595,16293532940875222623,10242280795639393713,2207367392909193951,12475581261163705826,5828479400759714477,17448369297221476946,6633691868862473600,12885064500541043230,17451081464767640873,12834800123387926000,16077852877357657790,157065244653388786,16298775755326758914,2500155018224599217,5828233102876652210,18005966495215002194,147223567588658022,1360114438184640032,16181592753172395232,16145563616037339266,11736118809066144432,16155503395424214555,9430696571630988784,12745222750736507008,17933346853962656514,11736140798538830381,1234568087377670428,8076036233354754,2513078977997963282,3508550538306273312,5055334725985210512,2500108181666613518,15721488248278483125,12685233531517975780,4747390217613934768,5787216643665961022,3337360840915333200,193850368707175135,792827095719881483,1160960042269896272,1737809279103009471,361696331021807840,45288468107317505,3662254642700351410,1536309260176731637,2381836798498066656,1162017008434348075,16510736225970249296,5768252262581485057,5827746841544753840,269985089026175200,3311586094499104062,16099894022929245451,16092802043128712690,6200878901566003698,63898801650622687,3833440838762835443,16516111598719524654,2442361856945468200,3842102642250953502,16285612545196044814,228309401461773040,3327793859988206082,9358231889093067743,12618512626887298547,3310798712898200037,3617012081953547030,2442391503845647646,2464085693360679712,10255455023172101413,17500807775667507682,17428893025414542685,5912752296321752667,6142384209833895250,5974902474449544667,3364948558203236926,2511021659223370731,17428893025682977983,16944268990630342140,15934407143708291598,2484630151102652194,6332869417687298783,2689248137128652245,1157831313199338069,2442391435125785003,1234519720793813310,3076241180898694482,6135562014993555024,6044205727438738369,16506789106487601678,5984741930389220880,12889601466764972382,1806701105640439385,4328824617967128875,7949420548811501793,1423466344020619601,8874974257970734430,1577733413096733778,1014528647889231381,10606735662509067794,1460064866733738313,4914627049186256158,17596482046331336003,4748234664201002285,3070916070783116062,13924054819497857659,4473571270424662803,10460484045875724261,16518098507997450929,6778675627909911833,2860526702500844773,4336426930204988357,4475422709456901861,1346881201437393212,7502417794782145294,12926139269525871025,16092851504213641657,3311203100152547506,1935098362812620717,21828917681]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 1000000 in
theorem s15_n_8 : 299 = s15_d_8.length := by decide +kernel
def s15_p_9 : List (List Nat) := [[4,3,0,1,6,9,12,7,10,13,2,17,5,34,30,21],[27,11,35,15,16,26,8,14,19,40,20,130,131,197,289,28],[29,38,132,135,173,177,202,18,250,317,410,143,144,145,146,147],[148,149,150,151,152,153,154,155,156,157,158,159,160,163,164,165],[168,169,170,171,172,179,180,181,182,183,184,185,186,187,188,189],[190,191,192,193,205,206,207,208,209,210,211,212,213,214,215,216],[217,218,219,220,224,225,226,227,228,229,234,238,239,240,241,242],[243,244,245,246,247,248,252,253,254,255,256,257,258,259,260,261],[262,263,267,268,269,270,271,272,22,273,277,278,279,280,281,282],[283,284,285,23,286,290,291,292,293,294,295,300,301,302,303,304],[305,306,307,320,321,322,323,324,325,326,327,337,338,339,340,341],[347,348,355,356,365,366,367,368,369,370,371,31,372,376,377,378],[379,386,387,388,389,390,395,396,36,397,403,39,411,422,133,134],[136,137,138,139,140,141,142,161,162,166,167,174,175,176,178,194],[195,196,198,199,200,201,203,204,221,222,223,230,231,232,233,235],[236,237,249,251,264,265,266,274,275,276,287,288,24,296,297,298],[299,25,308,309,310,311,312,313,314,315,316]]
set_option maxRecDepth 1000000 in
def s15_d_9 : List (List Nat) := [[w133,w0,w1,w2,w3,w9,w161],[w0,w1,w273,w2,w3,w9,w161],[w134,w0,w1,w2,w3,w9,w161],[w195,w0,w1,w2,w3,w9,w161],[w76,w0,w1,w2,w3,w9,w161],[w0,w1,w2,w180,w3,w9,w161],[w82,w0,w1,w2,w3,w9,w161],[w143,w0,w1,w2,w3,w9,w161],[w83,w0,w1,w2,w3,w9,w161],[w325,w0,w1,w2,w3,w9,w161],[w36,w0,w1,w2,w3,w9,w161],[w26,w0,w1,w2,w3,w9,w161],[w0,w20,w1,w2,w3,w9,w161],[w0,w1,w2,w111,w3,w9,w161],[w6,w0,w1,w2,w3,w9,w161],[w22,w0,w1,w2,w3,w9,w161],[w0,w135,w1,w2,w3,w9,w161],[w0,w135,w1,w2,w9,w161],[w136,w0,w1,w2,w9,w161],[w112,w0,w1,w2,w3,w9,w161],[w0,w47,w1,w2,w3,w9,w161],[w137,w0,w1,w2,w3,w9,w161],[w0,w1,w4,w2,w3,w9,w161],[w16,w0,w1,w2,w3,w9,w161],[w0,w1,w10,w2,w3,w9,w161],[w23,w0,w1,w2,w3,w9,w161],[w0,w1,w165,w2,w3,w9],[w0,w1,w2,w11,w3,w9,w161],[w0,w1,w2,w3,w159,w9]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 299) (nx := s15_x_8) (decHints s15_p_9 2517 [4702175901389996033,1678138498440313329,8788386756523849100,13410214117467879583,864973499905124854,4403307755060662556,7880572639781393745,5813508344972300305,1521321375700279376,13500594114625920363,390406881131823211,6993914363899011085,1012358877221610798,16150471354799824388,1081040531975319632,2162870221859255906,16171020115451445733,2368927072515264528,221520942490190354,5832689351915077653,1158855663604542992,1808212696564698880,136532962617333013,17998190729042461998,7090744642529158154,1962151296067463010,16148795674410917915,18162930395517047024,17415421640746198736,17726483701504733408,2262550782015459361,32072436880331252,1953154981059500827,17852625240659593247,14640101431075409994,12649188663212608369,13471132469992009593,1087632098824035503,1351433145498078992,800267554003218827,2297395594819399857,11178762409302603967,1779276934412447643,12732066407464506671,13308340006687289104,11172036063167297712,4704325486847812049,7016996765292081473,138191959826175073,7395747522564850753,14763633477287082799,4702111233619381350,2612669148303541268,3765874325428691986,1919740789844403219,811049007428103780,4905617688585372737,1567044945374036498,3248994756094238948,17384248402464674063,4548548847887651843,4554252003205794578,18119096477694148020,4702111237217468411,15851504741915038785,13815424401946696523,1179971441708217524,8153240966278158271,7644975537334721990,284079909105965082,12967576461175559700,17579359415905828625,13145077466472443983,18208441717170975996,13143279898033086804,1855324787519316588,3995017409002214423,7027763484074702641,1591483807404515681,5701037232376345848,17429619429484066409,2437843899767677364,8134219249152751710,8391347934648627214,17003119601336659391,17753460475223843047,9360219621213599393,2476722442223286374,9685067923191701031,8500656405598925538,17755828034520768358,13790040032390559877,2770009476131044383,9701218146182198817,1424231914589479249,17751887450061796886,1593534667626001861,2086889972662789619,5790158447524060721,14935699774255583120,3729954822619028724,12823530780443977350,2189562216546968566,8026864763112738927,7309155661688005459,7851576729253668598,17854467113765707321,11298682434544586636,5485350222873783645,6914427007766868980,64276351775339866,9137569115827719950,16132771221084229583,4614038563687087921,12032123516933308430,8019420784338423888,8018008283352352076,17795334767797515614,4746563178795981568,6852536078726860824,18302981691697075472,1441505104258679042,2306434829390971136,2157752068747886610,3315182596031291828,17384391669507497477,1316194589111276573,2158423871121004354,5339760645812379620,3323391611690409860,13907422350000124236,13841796409086448709,4702113017139046388,5500364029204644161,6178943633808162908,2163788165890830816,410637447101698527,16187377382349349406,15051206567490760752,10975206270958509575,9204799627636057593,5899829793507330373,5899449919136260126,139621310078771069,16317337441613839903,1040580553450281330,3595878215087780980,8170056416392344435,17465486602880591623,16163507427827249286,540301481009358626,16316790424426677168,16101840916200301056,1292543913791190369,6584231818418126623,16100617410884347637,10817071777400715105,265848038309109239,5771345978768613179,17562489702482894928,6030333640888221879,17446664227139072994,6180626711092866818,5775849647041971055,9191423896181727312,644016462688219151,8205292462640401925,8583281310789799462,1010217003069452802,17744115397998545418,3323698169511010820,2162448009392956896,12406951627087742434,1510746375244959749,4107443265211046223,5933226789439456526,64634380956481362,10317188069933995269,17295387800732498323,280225970663260685,17429167081713164062,4674752078866802461,144715384121848032,11574497539935821680,17460319408075502560,13692191011351009700,8717164095180301059,16365528605727623411,4219594888617004530,1041210577530109230,4825458024946041311,12879555092459769668,17798480297457112818,8239322648120104989,8900959129115881954,17813760620388821115,4891621299306604573,10338941548840569743,15634161162961412685,9358220671959634968,2170895408431121439,4690813421517816100,17377453589326309902,3105001191143239984,2820398267973592817,13238464088431169310,4905617642664116871,2368747357811007009,10511327403967892869,8727402759291739636,11075746004896775625,10864592282810529119,14335054997464571593,3329804965458711876,2966034931535681679,12248816346155139961,16377704599771548153,2176375475383433539,4740353004803076585,2158351239213555185,3762548659910140905,17950776663422406209,16385768432406229329,10783861890675207185,3549194490044702335,2202791368894721588,17902363837684634595,17601808427437197853,13744809548043800404,9485107662203418366,9851614836473220463,11024458624849739647,5340698425563185386,12977672652389196255,3415240178187542350,8587083218634227559,9177895713690759650,2172741022298203987,5128320206139392483,2368724259462590946,2916777911134597769,9364496363842052894,10254525902523398191,9845395975990449656,9189583254090871267,3862432570760820828,18198922437414522670,10133626627020202463,3998130012643]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 1000000 in
theorem s15_n_9 : 29 = s15_d_9.length := by decide +kernel
def s15_p_10 : List (List Nat) := [[2,0,1,130,131,132,133,134,135,136,137,138,139,140,141,142],[143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158]]
set_option maxRecDepth 1000000 in
def s15_d_10 : List (List Nat) := [[w0,w1,w2,w3,w9,w161]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelN true s15_T 10 s15_d_10 := levelStep_fast (nl := 29) (nx := s15_x_9) (decHints s15_p_10 60 [3106095109788624195,13237967942385154850,986900453150235064,13842976793777269534,5476659726223416834,8194]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
def s15_x_10 := toC16 s15_d_10
set_option maxRecDepth 1000000 in
theorem s15_n_10 : 1 = s15_d_10.length := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 11 := lowSearch s15_B s15_l_10 (by decide +kernel)

def T_raw : Nat := 8678570838317890098
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s15_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) s15_B (by change LowN true s15_R s15_T 11; exact s15_L) h hlt

end PEqualNP.Outside.V_meta_130279__k13

theorem PEqualNP.Outside.V_meta_130279__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8678570838317890098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8678570838317890098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130279__k13.upper, PEqualNP.Outside.V_meta_130279__k13.lower⟩
