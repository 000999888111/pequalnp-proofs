import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133846__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 9838263505978427528
def w1 : Nat := 11574427654092267680
def w2 : Nat := 723401728380766730
def w3 : Nat := 2459565876494606882
def w4 : Nat := 12297829382473034410
def w5 : Nat := 17361641481138401520
def w6 : Nat := 14757395258967641292
def w7 : Nat := 16204198715729174752
def w8 : Nat := 15914838024376868060
def w9 : Nat := 17216961135462248174
def w10 : Nat := 5787213827046133840
def w11 : Nat := 12731870419501494448
def w12 : Nat := 16927600444109941482
def w13 : Nat := 4919131752989213764
def w14 : Nat := 13889313184910721216
def w15 : Nat := 3472328296227680304
def w16 : Nat := 17294086455919964160
def w17 : Nat := 11596945995831746800
def w18 : Nat := 18374966859414961920
def w19 : Nat := 16932104112457837306
def w20 : Nat := 67555025218437360
def w21 : Nat := 6124988953138320640
def w22 : Nat := 13455272147882261178
def w23 : Nat := 14916149568230969088
def w24 : Nat := 13522827173100698538
def w25 : Nat := 13902824189954408688
def w26 : Nat := 18062524867779689130
def w27 : Nat := 18216212550151634124
def w28 : Nat := 3674993371882992384
def w29 : Nat := 868082074056920076
def w30 : Nat := 5764695485306654720
def w31 : Nat := 12610271374108307200
def w32 : Nat := 17339123139398922400
def w33 : Nat := 17721934948970067440
def w34 : Nat := 12320347724212513530
def w35 : Nat := 18422818335611355050
def w36 : Nat := 18442521884633399280
def w37 : Nat := 1080880403494997760
def w38 : Nat := 281251638476748
def w39 : Nat := 18206079296368868520
def w40 : Nat := 18374311181117467306
def w41 : Nat := 216454033802592204
def w42 : Nat := 18374161063420502562
def w43 : Nat := 18446462603027742720
def w44 : Nat := 18229445395933298688
def w45 : Nat := 18446742978492890880
def w46 : Nat := 18445898553562562304
def w47 : Nat := 18229722472863562752
def w48 : Nat := 18413248040372076424
def w49 : Nat := 18197071959673076872
def w50 : Nat := 18432388630850633676
def w51 : Nat := 144865785184168618
def w52 : Nat := 18229445602091728944
def w53 : Nat := 18229723555195321596
def w54 : Nat := 12297679264776069666
def w55 : Nat := 18374967735588290508
def w56 : Nat := 23922057311223036
def w57 : Nat := 278021823069404
def w58 : Nat := 70932776479359228
def w59 : Nat := 18182435037542415444
def w60 : Nat := 12153241756550888700
def w61 : Nat := 12288822045777242762
def w62 : Nat := 18446462809186172976
def w63 : Nat := 32651595522244724
def w64 : Nat := 6085581855094232180
def w65 : Nat := 6052965443944084480
def w66 : Nat := 6076609840209491060
def w67 : Nat := 23644396265406580
def w68 : Nat := 18350760002822274814
def w69 : Nat := 18384256633160204288
def w70 : Nat := 18446500132451983906
def w71 : Nat := 280375465148160
def w72 : Nat := 15986934255957377024
def w73 : Nat := 18384537154654240546
def w74 : Nat := 18167798115411754016
def w75 : Nat := 217016253611704098
def w76 : Nat := 278159262022908
def w77 : Nat := 18446461649545002786
def w78 : Nat := 12369980804383309824
def w79 : Nat := 6076574518398440532
def w80 : Nat := 18229480717744349216
def w81 : Nat := 18422537230001766400
def w82 : Nat := 18446650250148948650
def w83 : Nat := 23644258826453076
def w84 : Nat := 47851476196393130
def w85 : Nat := 18229630835441313960
def w86 : Nat := 18158790778715962368
def w87 : Nat := 12153149036796881064
def w88 : Nat := 18423099080443690752
def w89 : Nat := 8536047675139039778
def w90 : Nat := 2459658596248614518
def w91 : Nat := 2521490371385369122
def w92 : Nat := 18158791861047721212
def w93 : Nat := 71494790130040866
def w94 : Nat := 18374402955978669602
def w95 : Nat := 17723341293061797120
def w96 : Nat := 6148820867675914240
def w97 : Nat := 9982943851654580874
def w98 : Nat := 14738254668489084040
def w99 : Nat := 18084954904991541930
def w100 : Nat := 18229670572478745804
def w101 : Nat := 18422553765625859850
def w102 : Nat := 12297922102227042046
def w103 : Nat := 12297643942965019138
def w104 : Nat := 18422537376030654498
def w105 : Nat := 3684563667122271010
def w106 : Nat := 18446687779573189836
def w107 : Nat := 18422762114489437320
def w108 : Nat := 3467824627879784480
def w109 : Nat := 225176545447116
def w110 : Nat := 18422540537126585090
def w111 : Nat := 61925439783567580
def w112 : Nat := 18220716218499529948
def w113 : Nat := 18206078574814362624
def w114 : Nat := 18422817605466914560
def w115 : Nat := 18350759642045021866
def w116 : Nat := 18441958780061024204
def w117 : Nat := 23644980380958972
def w118 : Nat := 18225219749408472268
def w119 : Nat := 6053114977525496832
def w120 : Nat := 6076759957906455804
def w121 : Nat := 18350756712877325312
def w122 : Nat := 18369897887471434956
def w123 : Nat := 18374967589559402410
def w124 : Nat := 18229538115687306324
def w125 : Nat := 18229688233384271068
def w126 : Nat := 15987159432502824140
def w127 : Nat := 9838338564826909900
def w128 : Nat := 11574515958619894000
def w129 : Nat := 57421771435671756
def w130 : Nat := 6076481798644432896
def w131 : Nat := 2314903191723978800
def w132 : Nat := 13511005043687472
def w133 : Nat := 6149102119314390988
def w134 : Nat := 6157828273091182640
def w135 : Nat := 18413530030744928256
def w136 : Nat := 18413810998915563402
def w137 : Nat := 18422255377067868072
def w138 : Nat := 6293499005738876928
def w139 : Nat := 242837450972380
def w140 : Nat := 12360317780800088968
def w141 : Nat := 12370073524137317460
def w142 : Nat := 6076763119002386396
def w143 : Nat := 18423099664559243144
def w144 : Nat := 12288259087233755784
def w145 : Nat := 18373748085135026824
def w146 : Nat := 18422254655513362176
def w147 : Nat := 18375530539512954794
def w148 : Nat := 18422817614056849154
def w149 : Nat := 18206079158929915016
def w150 : Nat := 18422818189582466952
def w151 : Nat := 18350757296992877704
def w152 : Nat := 18423043589466213512
def w153 : Nat := 18229723349036891340
def w154 : Nat := 18441395830107471820
def w155 : Nat := 18422255239628914568
def w156 : Nat := 8391460049216894068
def w157 : Nat := 18445899137678114696
def w158 : Nat := 18229722679021993008
def w159 : Nat := 18441958788650958798
def w160 : Nat := 18422818198172401546
def w161 : Nat := 12297794060661983882
def w162 : Nat := 70932570320928972
def w163 : Nat := 62205969867538432
def w164 : Nat := 280521494036258
def w165 : Nat := 18446462749056630818
def w166 : Nat := 18374686483949813760
def w167 : Nat := 71776265106817058
def w168 : Nat := 18437172829282500352
def w169 : Nat := 23925373025976320
def w170 : Nat := 281105609588650
def w171 : Nat := 71776849222369450
def w172 : Nat := 18398892232440938240
def w173 : Nat := 71776119077928960
def w174 : Nat := 18398611118241414996
def w175 : Nat := 18446555322781750356
def w176 : Nat := 92719754007636
def w177 : Nat := 70931694147600384
def w178 : Nat := 47288517652906152
def w179 : Nat := 1082331758844
def w180 : Nat := 18374967941746720764
def w181 : Nat := 15987177248027172096
def w182 : Nat := 6148914326164296960
def w183 : Nat := 2521771846362145314
def w184 : Nat := 12321754755499010730
def w185 : Nat := 6510615555426900570
def w186 : Nat := 747327101406743050
def w187 : Nat := 18085043209519168250
def w188 : Nat := 3617008641903833650
def w189 : Nat := 14902075604643794638
def w190 : Nat := 18377781652132396810
def w191 : Nat := 68961369310167040
def w192 : Nat := 15891193765550414984
def w193 : Nat := 9838356225732435164
def w194 : Nat := 18384538108136980480
def w195 : Nat := 15852913529486105820
def w196 : Nat := 3689330050029789730
def w197 : Nat := 1083959766197927850
def w198 : Nat := 17361376567555522560
def w199 : Nat := 12297917687000660730
def w200 : Nat := 264913582878960
def w201 : Nat := 217016837727256490
def w202 : Nat := 18446462233660555178
def w203 : Nat := 18206079657146121468
def w204 : Nat := 18446743854666219468
def w205 : Nat := 18422818696388607998
def w206 : Nat := 18441902704967994572
def w207 : Nat := 18422801799987261600
def w208 : Nat := 18422590143998865440
def w209 : Nat := 3689348595698578176
def w210 : Nat := 18422537917196533920
def w211 : Nat := 1106213537951911770
def w212 : Nat := 18445055228143861760
def w213 : Nat := 18445055571741245520
def w214 : Nat := 14761898927315537116
def w215 : Nat := 1083695196212432650
def w216 : Nat := 18423944604885647360
def w217 : Nat := 12297828652328593920
def w218 : Nat := 24206478635564970
def w219 : Nat := 18398611856975790080
def w220 : Nat := 47565955360423164
def w221 : Nat := 18230009076031291562
def w222 : Nat := 48128913903910142
def w223 : Nat := 6149008514797120170
def w224 : Nat := 18398892962585378730
def w225 : Nat := 23926103170416810
def w226 : Nat := 12297641735351828480
def w227 : Nat := 187647121205930
def w228 : Nat := 12250071364765024000
def w229 : Nat := 18437173705455828940
def w230 : Nat := 62206846040867020
def w231 : Nat := 18182434676765162496
def w232 : Nat := 8463724059399893040
def w233 : Nat := 18388477864458649392
def w234 : Nat := 6149099026937937148
def w235 : Nat := 12288352837779914700
def w236 : Nat := 6293594663250515712
def w237 : Nat := 12370168820871703296
def w238 : Nat := 18399174806929342464
def w239 : Nat := 18422818704978542592
def w240 : Nat := 12321473280522234538
def w241 : Nat := 12297829743250287358
def w242 : Nat := 71495374245593258
def w243 : Nat := 6148632851187520768
def w244 : Nat := 12153149397574134012
def w245 : Nat := 12176792934846081192
def w246 : Nat := 71776995251257548
def w247 : Nat := 12370130922080274568
def w248 : Nat := 6076574157621187584
def w249 : Nat := 12152963597288865792
def w250 : Nat := 12297791853048793224
def w251 : Nat := 3616990980998308386
def w252 : Nat := 18398610757464162048
def w253 : Nat := 12153113714985830536
def w254 : Nat := 18445899429735890892
def w255 : Nat := 876173328588
def w256 : Nat := 2459583537400132146
def w257 : Nat := 47851836973646078
def w258 : Nat := 15987178124200500684
def w259 : Nat := 18374403540094221994
def w260 : Nat := 12321473572580010734
def w261 : Nat := 18422817648416587530
def w262 : Nat := 68962400102318320
def w263 : Nat := 18441957903887695616
def w264 : Nat := 18379751934020157184
def w265 : Nat := 18436892453817352192
def w266 : Nat := 9570295239278626
def w267 : Nat := 18384537008625352448
def w268 : Nat := 37529424241186
def w269 : Nat := 17072280789786094828
def w270 : Nat := 18420003542893920160
def w271 : Nat := 6872211557990727680
def w272 : Nat := 17723248521768181920
def w273 : Nat := 18445335603609009920
def w274 : Nat := 18446743021442563850
def w275 : Nat := 17723071912712929280
def w276 : Nat := 18443928228725128960
def w277 : Nat := 15914595186925895680
def w278 : Nat := 18397485201154441040
def w279 : Nat := 18446550907555369040
def w280 : Nat := 12659337080509235200
def w281 : Nat := 18446463333172183210
def w282 : Nat := 14974187289516638208
def w283 : Nat := 18446727516610621680
def w284 : Nat := 1085086035472220160
def w285 : Nat := 18446515585744318512
def w286 : Nat := 18441958926089912302
def w287 : Nat := 18441677528422547456
def w288 : Nat := 3684507446000353280
def w289 : Nat := 3689292520605548544
def w290 : Nat := 23925665083752516
def w291 : Nat := 18389322083230547712
def w292 : Nat := 14738310889611001770
def w293 : Nat := 14770906264011328764
def w294 : Nat := 18446463633819894000
def w295 : Nat := 18225219886847425772
def w296 : Nat := 1107604033614315520
def w297 : Nat := 18445336677350834170
def w298 : Nat := 22518341739479120
def w299 : Nat := 723578337436019370
def w300 : Nat := 18442520853841248000
def w301 : Nat := 18445336333753450410
def w302 : Nat := 3689345503322124336
def w303 : Nat := 71777149870080240
def w304 : Nat := 23925716623360080
def w305 : Nat := 12297652773417781770
def w306 : Nat := 14757448241684217084
def w307 : Nat := 18422818679208738810
def w308 : Nat := 14974412466062085324
def w309 : Nat := 18379188984066604800
def w310 : Nat := 17339139675023015850
def w311 : Nat := 18446743708637331370
def w312 : Nat := 3689348741727466274
def w313 : Nat := 17361641137541017760
def w314 : Nat := 1085102571096313610
def w315 : Nat := 14757451480089559022
def w316 : Nat := 18398836449405684804
def w317 : Nat := 18398876083363901520
def w318 : Nat := 17216923606038006988
def w319 : Nat := 3684563521093382912
def w320 : Nat := 18445336634401161200
def w321 : Nat := 1083695153262759680
def w322 : Nat := 3688504376926679856
def w323 : Nat := 6149085781258793200
def w324 : Nat := 18432107379212156928
def w325 : Nat := 14757432788391882478
def w326 : Nat := 17723336826295808240
def w327 : Nat := 3544667365259161648
def w328 : Nat := 17072298450691620092
def w329 : Nat := 18420003886491303920
def w330 : Nat := 12295108391841366000
def w331 : Nat := 6193857894752256240
def w332 : Nat := 18374967890207113200
def w333 : Nat := 6148895926524396612
def w334 : Nat := 52982716575792
def w335 : Nat := 14771750482783227084
def w336 : Nat := 6148838528581439504
def w337 : Nat := 6148909172203540560
def w338 : Nat := 8463671076683317248
def w339 : Nat := 71776325236359216
def w340 : Nat := 18441865175543753386
def w341 : Nat := 6148914618222073156
def w342 : Nat := 12297923133019193326
def w343 : Nat := 12302614457078229674
def w344 : Nat := 18398892524498714436
def w345 : Nat := 52636550801588394
def w346 : Nat := 18413248186400964522
def w347 : Nat := 6129774027743515904
def w348 : Nat := 18445242875265067690
def w349 : Nat := 12297923184558800890
def w350 : Nat := 4923635421337109588
def w351 : Nat := 6148821211273298000
def w352 : Nat := 18377782339327164330
def w353 : Nat := 6076556857492915268
def w354 : Nat := 1085350949055099120
def w355 : Nat := 18422818292661682080
def w356 : Nat := 18398892576038322000
def w357 : Nat := 49258851080274090
def w358 : Nat := 18420003585843593130
def w359 : Nat := 17723342323853948400
def w360 : Nat := 4923916827594409028
def w361 : Nat := 66992066674950382
def w362 : Nat := 17216698429492559872
def w363 : Nat := 18446725308997431022
def w364 : Nat := 262705969688302
def w365 : Nat := 1229764173535182848
def w366 : Nat := 2459528347070365696
def w367 : Nat := 18446639212082995360
def w368 : Nat := 70369817935872250
def w369 : Nat := 18084767257870336000
def w370 : Nat := 275951648832250
def w371 : Nat := 18446473641093696010
def w372 : Nat := 14766965554206919918
def w373 : Nat := 47850746051952640
def w374 : Nat := 730144440490
def w375 : Nat := 6125175870115086080
def w376 : Nat := 6144129543616877892
def w377 : Nat := 14355223815585792
def w378 : Nat := 13527593556008217258
def w379 : Nat := 9838301035402668714
def w380 : Nat := 12295014589755599520
def w381 : Nat := 6147507294877799760
def w382 : Nat := 18442240478376099840
def w383 : Nat := 281406257299440
def w384 : Nat := 12252792698994076170
def w385 : Nat := 18378908608601456640
def w386 : Nat := 12297818344407081120
def w387 : Nat := 12659524727630441130
def w388 : Nat := 11574438692158220970
def w389 : Nat := 12249978636421081770
def w390 : Nat := 18446744069414584320

def s0_T : Nat := 2893606913523066920
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32]
def s0_QM : List Nat := [1,2,4,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w5],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [4896]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w6,w7],[w8,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w6,w9,w5],[w3,w6,w5],[w1,w6,w5],[w10,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w11],[w12,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w9,w5],[w13,w4,w5],[w4,w14,w5],[w15,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 1930384845616847562
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[3,0,2],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(71777214294589695,3,[1,0,2],false)]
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
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,1)]),(2,[(3,1,2)]),(0,[(0,0,1)]),(3,[(0,1,2)]),(0,[(2,0,1)]),(3,[(3,1,2)]),(1,[(1,0,1)]),(1,[(3,0,2),(1,3,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,64,128,512,2048,4096]
def s5_QM : List Nat := [1,4,16,32,256,1024,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 18 18 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,1,3,0,4,5,19,18,20,22,23,10,14,9,21,8],[24,25,11,26,27,15,16,13,12,6,7,28,29,30,31,17]]
def s5_d_3 : List (List Nat) := [[w4,w6,w7,w16],[w15,w17,w4,w18],[w6,w19,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [203]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 3 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w4,w6,w7,w5,w18],[w4,w6,w9,w16,w5],[w20,w4,w6,w9,w5],[w17,w4,w6,w5,w18],[w21,w4,w14,w5,w18],[w15,w21,w4,w5,w18],[w4,w22,w6,w5,w18],[w15,w4,w22,w5,w18],[w15,w4,w23,w5,w18],[w4,w24,w6,w5,w18],[w4,w25,w6,w5,w18],[w4,w6,w5,w26,w18],[w4,w6,w16,w5,w26],[w4,w6,w16,w5,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 22 [10209766277766411281,86720531]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 14 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w4,w6,w9,w5,w18],[w10,w4,w6,w5,w18],[w21,w4,w6,w5,w18],[w4,w14,w5,w18],[w15,w4,w6,w5,w18],[w15,w4,w5,w18],[w28,w4,w6,w5,w18],[w4,w6,w16,w5,w18],[w4,w6,w16,w5],[w20,w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 14) (nx := s5_x_4) (decHints s5_P 193 [8161666995789697251,3549983333035430912,4697850360343372371,3684858959018067220,3119620168895243689,5022426187239070027,135464321357504771,16216132622189936865,827267180175588160,864762748271279626,5988716927451742433,167236819191157285,12881890443254571582,166076469268832337,9080606742957656034]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 10 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 10) (nx := s5_x_5) (decHints s5_P 28 [266138040999809907,11178087568339245713,0]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 7668058320836127338
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64]
def s6_QM : List Nat := [1,4,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,2,5]]
def s6_d_1 : List (List Nat) := [[w4,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w14,w6],[w4,w14],[w29,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 3) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2170205185142300190
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16]
def s7_QM : List Nat := [1,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,2,5]]
def s7_d_1 : List (List Nat) := [[w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w4,w9,w5],[w9,w5],[w3,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w4,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7378697629483820646
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 2 2 4 5 15 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_1 : List (List Nat) := [[w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 2 := lowSearch s8_B s8_l_1 (by decide +kernel)

def s9_T : Nat := 2008636083161537504
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (12297829382473034410,2,[2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(3689348814741910323,4,[3,0,2],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true),(12297829382473034410,2,[2,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(1,0,1)]),(3,[(3,0,1)]),(0,[(2,0,1)]),(1,[(3,1,2)]),(2,[(3,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,8,9,11,12],[0,1,2,3,4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,256,512,2048,4096]
def s9_QM : List Nat := [1,2,4,8,16,1024,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 11 11 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,5,4,6,8,17,11,12,13,14,15,16,7],[19,18,9,20,21,22,23,24,10,25,26]]
def s9_d_4 : List (List Nat) := [[w21,w9,w5,w18],[w4,w9,w16,w5,w18],[w20,w4,w9,w5,w18],[w13,w10,w5,w18],[w13,w4,w16,w5,w18],[w20,w13,w4,w5,w18],[w30,w4,w6,w5,w18],[w4,w31,w6,w5,w18],[w10,w21,w6,w5,w18],[w4,w6,w32,w5,w18],[w21,w4,w6,w33,w18],[w21,w17,w4,w6,w18],[w17,w4,w6,w5,w18],[w17,w4,w6,w18],[w4,w6,w5,w26,w18],[w4,w34,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 30 [6935594278635070481,8278799685536203810]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 16 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w4,w9,w5,w18],[w13,w4,w5,w18],[w10,w4,w6,w5,w18],[w4,w6,w5,w18,w35],[w21,w4,w6,w5,w18],[w4,w6,w16,w5,w18],[w20,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 16) (nx := s9_x_4) (decHints s9_P 122 [13161737569355956480,2162205972835078240,5102847611587371,16154442078708217176,4085347693468976560,1025052778206396469,12745360328469756843,1303808241932698885,1306331942564848466,3999161004002869]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 7 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 7) (nx := s9_x_5) (decHints s9_P 26 [12689737131776608544,15819438596166162]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 1939392182312639210
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s10_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2]]
def s10_d_5 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 9 [1093043712039904]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 282605188830462956
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1085102592571150095,2,[1,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,2,[1,3],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,256,512]
def s11_QM : List Nat := [1,2,16,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3,5,4,6,7,8]]
def s11_d_3 : List (List Nat) := [[w4,w5,w27,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [3]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w4,w6,w16,w5,w18],[w4,w6,w5,w18,w36],[w20,w4,w6,w5,w18],[w37,w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 12 [88106992747266]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 17 [9084006876489581056,34660]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1071873066799206112
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,2,4,8,16,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [736]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 16928163402653428460
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,16,256,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 168324604502606422
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,64,512]
def s14_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1248]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12154274953883855020
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 215613122155512574
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16,32,64,128,512]
def s16_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w4,w6,w5,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 168601904771169930
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71777214294589695,7,[1,2,4,0],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (17361641481138401520,6,[1,3,0,4],false) := mkSlice (w := 4) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (281470681808895,5,[3,0,1,2],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (67555025218437360,4,[1,4,0],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (3472328296227680304,4,[3,0,4],false) := mkSlice (w := 4) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SliceProp true s17_R s17_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SliceProp true s17_R s17_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SliceProp true s17_R s17_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SliceProp true s17_R s17_T (71776119077928960,4,[1,2,0],false) := mkSlice (w := 16) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SliceProp true s17_R s17_T (12297829382473034410,4,[4,2,1,3],true) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_20 : SliceProp true s17_R s17_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_21 : SliceProp true s17_R s17_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_22 : SliceProp true s17_R s17_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_23 : SliceProp true s17_R s17_T (47851476196393130,3,[4,2,1],true) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false),(71777214294589695,7,[1,2,4,0],false),(1085102592571150095,6,[0,3,1,4],false),(17361641481138401520,6,[1,3,0,4],false),(6148914691236517205,5,[1,2,3,4],false),(281470681808895,5,[3,0,1,2],false),(18446462603027742720,5,[0,1,2,3],false),(3689292520605548544,4,[0,3,2],false),(4222189076152335,4,[0,1,4],false),(67555025218437360,4,[1,4,0],false),(14355442858917939,4,[4,0,2],false),(13889313184910721216,4,[0,3,4],false),(3472328296227680304,4,[3,0,4],false),(868082074056920076,4,[0,3,4],false),(1085086035472220160,4,[0,3,1],false),(361700864190383365,4,[1,3,4],false),(1229782938247303441,4,[2,3,4],false),(71776119077928960,4,[1,2,0],false),(12297829382473034410,4,[4,2,1,3],true),(18374966859414961920,4,[0,1,2,4],false),(56294136361779,3,[3,0,2],false),(3674993371882992384,3,[0,2,4],false),(1080880403494997760,3,[0,1,4],false),(47851476196393130,3,[4,2,1],true)]
set_option maxRecDepth 16384 in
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(0,[(1,0,1)]),(1,[(3,0,3)]),(9,[(3,0,2)]),(1,[(1,0,3)]),(13,[(1,0,1)]),(11,[(1,0,1)]),(11,[(2,0,1)]),(0,[(3,0,3)]),(0,[(3,1,3)]),(7,[(1,0,1)]),(1,[(3,0,3),(1,0,1)]),(0,[(3,1,3),(1,4,0)]),(0,[(3,1,2)]),(1,[(1,0,1)]),(7,[(3,1,2)]),(0,[(0,2,3)]),(8,[(0,1,2)]),(15,[(0,0,2)]),(15,[(2,0,2)]),(17,[(1,0,1)]),(0,[(3,0,2)]),(9,[(3,0,2),(1,3,1)]),(15,[(2,0,1)]),(1,[(3,0,3),(3,4,2)]),(0,[(1,0,1),(1,0,2)]),(15,[(0,0,1)]),(15,[(0,0,1),(0,0,2)]),(0,[(3,1,2),(1,4,0)]),(0,[(0,2,3),(3,0,1)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,0,1)]),(0,[(1,0,1),(0,4,2)]),(0,[(0,2,3),(1,4,0)]),(9,[(0,0,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(3,0,3)]),(0,[(3,1,2),(3,0,3)]),(0,[(3,0,3),(1,0,2)]),(0,[(0,1,2),(1,0,3)]),(3,[(0,2,3)]),(3,[(3,2,3)]),(3,[(3,2,3),(0,0,2)]),(3,[(0,2,3),(0,0,2)]),(3,[(0,2,3),(1,4,1)]),(12,[(0,1,2),(1,3,0)]),(3,[(1,2,3)]),(14,[(1,0,1)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[(3,0,1)]),(17,[(3,0,1)]),(3,[(2,2,3)]),(1,[(1,0,1),(0,2,3)]),(0,[(0,2,3),(1,0,1)]),(0,[(2,2,3),(1,0,1)]),(10,[(3,0,2)]),(16,[(0,0,1),(0,0,2)]),(16,[(0,0,1)]),(16,[(0,0,2)]),(16,[(2,0,2)]),(1,[(2,2,3),(1,0,1)]),(16,[(2,0,1)]),(10,[(0,0,2)]),(9,[(1,0,1)]),(10,[(1,0,1)]),(7,[(0,1,2)]),(14,[(0,1,2)]),(14,[(3,1,2)]),(1,[(2,2,3),(1,4,0)]),(11,[(3,0,1)]),(0,[(3,0,3),(3,4,2)]),(1,[(3,0,1),(2,2,3)]),(16,[(2,0,1),(2,0,2)]),(10,[(2,0,1)]),(12,[(3,1,2)]),(9,[(2,0,1)]),(9,[(1,0,1),(0,3,2)]),(0,[(3,1,3),(3,4,2)]),(1,[(3,0,1),(3,0,2)]),(1,[(3,0,2)]),(13,[(3,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,7,9,10,11,12,13,14,15,17,18,20,22,25],[0,2,4,5,6,8,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,128,512,1024,2048,4096,8192,16384,32768,131072,262144,1048576,4194304,33554432]
def s17_QM : List Nat := [1,4,16,32,64,256,65536,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 105 105 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[7,11,4,3,2,9,8,5,15,6,0,10,1,21,16,17],[14,20,12,19,13,18,43,22,28,26,38,24,64,33,41,42],[63,46,31,69,23,29,71,37,82,67,75,32,49,83,34,72],[30,56,84,105,39,81,85,60,106,118,35,76,70,109,40,107],[57,131,177,110,112,119,121,130,77,25,36,111,114,116,122,123],[124,125,138,141,145,150,156,230,44,108,152,161,186,208,238,261],[262,264,270,113,126,127,140,142,143,146,153,162,163,165,169,175],[178,181,188,201,224,235,254,47,94,73,115,117,120,128,129,134],[139,147,148,170,55,180,182,183,184,187,195,202,214,215,222,87],[226,228,252,253,256,260,275,284,286,295,74,45,65,151,157,160],[166,167,168,172,173,190,203,209,213,225,227,231,237,239,242,243],[248,251,257,259,263,265,268,269,271,274,279,281,282,292,294,297],[361,379,394,485,53,132,135,136,59,144,149,155,164,171,174,176],[179,185,189,191,193,194,198,199,200,216,223,229,233,234,240,244],[249,255,258,266,267,272,273,278,280,285,287,293,296,301,323,324],[334,340,384,27,133,158,159,192,196,197,205,207,210,211,217,218],[220,221,232,236,241,246,250,276,277,283,289]]
def s17_d_2 : List (List Nat) := [[w38,w39,w40],[w41,w39,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3_0 : List (List Nat) := [[w39,w42,w18,w43],[w3,w39,w44,w45],[w39,w44,w42,w18],[w3,w39,w44,w46],[w3,w39,w47,w43],[w4,w39,w44,w48],[w4,w49,w39,w44],[w39,w40,w50,w43],[w38,w4,w39,w44],[w39,w44,w40,w50],[w51,w39,w44,w50],[w41,w4,w39,w44],[w4,w39,w52,w43],[w38,w53,w40,w35],[w41,w53,w40,w35],[w54,w39,w44,w18],[w4,w39,w44,w55],[w56,w4,w6,w47],[w57,w58,w4,w59],[w38,w58,w60,w4],[w60,w4,w52,w18],[w58,w60,w61,w43],[w58,w60,w4,w62],[w63,w60,w4,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_0 : LevelN true s17_T 3 s17_d_3_0 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 11 [15987089892908134511,1574800651]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3_1 : List (List Nat) := [[w63,w64,w4,w44],[w65,w66,w4,w44],[w67,w66,w4,w44],[w53,w68,w48,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3_1 : LevelN true s17_T 3 s17_d_3_1 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 3 [196981519]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_d_3 : List (List Nat) := (s17_d_3_0 ++ s17_d_3_1)
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := (LevelN_append s17_l_3_0 s17_l_3_1)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 28 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w4,w53,w18,w69,w70],[w71,w4,w72,w53,w73],[w4,w74,w44,w18,w73],[w75,w4,w53,w18,w43],[w76,w4,w44,w18,w73],[w4,w44,w53,w73,w45],[w4,w44,w53,w73,w46],[w4,w44,w53,w18,w77],[w75,w4,w44,w53,w18],[w4,w47,w53,w73,w43],[w4,w78,w53,w18,w70],[w79,w4,w80,w18,w43],[w71,w3,w72,w53,w35],[w3,w53,w18,w81,w82],[w4,w8,w39,w18,w43],[w3,w79,w39,w18,w43],[w58,w3,w4,w39,w43],[w3,w4,w39,w44,w18],[w3,w4,w53,w81,w45],[w58,w3,w39,w43],[w3,w39,w44,w18,w35],[w3,w39,w44,w18,w43],[w3,w39,w44,w18],[w3,w39,w53,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 27 [12881155852705402625,2525941257753844651,13672574099802283405,2377301086469033470]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w53,w42,w18,w35,w43],[w76,w3,w44,w18,w35],[w3,w44,w53,w35,w45],[w44,w53,w42,w18,w35],[w3,w44,w53,w35,w46],[w3,w47,w53,w35,w43],[w83,w3,w59,w53,w43],[w58,w3,w59,w43],[w84,w53,w42,w18,w43],[w76,w84,w3,w44,w18],[w84,w44,w53,w42,w18],[w3,w79,w85,w18,w43],[w3,w4,w86,w85,w43],[w60,w4,w8,w18,w43],[w3,w79,w60,w18,w43],[w58,w3,w60,w4,w43],[w3,w60,w4,w44,w18],[w3,w87,w47,w18,w43],[w3,w4,w53,w88,w43],[w79,w89,w53,w18,w43],[w90,w79,w53,w18,w43],[w3,w79,w53,w88,w43],[w91,w4,w53,w18,w43],[w58,w3,w4,w47,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 14 [16281655075553701773,18353593358899486968,17421]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w58,w3,w4,w92,w43],[w58,w91,w4,w53,w43],[w76,w4,w44,w42,w18],[w3,w4,w92,w44,w18],[w93,w4,w44,w53,w18],[w91,w4,w44,w53,w18],[w4,w53,w94,w18,w43],[w4,w6,w5,w95,w81],[w38,w96,w4,w53,w35],[w97,w53,w18,w81,w43],[w4,w98,w32,w44,w18],[w6,w99,w39,w18,w43],[w4,w39,w100,w18,w43],[w4,w6,w44,w18,w101],[w4,w6,w5,w47,w81],[w56,w4,w6,w5,w45],[w79,w4,w39,w50,w43],[w4,w39,w44,w35,w50],[w4,w49,w39,w53,w43],[w4,w39,w44,w50,w43],[w4,w39,w44,w50],[w38,w4,w39,w53,w43],[w38,w83,w4,w53,w43],[w53,w40,w35,w50,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 29 [859021500986734593,17678932957318881067,12691103218558517009,1117720297573842365,3801]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w76,w4,w44,w35,w50],[w38,w4,w44,w53,w35],[w44,w53,w40,w35,w50],[w51,w44,w53,w35,w50],[w41,w4,w44,w53,w35],[w102,w53,w35,w50,w43],[w76,w102,w53,w35,w50],[w76,w103,w53,w35,w50],[w4,w52,w53,w35,w43],[w4,w53,w104,w35,w43],[w105,w4,w39,w44,w18],[w58,w4,w39,w43,w106],[w58,w4,w53,w107,w43],[w4,w39,w44,w18,w106],[w4,w98,w39,w44,w18],[w108,w4,w39,w44,w18],[w6,w39,w40,w18,w43],[w109,w4,w39,w44,w18],[w4,w6,w39,w44,w45],[w0,w4,w39,w44,w18],[w6,w39,w44,w40,w18],[w51,w6,w39,w44,w18],[w4,w39,w44,w100,w18],[w4,w6,w39,w44,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 45 [18392439168904134352,17585976192459218848,13672562022825655728,2215125669929467314,13744350386353142031,15849290450832425214,230563803]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w4,w6,w39,w47,w43],[w4,w6,w44,w18,w110],[w4,w6,w47,w53,w81],[w56,w4,w6,w53,w45],[w111,w4,w59,w53,w43],[w57,w4,w59,w53,w18],[w58,w4,w59,w112,w43],[w58,w4,w59,w43,w106],[w4,w113,w53,w50,w43],[w4,w44,w53,w114,w50],[w76,w4,w53,w114,w50],[w6,w5,w113,w115,w43],[w4,w113,w53,w116,w43],[w4,w44,w53,w114,w116],[w76,w4,w53,w114,w116],[w4,w113,w53,w43,w106],[w117,w4,w53,w43,w106],[w6,w113,w53,w115,w43],[w4,w113,w118,w53,w43],[w119,w120,w4,w6,w44],[w117,w120,w4,w6,w44],[w120,w4,w44,w18,w50],[w4,w53,w121,w122,w43],[w4,w44,w53,w123,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 26 [16961434921161568783,18353929889253252412,13669285973083252289,11]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w58,w4,w124,w125,w43],[w58,w4,w124,w50,w43],[w58,w60,w4,w126,w43],[w58,w127,w128,w4,w43],[w129,w20,w60,w4,w43],[w38,w130,w4,w53,w18],[w58,w127,w60,w4,w43],[w58,w131,w60,w4,w43],[w131,w60,w4,w44,w18],[w58,w60,w4,w50,w43],[w60,w4,w44,w18,w50],[w38,w60,w4,w53,w18],[w58,w60,w4,w43,w106],[w129,w58,w60,w4,w43],[w132,w58,w60,w4,w43],[w58,w0,w60,w4,w43],[w109,w58,w60,w4,w43],[w38,w58,w96,w4,w53],[w96,w133,w4,w53,w18],[w96,w4,w52,w53,w18],[w58,w134,w4,w53,w43],[w58,w96,w61,w53,w43],[w58,w96,w4,w53,w62],[w4,w53,w135,w136,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 19 [2256849533152985009,2664494437693280758,11743469230780183839]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w38,w4,w53,w137,w43],[w38,w138,w4,w53,w18],[w4,w8,w53,w88,w43],[w139,w4,w78,w53,w18],[w83,w4,w140,w53,w43],[w4,w141,w6,w53,w18],[w142,w4,w53,w18,w43],[w79,w4,w52,w18,w43],[w79,w4,w53,w143,w43],[w4,w53,w143,w43],[w63,w64,w4,w53,w43],[w64,w4,w44,w18,w43],[w64,w4,w44,w18],[w76,w144,w4,w44,w18],[w4,w44,w53,w145,w18],[w144,w102,w53,w18,w43],[w76,w144,w102,w53,w18],[w38,w4,w53,w40,w18],[w4,w44,w53,w146,w50],[w41,w4,w53,w40,w18],[w4,w44,w53,w147,w50],[w41,w130,w4,w53,w18],[w76,w4,w53,w148,w50],[w65,w66,w4,w53,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 32 [12876334184170260155,5715333872396320182,13406968499474252739,828768004875]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_7 : List (List Nat) := [[w67,w66,w4,w53,w43],[w67,w4,w53,w43],[w66,w4,w44,w18],[w4,w149,w53,w18,w43],[w4,w44,w53,w18,w150],[w4,w149,w53,w150,w43],[w4,w149,w53,w43],[w4,w44,w53,w150],[w76,w4,w53,w150],[w4,w53,w151,w43],[w58,w4,w53,w152,w43],[w58,w4,w47,w153,w43],[w83,w4,w53,w43,w62],[w76,w4,w100,w40,w18],[w4,w44,w53,w55,w46],[w4,w44,w53,w146,w154],[w4,w44,w53,w18,w155],[w4,w44,w53,w155],[w156,w4,w44,w18,w46],[w4,w44,w53,w48,w46],[w4,w44,w53,w18,w157],[w4,w44,w158,w18,w46],[w76,w4,w53,w148,w159],[w76,w4,w53,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_7 : LevelN true s17_T 4 s17_d_4_7 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 64 [17127438654466939677,9707146225621401874,12876549919069494059,17129086855262158269,13525978424882152128,12752807375970418107,16339320817223317174,15108548980145]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_8 : List (List Nat) := [[w76,w161,w53,w160],[w162,w4,w47,w53,w43],[w0,w53,w68,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_8 : LevelN true s17_T 4 s17_d_4_8 := levelStep_fast (nl := 28) (nx := s17_x_3) (decHints s17_P 11 [15842462049546997292,2835329807]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := (((s17_d_4_0 ++ s17_d_4_1) ++ (s17_d_4_2 ++ s17_d_4_3)) ++ ((s17_d_4_4 ++ s17_d_4_5) ++ (s17_d_4_6 ++ (s17_d_4_7 ++ s17_d_4_8))))
set_option maxRecDepth 16384 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append (LevelN_append s17_l_4_0 s17_l_4_1) (LevelN_append s17_l_4_2 s17_l_4_3)) (LevelN_append (LevelN_append s17_l_4_4 s17_l_4_5) (LevelN_append s17_l_4_6 (LevelN_append s17_l_4_7 s17_l_4_8))))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 195 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w3,w9,w5,w35,w43,w45],[w4,w6,w9,w5,w81,w45],[w4,w53,w18,w73,w43,w70],[w4,w6,w5,w18,w69,w70],[w4,w72,w53,w18,w73,w43],[w3,w4,w53,w73,w43,w45],[w3,w4,w53,w18,w69,w43],[w163,w3,w4,w53,w18,w43],[w4,w53,w18,w73,w43,w82],[w96,w4,w53,w18,w73,w43],[w79,w4,w53,w18,w73,w43],[w58,w4,w53,w73,w43],[w4,w74,w53,w18,w73,w43],[w111,w4,w53,w18,w43],[w4,w44,w53,w18,w73,w43],[w4,w44,w53,w18,w73],[w76,w4,w53,w18,w73,w43],[w76,w4,w53,w18,w73],[w4,w53,w73,w43,w45],[w4,w53,w18,w69,w73,w43],[w164,w4,w53,w18,w73,w43],[w4,w53,w18,w165],[w3,w53,w18,w35,w43,w70],[w3,w4,w53,w166,w18,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 162 [804891992517323564,52020141691624704,50303415882923985,12734077139455881904,3125700119726448992,3103182504856329750,3125504834743124214,16281269884504706582,14893420151404819215,10447981833039579059,12817579839255877679,1081122485332607664,16213043230737754898,3103528559296866435,3099233768025297166,1288098220974715147,581721583754678334]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w167,w3,w4,w53,w18,w43],[w79,w4,w53,w18,w43,w70],[w58,w4,w53,w43,w70],[w4,w44,w53,w18,w70],[w4,w80,w53,w18,w43],[w3,w72,w53,w18,w35,w43],[w3,w4,w53,w18,w168,w43],[w3,w4,w72,w53,w166,w18],[w71,w3,w4,w72,w53,w18],[w3,w53,w18,w35,w43,w82],[w3,w6,w5,w18,w81,w82],[w3,w96,w53,w18,w35,w43],[w4,w8,w53,w18,w35,w43],[w3,w79,w53,w18,w35,w43],[w58,w3,w4,w53,w35,w43],[w3,w4,w39,w53,w18,w43],[w83,w3,w4,w53,w18,w43],[w3,w4,w44,w53,w18,w35],[w76,w3,w4,w53,w18,w35],[w3,w4,w53,w35,w43,w45],[w3,w4,w53,w18,w81,w43],[w169,w3,w4,w53,w18,w43],[w3,w4,w6,w5,w81,w45],[w3,w5,w53,w35,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 146 [1098599839281773835,12713656369461295995,9817302619095745202,3958360973041787,12745253061941492667,1016603018243871410,3099867093788586464,5754764770105536688,50312349618450608,1004761147497427120,9827222771284519683,12816014120296968369,18090690451296550576,18280883512170045233,16130507515244528397,9520344083236566576,18434393872982061067,34881]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w58,w3,w53,w35,w43],[w3,w39,w53,w18,w35,w43],[w3,w39,w53,w18,w43],[w83,w3,w53,w18,w43],[w3,w44,w53,w18,w35,w43],[w3,w44,w53,w18,w35],[w76,w3,w53,w18,w35,w43],[w76,w3,w53,w18,w35],[w3,w53,w35,w43,w45],[w3,w53,w18,w81,w35,w43],[w170,w3,w53,w18,w35,w43],[w3,w59,w53,w18,w43],[w84,w58,w3,w53,w43],[w84,w3,w44,w53,w18,w43],[w84,w3,w44,w53,w18],[w76,w84,w3,w53,w18,w43],[w76,w84,w3,w53,w18],[w3,w79,w53,w18,w43,w82],[w3,w4,w86,w53,w43,w82],[w58,w3,w4,w53,w43,w82],[w3,w4,w44,w53,w18,w82],[w3,w4,w85,w53,w18,w43],[w171,w3,w4,w53,w18,w43],[w3,w4,w53,w18,w172,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 209 [3164766890665642888,12876553430091107083,12814463935449185982,12876562911530496176,5904991736349334926,12848747659195396075,13741241945173111486,3818686066369674930,16960833340497244856,1103660900096522895,11742607296077495996,12883689311546642155,15842514692375036158,17906506408836117775,1020985550025206564,9273671054780992392,12819632150730713899,3164671452208755390,12733842058834263183,795778050850468066,555947754436684779,13102613230130097131,16965612984047727102,1075056201247222528,5097179234511598321,12731819021665655643,3143551003308214]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w96,w4,w8,w53,w18,w43],[w3,w130,w4,w53,w18,w43],[w3,w60,w4,w53,w18,w43],[w3,w79,w96,w53,w18,w43],[w3,w96,w4,w86,w53,w43],[w58,w3,w96,w4,w53,w43],[w3,w96,w4,w44,w53,w18],[w76,w3,w96,w4,w53,w18],[w3,w4,w5,w47,w18,w43],[w173,w4,w8,w53,w18,w43],[w3,w53,w18,w137,w43],[w3,w87,w53,w18,w43,w45],[w173,w3,w87,w53,w18,w43],[w3,w4,w53,w18,w174,w43],[w3,w4,w78,w53,w18,w43],[w3,w79,w53,w18,w174,w43],[w3,w53,w18,w174,w43],[w83,w3,w79,w53,w18,w43],[w3,w130,w79,w53,w18,w43],[w3,w79,w53,w18,w43,w175],[w176,w3,w79,w53,w18,w43],[w3,w79,w78,w53,w18,w43],[w3,w79,w53,w18,w43,w45],[w173,w3,w79,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 87 [17301755564518469888,17369593074623090642,17369978179312213970,12734081541613138065,13298776424584494768,12733842948499881650,821047062102216882,13742654817614083343,5715334776651430018,3393171291890209009,13411477857800026365,702]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w177,w3,w4,w53,w18,w43],[w58,w3,w4,w53,w43,w45],[w58,w173,w3,w4,w53,w43],[w111,w58,w4,w53,w43],[w178,w58,w3,w53,w43],[w83,w58,w3,w4,w53,w43],[w83,w58,w3,w53,w43],[w177,w58,w3,w4,w53,w43],[w179,w58,w3,w4,w53,w43],[w4,w44,w53,w42,w18,w43],[w4,w53,w42,w18,w43],[w3,w4,w53,w40,w18,w43],[w3,w4,w53,w18,w46,w43],[w76,w3,w4,w44,w18],[w3,w4,w44,w53,w18,w45],[w173,w3,w4,w44,w53,w18],[w4,w44,w53,w42,w18],[w3,w4,w44,w53,w40,w18],[w3,w130,w4,w44,w53,w18],[w3,w4,w44,w53,w18,w46],[w177,w3,w4,w44,w53,w18],[w3,w4,w102,w53,w18,w43],[w3,w4,w53,w18,w180,w43],[w76,w173,w3,w4,w53,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 153 [1089610186989703791,12747011084220821947,12759470385044566719,16990109637677658802,12750588704602139435,16945878876824480555,12879941659239036191,17489433322677206718,12254576103752674289,16213024889480541007,12713387901221778097,4749970513799957,1112947724594909343,4373541359297032200,717567302643159356,10444146673617137889,10443882247644164975,13118434992797490161,113419]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w76,w3,w4,w102,w53,w18],[w76,w3,w4,w53,w18,w180],[w3,w4,w181,w53,w18,w43],[w3,w182,w4,w53,w18,w43],[w3,w4,w47,w53,w18,w43],[w3,w183,w4,w53,w18,w43],[w3,w4,w184,w53,w18,w43],[w3,w4,w92,w53,w18,w43],[w173,w185,w4,w6,w18,w43],[w186,w4,w6,w5,w18,w43],[w4,w6,w5,w187,w81,w45],[w188,w6,w5,w35,w43,w45],[w6,w189,w5,w35,w43,w45],[w4,w6,w5,w190,w81,w43],[w182,w4,w6,w5,w190,w43],[w4,w184,w6,w5,w190,w43],[w173,w2,w4,w8,w18,w43],[w4,w6,w5,w95,w35,w43],[w2,w4,w6,w5,w81,w45],[w6,w5,w95,w35,w43],[w191,w4,w6,w5,w95,w43],[w4,w78,w8,w5,w18,w43],[w4,w192,w8,w5,w18,w43],[w4,w8,w5,w18,w81,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 55 [1294135888683184384,5093837196134514223,15803618313313979323,5424289040642719157,14684869337652352111,916495148176034587]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w193,w4,w8,w5,w18,w43],[w4,w8,w5,w18,w194,w43],[w4,w195,w8,w5,w18,w43],[w10,w4,w6,w39,w18,w43],[w10,w60,w4,w6,w18,w43],[w4,w53,w35,w50,w43,w82],[w105,w4,w53,w18,w43,w82],[w196,w4,w53,w18,w35,w43],[w4,w6,w53,w18,w81,w82],[w15,w4,w6,w18,w81,w82],[w4,w126,w53,w18,w35,w43],[w96,w4,w53,w35,w50,w43],[w105,w96,w4,w53,w18,w43],[w38,w96,w4,w6,w5,w35],[w97,w53,w18,w35,w43],[w15,w4,w53,w18,w81,w43],[w105,w4,w5,w44,w18,w35],[w4,w5,w53,w18,w107,w43],[w20,w4,w6,w39,w43],[w4,w6,w32,w44,w18,w35],[w6,w99,w53,w18,w35,w43],[w4,w100,w53,w18,w35,w43],[w197,w4,w6,w53,w18,w43],[w4,w6,w198,w39,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 88 [14049728972078518337,12875992204680671936,50296107867827456,1138036762915897391,4570230466062384309,1851203216709254320,12912577581447621804,17639337067604693682,1926153327804069913,2355615]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w199,w6,w53,w18,w35,w43],[w4,w6,w53,w18,w101,w43],[w200,w4,w6,w44,w18,w35],[w58,w4,w6,w5,w81,w43],[w4,w6,w5,w39,w43,w45],[w201,w4,w6,w5,w18,w43],[w4,w6,w5,w44,w35,w45],[w6,w5,w44,w40,w18,w35],[w51,w6,w5,w44,w18,w35],[w4,w5,w44,w100,w18,w35],[w4,w6,w5,w44,w35,w46],[w4,w6,w5,w44,w18,w202],[w201,w4,w6,w5,w44,w18],[w4,w6,w5,w47,w35,w43],[w4,w6,w5,w53,w81,w45],[w56,w4,w6,w5,w18,w43],[w4,w6,w5,w203,w18,w43],[w79,w4,w53,w35,w50,w43],[w79,w4,w6,w39,w18,w43],[w4,w39,w53,w35,w50,w43],[w4,w39,w53,w50,w43],[w83,w4,w53,w50,w43],[w4,w44,w53,w35,w50,w43],[w4,w44,w53,w35,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 141 [1177392808488651592,12747212073459207051,5981065083079453465,17829606572773174450,5988564225654147942,18059706854984592214,9579919515971698452,15221901028575000911,13668619150293122481,11518894578831658576,14220857661889623379,4272214273681150646,6052187473506667307,17360729783945983391,6444515781269894512,15082712796958]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w76,w4,w53,w35,w50,w43],[w76,w4,w53,w35,w50],[w4,w53,w81,w35,w50,w43],[w170,w4,w53,w35,w50,w43],[w4,w53,w35,w43,w204],[w38,w4,w53,w35,w43],[w105,w4,w39,w53,w18,w43],[w105,w4,w44,w53,w18,w35],[w76,w105,w4,w53,w18,w35],[w105,w4,w53,w18,w81,w43],[w170,w105,w4,w53,w18,w43],[w58,w4,w53,w35,w43,w106],[w4,w39,w53,w18,w43,w106],[w83,w4,w53,w18,w43,w106],[w4,w44,w53,w18,w35,w106],[w4,w53,w18,w107,w35,w43],[w4,w53,w18,w107,w43],[w58,w4,w6,w39,w43],[w58,w4,w6,w53,w81,w43],[w4,w6,w39,w44,w18,w35],[w108,w4,w39,w53,w18,w43],[w4,w6,w39,w44,w18,w43],[w4,w6,w39,w44,w18],[w4,w6,w39,w53,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 222 [3232184920196758351,16562880807024524367,1027066036340241601,579604715797155248,3135270648186395435,13295391810455808987,1364791481302311094,3399103964319001355,3110628706721151472,3101831204528956651,15846793038715076175,17730847840494354608,8355420903854022515,12029878425367083631,13475011818871504305,13288868742453180319,12912579781101054854,1348077255832695474,7057335290506247350,17316586025954965583,3444124200509553232,12248224761968040441,15794684359566380800,5827477185257364015,13447689099726129648,17316586102019682141,17653766107429139929,2111]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w6,w53,w40,w18,w35,w43],[w201,w4,w6,w53,w18,w43],[w76,w4,w6,w44,w18,w35],[w4,w6,w44,w53,w35,w45],[w6,w44,w53,w40,w18,w35],[w51,w6,w44,w53,w18,w35],[w4,w44,w100,w53,w18,w35],[w4,w6,w44,w53,w35,w46],[w4,w6,w44,w53,w18,w202],[w201,w4,w6,w44,w53,w18],[w102,w6,w53,w18,w35,w43],[w4,w6,w53,w18,w110,w43],[w76,w4,w6,w53,w18,w81],[w76,w169,w4,w6,w53,w18],[w76,w102,w6,w53,w18,w35],[w76,w103,w6,w53,w18,w35],[w76,w4,w6,w53,w18,w205],[w76,w4,w6,w53,w18,w110],[w4,w6,w47,w53,w35,w43],[w4,w6,w53,w81,w45],[w4,w53,w18,w35,w206,w43],[w56,w4,w6,w53,w18,w43],[w4,w6,w203,w53,w18,w43],[w22,w6,w5,w18,w81,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 119 [17320566103866296824,7771912170279779264,15807282135346626383,17396239585540438607,485719620420628937,11601471585189430017,5277736128774239,1156667943120335067,13283442910324506719,4753192542898749132,16099079127195962219,7726817324979125440,3795620651775210656,3414602419]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w97,w6,w5,w18,w81,w43],[w15,w4,w6,w18,w207,w43],[w15,w22,w6,w18,w81,w43],[w15,w97,w6,w18,w81,w43],[w15,w4,w6,w18,w208,w43],[w15,w209,w4,w35,w43],[w15,w4,w6,w81,w45],[w4,w6,w5,w104,w35,w43],[w4,w6,w5,w210,w35,w43],[w211,w4,w6,w18,w43],[w4,w6,w32,w18,w212,w43],[w4,w6,w5,w18,w213,w43],[w4,w214,w5,w18,w81,w43],[w215,w4,w6,w18,w216,w43],[w182,w217,w6,w5,w35,w43],[w182,w4,w6,w5,w81,w45],[w182,w4,w6,w5,w114,w43],[w218,w4,w6,w5,w18,w81],[w218,w4,w6,w5,w18],[w58,w4,w6,w5,w219,w43],[w220,w4,w6,w5,w18,w43],[w58,w4,w6,w53,w219,w43],[w220,w4,w6,w53,w18,w43],[w76,w4,w6,w53,w18,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 58 [13276681844959625279,12731872627316800444,1365354515732541676,10037199257238312114,5443492041164794795,3257407310267059019,80747]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w4,w6,w5,w44,w221,w18],[w84,w6,w5,w44,w40,w18],[w4,w59,w112,w53,w18,w43],[w4,w59,w53,w18,w43,w106],[w83,w4,w6,w59,w53,w43],[w58,w4,w6,w59,w43],[w84,w58,w4,w53,w43,w106],[w84,w4,w44,w53,w18,w106],[w4,w6,w53,w221,w18,w43],[w84,w6,w53,w40,w18,w43],[w76,w84,w4,w6,w44,w18],[w4,w6,w44,w53,w221,w18],[w84,w6,w44,w53,w40,w18],[w84,w4,w44,w100,w53,w18],[w222,w4,w6,w53,w18,w43],[w84,w102,w6,w53,w18,w43],[w76,w222,w4,w6,w53,w18],[w76,w84,w102,w6,w53,w18],[w4,w6,w5,w113,w18,w43],[w4,w53,w114,w50,w43],[w4,w6,w113,w53,w18,w43],[w4,w6,w44,w53,w18,w114],[w76,w4,w6,w53,w18,w114],[w4,w6,w5,w113,w114,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 119 [17009532567133137030,3616226676560670927,3112865155266613165,1211210312069114923,12766335987917977131,14179336107591473670,12905711644880261389,12444601756594976779,9812154983864474411,3182817553985368527,12812507309448559174,14664365805079949334,11067]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_12 : List (List Nat) := [[w4,w6,w5,w113,w43],[w117,w4,w6,w5,w43],[w76,w4,w6,w5,w114],[w4,w53,w114,w116,w43],[w4,w53,w114,w43,w106],[w4,w6,w113,w53,w114,w43],[w4,w6,w113,w53,w43],[w117,w4,w6,w53,w43],[w4,w6,w44,w53,w114],[w76,w4,w6,w53,w114],[w223,w4,w6,w5,w18,w224],[w225,w223,w4,w6,w5,w18],[w119,w120,w4,w6,w5,w43],[w117,w120,w4,w6,w5,w43],[w130,w120,w4,w6,w5,w18],[w119,w120,w4,w6,w53,w43],[w117,w120,w4,w6,w53,w43],[w130,w120,w4,w6,w53,w18],[w120,w4,w53,w18,w50,w43],[w120,w4,w53,w18,w43,w106],[w120,w4,w6,w44,w18],[w58,w226,w4,w53,w50,w43],[w226,w4,w44,w53,w18,w50],[w76,w226,w4,w53,w18,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_12 : LevelN true s17_T 5 s17_d_5_12 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 160 [14749801009279979743,14174150407914828478,9812172576006582978,9812265221528875359,7722415710415945375,12526467387325627195,13622820239780420907,14029481254527507885,12877694309048172238,7727169725979639036,14898689005257178158,14034556497517789902,1969634261735319028,6698366380593638443,7121155277414644438,9240525188641327915,17712432019413894836,6247441692345789292,1521358364947296555,1099123591120048351]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_13 : List (List Nat) := [[w58,w226,w4,w53,w43,w106],[w4,w6,w53,w121,w43],[w171,w4,w6,w5,w44,w18],[w4,w78,w6,w53,w18,w82],[w79,w4,w6,w85,w18,w43],[w58,w4,w53,w50,w43,w82],[w4,w44,w53,w18,w50,w82],[w4,w85,w53,w18,w50,w43],[w4,w6,w86,w85,w43],[w4,w44,w100,w53,w18,w82],[w171,w4,w6,w44,w53,w18],[w4,w6,w5,w44,w18,w123],[w4,w53,w123,w50,w43],[w4,w6,w44,w53,w18,w123],[w4,w5,w124,w18,w50,w43],[w4,w124,w125,w53,w18,w43],[w4,w124,w53,w18,w50,w43],[w58,w4,w6,w124,w18,w43],[w58,w4,w6,w124,w43],[w227,w58,w4,w53,w50,w43],[w227,w4,w44,w53,w18,w50],[w227,w4,w44,w100,w53,w18],[w4,w126,w53,w18,w172,w43],[w58,w96,w4,w126,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_13 : LevelN true s17_T 5 s17_d_5_13 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 137 [12686390689160557663,13527597194752938219,12896721487354670060,12782638492019325883,2275740511245153600,7358524471553801144,844638995256856799,13526709200587129211,45222915732780466,17294115432918223167,411339741232586982,7308492752518340699,8048467935036665083,13069255585222687739,13409101617181997840,39696]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_14 : List (List Nat) := [[w60,w4,w126,w53,w18,w43],[w228,w4,w126,w53,w18,w43],[w96,w4,w53,w18,w229,w43],[w96,w4,w126,w86,w53,w43],[w58,w96,w4,w126,w53,w43],[w76,w96,w4,w126,w53,w18],[w21,w4,w126,w53,w18,w43],[w230,w4,w53,w18,w43],[w58,w96,w128,w4,w6,w43],[w4,w6,w231,w53,w18,w43],[w4,w6,w44,w53,w18,w172],[w76,w4,w6,w53,w18,w172],[w60,w4,w5,w18,w50,w43],[w20,w60,w4,w6,w18,w43],[w96,w232,w4,w53,w18,w43],[w96,w97,w53,w18,w43],[w96,w4,w53,w18,w233,w43],[w96,w234,w4,w6,w5,w18],[w130,w4,w53,w18,w50,w43],[w58,w96,w60,w4,w6,w43],[w131,w60,w4,w53,w18,w43],[w79,w60,w4,w6,w18,w43],[w60,w4,w53,w18,w50,w43],[w60,w4,w53,w18,w43,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_14 : LevelN true s17_T 5 s17_d_5_14 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 93 [822752920141738058,1006185147098247344,13164551306333301461,1158185572861188918,8004850257056429472,16244202966600170673,8015315570585482672,1635210874322880511,4664937303491934159,9170367385796815600,439985]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_15 : List (List Nat) := [[w58,w60,w4,w6,w18,w43],[w58,w60,w4,w6,w43],[w60,w4,w6,w44,w18],[w96,w235,w4,w53,w18,w43],[w58,w96,w4,w53,w50,w43],[w96,w4,w44,w53,w18,w50],[w76,w96,w4,w53,w18,w50],[w38,w96,w4,w53,w18],[w58,w96,w4,w53,w43,w106],[w132,w58,w96,w4,w53,w43],[w96,w234,w4,w6,w53,w18],[w96,w133,w4,w6,w5,w18],[w236,w4,w6,w5,w18,w43],[w79,w4,w6,w5,w88,w43],[w4,w237,w6,w5,w18,w43],[w4,w53,w18,w136,w43],[w4,w53,w136,w43],[w173,w97,w4,w53,w18,w43],[w15,w4,w184,w53,w18,w43],[w162,w4,w53,w18,w43],[w76,w4,w100,w18],[w58,w182,w4,w6,w5,w43],[w58,w4,w184,w6,w5,w43],[w58,w4,w6,w5,w238,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_15 : LevelN true s17_T 5 s17_d_5_15 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 147 [2878696698512846694,17420029871304675455,17321089383964512058,7724537229568757527,17654510366151325983,17412030205074125098,9155607894270108941,13317075859772737540,9156802911647494834,16104218016703445969,8555911850498152432,795843797895637126,12682899798168599419,8866315662443184615,8915767239101480830,12277206795558239416,13024939666160946710,505132235]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_16 : List (List Nat) := [[w58,w4,w6,w5,w239,w43],[w58,w4,w240,w6,w5,w43],[w58,w4,w241,w6,w5,w43],[w182,w4,w6,w5,w44,w18],[w242,w4,w6,w5,w44,w18],[w4,w6,w5,w44,w18,w147],[w243,w4,w6,w5,w44,w18],[w15,w4,w6,w44,w18,w46],[w76,w4,w6,w5,w148],[w244,w4,w6,w5,w18,w43],[w177,w4,w6,w5,w47,w43],[w245,w4,w6,w5,w18,w43],[w4,w53,w137,w50,w43],[w4,w53,w18,w137,w43,w106],[w138,w4,w53,w18,w50,w43],[w38,w87,w4,w53,w18,w43],[w246,w87,w4,w53,w18,w43],[w236,w4,w6,w53,w18,w43],[w87,w4,w6,w47,w18,w43],[w4,w8,w53,w18,w174,w43],[w83,w4,w8,w53,w18,w43],[w130,w4,w8,w53,w18,w43],[w4,w78,w8,w53,w18,w43],[w111,w79,w4,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_16 : LevelN true s17_T 5 s17_d_5_16 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 70 [14174148556286364555,6378801705334317762,7722365984615082046,17297018815243029264,12876322331586291900,14046774704152296034,3133280991341705136,6]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_17 : List (List Nat) := [[w139,w79,w4,w53,w18,w43],[w4,w53,w18,w174,w43,w106],[w83,w79,w4,w53,w50,w43],[w130,w4,w6,w53,w18,w175],[w176,w4,w78,w6,w53,w18],[w79,w4,w6,w53,w88,w43],[w4,w6,w53,w88,w43],[w4,w78,w53,w18,w50,w43],[w79,w4,w140,w53,w18,w43],[w38,w79,w4,w53,w18,w43],[w79,w4,w247,w53,w18,w43],[w4,w247,w53,w18,w43],[w246,w79,w4,w53,w18,w43],[w248,w4,w6,w53,w18,w43],[w4,w237,w6,w53,w18,w43],[w64,w4,w53,w18,w43],[w58,w144,w4,w53,w43],[w144,w4,w44,w53,w18,w43],[w144,w4,w44,w53,w18],[w76,w144,w4,w53,w18,w43],[w76,w144,w4,w53,w18],[w38,w58,w4,w53,w43],[w4,w53,w40,w18,w50,w43],[w76,w4,w44,w18,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_17 : LevelN true s17_T 5 s17_d_5_17 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 191 [7399543861992209019,18104336304526013429,13136836981436088243,14317715901077699766,17850121625554477758,1207514726726496362,8859344292091557872,1893407066025519979,8866329764335732410,3433415344926496768,14323611442865025300,12758908511456387254,9156190711935529147,13237139436245947337,5977336381582359559,373532723277463777,16162343831248611312,797502499680732352,6980316300034444155,9222012125840098291,362732532619931923,205683080655088]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_18 : List (List Nat) := [[w38,w4,w44,w53,w18],[w249,w4,w44,w53,w18,w50],[w4,w44,w53,w40,w18,w50],[w51,w4,w44,w53,w18,w50],[w130,w4,w44,w53,w18,w50],[w41,w4,w44,w53,w18],[w4,w102,w53,w18,w50,w43],[w76,w4,w102,w53,w18,w50],[w76,w103,w4,w53,w18,w50],[w4,w52,w53,w18,w43],[w4,w53,w150,w43,w106],[w66,w4,w53,w18,w43],[w4,w53,w18,w150,w43],[w4,w53,w150,w43],[w250,w4,w86,w53,w43],[w58,w250,w4,w53,w18,w43],[w58,w250,w4,w53,w43],[w250,w4,w44,w53,w18],[w76,w250,w4,w53,w18],[w58,w246,w4,w53,w43],[w178,w58,w4,w53,w43,w106],[w83,w58,w4,w53,w43,w106],[w177,w58,w4,w53,w43,w106],[w162,w58,w4,w53,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_18 : LevelN true s17_T 5 s17_d_5_18 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 296 [13977113891113599936,3886908512064484671,13255676334609357231,11885347259574276319,4340470543122635327,7203278596062515217,3437637517005929403,1007257950502260918,15348057381990298100,12610279753169078348,1216169828942917636,9491402026654761227,7750053786321410875,4689438238398163819,16713627528151626116,10209971926860699648,13605333977773309998,7722595201889066226,13798970953693890560,14825198426159313586,1255145486150207730,12731988114504923933,13262556557127433136,14032005544668433906,13169757725123855030,1295905368424787483,7761374975000017664,1224997921000979919,13875514912328913632,12682330822249682116,17370585756735708082,13487134030867868450,8867137702808740063,73752339979]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_19 : List (List Nat) := [[w4,w53,w40,w18,w43,w106],[w4,w44,w53,w40,w18,w106],[w51,w4,w44,w53,w18,w106],[w4,w44,w53,w18,w46,w106],[w246,w4,w44,w53,w18],[w4,w240,w6,w53,w18,w43],[w58,w182,w4,w6,w53,w43],[w58,w4,w6,w47,w43],[w58,w4,w184,w6,w53,w43],[w58,w4,w6,w92,w43],[w58,w4,w6,w53,w238,w43],[w58,w4,w6,w53,w239,w43],[w132,w83,w4,w53,w43],[w58,w61,w4,w53,w43],[w58,w4,w53,w43,w62],[w58,w4,w240,w6,w53,w43],[w58,w4,w241,w6,w53,w43],[w4,w100,w53,w40,w18,w43],[w76,w4,w6,w44,w40,w18],[w251,w4,w53,w40,w18,w43],[w76,w51,w4,w6,w44,w18],[w4,w100,w53,w18,w46,w43],[w76,w4,w44,w100,w18],[w4,w44,w100,w53,w18,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_19 : LevelN true s17_T 5 s17_d_5_19 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 176 [7712326931018396011,12760870051938545771,1878400627399397142,17433982493126906033,5839854989205483973,14655042984894354229,797386382561848251,7786208132744293243,12890757153226945835,14030615783420704448,17780527712004939366,3127445322278572460,13170760480048511787,1203218712976100895,117389767454167147,1157455591635207857,6393337143585536,30125182931417963]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_20 : List (List Nat) := [[w109,w4,w44,w53,w18,w46],[w76,w4,w6,w44,w18,w46],[w243,w4,w6,w53,w18,w43],[w182,w4,w6,w44,w53,w18],[w4,w184,w6,w44,w53,w18],[w4,w6,w92,w44,w18],[w4,w6,w44,w53,w18,w146],[w4,w6,w44,w53,w146],[w4,w44,w100,w53,w40,w18],[w251,w4,w44,w53,w40,w18],[w242,w4,w6,w44,w53,w18],[w4,w6,w44,w53,w18,w147],[w51,w4,w44,w100,w53,w18],[w4,w6,w44,w53,w18,w252],[w253,w4,w44,w53,w18],[w4,w44,w100,w53,w18,w46],[w162,w4,w44,w53,w18],[w0,w4,w44,w53,w18,w46],[w243,w4,w6,w44,w53,w18],[w4,w44,w53,w18,w46,w254],[w255,w4,w44,w53,w18,w46],[w4,w240,w6,w44,w53,w18],[w256,w4,w102,w53,w18,w43],[w76,w256,w4,w102,w53,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_20 : LevelN true s17_T 5 s17_d_5_20 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 115 [12754223144796954543,6155131766927241718,12688533162888508723,7710758444795868102,6682141980028011,1497078555728726001,14946239836846534928,16243095303385914879,7712330552834440112,17372273485750022385,13524327324493754909,11533753483131117318,224]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_21 : List (List Nat) := [[w76,w257,w4,w6,w53,w18],[w76,w4,w6,w53,w18,w148],[w76,w4,w6,w53,w148],[w76,w161,w4,w53,w18],[w76,w161,w53,w18],[w182,w4,w258,w53,w18,w43],[w244,w4,w6,w53,w18,w43],[w4,w6,w53,w259,w18,w43],[w4,w47,w153,w53,w18,w43],[w177,w4,w6,w47,w53,w43],[w245,w4,w6,w53,w18,w43],[w4,w6,w53,w68,w18,w43],[w4,w6,w5,w135,w136,w43],[w15,w4,w6,w135,w136,w43],[w4,w260,w5,w100,w18,w43],[w4,w6,w5,w81,w261,w43],[w262,w182,w4,w6,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_21 : LevelN true s17_T 5 s17_d_5_21 := levelStep_fast (nl := 195) (nx := s17_x_4) (decHints s17_P 85 [14898156881918656272,17072069653620245698,13961083305248953568,1277699286609302724,10356955460101215200,118406673948456132,14263078269348088371,16121685221829229360,339317362655341345]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := ((((s17_d_5_0 ++ s17_d_5_1) ++ (s17_d_5_2 ++ (s17_d_5_3 ++ s17_d_5_4))) ++ ((s17_d_5_5 ++ (s17_d_5_6 ++ s17_d_5_7)) ++ (s17_d_5_8 ++ (s17_d_5_9 ++ s17_d_5_10)))) ++ (((s17_d_5_11 ++ s17_d_5_12) ++ (s17_d_5_13 ++ (s17_d_5_14 ++ s17_d_5_15))) ++ ((s17_d_5_16 ++ (s17_d_5_17 ++ s17_d_5_18)) ++ (s17_d_5_19 ++ (s17_d_5_20 ++ s17_d_5_21)))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 s17_l_5_1) (LevelN_append s17_l_5_2 (LevelN_append s17_l_5_3 s17_l_5_4))) (LevelN_append (LevelN_append s17_l_5_5 (LevelN_append s17_l_5_6 s17_l_5_7)) (LevelN_append s17_l_5_8 (LevelN_append s17_l_5_9 s17_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s17_l_5_11 s17_l_5_12) (LevelN_append s17_l_5_13 (LevelN_append s17_l_5_14 s17_l_5_15))) (LevelN_append (LevelN_append s17_l_5_16 (LevelN_append s17_l_5_17 s17_l_5_18)) (LevelN_append s17_l_5_19 (LevelN_append s17_l_5_20 s17_l_5_21)))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 521 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w3,w9,w5,w18,w35,w43],[w3,w4,w9,w5,w18,w43,w45],[w173,w3,w4,w9,w5,w18,w43],[w4,w6,w9,w5,w35,w43,w45],[w4,w6,w9,w5,w18,w81,w43],[w105,w9,w5,w18,w35,w43],[w6,w9,w5,w35,w43,w45],[w6,w9,w5,w18,w81,w35,w43],[w170,w6,w9,w5,w18,w35,w43],[w4,w6,w5,w18,w263,w43],[w4,w6,w5,w18,w264,w43],[w4,w6,w5,w18,w73,w43,w70],[w4,w6,w72,w5,w18,w73,w43],[w3,w4,w53,w18,w73,w43],[w3,w4,w6,w5,w73,w43,w45],[w3,w4,w6,w5,w18,w69,w43],[w163,w3,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w73,w43,w82],[w96,w4,w6,w5,w18,w73,w43],[w4,w5,w53,w18,w73,w43],[w4,w53,w18,w73,w43],[w4,w6,w5,w73,w43,w45],[w4,w6,w5,w18,w69,w73,w43],[w164,w4,w6,w5,w18,w73,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 345 [12266463465560744114,12770956318069301896,12324995192505641169,4263513763662725303,11244096545180289803,3138212465087298347,3115131100114670910,13020100802271456136,13453008691526807731,11646840459397637043,13454252215350018881,1016153382347014586,14127635564109182004,17805984679773909170,559555181659523872,1011918006158166795,1045600447210012913,17861570382072130442,2457717382129335680,16280989888807440171,17946645684125900983,13310584107014228866,9921739702594372016,11212574436491311784,11176159230669992971,1729641514525941985,13438944159646610417,797691850412236978,12781302651710255421,2283590083473776338,12957054173904051731,12804490625255428594,10028156557682979361,8248544527768062737,11002489954666329890,628686875869099915]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w4,w6,w5,w18,w165],[w4,w6,w5,w18,w265],[w266,w4,w53,w18,w43],[w4,w6,w5,w18,w267,w43],[w4,w6,w5,w267,w43],[w3,w6,w5,w18,w35,w43,w70],[w3,w4,w53,w18,w43,w70],[w3,w4,w6,w5,w166,w18,w70],[w167,w3,w4,w6,w5,w18,w43],[w4,w53,w18,w43,w70],[w268,w4,w53,w18,w43],[w3,w6,w72,w5,w18,w35,w43],[w3,w4,w72,w53,w18,w43],[w3,w4,w6,w5,w18,w168,w43],[w4,w6,w72,w5,w18,w35,w43],[w4,w6,w5,w18,w168,w43],[w3,w6,w5,w18,w35,w43,w82],[w3,w96,w6,w5,w18,w35,w43],[w3,w4,w53,w18,w35,w43],[w3,w4,w6,w5,w35,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 349 [10799793470454108130,16680802927913328926,1014454373375745553,16213401693236281620,2166428130452865203,3324413756468093195,3759971438913761819,2153408579861160500,3216403456886695806,1995447521802988299,11574401275752616672,49580213407845912,12831405317824722160,1744285813705939828,11736522171918893297,99355932579531264,16193587504537799311,12683277861062052790,4472602326588276235,882436332456370192,9946763831110734126,13326346877558607633,10956691160614091023,12362146792190263179,559555183113712161,11647068094662983563,1955256627627246401,13064708372181425035,17729276500735210160,9852484050453969025,1011936079479240939,16788626927949214200,8428634380291903985,10169703698701193021,2366488661794]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w3,w4,w6,w5,w18,w81,w43],[w169,w3,w4,w6,w5,w18,w43],[w3,w5,w53,w18,w35,w43],[w3,w53,w18,w35,w43],[w3,w6,w5,w35,w43,w45],[w3,w6,w5,w18,w81,w35,w43],[w170,w3,w6,w5,w18,w35,w43],[w84,w3,w53,w18,w43],[w3,w4,w53,w18,w43,w82],[w171,w3,w4,w6,w5,w18,w43],[w3,w4,w6,w5,w18,w172,w43],[w3,w96,w4,w53,w18,w43],[w3,w4,w5,w53,w18,w43,w45],[w173,w3,w4,w5,w53,w18,w43],[w4,w8,w53,w18,w43],[w3,w87,w53,w18,w43],[w3,w79,w4,w53,w18,w43],[w3,w79,w53,w18,w43],[w3,w4,w86,w53,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 412 [17939331601321631922,819244052223816353,3134699851858622494,17435832118204403384,13295391411018840299,12957054381658702304,719046378171593394,13456534679295306539,3101588774450084862,4551736189321785391,3107678035709055665,12962116397494874802,283921055657146509,4548832104182582235,3350882681998193329,12747451245787644319,12844032126991675008,12916173092676392688,17705251035677896894,8212401364978894978,10878567125832753288,19122709199862256,4551814909326308530,5328368596751268020,16177245906510471194,2254597751324103665,9261849421825343674,13145250594812814320,12784014002186481676,1878459981650565915,6583003199532294529,78510688280921871,17751892175871893761,17906748494100173074,18354209087573780708,17578078739398898041,2280774906471891185,16249419147016138937,11887397421083012992,18212533909342106593,15852477087089336217,16990391143541374655,6992701800413445535,801144901409158113,4401775080291554273,68254826746033]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w58,w3,w4,w53,w18,w43],[w58,w3,w4,w53,w43],[w3,w4,w44,w53,w18,w43],[w3,w4,w44,w53,w18],[w76,w3,w4,w53,w18,w43],[w76,w3,w4,w53,w18],[w3,w4,w53,w18,w43,w45],[w173,w3,w4,w53,w18,w43],[w3,w4,w6,w181,w5,w18,w43],[w4,w6,w181,w5,w18,w43],[w3,w182,w4,w6,w5,w18,w43],[w3,w183,w4,w6,w5,w18,w43],[w3,w4,w184,w6,w5,w18,w43],[w173,w4,w6,w269,w5,w18,w43],[w96,w4,w6,w5,w18,w270,w43],[w4,w6,w53,w18,w270,w43],[w271,w4,w6,w5,w18,w35,w43],[w271,w4,w6,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 453 [16971862607103988758,17370578070074367787,3102441430005252227,15203783875602813471,12820380289596337963,16935222010239325136,13793431373431577455,4404151892679982783,1707179528430494449,17782585640166494046,1355333834543194548,1225446322603691838,17541258125977128440,792850085752814678,6845756074163961199,8868126421392812817,4327415325333376785,18353261108564051151,1581303771593097186,17485219067920049,17298467137879334932,79673984601338105,17295167751717970238,66147724927492564,5480439846643173695,1216230307691304433,5113362299508432734,17705339251856719692,16145408867623185280,17489535406771795699,6862753488787286786,1009000930272617968,10447150605084450829,1747267046325359035,1366279584382745841,3110819625177197355,792837218576854845,11723636918442728080,2429535542757613728,8529564809852754715,4283336322832579615,9699494075408222982,1632108147978298195,6139873411521515114,10888449815782775620,12745639544820709207,5074249914699594405,13381243101762853764,125365]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := [[w185,w4,w6,w18,w43],[w173,w1,w4,w6,w187,w18,w43],[w1,w4,w6,w5,w18,w81,w43],[w96,w4,w6,w5,w272,w18,w43],[w4,w6,w5,w272,w18,w43],[w173,w1,w4,w6,w53,w18,w43],[w1,w4,w184,w6,w5,w18,w43],[w4,w6,w5,w187,w35,w43,w45],[w4,w6,w5,w187,w18,w81,w43],[w15,w6,w187,w18,w35,w43],[w188,w6,w5,w18,w35,w43],[w6,w32,w187,w18,w35,w43],[w6,w5,w187,w35,w43,w45],[w6,w5,w187,w18,w81,w35,w43],[w170,w6,w5,w187,w18,w35,w43],[w173,w15,w4,w6,w187,w18,w43],[w188,w4,w6,w5,w18,w43,w45],[w173,w188,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w273,w43],[w6,w189,w5,w18,w35,w43],[w4,w6,w189,w5,w18,w43,w45],[w173,w4,w6,w189,w5,w18,w43],[w4,w6,w5,w190,w35,w43],[w4,w6,w5,w18,w190,w43,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelN true s17_T 6 s17_d_6_4 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 312 [13288018563900617188,12788929578531980725,8382354431775454743,4774421593946601291,12917240318754271458,7762872342874208433,3044301566341708564,7306362789859537782,5063823783211944718,1968730018289518180,1035185929707368888,7834106850035336536,6254240135598106198,7335050820604196299,2939666751133168054,12379088222937434982,8888081994371597112,9611352686202420081,1959601524285184538,12949321428671537947,13059061484948927421,1726312360942395825,8175048282828969909,9611352179432162683,7161200258328278331,10020782619376267811,152950606096566]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := [[w96,w4,w6,w5,w18,w190,w43],[w15,w4,w6,w18,w190,w43],[w4,w6,w5,w190,w43,w45],[w173,w4,w6,w5,w190,w43],[w4,w6,w5,w190,w43,w82],[w96,w4,w6,w5,w190,w43],[w15,w4,w6,w190,w43],[w4,w6,w5,w190,w43,w274],[w191,w4,w6,w5,w190,w43],[w4,w6,w5,w275,w18,w35,w43],[w15,w4,w6,w275,w18,w43],[w4,w6,w5,w18,w276,w43],[w2,w4,w8,w18,w43],[w173,w2,w10,w4,w6,w18,w43],[w2,w6,w5,w18,w35,w43,w82],[w2,w96,w6,w5,w18,w35,w43],[w2,w4,w6,w5,w35,w43,w45],[w2,w4,w6,w5,w18,w81,w43],[w169,w2,w4,w6,w5,w18,w43],[w2,w15,w6,w18,w35,w43],[w2,w6,w5,w35,w43,w45],[w2,w6,w5,w18,w81,w35,w43],[w170,w2,w6,w5,w18,w35,w43],[w171,w2,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelN true s17_T 6 s17_d_6_5 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 399 [16587715493535201462,1253766815019320897,23281245554581926,3121697304484715371,6004252167036711291,4247570052153816919,6428382038563730059,1020445002341692309,1707281539291619599,2382160710054786614,6393060208284471675,3558239783783297250,7387361436170065422,3121756632528277992,1707626391904396619,12746652827335221627,1707580294016895832,13054561311226292145,3870676303448057176,1899252681321562435,2705312517344071194,16659998208263149865,16241072132599782193,7519704636197364064,1943812749941151249,6586175029882698191,3671075777362261174,5184280231983407947,16597545519291085487,5872531978359367251,13597857099075118606,7074236602025471420,13597689354920547510,915559699368856380]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := [[w2,w4,w6,w5,w18,w172,w43],[w173,w2,w15,w4,w6,w18,w43],[w4,w6,w5,w95,w18,w43],[w2,w182,w4,w6,w5,w18,w43],[w2,w4,w184,w6,w5,w18,w43],[w4,w6,w8,w5,w18,w35,w43],[w96,w4,w6,w8,w5,w18,w43],[w111,w4,w6,w5,w18,w43],[w173,w4,w6,w8,w5,w18,w43],[w79,w4,w8,w5,w18,w43],[w4,w8,w5,w18,w35,w43],[w96,w4,w8,w5,w18,w43],[w111,w4,w8,w5,w18,w43],[w4,w277,w8,w5,w18,w43],[w173,w4,w8,w5,w18,w43],[w4,w6,w5,w278,w35,w43],[w4,w6,w53,w18,w278,w43],[w96,w4,w6,w5,w18,w279],[w4,w280,w6,w5,w18,w35,w43],[w4,w280,w6,w53,w18,w43],[w10,w4,w6,w53,w18,w35,w43],[w10,w4,w6,w5,w18,w81,w43],[w10,w96,w4,w6,w53,w18,w43],[w173,w10,w4,w6,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelN true s17_T 6 s17_d_6_6 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 457 [3759579570879810443,9193135891007927795,3754342217751506771,1978752453775045940,5415567237714129331,2244352498027449140,1984769649907518312,539043800715842315,7684647319770185987,10908076801117544676,2189046763079906937,3407942301922080395,4943578087614910561,13461078260509752502,7522852728462839319,1006215214821959694,12350106460529275263,13453859252970764385,1016322968610583989,9634809746401150043,12370116434170275256,13598078417405822568,7986602557579261365,12360894122991444238,11177393408655475099,1014915071815235140,17373964509945115407,3430882987825587303,13122194685225711201,12998552257626312289,3142252822159563594,12006985448821052262,7225272794834385334,10016043608653261568,13272161274725357339,13449350345237378489,11177448752089248569,829213318217177963,8498710085835638059,5526608318877620211,6861147630449259331,333680646798152]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_7 : List (List Nat) := [[w4,w6,w5,w35,w43,w281],[w84,w4,w6,w5,w81,w35,w43],[w170,w84,w4,w6,w5,w35,w43],[w4,w6,w5,w114,w35,w43],[w226,w4,w6,w5,w35,w43,w45],[w4,w6,w53,w18,w35,w43,w82],[w15,w4,w6,w18,w35,w43,w82],[w4,w6,w5,w35,w50,w43,w82],[w105,w4,w6,w5,w18,w43,w82],[w196,w4,w6,w5,w18,w35,w43],[w171,w4,w6,w5,w35,w43],[w4,w6,w5,w18,w81,w82],[w4,w6,w126,w5,w18,w35,w43],[w4,w6,w5,w172,w35,w43],[w96,w4,w6,w53,w18,w35,w43],[w15,w96,w4,w6,w18,w35,w43],[w96,w4,w6,w5,w35,w50,w43],[w105,w96,w4,w6,w5,w18,w43],[w96,w4,w6,w5,w35,w43,w45],[w170,w96,w4,w6,w5,w18],[w15,w4,w53,w18,w35,w43],[w4,w5,w53,w35,w50,w43],[w105,w4,w5,w53,w18,w35,w43],[w4,w5,w53,w18,w35,w43,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_7 : LevelN true s17_T 6 s17_d_6_7 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 360 [4259027706712326715,2427920384119661496,13022469667837911474,9490406350474716090,8192525055866322491,4571701701563075403,8643170290470661899,27156780625363024,13333904002382511979,831788384919418545,5411937294040608880,1988650837698353995,13021239932683465258,2688556177450250930,8409548128880424818,1984682103177128779,2002882663337474315,10028156597662587723,8840814247336699435,7711942330881637047,3100363507621671664,13308345464287309926,1204431542700647920,10532434258875757615,1035834192195531961,7234017410541852664,5901552131520560075,27855901710169397,830462630125976523,7281024459487924408,1034901424179992619,14675166875365022491,15829004712698872079,12104182159501269803,7357106749253069996,569291]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_8 : List (List Nat) := [[w20,w4,w6,w53,w35,w43],[w4,w6,w32,w53,w18,w35,w43],[w4,w6,w198,w53,w18,w35,w43],[w200,w4,w6,w53,w18,w35,w43],[w58,w4,w6,w5,w35,w43],[w4,w6,w5,w39,w18,w35,w43],[w4,w6,w5,w39,w18,w43],[w83,w4,w6,w5,w18,w43],[w4,w6,w5,w44,w18,w35,w43],[w4,w6,w5,w44,w18,w35],[w76,w4,w6,w5,w18,w35],[w4,w6,w5,w53,w35,w43,w45],[w4,w6,w5,w53,w18,w81,w43],[w169,w4,w6,w5,w53,w18,w43],[w79,w4,w6,w53,w18,w35,w43],[w4,w53,w35,w50,w43],[w105,w4,w53,w18,w35,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_8 : LevelN true s17_T 6 s17_d_6_8 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 470 [3833554323079827032,12732210874543159429,6462431624669868210,9627452441541629982,17563052883957209267,17594232420520627058,9611732391294578647,6898125720703156916,3625878537565787435,6225472987399008821,13153625491133631275,10086809502829918648,3610527160504885685,5887178815412362013,11865101906170565403,16546986604427632052,2099154293800016625,12367137313968976306,12342872249251573988,13090572490365180277,17367615972211316914,12353858367749993936,15842379291175144183,17430404268728102741,13623113839480508368,17358480403085594647,6878664535697497015,6103867656478044028,13971815153899190603,1157528175947750996,12818917947962896613,17635954904490609852,4848712342347664341,13200087750420526259,14930404953299070852,829213510909344959,12835786441381602603,2157757738910867223,13275251655008380194,2952777215721582768,13099857869626101951,2158507702691952002,829703270996948386,12879206276767292922,12879769226175050416,9489333686366833794,4317803856888115384,2440717064286714635,12768231623052307231,16080985506008183731,176945]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_9 : List (List Nat) := [[w105,w4,w53,w18,w43],[w4,w53,w18,w35,w43,w106],[w58,w4,w6,w53,w35,w43],[w4,w6,w39,w53,w18,w35,w43],[w4,w6,w39,w53,w18,w43],[w83,w4,w6,w53,w18,w43],[w4,w6,w44,w53,w18,w35,w43],[w4,w6,w44,w53,w18,w35],[w76,w4,w6,w53,w18,w35,w43],[w76,w4,w6,w53,w18,w35],[w4,w6,w53,w35,w43,w45],[w4,w6,w53,w18,w81,w35,w43],[w4,w6,w53,w18,w81,w43],[w170,w4,w6,w53,w18,w35,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_9 : LevelN true s17_T 6 s17_d_6_9 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 483 [810895604911747489,12889584712597704897,3403431538282705584,12875989113787781300,16191479371356025520,1527247228014147712,8285417364302213599,3169886193580225462,13272635227499080667,12733558560690216438,3834032292041581952,2188519809194451637,1346869959970567467,4193378105222771167,3169174811086742837,5704079455410622687,16081037825456348665,18284209710430870577,2440685286981522185,3593672711852436819,16092781994053291853,6545194074349303089,6499221058668725939,4746607034940404191,3146374629920738896,2245936577742852789,3121753964558807737,2185009094544668917,8283159036140385579,13623233970254536459,2157859599295408978,7710280573788091363,2160249922404597007,17358522361623732052,13789377543281800221,3593608721807115601,16099058332908896016,2157476714550573377,18286080364817539011,193702432532575261,13524596171351015903,13763233686376692731,18139285789860961781,2157247439838139707,8060146999091060517,13106616143843237460,1027065929120472925,6004158469590872321,16502018853760084781,14029483264901131137,4746559996692587186,12876725778545111728,4263566803712341682,2160357687982118584,3122034893969361749,9178425070802350768,12801112570978547383,16069114734982904342,16099021018231126833,3136387959758720321,13284405803985846123,12912346849848792054,11010]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_10 : List (List Nat) := [[w169,w4,w6,w53,w18,w43],[w22,w6,w5,w18,w35,w43],[w97,w6,w5,w18,w35,w43],[w4,w6,w282,w5,w18,w35,w43],[w15,w4,w6,w18,w35,w43,w283],[w284,w15,w4,w6,w18,w35,w43],[w15,w4,w6,w5,w18,w81,w43],[w15,w22,w6,w18,w35,w43],[w15,w97,w6,w18,w35,w43],[w15,w4,w6,w18,w35,w43,w285],[w15,w4,w6,w282,w18,w35,w43],[w15,w4,w6,w35,w43,w45],[w15,w4,w6,w18,w81,w35,w43],[w15,w4,w6,w18,w81,w43],[w170,w15,w4,w6,w18,w35,w43],[w169,w15,w4,w6,w18,w43],[w105,w4,w5,w35,w50,w43],[w4,w6,w5,w81,w35,w50,w43],[w170,w4,w6,w5,w35,w50,w43],[w4,w6,w5,w35,w43,w204],[w38,w4,w6,w5,w35,w43],[w4,w6,w5,w18,w81,w286,w43],[w170,w4,w6,w5,w18,w286,w43],[w4,w6,w5,w18,w35,w287,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_10 : LevelN true s17_T 6 s17_d_6_10 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 377 [7758131016354168171,17358758311575543603,3133676769178774433,7099473285703122795,1004782220394739739,7688880853370058243,2747858470343503032,9179380721342620082,14637336944076633705,6589250825058852342,12914724900385670583,2159392850183414450,5057388979420258181,7350734369273381699,7225540195253007460,13497815216248919755,6031523219876046956,17783454962847770246,15356697171051922717,8888833953464855296,7362025733676256091,12879822003320357560,13295391820389621238,5899551869351921254,13005066097261878779,9230719435176019463,17662544561075587179,8881855115662073451,12877684769639806075,5814904573746001590,16194025831493841077,831876252170329587,13597126731294186994,18208814921269948604,12836580990328384299,17345158430689636532,12442332013649397277,16073611731058494219,13309461521317805601,8696929930021898419,128690443]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_11 : List (List Nat) := [[w288,w4,w6,w5,w18,w35,w43],[w105,w289,w4,w5,w18,w35,w43],[w105,w4,w6,w5,w18,w81,w43],[w170,w105,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w107,w35,w43],[w4,w6,w5,w18,w107,w43],[w290,w4,w6,w5,w18,w43],[w4,w6,w5,w291,w35,w43],[w4,w292,w6,w5,w18,w35,w43],[w4,w6,w293,w5,w35,w43],[w4,w6,w5,w35,w43,w294],[w20,w215,w4,w6,w35,w43],[w20,w4,w6,w5,w81,w35,w43],[w4,w6,w5,w295,w18,w35,w43],[w296,w4,w6,w5,w18,w35,w43],[w4,w6,w32,w18,w297,w43],[w284,w4,w6,w32,w18,w35,w43],[w4,w6,w32,w5,w18,w81,w43],[w4,w6,w5,w18,w81,w297,w43],[w170,w4,w6,w5,w18,w297,w43],[w4,w6,w5,w18,w35,w212,w43],[w4,w214,w5,w18,w35,w43],[w4,w6,w5,w18,w35,w216,w43],[w298,w215,w4,w6,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_11 : LevelN true s17_T 6 s17_d_6_11 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 332 [10427832842901455282,3115095740030874810,3683366946827903161,14611566947190976991,3593743819812772650,12746514776015824569,2644090629439832909,12068040939045079883,7758429642023453492,10037199256700046251,2932630380834671435,10028191644048362379,12858383435376790289,2371193063196815793,3101720674941592869,1969510287219035003,7302827968044094389,16076473423409730086,3126962153566130529,9850268922547451493,4721207614873144236,8732964234082990875,16093221112424848245,6176886132974117473,10139930928550855859,9454777403162188683,16612292121808309019,12327115839838938753,10053752588316591713,2158538530280054262,7447609456946023270,16081898067949133301,1700378209]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_12 : List (List Nat) := [[w298,w4,w6,w5,w18,w81,w43],[w215,w4,w6,w5,w18,w81,w43],[w170,w215,w4,w6,w5,w18,w43],[w6,w5,w99,w18,w35,w43],[w299,w6,w5,w18,w35,w43],[w4,w6,w5,w100,w18,w35,w43],[w4,w5,w100,w18,w35,w43],[w4,w6,w5,w35,w300,w43],[w4,w6,w5,w18,w301,w43],[w197,w4,w6,w5,w18,w43],[w302,w4,w6,w5,w18,w35,w43],[w303,w4,w6,w5,w35,w43],[w4,w6,w5,w18,w207,w35,w43],[w4,w6,w5,w18,w207,w43],[w304,w4,w6,w5,w18,w43],[w199,w6,w5,w18,w35,w43],[w305,w6,w5,w18,w35,w43],[w4,w6,w306,w5,w18,w35,w43],[w4,w6,w5,w18,w307,w43],[w4,w6,w5,w18,w101,w43],[w4,w6,w308,w5,w18,w35,w43],[w4,w6,w5,w309,w35,w43],[w4,w6,w310,w5,w18,w35,w43],[w217,w4,w6,w5,w35,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_12 : LevelN true s17_T 6 s17_d_6_12 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 476 [17922151811627966943,7190988802071159602,12352388390259221300,1975589729858907320,7834118977987756472,13123966618745060215,8605448856775572323,73970087931590875,12328236436779553009,8282373179693557329,13167149504736411878,9714529993101503340,2747730696763111115,4784664788075242166,1901282523413443620,10630372211160278554,4842672633473512505,2192548478857191963,5913320709840538395,7291946966474863909,10605980100586711851,16091839873011622329,1969396038513044049,1271518421339283890,12746722170155316042,4735565117656880306,30600211520035611,2748244252789458022,7184995548063801883,12360575901736658432,5836956151388883810,7152638018332273510,9158986510470964408,13021652772244298350,6283495970245912609,3114715759540025526,6391370272264574251,3617854548210318203,17459103473975630627,45905437]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_13 : List (List Nat) := [[w217,w6,w5,w35,w43,w45],[w182,w4,w6,w5,w35,w43,w45],[w182,w6,w5,w35,w43,w45],[w209,w4,w6,w5,w35,w43],[w4,w6,w5,w81,w35,w43,w45],[w4,w6,w5,w81,w35,w45],[w4,w6,w5,w81,w45],[w170,w4,w6,w5,w35,w45],[w4,w6,w5,w114,w43,w45],[w4,w6,w5,w114,w43],[w4,w6,w5,w18,w35,w206,w43],[w4,w6,w5,w81,w114,w35,w43],[w4,w6,w5,w18,w81,w311],[w312,w4,w5,w18,w35,w43],[w4,w6,w313,w18,w35,w43],[w314,w4,w6,w18,w35,w43],[w312,w4,w5,w18,w43],[w4,w6,w315,w5,w18,w35,w43],[w170,w169,w4,w6,w5,w18],[w4,w6,w5,w53,w18,w219,w43],[w4,w6,w53,w18,w219,w43],[w15,w4,w6,w18,w219,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_13 : LevelN true s17_T 6 s17_d_6_13 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 435 [13214088296161159979,12836587915588055732,16090083964704896180,1953248507294447713,12877113715164930527,2499749275147744444,12804775761499435563,12731937498518958769,3110831884585722544,3110711132904246091,3110733398009433035,14666970316187339627,7743012359771016011,13006294554661515229,13286145890205834876,17662551175297235702,14636261959452242407,13225747526797970251,12818577958041203121,17459085427556528818,13270765921278569304,16306160362358033284,9360483589508282509,12784405554520254238,13309458213636452787,3119775919073110904,10037199255406086955,13122913970570595915,72492223977728811,10024533019648052139,11028835736548389275,13126601379251006283,9683975490603954280,1032086640116676171,12746782702635275091,11046015671934652504,10512723010628870219,12698773331421290782,2183038684267591584,12343183139771468715,13409621046001871659,16084542426138755907,2197845027990224225,4258781962104879997,3944697936126819179,3098601748021862879,5166819743515195056,4258745569151191163,38398431055753275]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_14 : List (List Nat) := [[w4,w6,w5,w59,w18,w43],[w84,w4,w5,w53,w18,w43,w106],[w84,w58,w4,w6,w5,w43],[w84,w4,w6,w5,w44,w18,w43],[w84,w4,w6,w5,w44,w18],[w76,w84,w4,w6,w5,w18],[w4,w6,w59,w53,w18,w43],[w84,w4,w53,w18,w43,w106],[w84,w58,w4,w6,w53,w43],[w84,w4,w6,w44,w53,w18,w43],[w84,w4,w6,w44,w53,w18],[w76,w84,w4,w6,w53,w18,w43],[w76,w84,w4,w6,w53,w18],[w4,w6,w5,w18,w316,w43],[w4,w6,w5,w18,w317,w43],[w84,w302,w4,w6,w5,w18,w43],[w84,w4,w6,w308,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_14 : LevelN true s17_T 6 s17_d_6_14 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 471 [5887666727978697656,6145342581213856539,14202975598305125796,620108733151124313,7375401830209436509,13382036395381166347,16549415565097746360,8586607654738244272,1176913251081504512,14356375129621214465,6035511654653713747,13347646491003512124,5769398459011320724,6107133283874948403,6008258455850732558,8205358769419682590,13002418851899148867,7725176522003404163,816672285747669760,12737222572300647179,15469873551469096963,18138389008536875957,12877633808813225757,12746641660366074034,3698874837320052914,16081223058288669995,7794371058050883169,13218591927631494955,7740431506740413778,831097878363466496,12699118958700687839,15908717154062646295,15259835759173252459,15856714474978240245,10308268740494614357,9781678714519555670,8000396179723585035,14994767877720751031,6237288375731625458,5995699667562679310,16515814552698668333,11257656763719439056,8825431546819844923,5412001957427821371,9597649210930703010,4778799808061381146,12831412665961284132,1623]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_15 : List (List Nat) := [[w4,w318,w53,w18,w43],[w4,w6,w5,w53,w18,w114,w43],[w4,w6,w53,w18,w114,w43],[w15,w4,w6,w18,w114,w43],[w4,w6,w5,w114,w50,w43],[w4,w6,w5,w114,w36,w43],[w4,w6,w5,w114,w43,w82],[w4,w6,w5,w53,w114,w43],[w4,w6,w53,w114,w43],[w15,w4,w6,w114,w43],[w4,w6,w5,w114,w116,w43],[w319,w4,w6,w5,w114,w43],[w4,w6,w5,w114,w43,w106],[w4,w6,w5,w114,w320,w43],[w321,w4,w6,w5,w114,w43],[w4,w6,w5,w114,w43,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_15 : LevelN true s17_T 6 s17_d_6_15 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 451 [9491401643695931777,1419163026371721984,30136516052912641,5676835202337126507,4043657114658583363,268029111370725555,5196576398683702789,13482153997885906491,6349511161837260603,9833642730941526707,16747480100666878827,137495336529593264,13166416041823417862,2427922541272543938,4271697217744777787,9851706903990876731,5425564570518987467,3115236654969268263,8395418075641984132,1019135301160225611,5436381441758050087,2892410620765490108,12758482013208686824,7746975227161623427,17044884469204508652,13746313717904543627,9491481043257531892,13275349153900378171,16410133938002660995,18339184409855925746,13745146450422790173,12867310991185616374,16734072773042943670,13164798750748815407,2160799505601733555,9851777272727354312,12948540198160645067,4268162038829386531,4268158102545937591,15572868134237578162,13279849656855509819,9404144361516873398,10020089929355474987,12864575539926042808,13021892827859045555,3207269407609384052,13900227701881746360,36384847035]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_16 : List (List Nat) := [[w223,w4,w6,w5,w18,w43],[w223,w4,w6,w5,w18,w82],[w223,w4,w6,w5,w18],[w223,w6,w5,w18,w43],[w120,w4,w6,w5,w18,w43],[w226,w4,w5,w53,w18,w50,w43],[w58,w226,w4,w6,w5,w18,w43],[w58,w226,w4,w6,w5,w43],[w76,w226,w4,w6,w5,w18],[w120,w4,w6,w53,w18,w43],[w226,w4,w53,w18,w50,w43],[w226,w4,w53,w18,w43,w106],[w226,w4,w6,w86,w53,w43],[w58,w226,w4,w6,w53,w18,w43],[w58,w226,w4,w6,w53,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_16 : LevelN true s17_T 6 s17_d_6_16 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 432 [4842671464377689890,12826822256894888731,16316790262329400101,8761605291559551088,10786289393080346402,12947882071771362745,17551054737590737667,6558287834972375325,2164080250754972424,8637941980301303387,4945571578690558750,1970639247923362634,1979605499244415771,12963738202135826911,12732077151925745795,14306681886388594101,14229394364574750902,3702153579193153221,14251306493173094086,3718598915183561878,5425632614896944539,4937258261938233429,10511167705973651594,7757764775674507961,9816504815079077315,6646126805595689439,12684025295055842062,2157984768835056979,12745533340312615752,13295668126771359923,6597370891124060163,1419724641609421279,9358404412974374385,13851669183566427069,12799757610353626631,15040821745234741254,70604087106539034,3874608671978856927,17298076707784938947,67571233263955200,9288040980328160541,5959024316177732277,6617242510716473823,1111471361796062507,13622856506226488768,7840130730018241291,16099362331174878572,24793305505]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_17 : List (List Nat) := [[w226,w4,w6,w44,w53,w18],[w76,w226,w4,w6,w53,w18],[w322,w226,w4,w6,w5,w18,w43],[w323,w4,w6,w5,w18,w43],[w182,w226,w4,w6,w5,w18,w43],[w4,w5,w53,w18,w50,w43,w82],[w58,w4,w6,w5,w18,w43,w82],[w58,w4,w6,w5,w43,w82],[w4,w6,w5,w44,w18,w82],[w4,w6,w5,w85,w18,w43],[w171,w4,w6,w5,w53,w18,w43],[w79,w4,w6,w53,w18,w43,w82],[w4,w53,w18,w50,w43,w82],[w196,w4,w53,w18,w43],[w4,w6,w86,w53,w43,w82],[w58,w4,w6,w53,w18,w43,w82],[w58,w4,w6,w53,w43,w82],[w4,w6,w44,w53,w18,w82],[w4,w6,w85,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_17 : LevelN true s17_T 6 s17_d_6_17 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 468 [13166186009485291744,16094857035613146678,1809873662932376977,4497930804916480875,415949675817983804,1165603300475677997,9358248397069730272,342367224199716343,7472136281978429275,5332442498927569666,8233743078749484083,13351863347305738247,11063938056417771621,6393914896040029109,12749616675670115723,8228005821416540944,8287638675199062023,3978288996225581136,11575377261319029703,13310584068362320388,12984794319513925825,4187776683550749496,17510957742220641721,12966806836781726596,16121487816079935675,2157358490605434529,5827423723451646090,16145422259262791176,1288100825329098912,843221373913273568,18316385279352758558,13659152394074438441,845475568841257195,8051224175851932603,2160523631372515003,6560543662810051482,12757566802644762667,13525732447743191899,13535691805277105083,13816965384210534639,18125897445515182000,9842319000707511180,11664141618325090411,13905989826193853959,17346209831487287528,14240909290909389625,16094462483473500685,3714452312373987489,13315351755593887968,1968331]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_18 : List (List Nat) := [[w171,w4,w6,w53,w18,w43],[w171,w15,w4,w6,w18,w43],[w4,w6,w5,w18,w324,w82],[w322,w4,w6,w5,w18,w43,w82],[w15,w4,w325,w18,w43],[w4,w6,w5,w53,w18,w123,w43],[w4,w6,w53,w18,w123,w43],[w15,w4,w6,w18,w123,w43],[w4,w6,w5,w123,w50,w43],[w96,w223,w4,w6,w5,w18],[w4,w6,w5,w124,w18,w43],[w227,w4,w5,w53,w18,w50,w43],[w227,w58,w4,w6,w5,w18,w43],[w227,w58,w4,w6,w5,w43],[w227,w4,w6,w5,w44,w18],[w4,w6,w124,w53,w18,w43],[w227,w4,w53,w18,w50,w43],[w227,w4,w6,w86,w53,w43],[w227,w58,w4,w6,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_18 : LevelN true s17_T 6 s17_d_6_18 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 444 [13407263415322722261,842934264257033010,13411142153319492443,11991957040814309600,69228208553069056,32844652983908130,216223431468235158,6619730599802429744,10037173594000923339,2197928837205504843,61394473100969605,12879081078459599370,411763712080423739,7521266993890351963,12691736504507697664,5405650004878171644,8246699609785785179,2645755335507642171,226068779761906215,4657948289526337032,14556936522039271903,4594156198289212863,13808563493038952595,7365833257354199148,18125675183909276555,18090466804296125292,13172958247930280374,17325518410612175087,9231939464397376029,801065292620380216,122124248377761956,3521872067684382254,18175153649387245308,12682613597071979232,16145651324109331954,265721739763253424,6565673992545492923,13479468004975293152,18173074992755247889,13523499045059673019,13545977819910970638,13054560874657919056,13545502896295006898]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_19 : List (List Nat) := [[w227,w58,w4,w6,w53,w43],[w227,w4,w6,w44,w53,w18],[w227,w322,w4,w6,w5,w18,w43],[w4,w6,w126,w5,w18,w172,w43],[w96,w4,w126,w5,w53,w18,w43],[w96,w4,w126,w53,w18,w43],[w96,w4,w126,w5,w18,w50,w43],[w96,w4,w6,w5,w18,w229,w43],[w4,w126,w53,w18,w43],[w230,w4,w6,w5,w18,w43],[w4,w6,w5,w326,w18,w172,w43],[w15,w96,w4,w6,w326,w18,w43],[w327,w96,w4,w6,w5,w18,w43],[w20,w96,w4,w6,w326,w18,w43],[w262,w96,w4,w6,w5,w18,w43],[w96,w4,w6,w328,w5,w18,w43],[w96,w4,w6,w5,w18,w329,w43],[w96,w128,w4,w6,w53,w18,w43],[w96,w128,w4,w6,w18,w36,w43],[w96,w4,w6,w53,w18,w172,w43],[w15,w96,w4,w6,w18,w172,w43],[w4,w6,w5,w53,w18,w172,w43],[w4,w6,w53,w18,w172,w43],[w15,w4,w6,w18,w172,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_19 : LevelN true s17_T 6 s17_d_6_19 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 346 [8866456668178437419,18090466845729562545,13526210666598359036,14969890256071348155,8863201782051880886,16073280208383250656,12817205902977601185,14970211843328815110,16139781970793233199,13410489374189094833,8696978052111511833,17778436575649833440,266762076065331997,13483203024406643640,7771838553111068779,13483197506303996383,13294409694212825234,16231372180770463219,11574269786081845568,5451237941765474017,12281619869341297227,13166471289769947415,12355374078826859317,14094994767983442804,15272085331648137073,13153773187370174266,16094589445649688369,7722401354692653505,14656602907493660267,4085781409031271585,362114444927612087,3143841406274751275,3657449750278159130,16624125289061806891,5166802015044502449,11646414667594541947,34368251569]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_20 : List (List Nat) := [[w96,w60,w4,w6,w5,w18,w43],[w60,w4,w6,w5,w18,w43],[w15,w96,w4,w53,w18,w43],[w96,w4,w5,w53,w18,w50,w43],[w20,w96,w4,w6,w53,w18,w43],[w58,w96,w4,w6,w5,w18,w43],[w58,w96,w4,w6,w5,w43],[w76,w96,w4,w6,w5,w18],[w130,w4,w6,w53,w18,w43],[w96,w60,w4,w6,w53,w18,w43],[w60,w4,w6,w53,w18,w43],[w79,w96,w4,w6,w53,w18,w43],[w96,w4,w53,w18,w50,w43],[w96,w4,w53,w18,w43,w106],[w96,w4,w6,w86,w53,w43],[w58,w96,w4,w6,w53,w18,w43],[w58,w96,w4,w6,w53,w43],[w96,w4,w6,w44,w53,w18],[w76,w96,w4,w6,w53,w18],[w96,w232,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_20 : LevelN true s17_T 6 s17_d_6_20 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 498 [5348468287833814707,13308616745756509348,6853391429585387960,17708681311184798920,8882988211087809747,16552897259561796063,6601184070594584448,9713080642101690848,6153518949512972379,6056878652027690838,13607276488485329748,13309934647912215924,18121866256495377768,850351403869080571,11196443312379774587,18000269765418618476,3718598910879640605,13433510912681358747,12877511433258733126,14320820871857335142,7718074709668797937,15471761650760938268,15407189598952194,13422094810687919091,3585853584675923638,17014020798367921075,4610593042888338733,2157472493152837117,4403947253976391453,7710286751095024412,16069024884539209649,7111947955522067393,13029440448646733579,4289816796782112944,17705855557404787632,1589190159908171037,7710317721779834352,12733571363991838481,13477037293968571139,30118282182382047,10308208147374521275,14065241353531470013,15553135407858567889,14812296258499828666,6246987243678579633,5895738787431646507,3133886715537992491,15634205226377761461,14775780077237697531,14708176816281778955,13041533692350160668,15122837744750820285,12745586128338406617,1039065852481862406,13969976729983019827,16625156274810214067,2025494393802060225,1010689644670295536,2031998772066562527,12742073496810298869,8888770589959724533,2082336809]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_21 : List (List Nat) := [[w96,w22,w6,w5,w18,w43],[w96,w97,w6,w5,w18,w43],[w96,w4,w6,w5,w18,w233,w43],[w15,w96,w4,w6,w18,w36,w43],[w15,w96,w232,w4,w6,w18,w43],[w15,w96,w22,w6,w18,w43],[w15,w96,w97,w6,w18,w43],[w15,w96,w4,w6,w18,w233,w43],[w96,w235,w4,w6,w5,w18,w43],[w38,w96,w4,w6,w5,w18],[w96,w330,w4,w6,w5,w18,w43],[w322,w96,w4,w6,w5,w18,w43],[w96,w331,w4,w6,w5,w18,w43],[w96,w4,w6,w293,w5,w18,w43],[w4,w6,w5,w18,w137,w43],[w87,w4,w6,w5,w18,w43,w45],[w173,w87,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w174,w43],[w79,w4,w6,w5,w18,w43,w175],[w79,w4,w78,w6,w5,w18,w43],[w79,w4,w6,w5,w18,w43,w45],[w173,w79,w4,w6,w5,w18,w43],[w97,w4,w53,w18,w43],[w4,w53,w18,w233,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_21 : LevelN true s17_T 6 s17_d_6_21 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 336 [13597593966027753876,3521698057716194186,16342379166049875389,6583009340636246675,5165800425096984389,2157893684427449142,13093131858048910460,1244119728593525637,6576387611583630283,1250693978881504696,16089021744454093771,15122966698992036289,13380205016339570580,2158825433954825401,4739528943289434253,13605474826926256305,4288864120411661603,6391209593025242789,15122851298542647703,6137046206770198973,7667988951490213291,12323457825185805364,17086088227005987193,18239008508839309413,1272179913160094903,2157472571476109947,12716758968009718558,9842608634988663015,8892570630008191110,1709029727519881137,13107197106834073014,5901576014205925479,4494843384508607078,24672]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_22 : List (List Nat) := [[w4,w53,w18,w43,w285],[w173,w15,w4,w53,w18,w43],[w246,w4,w5,w53,w18,w43],[w4,w6,w99,w53,w18,w43],[w4,w100,w53,w18,w43],[w4,w6,w53,w18,w300,w43],[w76,w4,w6,w198,w18],[w4,w199,w6,w53,w18,w43],[w4,w6,w53,w18,w332,w43],[w200,w4,w6,w44,w18],[w58,w4,w6,w5,w43,w45],[w58,w173,w4,w6,w5,w43],[w178,w58,w4,w6,w5,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_22 : LevelN true s17_T 6 s17_d_6_22 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 429 [589415798363853179,16175529614047163934,7832292720898605218,6398275994050127483,6918340325729633587,5312136911914360838,1268794638727420689,12734413591507173531,13381401447450415113,11176274607085242361,6931890546648134721,16249302582403754027,6981822972332289893,11604088585184997601,9867405338119102817,9418824220494463073,13382066554836247622,246400853530051941,11177373425657571632,9870114535899444510,11172872422562682336,12730002727375583664,469138088901976329,4111134268604467,720752292919424667,16160047089015193702,5901789194603070256,5901718838807087967,14083692223662609803,1203223535015213238,3847854618911138059,2159675690299135289,831777845069777790,3122799624368379515,1023830825376998795,10240614630031996555,3102508120730340181]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_23 : List (List Nat) := [[w83,w58,w4,w6,w5,w43],[w177,w58,w4,w6,w5,w43],[w179,w58,w4,w6,w5,w43],[w4,w6,w5,w40,w18,w43],[w4,w6,w5,w18,w46,w43],[w4,w6,w5,w44,w18,w45],[w4,w6,w5,w44,w40,w18],[w51,w4,w6,w5,w44,w18],[w4,w5,w44,w100,w18],[w4,w6,w5,w44,w18,w46],[w4,w102,w6,w5,w18,w43],[w76,w4,w102,w6,w5,w18],[w76,w103,w4,w6,w5,w18],[w182,w4,w6,w5,w53,w18,w43],[w4,w6,w5,w47,w18,w43],[w4,w184,w6,w5,w53,w18,w43],[w4,w6,w53,w18,w137,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_23 : LevelN true s17_T 6 s17_d_6_23 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 472 [831865314851480971,18125751999229286011,16540347422872821643,13081596883144718514,1264116681235373560,13153622759201355958,17921383310425800281,6200156013699251741,13067388819016823011,12355516362966900312,12804652114708453079,6391499241024501946,4847745266673724082,17517685005759094387,8575080318489576951,8194048227815158240,8205517774298816112,4158917030134077138,8493258917035624240,16093398430704996615,4325979518726819553,2166767012077321468,16230536616359817999,4350142018142803831,1089297156666543199,5829681248843337847,16837634417359419223,13021227810147664032,5480476135686089393,12817327324993066185,5516915364473713465,6463573326340986057,384130544593488716,4230062343197078704,17789745517835525619,3076615738288098845,6578170608647757739,6486485989790662820,13204305579622486021,1877443805626184529,2158547161394922292,9491419192946019134,13080200682619686715,7645488898712395603,3832815326322357803,1882392716083429]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_24 : List (List Nat) := [[w138,w4,w6,w53,w18,w43],[w87,w4,w53,w18,w50,w43],[w87,w4,w53,w18,w43,w106],[w87,w4,w6,w53,w18,w43,w45],[w173,w87,w4,w6,w53,w18,w43],[w79,w4,w8,w53,w18,w43],[w79,w4,w6,w53,w18,w174,w43],[w4,w6,w53,w18,w174,w43],[w83,w79,w4,w6,w53,w18,w43],[w130,w79,w4,w6,w53,w18,w43],[w79,w4,w6,w53,w18,w43,w175],[w176,w79,w4,w6,w53,w18,w43],[w79,w4,w78,w6,w53,w18,w43],[w4,w78,w6,w53,w18,w43],[w79,w4,w53,w18,w50,w43],[w79,w4,w53,w18,w43,w106],[w79,w4,w6,w53,w18,w43,w45],[w173,w79,w4,w6,w53,w18,w43],[w144,w4,w53,w18,w43],[w58,w4,w53,w50,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_24 : LevelN true s17_T 6 s17_d_6_24 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 432 [7758078239795982339,2158887124176608307,2047761363151567743,6151668555112069973,265910706999703638,1752942252323184112,12770820474719507685,7710227481486106096,6780234239376951320,37483863617434079,13771435577095942623,1702185265976294275,16127141735209506737,2158831428100386289,12934523824208895,13614908691278999025,17488242277292059474,3834343071598717862,17771971669009687851,12746652804461568045,2440804854905439922,18059243958423379795,18357199275928072237,17651493713956564765,12816108401464307803,411412922188809911,13831081185063742960,16103495263652279990,2159651304042944002,4083193720419806026,13165995193170355123,7746241892603835750,6141596372276370446,1204212576094647638,13969896713418044942,2157476265226792971,1874305660360951074,7142130678225376177,3310392091531569931,16249235102296306096,17488890987807780341,12811051002828480557,85422276903417527,1359856237548715423,12690593584930414768,16192704604249000704,17343664389471542914,17587364767849193773,6021064563828543789,1359818112355949118,7646547644810726929,14702939266904011231,99411178564925669]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_25 : List (List Nat) := [[w4,w44,w53,w18,w50,w43],[w4,w44,w53,w18,w50],[w76,w4,w53,w18,w50,w43],[w76,w4,w53,w18,w50],[w4,w53,w18,w43,w204],[w38,w4,w53,w18,w43],[w250,w4,w53,w18,w43,w106],[w250,w4,w53,w18,w43],[w333,w4,w53,w18,w43,w106],[w4,w86,w53,w43,w106],[w58,w4,w53,w18,w43,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_25 : LevelN true s17_T 6 s17_d_6_25 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 386 [6898421661810483003,2161606733428088670,6197073062705356666,16504298158841465701,1289437246585242884,11614204619901636865,6706668815901201119,16226801445743214398,3310956265233112913,265977557619041761,3166598018237701,45562748559381647,581772505417326064,16069193120793038341,6346380364488835106,2158320503339634768,16509656454782838178,3110846808341941769,2166426998591765259,954204570217615371,720613521122952928,11542146509459889674,3314896432961358603,819987124038717919,2166232206216867312,12948890315984157451,13105493623194651568,481892517408673299,17359197528902436910,11574302195987730989,16121622091224179080,12795340035073185570,7717800727613156854,13167312213578377984,265713580667611648,12731683499577237774,3310460990106153451,13478071966220083570,798964641304350987,809349538348219150,2157553435055689995,16087735260745326670,13477885560651233137,13545697086449715985,49746453858530017]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_26 : List (List Nat) := [[w58,w4,w53,w43,w106],[w4,w44,w53,w18,w43,w106],[w4,w44,w53,w18,w106],[w76,w4,w53,w18,w106],[w246,w4,w53,w18,w43],[w177,w4,w6,w53,w18,w43],[w58,w4,w6,w53,w43,w45],[w58,w173,w4,w6,w53,w43],[w178,w58,w4,w6,w53,w43],[w83,w58,w4,w6,w53,w43],[w132,w58,w4,w53,w43],[w177,w58,w4,w6,w53,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_26 : LevelN true s17_T 6 s17_d_6_26 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 410 [5043506975048803039,5043960935322950577,18093807394793663985,17156782597050851323,7740345338127692155,13167312209273645824,77370509301886992,13236086659621088014,2168117301698833910,17418664546556567483,3312029052381995565,16213079706578938691,16146495736911036672,16069384094661861539,616712790146419490,7749488501190278014,482131913265701343,206903482982119946,13164029066786025661,17775914587190401968,7718607574706180909,12746431216465686008,9508982162634226342,16531357807160649067,3834447731655332528,3310905195795262261,12766315928618347379,9452478034492240560,208626090835333971,12735004064184478544,3112925754399854098,5961480763666017781,12732433594850814907,7430364525449259799,5959769955945413419,13069374836871736110,1032086631586389842,5960426913366354699,14064164116499149279,12746826514640921899,13065170306552688866,1608082290488041298,17396496158421807457,6715675315665302317,17783396474128584934,4818617760515206429,804752431853064880,5959922170908191611,5962522774222286635,5]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_27 : List (List Nat) := [[w179,w58,w4,w6,w53,w43],[w4,w6,w44,w53,w40,w18,w43],[w4,w6,w53,w40,w18,w43],[w51,w4,w6,w44,w53,w18,w43],[w4,w44,w100,w53,w18,w43],[w4,w6,w44,w53,w18,w46,w43],[w4,w6,w53,w18,w46,w43],[w76,w4,w6,w44,w18],[w4,w6,w44,w53,w18,w45],[w173,w4,w6,w44,w53,w18],[w249,w4,w6,w44,w53,w18],[w4,w6,w44,w53,w40,w18],[w51,w4,w6,w44,w53,w18],[w130,w4,w6,w44,w53,w18],[w4,w44,w100,w53,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_27 : LevelN true s17_T 6 s17_d_6_27 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 476 [3151722679899436331,16092118693117524747,1032082862449252402,7734136293503561515,2534947176879152926,16099577033237854317,1449585919727813840,14327847925811147231,16074546495975222696,3472395241845610258,10115844210137336972,9439605090295857203,16130824237789744747,12784430174433150274,11531104771006668278,4898007596097760,72586987429697201,5041853310183097055,4840789137651064683,13088636953431720671,3135960917728231478,1347034669701672440,5981630582972916410,3481338959385422606,17775731875001547232,17563852408279217197,16179453527910647144,13421535377974439411,16069085727000227926,1288122954133929026,16502709342796020480,14320675917448687664,16381134488297630477,1027629228460402016,6917780877743879856,1015193364197631339,15644930889408295019,13164112832631797429,17565136674382853462,14946618528414540077,13166494266530643396,1526154514268429814,16073373144035650925,3759932684699112018,6397577690695400588,14318831305280274911,3489687183466527491,4340447238663659459,4746790693343386731,16085798886080118214,7714380650211298322,16624950523305832557,7738642066021675456,7772205167412115125,16268891627104181278,1636305157705561776,8367112373161906911,3310453251244978655,17778050648580354420,1373930744242501]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_28 : List (List Nat) := [[w4,w6,w44,w53,w18,w46],[w177,w4,w6,w44,w53,w18],[w4,w102,w6,w53,w18,w43],[w4,w6,w53,w18,w180,w43],[w76,w173,w4,w6,w53,w18],[w76,w4,w102,w6,w53,w18],[w76,w103,w4,w6,w53,w18],[w334,w76,w4,w53,w18],[w76,w4,w6,w53,w18,w180],[w182,w4,w6,w53,w18,w43],[w4,w6,w47,w53,w18,w43],[w4,w184,w6,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_28 : LevelN true s17_T 6 s17_d_6_28 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 416 [15877512913888105183,5971690840052548063,1156951154049166840,17400735978554675935,5981693272134100013,7714040257491987307,3311671115881296097,16505247800099171300,3887415849282524848,204843088386048448,3587698698377800222,3675784839734978227,1016703073782815488,11553153304721596160,3832815072710795424,14358544057175557,6628087909033774597,16164321890545676475,202908638997681136,2021675526124527661,17428974667225489180,16091857562014582317,2512827194501099857,14042273128245894144,14066362179249835525,3257841899513261397,16094840343800861997,6629618469166043217,388118010419208284,2162130292591595280,16158382976377602529,16121573781730811984,1996467190705082705,460175998289522917,7124470173460504577,12877584835793333095,3312345713548660226,3312409552045137779,16094723637179709574,5335157397575586641,7124504623393889104,3310679199176676186,18260806822063375747,1922991646080938111,485038242420887995,15831245467282310496,4818731952016186303,60349]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_29 : List (List Nat) := [[w4,w335,w53,w18,w43],[w4,w6,w92,w53,w18,w43],[w173,w4,w22,w6,w5,w18,w43],[w4,w6,w5,w18,w136,w43],[w4,w6,w5,w136,w43],[w173,w97,w4,w6,w5,w18,w43],[w336,w4,w6,w5,w18,w43],[w15,w337,w4,w6,w18,w43],[w303,w15,w4,w6,w18,w43],[w15,w4,w184,w6,w5,w18,w43],[w173,w15,w4,w22,w6,w18,w43],[w15,w4,w6,w18,w136,w43],[w15,w4,w6,w136,w43],[w15,w338,w4,w6,w18,w43],[w173,w15,w97,w4,w6,w18,w43],[w15,w336,w4,w6,w18,w43],[w339,w15,w4,w6,w18,w43],[w15,w182,w4,w6,w18,w43],[w15,w209,w4,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_29 : LevelN true s17_T 6 s17_d_6_29 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 431 [482081640667275649,12740980231386699440,1202990013040599056,6200883497745321985,12374409137782491087,13527421708520895652,3834343442418455915,4818688161454435923,9762531549386575454,17760819524475430832,6510630249962016285,8698292983927357926,17359044285268371353,8892049285231353373,10076291758229776310,10019579152826937615,3695767172524662555,689688604497457588,13159529235961954624,6360881535071052466,7147287389285688619,3695120460759982774,7528747046396632564,8891341645973413755,7473642648942184059,482648407621917210,2170156572963727024,9821923522715019190,3163266322451785830,18832110811001103,9779485687264448932,14665891644605102939,2196428083348824543,4901652709901377760,757378104315756768,3127392625770946720,16144942299211898374,3106927850291855520,1228108390345072683,3162967241482166283,403833937675]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_30 : List (List Nat) := [[w15,w4,w184,w6,w18,w43],[w4,w6,w5,w18,w340,w43],[w341,w4,w6,w5,w18,w43],[w4,w342,w6,w5,w18,w43],[w4,w343,w6,w5,w18,w43],[w4,w6,w5,w150,w43,w106],[w4,w6,w5,w18,w150,w43],[w4,w6,w5,w150,w43],[w4,w6,w5,w18,w344,w43],[w345,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w346,w43],[w347,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w348,w43],[w4,w349,w6,w5,w18,w43],[w350,w4,w6,w5,w18,w43],[w351,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w352,w43],[w353,w4,w6,w5,w18,w43],[w162,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_30 : LevelN true s17_T 6 s17_d_6_30 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 477 [13168476802525120436,29855755258737334,801217833843687526,800290756926421515,3792042540407393051,11701119970122563,45573660031535889,11034294834976535370,1272118162985807874,1667019812837274442,12948476903336162225,4272559503270870451,10037199119262726219,4259034929091972667,1880849035419594232,11056870013918200296,4289834948294324775,6811100364715208184,14684878475992189803,1885648773860510635,1957256777467966490,2810320060781566839,1954035437650247794,3761781165461995954,3792041883402174498,12353850652851903299,13972283763523182731,7040844978466724456,12984803517216141859,4730274954000578145,11914916788356556814,763660187786049943,2612680786171868320,4259070114529319253,2464652509207749558,12109688608187315851,1993840209358285332,7650132192019380903,12060998305724391652,2189046720327803258,1675]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_31 : List (List Nat) := [[w353,w4,w5,w100,w18,w43],[w4,w100,w18,w43,w283],[w162,w4,w5,w100,w18,w43],[w354,w4,w6,w18,w43],[w4,w6,w5,w18,w355,w43],[w4,w6,w5,w18,w356,w43],[w4,w6,w5,w18,w261,w43],[w4,w6,w5,w261,w43],[w357,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w358,w43],[w217,w4,w6,w5,w114,w43,w45],[w182,w217,w4,w6,w5,w18,w43],[w169,w182,w4,w6,w5,w43,w45],[w182,w4,w6,w258,w5,w18,w43],[w182,w4,w6,w5,w359,w18,w43],[w360,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_31 : LevelN true s17_T 6 s17_d_6_31 := levelStep_fast (nl := 521) (nx := s17_x_5) (decHints s17_P 311 [14655140114461496337,1852071816332342891,1252528592828216894,16437577781914639990,6923744046097817472,16275752248756233796,13144619067570724452,136345719848960485,6805466933375579678,11906256391728467493,10904536462293029281,3121868867013137785,16328128881761720858,7184286369885461314,5431942872337619482,7510745092275664054,3312512323568395192,1881153462751415047,13066950731276432545,5887079034673018202,2540950831673719643,13021471245778507186,7052453368645270564,11602837821180916151,1670260091656757983,11868315715837065745,65108647]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := (((((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3)) ++ ((s17_d_6_4 ++ s17_d_6_5) ++ (s17_d_6_6 ++ s17_d_6_7))) ++ (((s17_d_6_8 ++ s17_d_6_9) ++ (s17_d_6_10 ++ s17_d_6_11)) ++ ((s17_d_6_12 ++ s17_d_6_13) ++ (s17_d_6_14 ++ s17_d_6_15)))) ++ ((((s17_d_6_16 ++ s17_d_6_17) ++ (s17_d_6_18 ++ s17_d_6_19)) ++ ((s17_d_6_20 ++ s17_d_6_21) ++ (s17_d_6_22 ++ s17_d_6_23))) ++ (((s17_d_6_24 ++ s17_d_6_25) ++ (s17_d_6_26 ++ s17_d_6_27)) ++ ((s17_d_6_28 ++ s17_d_6_29) ++ (s17_d_6_30 ++ s17_d_6_31)))))
set_option maxRecDepth 16384 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3)) (LevelN_append (LevelN_append s17_l_6_4 s17_l_6_5) (LevelN_append s17_l_6_6 s17_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_8 s17_l_6_9) (LevelN_append s17_l_6_10 s17_l_6_11)) (LevelN_append (LevelN_append s17_l_6_12 s17_l_6_13) (LevelN_append s17_l_6_14 s17_l_6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_6_16 s17_l_6_17) (LevelN_append s17_l_6_18 s17_l_6_19)) (LevelN_append (LevelN_append s17_l_6_20 s17_l_6_21) (LevelN_append s17_l_6_22 s17_l_6_23))) (LevelN_append (LevelN_append (LevelN_append s17_l_6_24 s17_l_6_25) (LevelN_append s17_l_6_26 s17_l_6_27)) (LevelN_append (LevelN_append s17_l_6_28 s17_l_6_29) (LevelN_append s17_l_6_30 s17_l_6_31)))))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 610 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := [[w3,w4,w9,w5,w18,w43],[w4,w6,w9,w5,w18,w35,w43],[w6,w9,w5,w18,w35,w43],[w84,w6,w9,w5,w18,w43],[w4,w6,w9,w5,w18,w43,w82],[w96,w4,w6,w9,w5,w18,w43],[w4,w6,w5,w18,w286,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelN true s17_T 7 s17_d_7_0 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 412 [16324772535384024298,2598467985635343892,13453290991105847819,16191482663403203251,11665363356293444528,12949631656521243195,1881275050464293297,12948325776260571563,17447396966182597556,15043072445459176673,12731888080408068280,12325402961213698240,867800596746517003,1962174893121710907,11653691973113166763,12950861254212848555,15783950297510703290,4300053279698365355,3137866204621507342,12843037619897678095,881363583794809760,12948887627376567218,13275216675408132992,809305545386572627,6737587537555897115,16149946406058112472,9574204196502192,6574036488676837898,10417871828331244347,11202451849402255993,12366886955097567488,8176577226274484449,12365771437495790139,160910288353288715,6574036489401475586,10644670290815855419,12324977862268467003,840831362052000571,1202708619658857233,1446521967238754571,1779124921838546451,119085335]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := [[w361,w4,w6,w5,w18,w43],[w4,w6,w362,w5,w18,w43],[w4,w6,w5,w18,w43,w363],[w364,w4,w6,w5,w18,w43],[w365,w4,w6,w5,w18,w43],[w4,w6,w9,w5,w18,w43,w45],[w173,w4,w6,w9,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelN true s17_T 7 s17_d_7_1 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 404 [800246143735503675,12903680015995112986,4292978534809395529,12734404145263481015,809258918553366755,1202754717637194673,11172194391075893515,76714075358960049,4295046029849896743,2857278472726476574,8176021310410865424,1294533604859409438,16652536376699498727,5420959638594943409,3357398989642746683,10634286884774338960,2443567361935612718,5307818757302364585,12747803309499824441,16409341441217662609,1851030676686188177,8176011851526279579,16713974339391943540,12948377798347485616,1157707747953390522,995302007848953616,2936112769436360462,6152093700275088160,267851416561299894,1155649399817867323,12370016950295781387,8174337575863587234,792804034338306891,17488234780241693963,12805516464783364064,3097013297199288]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := [[w3,w4,w6,w5,w18,w73,w43],[w4,w6,w5,w18,w73,w43],[w266,w4,w6,w5,w18,w43],[w366,w4,w6,w5,w18,w43],[w3,w4,w6,w5,w18,w43,w70],[w4,w6,w5,w18,w43,w70],[w268,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelN true s17_T 7 s17_d_7_2 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 376 [801838517219102946,2355631115984826907,1342812396990816811,1090519933791379153,12831512833192616186,11676464439864533280,17451996229010594699,13886320937835498305,797331408485551120,797331795143078170,11182800373116678555,10019117333514662676,10050397796251515183,3621477814256608505,2544412714539827762,1013503498433656606,1202793200500127247,12734122224421376267,1955726772022619688,2427917260967022370,8142790769779794546,1302104214510625054,16316576901239022066,10308785907165318912,10308740651026095627,2309829292361517836,2964014125750624544,17703896948217062034,11100980075562393713,4126117062996859312,12747750107126511945,4769930214486723473,16326148642766004658,16221567698565402125,24209]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := [[w3,w4,w6,w72,w5,w18,w43],[w4,w6,w72,w5,w18,w43],[w3,w4,w6,w5,w18,w35,w43],[w3,w6,w5,w18,w35,w43],[w84,w3,w6,w5,w18,w43],[w3,w4,w6,w5,w18,w43,w82],[w3,w96,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelN true s17_T 7 s17_d_7_3 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 405 [2328115958679474402,17483712892091903039,16249533782399443634,17370982700516831413,8802701225086435267,2505112805575434535,8939776819870528039,8367249913885522960,12747413418310660979,8769044047006993953,2748642390200565550,795766802759752475,804125295701337266,10516480314948354690,4268155039106458354,5702148328813763098,10176905835399078135,2462091456364773900,12894444489523534603,868053376746392587,12736374019397300424,13884809525041245088,12430700281164693680,17506248975306230472,11469446753401310987,11680976421105312432,2466633531361764066,801114835899850277,3317761496546509752,12819509018241993531,6568535301603504816,2864332420670435826,8034423942348402702,3113858547884035,2892349870412016319,11675345796567528027,2286685916151527953,12835297296093421754,142897027]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := [[w3,w4,w5,w53,w18,w43],[w3,w4,w53,w18,w43],[w3,w4,w6,w5,w18,w43,w45],[w173,w3,w4,w6,w5,w18,w43],[w4,w6,w269,w5,w18,w43],[w4,w6,w5,w18,w270,w43],[w4,w6,w5,w18,w43,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelN true s17_T 7 s17_d_7_4 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 419 [3320301082139234538,12817626267954123076,2808136771091246617,16256602783431435496,215816409803790768,1436895950665695211,13326500258941894353,1232289210112612127,2274070855369028159,7418506586620920795,17377693655694800625,4896489900760199046,10061307332964441344,8761501406625052975,8138085832848900610,17491751341422284240,260930534634554080,797147789868966048,11478305943488360672,11885248230445774005,43647981510601247,7302177726167780107,4679373702747097883,15293947192435453965,2387490681292632272,4260656023285738003,7125842381372764770,1217121653031678177,7183488913361904810,6585921206523883803,7071746782655570934,6566730058006996514,11197653244413523186,6600934990900797926,7269965446528820379,2316936434727937462,2964092197285273152,2161978528169666963,10380766396117787369,64259383800437550]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := [[w271,w4,w6,w5,w18,w43],[w1,w4,w6,w187,w18,w43],[w1,w4,w6,w5,w18,w35,w43],[w96,w1,w4,w6,w5,w18,w43],[w1,w4,w6,w53,w18,w43],[w173,w1,w4,w6,w5,w18,w43],[w4,w6,w5,w187,w18,w35,w43],[w6,w5,w187,w18,w35,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelN true s17_T 7 s17_d_7_5 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 449 [11594261772562306866,16436747163764749796,7121583122578316064,13118500414438909730,3765545292916024249,2172393165316571460,7471869473824055524,16498474778078196091,1953196785266271522,15344409504068079142,4279464346031366715,12836177332498274230,17472274086728515436,7220193453537385382,2716235978458450891,1019417095819701071,1487387737806545499,1030285337437709028,1263179014755847749,13287935999945702299,4286189989404063157,13159009430208714678,8535647628161490789,8868004573344638022,460475821469680436,7948705557238913894,13306877295406391054,16610724723371091498,12431431099152378752,4848201217915688885,12978108472688857939,6348698011542303153,13093576685215752792,7908090457574401386,14608182065281522373,6539280396163681786,5070700539535578638,1972828542363653717,9504032706642254661,15707074042926964566,171]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_6 : List (List Nat) := [[w84,w6,w5,w187,w18,w43],[w4,w6,w5,w187,w18,w43,w82],[w96,w4,w6,w5,w187,w18,w43],[w15,w4,w6,w187,w18,w43],[w188,w4,w6,w5,w18,w43],[w368,w4,w6,w5,w18,w43],[w4,w6,w5,w369,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_6 : LevelN true s17_T 7 s17_d_7_6 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 420 [6363839462421725826,6233797198163116674,3341919813564709733,6205487180116878693,6568688134666957398,13261605959989167538,6571935322796555031,8761112641817586563,6585233838649329076,5165936316775541190,3977685929711166379,3078248187086390403,6567851940332810843,5443365557957756956,4847037463628650360,17651965272352220212,4183345117599073928,16393352658474635617,1747227013657191296,4484073530196235290,10480187842971638618,5900730600312107409,1519370169536273400,13183450035602448721,1217560811340583349,6291778385315214245,6205458570309753177,12746708867957151320,13070967718565477223,5127144934120861975,12070459602596485253,8871657487468046103,16100852032932295735,8568370015141056]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_7 : List (List Nat) := [[w370,w4,w6,w5,w18,w43],[w4,w6,w5,w187,w18,w43,w45],[w173,w4,w6,w5,w187,w18,w43],[w4,w6,w189,w5,w18,w43],[w4,w6,w5,w18,w190,w43],[w4,w6,w5,w190,w43],[w4,w6,w5,w18,w43,w371]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_7 : LevelN true s17_T 7 s17_d_7_7 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 390 [11594809337788844329,12747803309499409219,16814335573520027185,9093305348273660802,11482383609137312233,17316441012337059163,1960249277887380229,6022304141200005973,2766816950236697497,8373114958144252843,7303577778743620981,594209416460821750,11056817922710925061,11619869922088606567,3440533690615308610,1247934924443034939,6530569354329815829,10489289369371861275,2364212511866479473,7071266394727480097,3201814926760563749,8885977422649766351,1707281341522224470,6153855646190122723,6437716925104836831,2463224782102013785,6818219154741485349,14940097029772892081,2644209123266449235,4004871684961243685,11100979656299569198,1958664739738652208,976225415401]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_8 : List (List Nat) := [[w4,w6,w5,w275,w18,w43],[w2,w10,w4,w6,w18,w43],[w2,w4,w6,w5,w18,w35,w43],[w2,w6,w5,w18,w35,w43],[w84,w2,w6,w5,w18,w43],[w2,w4,w6,w5,w18,w43,w82],[w2,w96,w4,w6,w5,w18,w43],[w2,w15,w4,w6,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_8 : LevelN true s17_T 7 s17_d_7_8 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 428 [8593597349206929938,16389205022325149170,8869126600716147954,11399752174213471861,8134375100898046391,4157720637121770526,3018596959687754926,6584679471968360094,1968648235033754102,12854999233457172306,5918770302502887204,8010002845337003557,3770946314038392926,17705267994971546164,6132533685338985061,6220124257074132322,12949368094426068494,7307868552277181372,1019332376315323990,9006267415774633814,16292655804117099211,16301691605407162946,16528740713792385618,7290872477403932768,2716235977921488229,2964693131873732338,2972194395487427367,8869757774581619486,12745779540809433921,14925635061151573429,6589490065467123185,17487306049511823282,16642402483717416549,11753906054992386850,4512374769066238739,6697102238862800414,9664185920234224452,6995926086696075439,704212853217]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_9 : List (List Nat) := [[w2,w4,w6,w5,w18,w43,w45],[w173,w2,w4,w6,w5,w18,w43],[w4,w6,w8,w5,w18,w43],[w4,w8,w5,w18,w43],[w4,w6,w5,w18,w278,w43],[w4,w6,w5,w18,w43,w279],[w4,w280,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_9 : LevelN true s17_T 7 s17_d_7_9 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 391 [6132588801518596198,4006358351588151519,6236629742699255093,2716327816790931035,5022665535471178111,8531424473270932291,3396617322552970035,12984800976571622899,5887700395857405525,6231177702122313461,1541839262681755551,4835198152814308888,17705260267563532574,1613383865879225402,6561213726482833166,1972828032667280401,1808502090211586273,9156244100611464775,13287953122109365828,1027171752902260149,4709384158653894422,3142276162691380830,7161200485422490596,13615588686953985563,12877597151138308324,4733534014831965625,4746924396389787214,10562769814114579998,16797864639462609555,3355199194479520162,8246341930933348635,7053881232442225267,8176881564382562143,12747257814261320206,7402147635020115521,8178778599]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_10 : List (List Nat) := [[w10,w4,w6,w5,w18,w35,w43],[w10,w96,w4,w6,w5,w18,w43],[w10,w4,w6,w53,w18,w43],[w173,w10,w4,w6,w5,w18,w43],[w84,w4,w6,w5,w35,w43],[w226,w4,w6,w5,w18,w35,w43],[w4,w6,w5,w18,w35,w43,w82],[w227,w4,w6,w5,w18,w35,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_10 : LevelN true s17_T 7 s17_d_7_10 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 478 [13886397204496016726,1953267404261929504,1953212468389065140,7089337111356073142,8869758975923392098,14637326280509769313,12336613558595578614,4248495911781747011,6566947570624884959,6599602584960064412,4230141265021983607,12745867254156253966,5024151704387607333,5377830204360401972,64265238042698804,4015435261487214820,17705260269912333874,13173582761952339093,7329219378417474327,5077373956202461055,3695116734620740388,7313625849660335540,8761501725432876294,13143111643186569062,11592749630293680353,16321856743349399330,12747504201079251376,12368567621960762851,12833959667636089058,2644934710662415096,12847402708432468907,4252436241615925796,8918586462395980680,5415930033010816921,17634605968780223666,12613087545391460247,12347613002411061432,1966748273126837339,13510600193087314763,13020389866731241338,16318699909697606833,12804211350944031666,4272556825625955876,13020155335094166146,6595586541311703939,34224821820884408]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_11 : List (List Nat) := [[w96,w4,w6,w5,w18,w35,w43],[w4,w6,w5,w53,w18,w35,w43],[w4,w6,w53,w18,w35,w43],[w15,w4,w6,w5,w18,w35,w43],[w15,w4,w6,w18,w35,w43],[w4,w6,w5,w35,w50,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_11 : LevelN true s17_T 7 s17_d_7_11 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 513 [6152122386919148363,1993876204120879542,13234805295432185627,8046774725585777082,17632238095756839726,6848480371323678634,14767903261226023051,14446931443117960092,3116277996360502400,796688969966624997,17867200732293631062,644536953024334421,17605009710216504588,14263835990768825580,15416073429074701045,13057395616680441115,2157824414523325690,5818515833223861554,881311397322949519,16517809192065978171,12890774634411400177,14623399966827845619,14198736133298372789,1349403213409591472,16072234029813473759,13787150481467948065,3113660928028172114,3593612047022043615,16408094613307514706,16081171560737483600,9447971662698772017,11753823704765559472,12803987000660980326,5168643935227612769,14059664415443957318,16576332473863530508,14654920648892212864,5063876558610080166,3593700752073437875,3593710567043489645,16106565644105592847,7522847617071497537,2159049184361786182,12738444993748530724,12647848842776569952,3143706904539958123,9277609574035857585,16081197541432145422,8367107751878194497,4254840668605510320,14676170898503568140,802688227642904091,868042387190921995,921843791336275724,4746560501565147659,13596579140411122105,12734081377666644152,13311128398275066572,4746666069265615651,16072155328207173819,572737]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_12 : List (List Nat) := [[w4,w6,w5,w18,w35,w286,w43],[w105,w4,w6,w5,w18,w35,w43],[w105,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w35,w43,w106],[w289,w4,w6,w5,w18,w35,w43],[w20,w4,w6,w5,w35,w43],[w4,w6,w32,w5,w18,w35,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_12 : LevelN true s17_T 7 s17_d_7_12 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 476 [809252909491104683,912835631119018814,11208276033664626955,11280160524065970609,13781542261805943563,13991465007226101242,6245273469482742192,1955190656873474917,3119669720953522955,13459793305291140011,16130471856878891187,10057696821781903905,3102042307532229419,1851431534585860575,3113427694409956155,800245569817851583,13952349639611260442,824600260648153616,4263513695994294497,16216254941657774859,1202655581118275056,12758892409623612427,3101620095123763472,809252908971068428,2157381506084155918,5407444477819096258,12798063882531523339,1966748380048021017,12805055062638283595,5899516865825708404,2158555427644216502,5425477157437246325,13281642564925744470,12714033243170648776,12731840102397556490,12948046543537094848,16076190461410197728,15842338626081591889,10893130231608619419,5899528755240838777,17534260636775307370,13296181587331080994,2198004790466055821,10055266019902066518,3857011112296524667,5899528967552889686,13122126862670166205,7502555797610255905,14658881851554389790,12803987297424610550,16097191308517582433,4639235018447548241,16099445496336049734,54588191329]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_13 : List (List Nat) := [[w4,w6,w5,w18,w35,w297,w43],[w298,w4,w6,w5,w18,w35,w43],[w215,w4,w6,w5,w18,w35,w43],[w4,w6,w198,w5,w18,w35,w43],[w4,w6,w5,w18,w35,w43,w283],[w200,w4,w6,w5,w18,w35,w43],[w284,w4,w6,w5,w18,w35,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_13 : LevelN true s17_T 7 s17_d_7_13 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 446 [12877267327558953899,6137092423352941400,9287888312668650166,12337081164754368597,6103879556730741215,821456260853818710,17747387979127711244,3102531673119225373,7234641012762306742,17765441065679763044,1973057285158296408,17677109370657919515,13063627941636428322,1038191499731978956,17430363983853698229,9664156035890726173,18210975655187207627,7052470066181027357,17430763335730460204,6973274224722372125,1139675692435991647,1974273311917586029,5062452661608277019,3775254907852815542,8560077243343424308,2370729650068047769,73654991662197541,3761725283975385265,1968553848044086454,16103068274341007797,12913283952925431153,8205424545594728282,7670157284363675240,4735550820935853579,16126093273150961222,17358704640966093937,13709202525803820778,5442119724890801764,15500815034613209462,6189949152319066293,6004243519610493723,1034362017894330847,1178480966106146438,3833746452395611408,547597545448453718]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_14 : List (List Nat) := [[w4,w6,w5,w35,w43,w45],[w4,w6,w5,w18,w81,w35,w43],[w4,w6,w5,w18,w81,w43],[w4,w6,w5,w18,w35,w43,w311],[w4,w6,w5,w18,w43,w311],[w170,w4,w6,w5,w18,w35,w43],[w170,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_14 : LevelN true s17_T 7 s17_d_7_14 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 433 [3166865406702788395,14682286051695370187,13820690413464260123,9358238909189971751,5989207783327145458,12878246212142091051,14131720254099076274,13310596182152522571,13022381596227189948,17827532065229228932,8698845476307040285,13022034731065421707,10439221825521552164,5442587761926195706,16117164031346418098,13531700457832838705,17776079222624230896,15356707120714050395,10319468523027387990,18195069758110834165,10054281504235461442,5443651729972625887,5465151084591495499,4570019965421975467,13599827897676179959,9184840143393466187,7742565116300430972,7763162751051968991,14683058492656822091,1958629831943156923,14371680320746388423,12334140357985034107,5452467492021291979,3101485131901905741,16090001421214960395,7833372416531545729,10511202889647644491,5452654023414559920,8411233963225219551,10512723030279473995,16837167805626928430,16797963823573698976,12891898326529165634,10511132294649093780,12804213910800479410,5425566260822942900,5425567604834695215,16105749654970612319,17590479927514101569,5052464497794182128,5425612646632251227,17634611327181291999,12189304179145652509,13351265488527747337,12817260558535969681,9083143822399287781,82938266235369]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_15 : List (List Nat) := [[w169,w4,w6,w5,w18,w35,w43],[w169,w4,w6,w5,w18,w43],[w4,w6,w372,w5,w18,w43],[w373,w4,w6,w5,w18,w43],[w84,w4,w6,w5,w18,w43,w281],[w4,w6,w5,w18,w43,w281],[w374,w4,w6,w5,w18,w43],[w84,w4,w6,w5,w18,w219,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_15 : LevelN true s17_T 7 s17_d_7_15 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 414 [7302036675617295947,13595123404142250923,5452534975090600875,12370098636265827086,10073333745886939947,5452534751214472107,1040747630611894751,1041694308982551674,7348393252180962155,17776243515859880875,9520043049052397541,13309458405749656395,1954758093661172920,12948431749858308769,12745814919912033059,4254512624052515088,4697590041846811403,1807942410950285835,3101605825413691161,4801085772430191371,8225701282606887474,16653813405588164066,9368115106835537537,12847430702170056114,2428043495534115700,809252907072598555,1966695672477799995,12851907408099861067,2964092191111281396,16792091256601876763,4821418252429224354,16797182731346331961,11592831297999573424,2964014115274764866,16797963847093715198,11252287802764365349,9384109799305811122,9489333021027119586,1969856506141293323,146272885643]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_16 : List (List Nat) := [[w4,w6,w5,w18,w219,w43],[w84,w4,w6,w5,w18,w43,w82],[w84,w96,w4,w6,w5,w18,w43],[w84,w4,w6,w5,w53,w18,w43],[w84,w4,w6,w53,w18,w43],[w84,w15,w4,w6,w18,w43],[w84,w4,w6,w5,w18,w43,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_16 : LevelN true s17_T 7 s17_d_7_16 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 465 [5416073892676182962,8225581139367653810,16105916330528022008,8176976388626298513,8391534648818876026,1978442648065897587,2315892416885084647,5569588421836561192,12847377912770495035,6221224854680208308,2644933367142501147,10568582399170591502,6152114675333090162,2892351243604767158,12134531047139461918,9454519429823010842,2158775848026657348,9491416607613278329,9692399569522124062,2158726602821077861,1953248895327091593,12186165665616228581,16557798441856242143,13118731182884421809,15644928632077662368,4253653918473272123,4289743771818889695,12949348327098465055,13046509997834713939,10511184975140797632,10511214391372001470,2158660312287534943,5056225945399189290,1774612756255442872,9259416780156832536,16589887215512228319,9682942074714556034,12733377139951822952,11578951137451290803,11057660595222985233,5420971835018853159,12732720492364210655,2158266224518149043,12948046513267924873,13020387444790637744,11580593]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_17 : List (List Nat) := [[w84,w289,w4,w6,w5,w18,w43],[w84,w4,w6,w5,w18,w43,w283],[w84,w284,w4,w6,w5,w18,w43],[w227,w226,w6,w5,w18,w43],[w227,w4,w6,w5,w18,w43],[w4,w6,w318,w5,w18,w43],[w226,w4,w6,w5,w18,w114,w43],[w226,w4,w6,w5,w114,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_17 : LevelN true s17_T 7 s17_d_7_17 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 391 [826194065807880818,881468652008839691,6213642727598487959,4254506485914737509,4254559397759114555,76673597443869499,3698108926208262964,7302689437412328242,2158720349077055064,7372873192791508586,460270020584637234,6352214529437548561,6132588824798289746,7518293820239078939,566934300798101605,11664989828120962942,12844884278661669378,1144637928704723745,11056871136887824496,3031520829879327095,2315890600427203074,16215388437733183015,1374749556183466240,8582475165296432147,33496011342586016,5631795467805986343,2841251440636378187,16733972895381554098,12962026521922078129,2486236037487726115,9808320736113335228,8207843795382888507,94]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_18 : List (List Nat) := [[w4,w6,w5,w18,w114,w43],[w4,w6,w5,w114,w43],[w375,w226,w4,w6,w5,w43],[w96,w226,w4,w6,w5,w18],[w96,w4,w6,w5,w18,w43],[w226,w4,w6,w5,w18,w43,w82],[w226,w4,w6,w5,w18,w82],[w226,w6,w5,w18,w43,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_18 : LevelN true s17_T 7 s17_d_7_18 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 387 [3425869885471400882,12835743488360624676,16112223569777992116,12948899657534388897,4304398061637606904,8337490101231360186,10071377585152953224,16318876210480822452,16698304635092645744,12842902131693434033,2157994035059894307,12732203886890742506,4263534404731789187,17902851619778965983,8871518880426122013,17490898743759599480,2442954866091483768,1019236424238644030,9491479024357241382,3019425137174112014,9359518962083695614,8393036736107214622,1949624155925410675,3076621723343499746,12717175817872286283,2043260342468609989,6566283501843729243,5414147116433024434,2314894952893674059,8583338287998284379,8761482116192469106,5447468209883814235,3076485877785968610,12698752761298683838,13372797371771033859,2821266740644254901,8638109822707724919,8208125270393219358,237103390]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_19 : List (List Nat) := [[w226,w4,w6,w5,w53,w18,w43],[w226,w4,w6,w53,w18,w43],[w15,w226,w4,w6,w18,w43],[w226,w4,w6,w5,w18,w50,w43],[w226,w4,w6,w5,w18,w43,w106],[w226,w4,w6,w5,w18,w36,w43],[w226,w4,w6,w5,w18,w43,w283],[w226,w4,w6,w5,w18,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_19 : LevelN true s17_T 7 s17_d_7_19 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 504 [3712171890004036096,9453675203428385592,16112223569684062044,2892411007213801377,13094316523420909704,14411619254989954549,14683060550096149637,14177245727266043333,2163711468851992437,4251829752028181434,13969949681698191530,12817150110139135361,559488402065341312,9491401651597640632,65367319421104187,16068908595093299003,14177858297062425537,17777333640093244917,483777152798456861,13238407760028481200,9635551712232454277,11535997529042387035,16724994607760246888,2197906185167716193,2162766013660192896,7302200978876072043,12948900757046508315,4260723090944369073,2572183463855328011,18280637807959489339,4272512726933908509,8761471996742359883,17633696693275265687,8975928366850329373,13969984640565513849,13094661978588672003,12758897536445757844,10205684020867773248,7508383727821631928,6666934627460062342,13094316642655034376,547039570728536964,8624920276607644679,1043054033445483879,1042995671682024082,6270989353796475211,1979217815679736679,16687161734083962651,12725217665772103968,2566780072868245]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_20 : List (List Nat) := [[w227,w4,w6,w5,w18,w82],[w96,w4,w6,w5,w18,w43,w82],[w96,w6,w5,w18,w43,w82],[w4,w6,w5,w53,w18,w43,w82],[w4,w6,w53,w18,w43,w82],[w15,w4,w6,w18,w43,w82],[w4,w6,w5,w18,w50,w43,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_20 : LevelN true s17_T 7 s17_d_7_20 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 319 [12819916394597097186,6590374870542881253,2187375033163936951,689297682794159691,8134146998750910811,16551266422632786414,10912759689064816241,12333866634418346880,6558848212210028040,1155747292675621343,4630228987213011712,14174157074954470147,14176981844223719624,17333362727904731000,27869978419203357,10104673965252399583,13491544181651398459,17295424422189859760,16186184041385442589,17925964650668432880,15122818957861416221,220116772498386440,6561193603634169134,16159724833939501086,17724025151311818816,724528126465663104,9155268088511202894,8939086410773374138,12889369332538269440,10113831710828940036,1005623986735828998,51678188113098629,1106374135819]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_21 : List (List Nat) := [[w196,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w36,w43,w82],[w171,w4,w6,w5,w18,w43],[w226,w4,w6,w5,w18,w43],[w4,w6,w325,w5,w18,w43],[w4,w6,w5,w18,w123,w43],[w4,w6,w5,w18,w43,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_21 : LevelN true s17_T 7 s17_d_7_21 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 454 [217299685439758496,11097344543343444995,4259860852066877966,16073875492875516335,135391564060820689,6596281052293562521,16071306769700953102,13020159071285722577,13092445383743980725,10824742945569731761,16479151204055866169,11535039483969489776,12747796856612107355,13806912433204138420,17632918215822433034,2098097208906632119,5407646534823760351,13021512590056555696,11664968579559045525,12844884278661669394,2427917260379898401,6558287800615821938,9635551589107251976,155939474130478567,2317422731662008618,16145420958676869134,1946684250417798801,16258028301609656336,9368115186075998465,13020509820219958706,2157306861541700129,135635045747646461,5449438334661287755,5430033872355375617,12996039098938121051,2203580603936889652,2315330359658236747,8224894855310105376,16837122373462452002,4127964223418075552,1949655914492934473,926905]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_22 : List (List Nat) := [[w227,w96,w4,w6,w5,w18,w43],[w227,w96,w4,w6,w5,w18],[w227,w96,w6,w5,w18,w43],[w227,w4,w6,w5,w53,w18,w43],[w227,w4,w6,w53,w18,w43],[w227,w15,w4,w6,w18,w43],[w227,w4,w6,w5,w18,w50,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_22 : LevelN true s17_T 7 s17_d_7_22 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 374 [6566283501890559858,8102669679086740914,1019140950417955696,2644258556498092064,10914921720389343006,16333181406892991097,11274119032761709213,12719766492185240759,2159361146926873347,10921953204548833979,2187375544227474151,4902749701457577447,2535561930277585712,18238998284221792307,9404179613111869536,9868988064870565888,18166970822093550304,2159161423509080907,11027501421959072638,382575116518928391,1011587939265875466,13260934886409167327,266521874185862019,13505744297755958030,16275954206581187039,8864330976770067389,15122821509980111072,16149378234195779086,16550828694293241952,4304887287506296321,12689842274612285450,144707940810366452,4268005119292998161,17910534496482698162,18184210403991531037,522224467035]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_23 : List (List Nat) := [[w227,w4,w6,w5,w18,w36,w43],[w96,w4,w6,w126,w5,w18,w43],[w4,w6,w126,w5,w18,w43],[w96,w4,w6,w5,w326,w18,w43],[w96,w128,w4,w6,w5,w18,w43],[w96,w4,w6,w5,w18,w172,w43],[w4,w6,w5,w18,w172,w43],[w96,w4,w6,w5,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_23 : LevelN true s17_T 7 s17_d_7_23 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 483 [12746131703795333211,6567974170870789189,2892918130650329651,1135008245522740664,13021512569473458655,11560808896223868341,5827500626979436311,4285081763765204860,12894332532878127335,2043358158446786230,8410108305087355755,11641981491203867150,1005348555316926401,17428664545340032965,33521635914998021,1013786284691374455,2855458597168935391,1683069729633235425,17817849103088777143,12867535838280908573,126258148339582842,8624144735708770783,8218634720563371083,4935170558667748187,186942774387533659,17428749649702613471,6590837188871894461,8484766164611702263,16101132893358082830,1966793978314192881,8775117306338192247,5700976655601763039,12848340676932647360,12875682256101571010,5426076190047253692,5437210076194097947,12899117612045350731,5443597729922940082,13021897439971949099,4086114287256030068,5421899320917800075,176120535777929035,7758149707971551136,5688573216280484932,206940677731720308,6854529169056723397,12868459455099037806,6592150208170732330,8971220991060935391,14484384665026190171,13962518604763104945,8197882842737290737,8521986415767]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_24 : List (List Nat) := [[w96,w4,w6,w53,w18,w43],[w15,w96,w4,w6,w5,w18,w43],[w15,w96,w4,w6,w18,w43],[w96,w4,w6,w5,w18,w50,w43],[w96,w4,w6,w5,w18,w43,w106],[w96,w4,w6,w5,w18,w36,w43],[w20,w96,w4,w6,w5,w18,w43],[w96,w4,w6,w5,w18,w43,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_24 : LevelN true s17_T 7 s17_d_7_24 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 494 [17428669912991900128,15000917215379723957,17306768231342977820,17776555310965454187,4286301923352351517,1359870604924448571,16157573497179796400,8937115144429503408,1359806147145568991,16076778843306753026,1359923381854401554,7710280671262797830,5022775279177151604,13094518142786500475,17703658681005170469,1873631135697449261,3941556710363388833,6583003490180941235,16094594034307718024,17707048585433646850,3311372072430335245,16106481637698272209,3312343730920734226,1005903755609865328,12784489952192781301,206901897476153366,16748694460138649268,17658043195898477312,2163909784791736456,16230724541652598891,13310584095368718272,17804718683335363441,16032598323236639277,17852333810099858212,5406509509740822573,17294321411396002992,3312703250183427597,13230293101021067042,10554598299437304692,10912224177198664370,8410917287314698471,16365026275191272889,1984833010024783344,7143517371031996263,14247238072447740038,12980182274657037809,11057944231434106037,6078528341327300423,411554757163582071,818348335082245723,5021763925779417873,12747539357980209588,6615169220821774565,13205455737177197326,12867480639658423924,10714318151129566730,619705]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_25 : List (List Nat) := [[w200,w96,w4,w6,w5,w18,w43],[w96,w4,w6,w5,w18,w43,w45],[w87,w4,w6,w5,w18,w43],[w79,w4,w6,w5,w18,w43],[w15,w4,w53,w18,w43],[w4,w5,w53,w18,w50,w43],[w4,w5,w53,w18,w43,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_25 : LevelN true s17_T 7 s17_d_7_25 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 408 [8111144111144296313,4643344770322221975,8072581280141374515,8535852297120283001,14487642055906106139,770839536623930619,16687936384185440526,3763360176365691793,2512764166595033763,2481732506577735207,1550051283973639713,3311656667612427643,17413080975707862402,12264220601161434183,11686271218461422499,12839190426973884331,1015697489063287481,9622702832590486296,6318934140678486187,6711171954710655355,1058102779405279967,4698062751039414084,6583003219128083214,3665760456715731679,17681666067558407010,2157418704083969527,12106484527774425051,6128069054597322254,6168635550599561542,1953230847287302998,6221176032345154661,12889754107355271435,13513365075942645273,1218805343025037403,1288199978290831771,33743188311151630,25738742640940817,65921416960213339]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_26 : List (List Nat) := [[w20,w4,w6,w53,w18,w43],[w4,w6,w198,w53,w18,w43],[w200,w4,w6,w53,w18,w43],[w58,w4,w6,w5,w18,w43],[w58,w4,w6,w5,w43],[w4,w6,w5,w44,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_26 : LevelN true s17_T 7 s17_d_7_26 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 399 [3334152756413092068,13046435600541168714,1798451253984563584,1029357148164556133,11173631821533093462,1954053927610702603,16431859432165827555,17734669848023346672,16087221011405629637,15031625972280083762,4901525738605752425,3766432358029266499,16459249690289764782,334466699359366640,5274523365955379940,7053492100967712014,698058921998716591,4193659900448575358,5935690494315192366,11793294766259856474,13211689213422148435,17714334459554214160,15861113502578415901,17362189790572110303,3533936703917331798,7724481868818795603,3311785295459049301,3313737707415909859,4013014809190462963,16275987191928315678,12789080492841381367,17809236443252515607,16078446559769334829,2159471751873387153,8391466669345830798,8896598174560438138,11778102947139254743,17805952245538191587,17358858895306990637,2002203693]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_27 : List (List Nat) := [[w4,w6,w5,w44,w18],[w76,w4,w6,w5,w18,w43],[w76,w4,w6,w5,w18],[w4,w6,w5,w53,w18,w43,w45],[w173,w4,w6,w5,w53,w18,w43],[w87,w4,w6,w53,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_27 : LevelN true s17_T 7 s17_d_7_27 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 381 [17600875973958111611,13339084998147789869,15543684689857162805,4193659523874624889,3312724456495773486,4875508652324219268,10716627113250892339,5427368743961565966,206935307145155915,4481132827707977276,5417431868476960249,651232138499468793,1226549997750579939,16383129932117909040,12695367950393186546,2512821134701213013,2164897571435514877,11574533208277386678,4828773877148438752,3310397630702617408,8759663190661733299,3474967162991599365,6905194672076164614,4930221190135134862,3699521571618247477,4543399750536573751,6166041380840114672,2534952701076054751,482418424800826726,13561146680559121744,16358769794865526609,4214037196667783088,6032822586876187451,17594987258597555077,4483247250932111483,4049783055718790459,17400593633678384917,3311727035289376045,892204325]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_28 : List (List Nat) := [[w79,w4,w6,w53,w18,w43],[w4,w53,w18,w50,w43],[w4,w53,w18,w43,w106],[w4,w6,w86,w53,w43],[w58,w4,w6,w53,w18,w43],[w58,w4,w6,w53,w43],[w4,w6,w44,w53,w18,w43],[w4,w6,w44,w53,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_28 : LevelN true s17_T 7 s17_d_7_28 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 456 [1437005819738042595,17677538085557992257,16101826578708649261,18231380004643885105,13055355487047947565,2589818077658763999,2014567207907579633,1359870677451257147,17851515616054026032,15129770736313939409,445282371566411313,18214198661335765727,1231222060114889800,17569069001922885135,16092993492059401757,7124505588117754466,7124507890911948275,16073554627807734358,1526141407347128162,16123482583006895889,1359805870690254481,6120403313370738162,3310645101893214943,3314476561194999766,5993711736343953415,3310352137962853376,17343619618999873654,2219237460864508685,16095053580353871413,13888187235350477793,7124431499244204892,14723336120365347004,3593606780350774469,3835470674662137424,816564427396347166,1031855428024213263,6637731216632009407,3752307515912016351,13053171100553658127,13646715083741400919,1033826581190144240,3311679403344556767,1581035827967685991,6445459468788986591,3742806916676088543,17857299652952580987,8880833710822252061,280101753190755825,8277399971017200029,17776760455239773691,2157560531708530733,10168547949541766410,1875207045644164592,12239100653395717617,11313995399074272065,517350332331752197,16092821830655137712,6013114103284760434,17317804121066094133,15542910635075446829,3311415522379821337,5900692075590115160,16075516518698463711,16074818023803304066,5987586227796685922,17510444998165215]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_29 : List (List Nat) := [[w76,w4,w6,w53,w18,w43],[w76,w4,w6,w53,w18],[w4,w6,w53,w18,w43,w45],[w173,w4,w6,w53,w18,w43],[w4,w22,w6,w5,w18,w43],[w97,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_29 : LevelN true s17_T 7 s17_d_7_29 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 395 [11530253950207783136,16072787434240482826,9723799422093888642,5954285592999435824,248029975654702576,1670261380691652611,9430262617262846176,17354671685240892977,43049145173338157,16069714481017557727,3501250852403085714,17533535754559288606,3862101002118300568,6135360577149722686,5959724516469854943,185455923399155916,16072795656627946928,16092993487616214882,3310955139244774514,59637855107952697,17776995118754786078,17418634319726613277,16099148265801079085,16170506496119100274,3310220427960258128,13054575569119696181,12692038687179321350,5768279548358364352,9430374159480739276,364229607037988867,5166442939984359652,13094363837990041700,8876930936958279557,1975466681866822730,8905788527517109883,7471859791221258169,3311935069154161019,5353129741020882041,9884822983693446722,10439936689482339039,16438389389238890722,11614209368074875425,12781748946258393924,17751894386535398247,43309]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_30 : List (List Nat) := [[w4,w6,w5,w18,w233,w43],[w4,w6,w5,w18,w43,w285],[w4,w6,w282,w5,w18,w43],[w15,w4,w6,w18,w36,w43],[w15,w4,w6,w18,w43,w283],[w284,w15,w4,w6,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_30 : LevelN true s17_T 7 s17_d_7_30 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 330 [8890719612355416331,4949787998795884070,16579546710144840827,16433829701994559137,5051713053090161764,4746924396389787214,10524510108002858526,16434529991272403679,4154915529287081473,16808736613128771812,1156937716094374323,17734690939558373121,4010235166003348253,16651907893907716932,6589249671368493632,4748797624495223015,16443840367433564990,7125648017552642225,4193386445432796600,16577258794178198030,7945262625901655601,472088371433321543,3882324077979075358,16081850911524785722,1023918980426780050,3868842360055243611,1156942686048896526,6557341563496560129,100057200222224]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_31 : List (List Nat) := [[w173,w15,w4,w6,w5,w18,w43],[w15,w4,w22,w6,w18,w43],[w15,w97,w4,w6,w18,w43],[w15,w4,w6,w18,w233,w43],[w15,w4,w6,w18,w43,w285],[w15,w4,w6,w282,w18,w43],[w15,w4,w6,w18,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_31 : LevelN true s17_T 7 s17_d_7_31 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 394 [17889537313971942471,14646948512194619693,16072889691605789491,7039132172868872082,478498936636142006,6557309640079439373,12990549870227228166,2159590035013996103,1359952628020578308,16696649745324681150,13236214577931970176,7329071494639104359,16463768563913560799,16260168273099618226,733514682742766384,16426452376274182879,12872096404481248891,7530372480229907991,8869541695895329672,4192277700489713590,4928033119580697572,7472850616919465542,7350488075161069179,797337702095265377,4487755690666233409,7124769411182046704,16081800313157337567,454311620589257890,4630962030388633390,6561316951619944526,6586580384849025915,6922087190828702464,8897806074351976704,6585870532063847526,292175621472519600,4567411705266692219,7928203273466031630,550247355883850250,8053931526]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_32 : List (List Nat) := [[w173,w15,w4,w6,w18,w43],[w144,w4,w6,w5,w18,w43],[w376,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w324,w43],[w4,w6,w5,w18,w43,w204],[w38,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_32 : LevelN true s17_T 7 s17_d_7_32 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 349 [17900478639812365126,6882659076025802741,6980755441750614159,17353392869721956126,938349623872660269,481892539606720525,16286720523006664715,3617026714739258017,2428049511703228994,828135331014256910,16190830847453083106,13405830571571747261,3509442794432278960,11581581602517463819,8122536119113554699,4268862257437031947,12797823857220860843,1268608478903929625,2853643853429083035,795730754739761639,1980018887583903920,2164839923158464423,13220793787745777479,281206110266554993,5459521585053557022,3312715186592893707,16815886179878625450,10634175819109415170,3312717386291778452,12185493443373492666,11140376853237807433,836281513728338203,16081950614308904715,6775774350823784994,823764802207417065]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_33 : List (List Nat) := [[w377,w4,w6,w5,w18,w43],[w250,w4,w6,w5,w18,w43,w106],[w250,w4,w6,w5,w18,w43],[w333,w4,w6,w5,w18,w43,w106],[w333,w4,w6,w5,w18,w43],[w289,w4,w5,w18,w43,w106],[w246,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_33 : LevelN true s17_T 7 s17_d_7_33 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 406 [8176039828415969063,1225233117849285492,137091007619210768,801201685119701009,2169170044199045905,12948901860848909067,1225116072528213168,676348154864018153,13372508464677447950,2605910869990582676,18348473169438057251,3030396646344292909,16327486069808441130,583227571517501696,11074803493320065281,16259976633159076633,10644163645358256305,16073415874279706626,12797287307850681186,11560988321552578964,11248667274197013659,1966794433897738975,12690598545617229739,4272574278116515353,74240157922537961,1844700802093979905,5666908235090336075,2166769212711023073,12748035307222241767,11539549707492543268,5310609364831203553,121802362971271401,13021226734221635601,3687868450404406448,75154716648174303,11212583943936737547,21144230057057035]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_34 : List (List Nat) := [[w4,w378,w6,w5,w18,w43],[w379,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w291,w43],[w380,w4,w6,w5,w18,w43],[w381,w4,w6,w5,w18,w43],[w322,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_34 : LevelN true s17_T 7 s17_d_7_34 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 357 [12338626104032887015,16181609894111587131,1009281581240565920,12042784450975740639,31977207115053024,3030394964533510263,3111409115967202084,155952707061002466,11176165162935680482,1268640735456329841,17345816626599758747,4264328446179571213,504579701468065799,288434583351528304,1040335804602450947,1342651283088087818,12845140462465687778,8134223177776899105,7125624961120481762,16365630121940450094,12905966581114301024,7449435671587677233,16590759311026121065,1707680294954904451,1037998500144361851,11753043844594540082,8545182779322025638,13969917974896382219,4768748926043758073,3535520849514620387,31874614]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_35 : List (List Nat) := [[w4,w6,w5,w18,w382,w43],[w383,w4,w6,w5,w18,w43],[w4,w34,w6,w5,w18,w43],[w384,w4,w6,w5,w18,w43],[w4,w6,w293,w5,w18,w43],[w4,w6,w5,w18,w43,w294]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_35 : LevelN true s17_T 7 s17_d_7_35 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 365 [17809236657237070203,8279355765423557421,3760003741369659770,8390689058517631771,10561190777440388891,1049508665277919967,5267967130319139898,16581745716405320009,3596415870653636241,5231946370010769790,6510053710014338622,1973054804545130766,5141238681188054325,11183297651336602708,11677347185621769051,12833902422860554770,2958339054206399009,6783843961017345806,6600934985263105348,12745609937013826715,2181627741731705424,17705260191098986326,1289545601111056941,6060509582840630117,3842514232948335786,4985000286622276195,16093083586740508190,17951604450851707729,3355709549180123949,12746343143148490394,10500486796820780097,3651]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_36 : List (List Nat) := [[w4,w6,w5,w18,w385,w43],[w4,w6,w5,w99,w18,w43],[w299,w4,w6,w5,w18,w43],[w4,w6,w5,w100,w18,w43],[w4,w5,w100,w18,w43],[w4,w6,w5,w18,w300,w43],[w4,w6,w198,w18,w43,w283]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_36 : LevelN true s17_T 7 s17_d_7_36 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 393 [2838769828162550200,6200969896343532983,1958577550172596069,1978049693720096996,11212697414252459831,8604281440081178184,1028002549455084379,7411154883434355624,2159506180122458551,8240344541143926807,1018141311522724723,1020261987012206154,4486115403425264155,4878602766162976546,16462268210225985038,16473325080025652085,16098595014162911761,16087155042057358945,8532579742080976178,11593522858479849585,1972827342160127137,230090085342507233,1261540540449005834,6590612755226276575,3312085621881980763,16102298508079457483,13291911919529825858,6949581329696733625,6590563275365114398,3341922038132787035,7946420790783271274,16674145848379106331,2180270221911242288,17583251288885724342,3328695715670313773,2197390339927653952,934371]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_37 : List (List Nat) := [[w386,w4,w6,w5,w18,w43],[w337,w4,w6,w5,w18,w43],[w302,w4,w6,w5,w18,w43],[w303,w4,w6,w5,w18,w43],[w4,w199,w6,w5,w18,w43],[w305,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_37 : LevelN true s17_T 7 s17_d_7_37 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 366 [3329349856894001379,2427689767588207396,4477672173181608974,689138774833303081,2169047146758231523,3312891985163142048,10928858983131228940,9994963324183413908,906031864701118853,340467478617982209,4484072430549143042,10707872919735769866,2158664791660431876,424193305436348215,135955587764127038,168728713881604249,3581174359789735514,76591312468555022,10715582244517667299,22532922597586105,1028261721635068166,2159585852238043904,12797999245932529799,9829378983293394969,3311350256466297270,16431823460029752451,1018141311519922533,16076775287776501322,3616639106825462466,10889125710014898802,12686151641811030754,340468578398045705]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_38 : List (List Nat) := [[w4,w6,w306,w5,w18,w43],[w4,w6,w5,w18,w332,w43],[w200,w284,w4,w6,w18,w43],[w4,w387,w6,w5,w18,w43],[w388,w4,w6,w5,w18,w43],[w4,w6,w308,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_38 : LevelN true s17_T 7 s17_d_7_38 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 336 [2179744422999101920,280359592639536630,4652234439060882148,72532644437073934,5333159794238823182,2179913309679583342,13373551408632439526,434035395809637444,1976588312444010858,1974299117555396836,5670840296346630457,1028196225082343486,16653750565461516768,12345461121266421301,2169181923096360792,1034450587778038395,2718304211054084831,8869654410288096071,1342651269733899831,16078328145039827170,4675460175783404738,6175248138819744226,6176509006343264177,16391715120386937095,33066841499885393,3994701068587077175,6318797784801689146,8288280586022307611,1792]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_39 : List (List Nat) := [[w4,w6,w5,w18,w309,w43],[w217,w4,w6,w5,w18,w43,w45],[w217,w4,w6,w5,w18,w43],[w182,w4,w6,w5,w18,w43,w45],[w182,w4,w6,w5,w18,w43],[w209,w4,w6,w5,w18,w43],[w173,w4,w6,w5,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_39 : LevelN true s17_T 7 s17_d_7_39 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 403 [16653736797863088507,13094028060537279845,11918689438159528821,1967571089019479317,4676818301671813347,6152445514892403125,8755524665347010998,14042067171259652939,5411107889177644438,1010709430114904395,5408423710742130841,2605910869990580457,2850703943819076387,16317134231432207134,12698884372611083208,13284222040929448069,11046091059994647429,17632069405843481056,16100845542824180781,9358281186372392642,281875396403967155,1050664421769124110,1923472644959889739,6573764089467919264,1966800579443406004,197065407727376299,13092385965685948331,13555259511039908532,2967303994135458281,10397409457896027568,6600407108100643593,16798445164892494155,508354820286120960,80512845856086538,804816251878683105,11736123208335057119,12758891389683503111,10265031144915376384,10513405231814557211,16797988906190757918,57777]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_40 : List (List Nat) := [[w4,w184,w6,w5,w18,w43],[w389,w4,w6,w5,w18,w43],[w4,w6,w335,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_40 : LevelN true s17_T 7 s17_d_7_40 := levelStep_fast (nl := 610) (nx := s17_x_6) (decHints s17_P 205 [13600778124752048359,5425561285539083002,5450676385053559671,5412002135653692596,2646228837300495545,15317551385038279095,8206887430656699903,8596047266307328843,3030396064045145675,1019135245332718372,13250182801310986779,2178350803663150628,5437965097885742007,16073925490780473163,507582168690465474,16214527520128638576,8574984580900129536,13020347015667724609,1228105534356436896,481161119499]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := (((((s17_d_7_0 ++ s17_d_7_1) ++ (s17_d_7_2 ++ (s17_d_7_3 ++ s17_d_7_4))) ++ ((s17_d_7_5 ++ s17_d_7_6) ++ (s17_d_7_7 ++ (s17_d_7_8 ++ s17_d_7_9)))) ++ (((s17_d_7_10 ++ s17_d_7_11) ++ (s17_d_7_12 ++ (s17_d_7_13 ++ s17_d_7_14))) ++ ((s17_d_7_15 ++ s17_d_7_16) ++ (s17_d_7_17 ++ (s17_d_7_18 ++ s17_d_7_19))))) ++ ((((s17_d_7_20 ++ s17_d_7_21) ++ (s17_d_7_22 ++ (s17_d_7_23 ++ s17_d_7_24))) ++ ((s17_d_7_25 ++ s17_d_7_26) ++ (s17_d_7_27 ++ (s17_d_7_28 ++ s17_d_7_29)))) ++ (((s17_d_7_30 ++ s17_d_7_31) ++ (s17_d_7_32 ++ (s17_d_7_33 ++ s17_d_7_34))) ++ ((s17_d_7_35 ++ (s17_d_7_36 ++ s17_d_7_37)) ++ (s17_d_7_38 ++ (s17_d_7_39 ++ s17_d_7_40))))))
set_option maxRecDepth 16384 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_0 s17_l_7_1) (LevelN_append s17_l_7_2 (LevelN_append s17_l_7_3 s17_l_7_4))) (LevelN_append (LevelN_append s17_l_7_5 s17_l_7_6) (LevelN_append s17_l_7_7 (LevelN_append s17_l_7_8 s17_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_10 s17_l_7_11) (LevelN_append s17_l_7_12 (LevelN_append s17_l_7_13 s17_l_7_14))) (LevelN_append (LevelN_append s17_l_7_15 s17_l_7_16) (LevelN_append s17_l_7_17 (LevelN_append s17_l_7_18 s17_l_7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s17_l_7_20 s17_l_7_21) (LevelN_append s17_l_7_22 (LevelN_append s17_l_7_23 s17_l_7_24))) (LevelN_append (LevelN_append s17_l_7_25 s17_l_7_26) (LevelN_append s17_l_7_27 (LevelN_append s17_l_7_28 s17_l_7_29)))) (LevelN_append (LevelN_append (LevelN_append s17_l_7_30 s17_l_7_31) (LevelN_append s17_l_7_32 (LevelN_append s17_l_7_33 s17_l_7_34))) (LevelN_append (LevelN_append s17_l_7_35 (LevelN_append s17_l_7_36 s17_l_7_37)) (LevelN_append s17_l_7_38 (LevelN_append s17_l_7_39 s17_l_7_40))))))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 283 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := [[w4,w6,w9,w5,w18,w43],[w3,w4,w6,w5,w18,w43],[w1,w4,w6,w5,w18,w43],[w4,w6,w5,w187,w18,w43],[w2,w4,w6,w5,w18,w43],[w10,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelN true s17_T 8 s17_d_8_0 := levelStep_fast (nl := 283) (nx := s17_x_7) (decHints s17_P 387 [4295046027828318698,17561997724108459997,4737409515116247840,4251944622474998065,12762946460125436175,11176159230144148467,12599029985643010481,1955709179568753950,2431398101476768271,10589685818106966815,11178251941871266351,17501265293908845810,11839853404411720288,1088096064695802782,5351196412292872446,17589686073041715423,1028315012574274673,3334949899687635759,17603778357414249202,13381239284974019816,1709432055275604405,3410038776777361329,2274194140201247998,4183345092163068746,16363742914384322335,17357747295801787200,11461162495598769138,11749402623405413168,17523983216290278387,17357747192100843451,3767175403763983106,8008032468089257795,17586051280405983829,4846290015786571059,3765747440071951171,5377830767121351844,1027296684288514846,2277585030472418367,13287994903515573837,13118499314925303221,16472860786838393337,2767608677]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := [[w4,w6,w5,w18,w35,w43],[w84,w4,w6,w5,w18,w43],[w226,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w43,w82],[w227,w4,w6,w5,w18,w43],[w96,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelN true s17_T 8 s17_d_8_1 := levelStep_fast (nl := 283) (nx := s17_x_7) (decHints s17_P 450 [17348797209693379852,1090981201650266050,18108743321855844791,16497018640399159236,13433986018293792524,18017778376544141537,13785250908433129419,4296239152247861729,8000073263594032287,12805491976137608699,936397836786596849,15050797896780149295,2404706293246580468,1965876454564805391,2580538338693985855,2250434012961961167,6265198640726019886,7850352611263832504,8035469844586968562,13794309424005898686,2441426740931690977,2244990794295933983,17416062089524585395,14005958238419463962,2485761556224874491,13559018137019724347,3421644054220043183,6849403541844688771,13254339426009141051,8612482808592988275,6558946541459721167,7853239035301920655,17762077631675871051,17331525370259201909,540160785461456819,17341411603996315723,13372793361123990394,13372510398221731253,6866612415557121204,2607515956140867482,3869764185598799626,14927602400450861874,2572227148023706804,2244115142006220832,17337443148837060508,972503944507719607,13021519159921053771,6878673083779365269,2447679990668944120,8416369481948101244,1967464971981672219,14596026718967771895,17642076895528866551,6878671391027322729,18410570806752946168,14902266138549255386,18351972183483315415,17829788170631728597,478716]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := [[w4,w6,w5,w53,w18,w43],[w4,w6,w53,w18,w43],[w15,w4,w6,w5,w18,w43],[w15,w4,w6,w18,w43],[w4,w6,w5,w18,w50,w43],[w4,w6,w5,w18,w43,w106],[w289,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelN true s17_T 8 s17_d_8_2 := levelStep_fast (nl := 283) (nx := s17_x_7) (decHints s17_P 393 [17590565979708715498,3611309533564891993,9201967291550339829,12270798870944610299,4378693609913753791,10323149468399984451,11681758966183566900,18168047782382477791,4549163260878906155,2207100127581167443,3683367467169588303,7706978155528867788,2160217709208075391,18212814535791929923,4049263225499509533,12906739989021798879,18216270905057489375,17358266173713867549,2158380091334853661,4774342332314084372,17593013856926678798,17705260268838601779,17358155692632041992,6061265539377980491,4746624366309929188,10351877645733584711,2158600761282262178,11521318262358799540,17969185551936382711,15284652258489372530,13380504219826257471,4746524687493165489,368715430716514079,17359948287162448591,1993436015799426827,810983561835426282,801107533373315507,2157420286215016927,13380504219827302709,11060574554511354356,2276096681329949791,12128720965592293265,2160578088959971086,12797851049836653205,11045976701619214745,12806307826068310859,16069722465221549556,16117347184707337041,123638120553359697,13036261787173736927,17798031620850692377,5899626069169234143,535936162592394921,112]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_3 : List (List Nat) := [[w4,w6,w5,w18,w36,w43],[w20,w4,w6,w5,w18,w43],[w4,w6,w198,w5,w18,w43],[w4,w6,w5,w18,w43,w283],[w200,w4,w6,w5,w18,w43],[w284,w4,w6,w5,w18,w43],[w4,w6,w5,w18,w43,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_3 : LevelN true s17_T 8 s17_d_8_3 := levelStep_fast (nl := 283) (nx := s17_x_7) (decHints s17_P 439 [17518469575975047547,17690127370312475933,5473015067605380999,440776210891611675,4819331117659697531,2158101748855714627,17358055102596834070,17628291935844447773,4734442212285503005,9755323520264560398,13770630102604815259,17603831364442972605,1088728656604357861,1016477479129692607,16473494104192430564,4567745517794500080,7052437211821340296,13771526393498296138,13382964617332264513,5503925692873865685,5575983272170887950,6067263564880918302,4589055161257029727,16379417980951224799,3501835687198580544,4846788481801391674,5447476360347262452,16435638295080087987,11832959466396392947,4733816063018868212,11169846383803199967,17985240246926590107,698073629866590749,16104380343290269446,8583281323854620273,10889127357723832547,4211392531099001059,3695116734590884622,6582983970382733140,6318926593095951175,17600969232190241559,13326238190310745885,17415901037234091440,10375442089143835643,16090510201677356534,16069720815894920561,135597554415635761,16071819100566454425,5023125011987283825,1980444611861760313,3786915611]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_4 : List (List Nat) := [[w173,w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_4 : LevelN true s17_T 8 s17_d_8_4 := levelStep_fast (nl := 283) (nx := s17_x_7) (decHints s17_P 65 [13650253798194226679,8323179102377352692,4950427182572025535,14483243051523751707,1991983700840619789,17379917685885024030,1971441124191888157,13021909950836029214,248179300637556]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := ((s17_d_8_0 ++ s17_d_8_1) ++ (s17_d_8_2 ++ (s17_d_8_3 ++ s17_d_8_4)))
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := (LevelN_append (LevelN_append s17_l_8_0 s17_l_8_1) (LevelN_append s17_l_8_2 (LevelN_append s17_l_8_3 s17_l_8_4)))
def s17_x_8 := toC16 s17_d_8
theorem s17_n_8 : 27 = s17_d_8.length := rfl
def s17_d_9 : List (List Nat) := [[w4,w6,w5,w18,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelN true s17_T 9 s17_d_9 := levelStep_fast (nl := 27) (nx := s17_x_8) (decHints s17_P 42 [17442408320180541658,17883542954629340032,18081113551321120529,3601221273551720352,3394414449570562554,13551079717998666489,24817]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 10 := lowSearch s17_B s17_l_9 (by decide +kernel)

def stop_T : Nat := 1230040056700141548
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,10,[1,2,5,0,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,10,[1,2,5,0,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,5,6,8,18,19,20,25,26,27,28,33,38,48,52,56],[0,1,4,16,17,21,22,23,29,30,31,34,36,40,42,57])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,32,64,256,262144,524288,1048576,33554432,67108864,134217728,268435456,8589934592,274877906944,281474976710656,4503599627370496,72057594037927936]
def stop_QM : List Nat := [1,2,16,65536,131072,2097152,4194304,8388608,536870912,1073741824,2147483648,17179869184,68719476736,1099511627776,4398046511104,144115188075855872]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w4,w6,w5,w18,w43,w390]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [217056]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1230040056700141548
def wit : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 34) (p2 := 35) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133846__k13

theorem PEqualNP.Outside.V_meta_133846__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230040056700141548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230040056700141548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133846__k13.upper, PEqualNP.Outside.V_meta_133846__k13.lower⟩
