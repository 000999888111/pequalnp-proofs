import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129686__k13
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
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 100000 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_s_0 : SliceProp true s1_R s1_T (170,3,[1,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(170,3,[1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 100000 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)
def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 100000 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_3 : List (List Nat) := []
def s2_d_3 : List (List Nat) := decS s2_W 1 [8451]
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)
def s3_T : Nat := 10995706271387654296
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_s_0 : SliceProp true s3_R s3_T (240,3,[0,1],true) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(240,3,[0,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 100000 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,128]
def s3_QM : List Nat := [1,2,4,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_3 : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := decS s3_W 1 [8451]
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_3 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 100000 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_2 : List (List Nat) := []
def s4_d_2 : List (List Nat) := decS s4_W 1 [8451]
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)
def s5_T : Nat := 11024417157105490174
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_s_0 : SliceProp true s5_R s5_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
theorem s5_s_1 : SliceProp true s5_R s5_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
theorem s5_s_2 : SliceProp true s5_R s5_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s5_B s3_B s3_L (by decide +kernel)
theorem s5_s_3 : SliceProp true s5_R s5_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_s_4 : SliceProp true s5_R s5_T (21845,3,[2,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(61680,4,[3,0,1],true),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false),(13107,3,[2,0,3],false),(21845,3,[2,1,3],false)]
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
def s5_C : List (Nat × List (Nat × Nat × Nat)) := decC 5 [4503600164503600]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,11,12,15],[0,8,9,10,13,14])
set_option maxRecDepth 100000 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,2048,4096,32768]
def s5_QM : List Nat := [1,256,512,1024,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 5 5 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xee00ee00ee00ee00,0xeeeeeeeeeeeeeeee]]
def s5_P_3 : List (List Nat) := []
def s5_d_3 : List (List Nat) := decS s5_W 1 [147716]
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_3 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := by decide +kernel
def s5_P_4 : List (List Nat) := [[0,3,4,5,2]]
def s5_d_4 : List (List Nat) := decS s5_W 1 [3297541]
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decH s5_P_4 5 [274960]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 1 = s5_d_4.length := by decide +kernel
def s5_P_5 : List (List Nat) := [[3,4,2,1,5,0]]
def s5_d_5 : List (List Nat) := decS s5_W 1 [205060]
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 1) (nx := s5_x_4) (decH s5_P_5 9 [8860534083]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)
def s6_T : Nat := 612498895313832064
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_s_0 : SliceProp true s6_R s6_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(52428,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,2048]
def s6_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 16383 2 14 16384 16385 268435455 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P_4 : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := decS s6_W 1 [205060]
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_4 1 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)
def s7_T : Nat := 9865848474609289450
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_s_0 : SliceProp true s7_R s7_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,2048,32768]
def s7_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P_4 : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := decS s7_W 1 [205060]
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_4 1 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)
def s8_T : Nat := 11022728281475029240
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_s_0 : SliceProp true s8_R s8_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(61680,4,[3,0,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,11,12,15],[0,1,2,8,9,10,13,14])
set_option maxRecDepth 100000 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,64,128,2048,4096,32768]
def s8_QM : List Nat := [1,2,4,256,512,1024,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P_4 : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := decS s8_W 1 [205060]
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)
def s9_T : Nat := 3093457196460944110
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 100000 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s9_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P_3 : List (List Nat) := []
def s9_d_3 : List (List Nat) := decS s9_W 1 [205060]
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)
def s10_T : Nat := 11022840440251023098
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_s_0 : SliceProp true s10_R s10_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s10_B s5_B s5_L (by decide +kernel)
theorem s10_s_1 : SliceProp true s10_R s10_T (4042322160,5,[3,4,0,1],true) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
theorem s10_s_2 : SliceProp true s10_R s10_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
theorem s10_s_3 : SliceProp true s10_R s10_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s10_B s8_B s8_L (by decide +kernel)
theorem s10_s_4 : SliceProp true s10_R s10_T (858993459,4,[2,0,3,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
theorem s10_s_5 : SliceProp true s10_R s10_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(4278255360,6,[0,1,2,4],false),(4042322160,5,[3,4,0,1],true),(252645135,5,[0,1,3,4],false),(4294901760,5,[0,1,2,3],false),(858993459,4,[2,0,3,4],false),(1145324612,3,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := decC 17 [72075186492407840,0x5004010210010110,0x1002101103001000,0x310100212110303,0x1211031310031011,771]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,19,20,21,22,23,27,28,31],[0,2,8,16,17,18,24,25,26,29,30])
set_option maxRecDepth 100000 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728,268435456,2147483648]
def s10_QM : List Nat := [1,4,256,65536,131072,262144,16777216,33554432,67108864,536870912,1073741824]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 17 17 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xee00ee00ee00ee00,0xcccc0000cccc0000,0x7777000077770000,0xeeeeeeeeeeeeeeee,0xeeee0000eeee0000,0xfef0fef0fef0fef0,0x10f010f010f010f0,0x7700770077007700,0xdddd0000dddd0000,0xeeeeaaaaeeeeaaaa,0x8888888888888888],[0x2222222222222222,0x4444444444444444,0xaaaa0000aaaa0000,0x5555000055550000,0x3333000033330000]]
def s10_P_4 : List (List Nat) := []
def s10_d_4 : List (List Nat) := decS s10_W 3 [0x2952195305215605,9520]
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_4 0 []) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[7,17,6,16,18,19]]
def s10_d_5 : List (List Nat) := decS s10_W 9 [0x7524130762130395,0x1530524186064130,0x4109305241093062,0x2415930624149306]
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decH s10_P_5 9 [22565556256]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 9 = s10_d_5.length := by decide +kernel
def s10_P_6 : List (List Nat) := [[7,16,6,2,0,14,3,20,5]]
def s10_d_6 : List (List Nat) := decS s10_W 8 [0x6241830624130696,0x6241308962413079,0x624130a962413099,0x24130b96241360]
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 9) (nx := s10_x_5) (decH s10_P_6 91 [0xf010110f6064030,0x400f034702310f21,0x301710f610f0510f,0xf2032080810f1084,0x800f43020120100,0x42021800f01900f1,0xf010b00f0a00f43,0xf0c00f43207291,0xf00f0254301c00fd,20741]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
theorem s10_n_6 : 8 = s10_d_6.length := by decide +kernel
def s10_P_7 : List (List Nat) := [[0,1,2,16,17,18,19,20,21]]
def s10_d_7 : List (List Nat) := decS s10_W 1 [2364165]
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 8) (nx := s10_x_6) (decH s10_P_7 23 [0x20610f3810207654,0x12301810f3710f10]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)
def s11_T : Nat := 10009965861741955818
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_s_0 : SliceProp true s11_R s11_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(61680,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := decC 1 [0]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
set_option maxRecDepth 100000 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,2048,32768]
def s11_QM : List Nat := [1,4,16,256,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcc00cc00cc00cc,0x3300330033003300,0x7070707070707070,0xff88ff88ff88ff88,0x7700770077007700,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee00,0xee00ee00ee00ee,0xcceecceecceeccee,0xcc44cc44cc44cc44,0xf050f050f050f050,0xddccddccddccddcc],[0x88cc88cc88cc88cc,0xa0f0a0f0a0f0a0f0,0x30f030f030f030f0,0xf0c0f0c0f0c0f0c0,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x4444444444444444,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0x5500550055005500,0xcc00cc00cc00cc00,0xffccffccffccffcc]]
def s11_P_3 : List (List Nat) := []
def s11_d_3 : List (List Nat) := decS s11_W 15 [0x4310847310421064,0x1029431910420910,0x1042349042339043,0x4230794236904259,0xa910421099421089,3167298]
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 15 = s11_d_3.length := by decide +kernel
def s11_P_4 : List (List Nat) := [[15,0,1,2,3,4,5,6,7]]
def s11_d_4 : List (List Nat) := decS s11_W 12 [0x9523c91052310b95,0xf952310e952310d,0x3101a50a23105231,0x52313a0523102a52,0x10552310454a2310,35]
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 15) (nx := s11_x_3) (decH s11_P_4 17 [0x900f800f87654321,0xd00fc00fb00fa00f,57359]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 12 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[1,2,3,4,0,5,6,7,8]]
def s11_d_5 : List (List Nat) := decS s11_W 1 [143620]
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 12) (nx := s11_x_4) (decH s11_P_5 13 [0xf900f876543210,51556057338]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)
def s12_T : Nat := 12442509728149187756
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 100000 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,128]
def s12_QM : List Nat := [1,2,16,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s12_P_2 : List (List Nat) := []
def s12_d_2 : List (List Nat) := decS s12_W 1 [8451]
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_2 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)
def s13_T : Nat := 9839987686240069802
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,2,18)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_s_0 : SliceProp true s13_R s13_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
theorem s13_s_1 : SliceProp true s13_R s13_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) s13_B s2_B s2_L (by decide +kernel)
theorem s13_s_2 : SliceProp true s13_R s13_T (572662306,3,[4,3,2],true) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(16711935,6,[0,1,4,2],false),(252641280,4,[0,1,3],false),(572662306,3,[4,3,2],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := decC 19 [72075190553542656,4557475730751760,0x2101002031002001,0x2100200431100200,0x3310120021310042,0x1000104201012004,0x312100301100302,200976]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,7,11,13,15,17,18,19,23,27,31],[0,2,4,6,8,9,10,12,14,16,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 100000 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,128,2048,8192,32768,131072,262144,524288,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,4,16,64,256,512,1024,4096,16384,65536,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 19 19 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xfff0fff0fff0fff0,0xfcfcfcfcfcfcfcfc,0x8888888888888888,0x2222222222222222,0xa0a0a0a0a0a0a0a,0x7777000077770000,0xf8f8f8f8f8f8f8f8,0xfcfc0000fcfc0000,0x3333000033330000,0xe0e0e0e0e0e0e0e,0xeeee0000eeee0000],[0xf5f50000f5f50000,0x3330333033303330,0x7770777077707770,0x333f0000333f0000,0xfff8fff8fff8fff8,0xe000e000e000e,0x202020202020202,0xf4f4f4f4f4f4f4f4,0xcececececececece,0xaaa0aaa0aaa0aaa0,0x5550555055505550,0xa8a8a8a8a8a8a8a8,0xccc0ccc0ccc0ccc0,0xc000c000c000c,0xeeeeeeeeeeeeeeee,0x4444444444444444],[0xf080f080f080f08,0xf0fef0fef0fef0fe,0xeee0eee0eee0eee0,0xfdfd0000fdfd0000,0xf4f40000f4f40000,0xce00ce00ce00ce,0xffa8ffa8ffa8ffa8,0xccceccceccceccce,0xccc4ccc4ccc4ccc4,0xfff50000fff50000,0xdddcdddcdddcdddc,0x888c888c888c888c,0xaaaf0000aaaf0000,0xfffc0000fffc0000,0xff88ff88ff88ff88,0xee00ee00ee00ee],[0x2222000022220000,0xbbbb0000bbbb0000,0xeeeecccceeeecccc,0x8888aaaa8888aaaa,0xfffafffafffafffa,0xa000a000a000a,0xfffcfffcfffcfffc,0xfafafafafafafafa,0xaaaa0000aaaa0000,0x5555000055550000,0xc0c0c0c0c0c0c0c,0xcccc0000cccc0000]]
def s13_P_3 : List (List Nat) := []
def s13_d_3 : List (List Nat) := decS s13_W 3 [0xa94260994560194,86]
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 3 = s13_d_3.length := by decide +kernel
def s13_P_4 : List (List Nat) := [[20,21,19,14]]
def s13_d_4 : List (List Nat) := decS s13_W 41 [0x952b931052529105,0xa52b929105242904,0x195463019523107,0x4393075256075531,0x952310c952310995,0x10521059c9525105,0x9a105536910528a3,0x2510d954aa310523,0x1054393085256085,0x10ca54ba310525e9,0x791009525f910523,0x511a0952510a0955,0x525102a52da31052,0x10525608952563a0,0x3fa05253ea055639,0x2531b050b5310525,0x955313b0525302b5,0x94a54b531055310a,8968]
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (decH s13_P_4 6 [1126402]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 41 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[14,0,4,36,20,26,29,37,19]]
def s13_d_5 : List (List Nat) := decS s13_W 40 [0x5242910524293106,0x952431019625b310,0x7496246307643101,0x1059625310762430,0x3106b52410595243,0x4369105243691062,0x24310d962535a106,0x62463086243107b6,0x625310862430498,0xa624318b0624e931,0x96243f9106253106,0x9547931054793100,0x2a62439b10625100,0x9310625610524310,0x310ab64393105463,0xb53106253100a624,0x3101a625310cb62b,0xb5310625313a0625,0x310896253104a62d,37]
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 41) (nx := s13_x_4) (decH s13_P_5 106 [0xf610f510f24900f8,0x10f2810f710f4900,0xfb10f5810f0a00f9,0xfc10f480b00f510,0xf10fe10f6c00f591,0xf0d00f120f6020f2,0x320f120f6220fe10,0x820f720f73620f73,0xf0a20f920f12720f,0xfb20f013a20fb20,0xf20f1e20f2d20fc2,0x130f030f03f20f75,0xfb10f230f0230f1,0x330fc20ff00f0262,0x30f530f0010f430f,0x1d20f830f01730f6,0x30f110f030f930f0,0x130f10b30f210f0a,45839]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 40 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[4,14,2,33,1,34,18,11,24]]
def s13_d_6 : List (List Nat) := decS s13_W 13 [0x62435a1062431076,0x6243106a6243108,0xb62431009624eb31,0x6243100c624310f,0xc06243101c624631,0x1052431049624312,595]
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 40) (nx := s13_x_5) (decH s13_P_6 161 [0x510f201410f310f0,0xf028710f610f010,0xfb10f0102a10f91,0xd10f300f0000fc1,0xf020f01f10fe10f,0x4320f0154301030,0xf1620f04520f420f,0xf820f0720f10500,0x20f01010f1010150,0xb20fa20f1f00f39,0x20f01c20ff00f101,0x600f1010600f15d,0x320f8101010700f1,0xf20f6101013e20f0,0x10f60130f1030f61,0xf010800f101011,0x10f071230f051018,0xfa10f71071420f9,0xfc20f1820f520f02,0xf630f530f430f330,0xf930f830f730ff20,268499504]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 13 = s13_d_6.length := by decide +kernel
def s13_P_7 : List (List Nat) := [[14,0,19,20,21,22,23,24,25]]
def s13_d_7 : List (List Nat) := decS s13_W 1 [2371845]
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 13) (nx := s13_x_6) (decH s13_P_7 21 [0xfa10f0817605432,0xe10f0d10f1c10fb1,17764593]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)
def s14_T : Nat := 11023291240018516218
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_s_0 : SliceProp true s14_R s14_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s14_B s1_B s1_L (by decide +kernel)
theorem s14_s_1 : SliceProp true s14_R s14_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
theorem s14_s_2 : SliceProp true s14_R s14_T (13107,3,[2,0,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(61680,4,[3,0,1],true),(65280,4,[0,1,2],false),(13107,3,[2,0,3],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [0x203110000010020]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,11,12,15],[0,2,8,9,10,13,14])
set_option maxRecDepth 100000 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,2048,4096,32768]
def s14_QM : List Nat := [1,4,256,512,1024,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xee00ee00ee00ee00,0xd0d0d0d0d0d0d0d0,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x5050505050505050]]
def s14_P_3 : List (List Nat) := []
def s14_d_3 : List (List Nat) := decS s14_W 2 [159186632964]
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_P_4 : List (List Nat) := [[4,1,2,5,3]]
def s14_d_4 : List (List Nat) := decS s14_W 3 [0x1084231075236105,2]
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decH s14_P_4 5 [274960]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[2,1,0,4,5,6]]
def s14_d_5 : List (List Nat) := decS s14_W 1 [143620]
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decH s14_P_5 8 [269812786]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)
def s15_T : Nat := 11023403390204575482
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,9,25)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_s_0 : SliceProp true s15_R s15_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
theorem s15_s_1 : SliceProp true s15_R s15_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s15_B s14_B s14_L (by decide +kernel)
theorem s15_s_2 : SliceProp true s15_R s15_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s15_B s5_B s5_L (by decide +kernel)
theorem s15_s_3 : SliceProp true s15_R s15_T (4042322160,5,[3,4,0,1],true) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
theorem s15_s_4 : SliceProp true s15_R s15_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s15_B s4_B s4_L (by decide +kernel)
theorem s15_s_5 : SliceProp true s15_R s15_T (855651072,3,[2,0,4],false) := mkSlice (w := 8) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(252645135,6,[0,1,3,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,6,[0,1,2,4],false),(4042322160,5,[3,4,0,1],true),(1145324612,3,[2,3,4],false),(855651072,3,[2,0,4],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := decC 16 [76562293713993728,0x1010212010111010,0x2011102011201021,0x1210101120040050,0x2042010120043010,70258706]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,27,28,31],[0,2,8,16,18,24,25,26,29,30])
set_option maxRecDepth 100000 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,268435456,2147483648]
def s15_QM : List Nat := [1,4,256,65536,262144,16777216,33554432,67108864,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 16 16 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xee00ee00ee00ee00,0xee000000ee000000,0xfef0fef0fef0fef0,0x7700770077007700,0x7777000077770000,0xeeee0000eeee0000,0x8888888888888888,0xeeeeeeeeeeeeeeee,0x2222222222222222,0x4444444444444444,0xfafafafafafafafa]]
def s15_P_3 : List (List Nat) := []
def s15_d_3 : List (List Nat) := decS s15_W 1 [483588]
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
def s15_P_4 : List (List Nat) := [[16,15]]
def s15_d_4 : List (List Nat) := decS s15_W 2 [41098629566725]
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decH s15_P_4 3 [16]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 2 = s15_d_4.length := by decide +kernel
def s15_P_5 : List (List Nat) := [[11,10,13,12,16,14,17,15]]
def s15_d_5 : List (List Nat) := decS s15_W 4 [0x1054210095321085,283888341797]
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 2) (nx := s15_x_4) (decH s15_P_5 15 [0x702654203010101]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 4 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[11,1,10,0,8,9,12,5,6]]
def s15_d_6 : List (List Nat) := decS s15_W 5 [0x3423910634210296,0x3421059634210496,54956293]
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 4) (nx := s15_x_5) (decH s15_P_6 53 [0xf05010f2423010,0xf601376020110f4,0xf830106310f7021,0x3020205201308070,68501844]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 5 = s15_d_6.length := by decide +kernel
def s15_P_7 : List (List Nat) := [[0,2,3,16,17,18,19,20]]
def s15_d_7 : List (List Nat) := decS s15_W 1 [3416325]
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 5) (nx := s15_x_6) (decH s15_P_7 13 [283743280457027]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)
def s16_T : Nat := 786453085251308266
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := decC 0 []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 100000 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,2048]
def s16_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_3 : List (List Nat) := []
def s16_d_3 : List (List Nat) := decS s16_W 1 [205060]
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)
def s17_T : Nat := 264287041639608234
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,0,8),(4,10,26)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_s_0 : SliceProp true s17_R s17_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
theorem s17_s_1 : SliceProp true s17_R s17_T (858980352,3,[0,3,2],false) := mkSlice (w := 16) s17_B s4_B s4_L (by decide +kernel)
theorem s17_s_2 : SliceProp true s17_R s17_T (1426085120,3,[4,2,1],true) := mkSlice (w := 8) s17_B s12_B s12_L (by decide +kernel)
theorem s17_s_3 : SliceProp true s17_R s17_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(4042322160,4,[0,1,3,4],false),(858980352,3,[0,3,2],false),(1426085120,3,[4,2,1],true),(202116108,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := decC 4 [3299071754256]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,7,8,9,10,11,13,14,15,17,19,21,23,24,25],[0,2,4,6,12,16,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 100000 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432]
def s17_QM : List Nat := [1,4,16,64,4096,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff000000ff000000,0xcf00cf00cf00cf00,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xffaaaaaaffaaaaaa,0xfc00fc00fc00fc00,0x5555000055550000,0xcc00cc00cc00cc00,0x3300330033003300,0xf000f000f000f000,0xf000f000f000f00],[0xff000000ff00]]
def s17_P_3 : List (List Nat) := []
def s17_d_3 : List (List Nat) := decS s17_W 1 [352788]
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := by decide +kernel
def s17_P_4 : List (List Nat) := [[4,3]]
def s17_d_4 : List (List Nat) := decS s17_W 6 [0x2150572153019215,0x3090425052185306,9458725]
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decH s17_P_4 3 [1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 6 = s17_d_4.length := by decide +kernel
def s17_P_5 : List (List Nat) := [[3,0,2,5,7,1,4,6,8]]
def s17_d_5 : List (List Nat) := decS s17_W 10 [0x8530721530421296,0x4149530439153021,0x3021695305921530,0x7950542153054216,1057]
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 6) (nx := s17_x_4) (decH s17_P_5 36 [0x4101701306101010,0x900f182052520202,34739250]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 10 = s17_d_5.length := by decide +kernel
def s17_P_6 : List (List Nat) := [[2,3,0,1,4,5,6,7,8]]
def s17_d_6 : List (List Nat) := decS s17_W 1 [3162645]
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 10) (nx := s17_x_5) (decH s17_P_6 31 [0x1072651420130210,0x321a00f30900f128,0xd00f2c00fb00f]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)
def stop_T : Nat := 12637029634459351594
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,1,17),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,3,5,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[0,3,1,4,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[0,3,5,2,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[5,1,4,0,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
theorem stop_s_4 : SliceProp true stop_R stop_T (3472328296227680304,6,[0,3,5,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_5 : SliceProp true stop_R stop_T (264913582878960,6,[0,3,5,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
theorem stop_s_6 : SliceProp true stop_R stop_T (14757170082422194176,6,[0,3,5,2],false) := mkSlice (w := 18) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_7 : SliceProp true stop_R stop_T (65535,6,[0,3,2,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
theorem stop_s_8 : SliceProp true stop_R stop_T (225176545447116,6,[0,3,5,2],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
theorem stop_s_9 : SliceProp true stop_R stop_T (71776119077928960,4,[5,1,0,2],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
theorem stop_s_10 : SliceProp true stop_R stop_T (61680,4,[0,3,1],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_11 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
theorem stop_s_12 : SliceProp true stop_R stop_T (211930866303168,4,[0,3,5],false) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292519746568192,4,[2,0,3],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_14 : SliceProp true stop_R stop_T (3472275313511104512,4,[0,3,5],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
theorem stop_s_15 : SliceProp true stop_R stop_T (225176545394688,4,[2,0,3],true) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
theorem stop_s_16 : SliceProp true stop_R stop_T (1030792151280,3,[5,0,1],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_17 : SliceProp true stop_R stop_T (11141290,3,[2,4,1],true) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
theorem stop_s_18 : SliceProp true stop_R stop_T (13511005043687472,3,[5,0,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_19 : SliceProp true stop_R stop_T (876173328588,3,[5,0,2],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_20 : SliceProp true stop_R stop_T (1224997790627664128,3,[5,2,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_21 : SliceProp true stop_R stop_T (88304527626320,3,[5,3,1],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_22 : SliceProp true stop_R stop_T (93458488382720,3,[5,2,1],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_23 : SliceProp true stop_R stop_T (1157442765409226768,3,[5,3,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
theorem stop_s_24 : SliceProp true stop_R stop_T (13889101250810609664,3,[0,3],true) := mkSlice (w := 54) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[0,3,5,2,4],false),(4294967295,8,[0,3,1,4,2],false),(281470681808895,8,[0,3,5,2,1],false),(71777214294589695,7,[5,1,4,0,2],false),(3472328296227680304,6,[0,3,5,4],false),(264913582878960,6,[0,3,5,1],false),(14757170082422194176,6,[0,3,5,2],false),(65535,6,[0,3,2,1],false),(225176545447116,6,[0,3,5,2],false),(71776119077928960,4,[5,1,0,2],false),(61680,4,[0,3,1],false),(808464432,4,[0,3,4],false),(211930866303168,4,[0,3,5],false),(3689292519746568192,4,[2,0,3],true),(3472275313511104512,4,[0,3,5],false),(225176545394688,4,[2,0,3],true),(1030792151280,3,[5,0,1],false),(11141290,3,[2,4,1],true),(13511005043687472,3,[5,0,4],false),(876173328588,3,[5,0,2],false),(1224997790627664128,3,[5,2,4],false),(88304527626320,3,[5,3,1],false),(93458488382720,3,[5,2,1],false),(1157442765409226768,3,[5,3,4],false),(13889101250810609664,3,[0,3],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := decC 144 [76578790683246656,0x311020111007041,0x2022100301021004,72357773917226257,0x311010216010212,0x1022100504131101,0x212110211110540,0x312040313032111,0x1701011701001701,0x3170542103210102,9308534698221584,0x4001005133212105,0x1310000020413100,0x2310221061120232,0x1001011201031005,0x1400210400110101,9294181473325137,0x2105311002105211,0x533101210523101,0x4021121032121121,0x5033212104031005,0x510321210410100,9571253367353875,0x2111300800e05321,0x61001422100270,0x2010241321010211,0x2202131305421002,0x430101250540101,0x3010127054010120,0x2003211012100c04,0x430101240101410,0x101001100a010118,0x5421022001004132,0x3130321103210021,0x2131020211009032,0x5003212106002113,0x310130501410200,0x1050143023032013,0x3212100315422022,0x623102321310202,0x2054210020010010,0x4301012605301012,0x542100210430130,0x6007162153010132,0x6421003213101011,0x2210430213230051,0x5332110031032110,0x1011405301012006,0x13100d0530211230,86152303978291984,0x6231013233106231,0x81630523101310,0xb06401013213100f,0x3006503211013100,0x1101250630101410,0x1062153310131042,0x4301012805401012,0x1100210420101270,0x316042210226032,0x3106425033213102,0x2213230611503321,0x64053010132053,0x2300110415321002,0x530101420430211,0x3042110124062164,0x1013006322134303,0x1530101300622530,24674]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,9,11,12,13,15,19,25,27,29,31,32,33,34,35,36,37,38,40,41,42,43,44,45,47,48,49,50,51,52,54,56,57,58,59,61,63],[0,2,4,6,7,8,10,14,16,17,18,20,21,22,23,24,26,28,30,39,46,53,55,60,62])
set_option maxRecDepth 100000 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,512,2048,4096,8192,32768,524288,33554432,134217728,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,9223372036854775808]
def stop_QM : List Nat := [1,4,16,64,128,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,549755813888,70368744177664,9007199254740992,36028797018963968,1152921504606846976,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 144 144 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffffffff00000000,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xf0a0f0a0f0a0f0a0,0xffffccccffffcccc,0xffaaffaaffaaffaa,0xaa00aa00aa00aa,0xfffffffff0a0f0a0,0x5050505050505050,0xaa00aa00aa00aa00,0xa0a0a0a0a0a0a0a0,0xf000f000f000f0,0x3333000033330000],[0xffffffffaaaaaaaa,0xffffffffcccccccc,0x50f050f050f050f0,0xf000f000f000f000,0xf5f0f5f00000000,0x5500550055005500,0x3322332233223322,4042322160,0xfaaafaaafaaafaaa,0xffaa0000ffaa,0xffffffffa0a0a0a0,0xffaacc88ffaacc88,0xffa0ffa0ffa0ffa0,0xcc88cc88cc88cc88,0xa000a000a000a0,0x50005000500050],[0xffffffffffff0000,0xf0f0c0c0f0f0c0c0,0xff00cc00ff00cc,0xf0a0f0a0f0a0f0a,0x55ff44cc55ff44cc,0xffaa0000ffaa0000,0x55aa55aa55aa55aa,0x2222222222222222,0x5555444455554444,0xffccffccffccffcc,0xfffffffff0f0f0f0,2863311530,0xaa0aaa0aaa0aaa0a,0x5f5f5f5f00000000,0xfcfcfcfcfcfcfcfc,0xffffffff0000aaaa],[0xffffffffff00ff00,0xf050f050f050f050,0x3030303030303030,0xaafaaafaaafaaafa,0xa0a0a0a0a0a0a0a,0xff50ff50ff50ff50,0xfafafafafafafafa,0xfcecfcecfcecfcec,0xff00cc00ff00cc00,0x3020302030203020,0xffffffff22222222,4244438268,4294954188,0xff00ff00aa00aa,0xaaaa0000aaaa,0xaa88aa88aa88aa88],[0xff00f000ff00f0,0xa0f0a0f0a0f0a0f0,0xeeeeeeeeeeeeeeee,4037079200,0xffffaaaaffffaaaa,0x3222322232223222,0xaaaa8888aaaa8888,0xf0f0f0f0c0c0c0c0,0xffffffff00a000a0,0xf0f00000f0f0,0xfa00fa00fa00fa,0xffffff00ffffff00,0xaaa0aaa0aaa0aaa,0x50a050a050a050a0,0xf0a0c080f0a0c080,0xff22ff22ff22ff22],[0xffaaffaaf0a0f0a0,0xcc88ffaacc88ffaa,56221121917730,0x3333303033333030,0x5f5f4c4c5f5f4c4c,4289396650,0xfffff0f0fffff0f0,0xaaaaaaaaaa00aa00,0xffffffff0a0a0a0a,0xff55cc44ff55cc44,4291624908,0xa0a0b0b0a0a0b0b0,0xffffffffaa00aa00,0xf0f0f0f0a0a0a0a0,0xfffff0a0fffff0a0,0xf0a00000f0a0],[0xffffffff00f000f0,0x5555555555005500,4278255360,0xfaaac888faaac888,0x3232323232323232,0xfafa0000fafa,0x3333302033333020,0xf0a0f080f0a0f080,0xfff0fff0fff0fff0,0xffffffffffaaffaa,0xffffffff00aa00aa,0xfffffffff000f000,0xff00ff00ffaaffaa,0xee00ee00ee00ee,0xdcdcdcdcdcdcdcdc,0xccdcccdcccdcccdc],[0xffff0050ffff0050,0xffffffff0000f0a0,0xfc00fc00fc00fc,0xff00aa00ff00aa,0xfaaa0000faaa,0xa000a000a000a000,0x5f005f005f005f00,4294963440,0xff00ffaaff00ffaa,0xffafcc8cffafcc8c,0xffffffff30203020,0xf5f0c4c0f5f0c4c,0xf0a0f0b0f0a0f0b0,0xd0d0d0d0d0d0d0d0,0x5050404050504040,0xf0f05050f0f05050],[0xf0c0f0c0f0c0f0c0,0xf0f0f000f0f0f000,0xa8a8a8a8a8a8a8a8,0xaaa0aaa0aaa0aaa0,0xaf5faf5faa00aa00,0xffffffff50a050a0,0xfca8fca8fca8fca8,0x3322000033220000,0xffaaffaacc88cc88,0xffeeccccffeecccc,0xccccffeeccccffee,0x5a5a5a5a5a5a5a5a,0xafa0afa0afa0afa0,0xeecceecceecceecc,0x50f040c050f040c0,0xf0f0f0f0f0a0f0a0],[0xff55ff44ff55ff44,0xaaaaaaaaffaaffaa,0x3300330033003300,0xf2a2f2a2f2a2f2a2,0x1122112211221122,0xf5f0f5f0a0a0a0a,0xf5f0f5f0c4c0c4c,0xffee0000ffee,0x3333333333223322,0xffff0000ffaa,0x3333332233333322,0xaa00bb00aa00bb00,0xecececececececec,0xfa00fa00fa00fa00,0xff0fcc0cff0fcc0c,1357926640],[0xffeeffeeffeeffee,0xffaaffaa0f0a0f0a,4293984240,0xffffffaaffffffaa,0xaaaaaaaaa0a0a0a0,4294967040,0xaaaaaaaa88888888,0xff00ff00cc00cc,0xffffffffa8a8a8a8,0xffffffffaa88aa88,0x55004400550044,0xf000f000f000f00,0xff0aff0aff0aff0a,0x5000500050005000,0xff00ff00f000f0,0xaaaaaaaa00aa00aa],[0x55aa000055aa0000,0xfff0fff00a000a0,0xfffffffff0a0c080,0xaa33aa00aa33aa,0xc888faaac888faaa,0x3332333233323332,0xf5a0f5a0f5a0f5a,0xfffa0000fffa,0xff00a000ff00a0,0xfaaaf888faaaf888,0xff00ff00a000a000,0xfa0afa0afa0afa0a,0xafaf8c8cafaf8c8c,0xf030f000f030f0,0x50307000503070,0xfffafffafffafffa],[0xffffffff0f0a0f0a,0x5555555550005000,0xff00ff00a000a0,0xaaff88ccaaff88cc,0xb0a0b0a0b0a0b0a0,0xffaaff88ffaaff88,0xfff0ccc0fff0ccc,0xa0a0f0a0a0a0f0a0,0xe0e0e0e0e0e0e0e0,0xf0f0f0f050505050,0xffffaa00ffffaa00,0xf0f0f0f0f000f000,0xaf00af00af00af00,0xffff5050ffff5050,0xf0f0a0a0f0f0a0a0,0x5544554455445544],[0x5550555055505550,0xaaaaaa00aaaaaa00,0x5555550055555500,0xf0faf0faf0faf0fa,0xa000a000a000a,0xaaaaffaaaaaaffaa,0xff000000ff00,0xd080d080d080d080,0x5fa05fa05fa05fa0,0xff5fff5ff000f000,3707559164,0xfffffffffaaafaaa,168430090,0xfffffffff080f080,4243389676,0xfffffffffcecfcec],[0x3333333330203020,0xff00ff00ff50ff50,0xf5f0f5f0f0a0f0a,0xaa00aa00aa0aaa0a,0xfffffffff0a0f080,0xf5f0f7f00000000,0xf0a0f0a0f080f080,0xff00ff00220022,0xf222f222f222f222,0x22f222f222f222f2,0xeccceccceccceccc,0xffffa000ffffa000,0x5fff5fff00a000a0,0xff5fff5fa000a000,0xffa0cc80ffa0cc80,4288741280],[0xfa5afa5afa5afa5a,0xff5fcc4cff5fcc4c,0x55ff55ff00a000a0,0x5f4c5f4c5f4c5f4c,0x5f5f5f5f50005000,0x50fa50fa50fa50fa,0xfa50fa50fa50fa50,0xdc00dc00dc00dc,0xcc8ccc8ccc8ccc8c,0xffaf0000ffaf0000,0xefccefccefccefcc,0xaf8caf8caf8caf8c,0xffffffffaa0aaa0a,0xdcfcdcfcdcfcdcfc,0x1030103010301030,0x55ff55ff000000aa],[0x54fc54fc54fc54fc,0xaa00aa00ffffeecc,0xffaaffaa00003322,0xffaaeeaaffaaeeaa,0xffffffff00220022,0xa800a800a800a8,0xa030b000a030b0,0xa8fca8fca8fca8fc,0xffa8ffa8ffa8ffa8,0x5757575700000000,0xaa02aa02aa02aa02,0x5577557700000000,0xaaaaaaaa00220022,0x55f544c455f544c4,0x50f050d050f050d0,0x5500440055004400],[0xffaaffaaff88ff88,0xaa00aa00aa22aa22,55121610289698,0xc888c888c888c888,0xfaaa0000faaa0000,0xffffffff0000faaa,0x2020202020202020,0xffffa0a0ffffa0a0,0xa0a00000a0a0,0xa0a08080a0a08080,0xafaaafaaafaaafaa,0xa0a0a0a0ffa0ffa0,0xc0f0c0f0c0f0c0f0,0xf0f000f0f0f000f0,0xf0f0f0f000f000f0,0xf0e0f0e0f0e0f0e0],[0xffaaf0a0ffaaf0a0,0x55005000550050,0xf0f0f0a0f0f0f0a0,9570295239278626,0xffffffff000000aa,0xaa008800aa0088,0xaa00a000aa00a0,0xff00ff000000aa,0xf000f000f0a0f0a0,0xbbaabbaabbaabbaa,0x88aa88aa88aa88aa,0x5050707050507070,0xf000c000f000c0,0xaaffaaeeaaffaaee,0xaa00aa22aa00aa22,0xf000f030f000f030],[0xaaaaaaaaffffeeee,0xaaaaaaaa00002222,0xff00ff00ffffffcc,0xccfcccfcccfcccfc,0xaaaaaaaaa000a000,0xffffffffaaa0aaa0,0x5555555500500050,0xaaffaafaaaffaafa,0xaa00aa0aaa00aa0a,0x5555555550505050,0xa0a0a0a0f0a0f0a0,2694881440,0xffffffff50505050,1347440720,11141290,15728880],[0xf0a0c080f3b3c080,0xdd88cc88dd88cc88,0xffffffffd080d080,0x55ff50a055ff50a0,0xfffffffff0a0faaa,0xf5f0f5f00000a0a,0xfffffffff0a05000,0xffff5555f0a05000,0xf5fafff0000aaaa,0xfca8cc88fca8cc88,0xff88cc88ff88cc88,0xffaacc88cc88cc88,0xccccccccccdcccdc,0xffff0000ffff0050,0x3333333332223222,0xffff0000faaa],[0x3333333333333020,0xff00ff00ff00a0,0xfffffffff0a0f000,0xaa55bb44aa55bb44,0xff22cc00ff22cc00,0x5fff5fff0aaa0aaa,0xff5fff5faa0aaa0a,0xff55ff55a000a000,0xffa0eca0ffa0eca0,0xaf50af50af50af50,0xaa50aa50aa50aa50,0xff50cc40ff50cc40,0xaff0aff0aff0aff0,0x50105000501050,0x3333103033331030,4294922480],[0x50f050f000a000a0,0x50f050f040c040c0,0x4488448844884488,0x50a050a050a050a,94188632823210,1442792652,0xf0a0faaaf0a0faaa,0xf0a05000f0a05000,0xf080f080f080f080,0xffffffffffaacc88,4289383560,0xf0a0f0a0c080c080,5242960,252317450,4294963360,0xffffffffffa0ffa0],[0xfffffffffffff0a0,0xffff0000f0a0,0xf0a0f000f0a0f000,0xf05af05af05af05a,0xf00af00af00af00a,0xf050c040f050c040,0xff55ff550000aa00,0xaa00aaffffccee,0xfff0fff00000aaa,0x5577444455774444,0x4f5f4f5f00000000,0xf050f040f050f040,0xf555f444f555f444,0x555044405550444,0xf555c444f555c444,0xffafeeaeffafeeae],[0xf0a0e0a0f0a0e0a0,0xfaaafabafaaafaba,0x50f050f050d050d0,0x3222000032220000,0xfeeeccccfeeecccc,0xccccfeeeccccfeee,0xaa5aaa5aaa5aaa5a,0xa000a0ffa0ffa0,0x500050ff50ff50,0x5f5f0f5f00000000,0xe000e000e000e0,0xf010f010f010f010,0xff00ff00ffeeffee,0xeee0eee0eee0eee,0xee0eee0eee0eee0e,0xd000d000d000d0],[0xf020f020f020f020,0xffffffff20202020,0xffffffffa000a000,0xff5fff5f00000000,0xffffffff0000a0a0,0xff00ff00ffa0ffa0,0x5f0a5f0a5f0a5f0a,0xf5a0f5a0f5a0f5a0,0xa080a080a080a080,0xb3a0b3a0b3a0b3a0,0x80a080a080a080a0,0xa0a0a000a0a0a000,0x5f5f5f005f5f5f00,0xa0a0ffa0a0a0ffa0,0xa0a000a0a0a000a0,0xa0a0a0a0a000a000],[0x5f5f5f5f5f005f00,0xa0a0a0a000a000a0,0xffffffff50005000,0xffffaf00ffffaf00,0xff005000ff0050,0xff00ff00500050,0x5040504050405040,0x7350735073507350,0x4050405040504050,0x5050500050505000,0xafafaf00afafaf00,0x5050ff505050ff50,0x5050005050500050,0x5050505050005000,0xafafafafaf00af00,0x50505050ff50ff50],[0x5050505000500050,0xffff50f0ffff50f0,88991722393840,0xffffffff50f050f0,0xbb33aa00bb33aa00,0xaaf0aaf0aaf0aaf0,0x55ff50f055ff50f0,0x55ff55ff50f050f0,0x54005400540054,0xf0e0f0e0f0e0f0e,0x55005500500050,0xf0f0f0a0f0f0f0a,0xf0f0f0f0f0a0f0a,0x3032303230323032,0xf0fa0000f0fa,0xffffffff000a000a],[0xf0f0f0f000a000a0,0xfc54fc54fc54fc54,0xf0aaf0aaf0aaf0aa,0xff55f050ff55f050,0xaa00aa00a000a0,0xff55ff55f050f050,0xaaffa0f0aaffa0f0,0xaaffaaffa0f0a0f0,0xfff0aaa0fff0aaa,0xf000a000f000a0,0xff0faa0aff0faa0a,0xf000f050f000f050,0xff00ff00ffffffaa,0xf0005000f00050,0xf000f0a0f000f0a0,0xff00ff000000aa00],[0xf000faaaf000faaa,0xf0aafa00f0aafa,0xfff0fff0aaa0aaa,0xf000f000a000a0,0xff0fff0faa0aaa0a,0xf000f000f050f050,0xf000f000500050,0xf000f000faaafaaa,0xf000f0aafaaafa,0xff54ff54ff54ff54,0xaafeaafeaafeaafe,0x5070507050705070,0xa0b0a0b0a0b0a0b0,0xaaaaaaaaffeeffee,0x7050705070507050,0xaaaaaaaa22002200],[0x5555555511001100,0xaa22aa00aa22aa,0xff55ff55ff44ff44,0xaaffaaffaaeeaaee,0x555f555f00000000,0xaaaaaaaa00a000a0,0xaaaaaaaaaafaaafa,0xaaaaaaaaaa0aaa0a,0xffaaffa0ffaaffa0,0xff55ff50ff55ff50,0xffaaffaaffa0ffa0,0xff55ff55ff50ff50,0xaaffaaffaafaaafa,0xaa00aa00fa00fa,0xffaaffaaff0aff0a,0xaa00aa00aaa0aaa0],[0x5500550055505550,0x505050f0505050f0,0xa0a0a0f0a0a0a0f0,0xaaaaaaaaffffffaa,0xaaaaaaaa000000aa,0x8888cc888888cc88,0x5050f0505050f050,0xaaaaaaaa0000aa00,0x5555555500005500,0x5050505050f050f0,0xa0a0a0a0a0f0a0f0,0x50505050f050f050,4008636142,4210752250,0x1010101010101010,88304527626320],[0xfaf0faf0faf0faf0,0xcceecceecceeccee,0xffff00aaffff00aa,730144440490,0xffffffff55005500,4294945450,0xff00ff00aa00aa00,0xff00ff0055005500,0x5454545454545454,0xffffffff33003300,0x5555555544444444,0x30003000300030,0xffff00f0ffff00f0,0xf0000000f0,0xa0aaa0aaa0aaa0aa,0xcfcccfcccfcccfcc],[0xffff0f00ffff0f00,0xffffffff0f000f00,0xaaaaa0a0aaaaa0a0,0x5555505055555050,0xff00f000ff00f000,0xaaaaaaaafafafafa,0xaaaaaaaa0a0a0a0a,0xff00ff00fff0fff0,0xaaaa00aaaaaa00aa,0xffffffff0000ff00]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := decS stop_W 2 [0x1927fd0489796ba4]
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[144,145]]
def stop_d_4 : List (List Nat) := decS stop_W 17 [0x1b3dbb572a4d0b95,0xd5c3d4040db4d546,0x975da5c3d1076d40,0x1ba5897985ba5897,0x4d58979763957936,0x589360ba5194139c,0x519610ba53eb60ba,0x5761b3d05610bab9,0x9720d4d561b3d069,1739680946769]
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decH stop_P_4 2 [16]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 17 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[135,136,148,151,149,152,159,144,145]]
def stop_d_5 : List (List Nat) := decS stop_W 235 [0xd50ba519461042d6,0xba61c3720996360,0x5061c3726061c325,0x6372a4d6061c32a2,0x260eab96197260ea,0x10b9632a258fd067,0x969fd42610642a4d,0xa1d50ea642e8d10b,0xf8d679343a199632,0x43a51086d6793451,0x61009643a09d5106,0xd6194260b1d6194,0x92610c1d61946101,0x39bb6f0d34613961,0x646139b9bb619461,0xcb6106303d2552d0,0x1061942662d06194,0x9303d25061972d26,0x9919d63720992c68,0xa689797209963720,0x194610da6194510d,0xdb4d5345040db4d6,0x6c3d4510da634040,0xd40d5c3d410da40d,0x96793751da631076,0x79451da679351da6,0x51ba6893750da689,0x9689797853967938,0x9361396967937613,0x6139689794613967,0x6346139c4d619794,0x64a039619461392b,0xba61946039d96194,0xba637610ba634610,0x3963610ba5893850,0x637eb60396893760,0x61039b9619761039,0x3969636039690c67,0x66103969b9619610,0xca6103964561b3d0,0x39619610390a619,0x634610afd613d461,0x4610396346039d1d,0xd629d1946139682d,0x61b3d05194613939,0xa92d58979250ba64,0x5963250ba2c6350b,0x9464a009689350ba,0xd610619460d90961,0x968937600963701,0x619761009637eb60,0x690c0967610b909,0x9096196106909636,0x19ca61009661069b,0x61009619610090a6,0x963460d1d09613d4,0x4610a2d682d46100,0xcfd6bfd42610619,0x106dfd4261064261,0x642610ffd6efd426,0x792a250689797260,0x4c6194210c4d689,0x6470d5104c619461,0x9725b60632a25b60,0x2602c6725b60b961,0x2c632a2d3d50637,0x32a25b50d0632a25,0xd09b632a200e506,0x9619260699b63268,0x970b2606260699bb,0x6011d670b260b961,0x1d632a10e2506372,0x49d42610632a2501,0xa254a06194260d96,0xa619ca264a0619c,0x2d4264a0619264a0,0x90d6192610e4d68,0x62610b990d619261,0x260d9b96197260d9,0xd9b961926069d967,0x19260d9e3d626069,0x990d6260d9e3db96,0x60d9b990d619260d,0xd90a619ca260d962,0x696d42610619260,0x421023d6194250d1,0xb99a61946109a619,0x6068932a26064610,0x619897260637f3d2,0x32a20aa637260d4d,0x25063f3d2a250689,0x6192a2510632a20e,0x8a6109a672eb50b9,0xa2610632a2eb6063,0xa6d62a2610b96192,0x632afb610637610,0x1972eb60632a1d61,0x26059d672eb60b96,0xd10696d72610637,0x63650d109a619725,0x197260619721023d,0x9a6197fb610669d,0xa67fb610b9619761,0x2a510a6d67610b99,0xd00c696d2a251063,0x61926180d0632680,0x690cb9626180d0b9,0x90c63261b6d06250,0x260690cb96192606,0xd4d61926079d696,0x961942613b619421,0x94260c6d642613bb,0xe6d6194210d6d61,0x961926100a619261,0x4260a0d64250d1db,0x30e061946107c619,0x619489d610619426,0xa0db961940e2610,0xf4d64610b97c6426,0x19421099d6194260,0xd2610619261005d6,0x619426015d61904,0xd2610b96192614d1,0xcc62614d10b9604,0x6192610b2d619426,0xd1db96194260d1d,0x6d6194610f6d6426,0x9426050e64610b9f,0x1a9d619261060e61,0x619426070e619426,0xe42610619461080e,0x96c3d41040d09690,0x2e1d106897975c90,0x642e1d10c9d6b9d4,0x10c9d6b9d72e1d10,0x63207d8a10672e1d,0x21d9a632f98a1dc,0x5d637510a0e63a91,0x951fa9a63733d102,0xcc68932a1d5063f,0x3f98a109a632a1d5,0xd9d106325b6d0cc6,302402]
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 17) (nx := stop_x_4) (decH stop_P_5 81 [0x290f010877580f70,88118175701569777,0x690f342690f42221,0xf0990f4860f5533,0xfa90f690f0980f86,0x3990fc90fb90f990,0xc90fd90fb90fa90f,0xe90fd90f8581e90f,0xf06a80f770f5304,0xfa80f470f160f658,0xa0f60a0f160f0a0,0xe80fd80fc80ff60f,11865894]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 235 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[135,116,136,97,104,91,119,142,54,102,89,100,79,111,61,101],[73,124,117,126,141,137,67,162,110,266,118,333,109,158,189,226],[108,125,121,363,56,167,168,176,184,185,186,187,190,191,192,202],[223,224,227,228,229,230,231,232,233,234,244,247,139,272,273,303],[122]]
def stop_d_6_0 : List (List Nat) := decS stop_W 250 [0x269c1073461042d6,0x297342643d107194,0x60d503963760d250,0x25063760d5009637,0xc34210997360db0e,0x825071c372503971,0x971c34261071c37,0xc37250c971c37250,0x99ea637250e9d61,0xea73250baea6372,0xea637260ea637256,0x342a4d610732a250,0x610ea73426e8d107,0x642610eab971942,0x72f950ea7372f9d5,0x5d04b6372500ad63,0x734210b0d2977253,0x4929737210b0d29,0x64251ad04b689372,0x34210997343a1099,0x499971a42109961a,0x2ad25104b6793421,0xa51c2d734510f8d6,0x1a425103ad779343,0xad25106425103ad6,0x3b63425149c0e744,0x71a3426107343a51,0x2561071a43a5a910,0xd51071a4261061a4,0xa5a9104b71a43a17,0x9779343aa9149743,0x4261049779342614,0x13974261049b9719,0x73461009679343a5,0x73a2507345ad2510,0x107373afb5107893,0x943a25107375ad25,0xa261071942561071,0xd743a2610b971943,0x194261063426106a,0x5107793451d2d5a7,0xd0e2514971a44ad2,0x251073427ad10634,0x7378ad25107348ad,0x21024d689372505a,0x971a445d104961a4,0x4986d71a42f9514,0xd71a42134d064251,0x5109ad61a425109a,0x1071a4e0e2510742,0x4251086d61a42f95,0x494b642104b24d6,0x425104bb0d7445d1,0x10497725104bb0d7,0x2f951494b7409d25,0xaad642134d04b64,0xd7370ba904963725,0x910b0d7342a910b0,0x789372a90497372a,0x9549cc737f0e2510,0x32f95149b2d7342f,0xbad64251049bad7,0xd6342099b1d64251,0x1099c1d634109910,0xb1d63410cad59632,0x61942db610734260,0x2610c1d63461010d,0x1009634dad105963,0xf0d342109973427d,0x26107f0d34851397,0xb7346139bb6f0d34,0x610b9bb71942610b,0xad7372552d06a742,0x2d0295973725029e,0x106345101e063725,0x73451011e634cb6,0x21e251078937cb25,0x2969737261029737,0x7194261029732610,0x662d07303d251029,0xd06342662d063425,0x2d25610730bd25fa,0x610619425106a737,0x719426106a7372d2,0x3d251073403d2510,0x6a7303d25106370,0x37fb5106a7893725,0x29597341bd029596,0x44d02959634131e0,0x29731d4102959634,0x37252bd0632a2510,0x210297370b029596,0x3721021d2973455d,0xd9a73721021d53d7,0xfb5137d073251053,0x2978937202959732,0xb10295973755d210,0xe7328a10299a737f,0x102947d737251041,0x73427ad129597372,0x5b099634241d1099,0x9b634210992c7372,0x4251054d73209969,0x54d73428a109973,0x7893725099737251,0x1099e973728a1099,0x9732109969e97372,0x2099a0d6342ec109,0x9e2d73410997c634,0xfc34210997342109,0x21995a7fc4210996,0x63bd342109977934,0x9919d73724bd099,0x632099695bd63421,0x9961e734209951e,0x7372109965d73421,0x109963210996965d,0x66b3421099734f2d,0x109971e76b421099,0x6977937210997342,0x9421099779321099,0xc7342109954d7897,0x109954d734210993,0x99637210fa997372,0x37210993c7893720,0xa0da6342109981e7,0xda73450dad963454,0xa634610da6345610,0x3ca510da63410daa,0xda91e63510da0a6,0xd73450dab4d6345,0x10da40d634510da4,0x76d63410daa1e634,0x3510dab1e63510da,0x51da2b6793451da6,0x10da6374510da734,0xda73510da696375,0x34510dae97893451,0x8513977a34510da7,0x7793851396977937,0x5613978979485139,0x2b67934613967934,0x73464a0396346139,0x6039d963456039d9,0x10397348510ba734,0xba6378510ba73746,0x6893785039738510,0x3610396963761039,0x5103978934610397,0x9735610390a71948,0x61039b9719456103,0x3973461039e9745,0x63ca610396194861,0xeb6103973610390a,0x39734610390c734,0x6103961d7351d461,27712756619060]
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 235) (nx := stop_x_5) (decH stop_P_6 521 [0xf546090f192090f0,0x290f5050d00f0190,0xfd50f6390f290f1,0x490f1616590f149,0x90f190f04290f541,0x490f3690f061843,0x990f079890f790f3,0x80a90f690f25590f,0xf790fc90f2b90f3,0x915140890fc90fa9,0x6106101d90fba043,0xf4af90f024a4a041,0x1a0f890210a0ff90,0x35912e9024a1921,0xf90f27e919895903,0xf21912191616169,0x202161401691190a,0x9010c916121a0f10,0x9101630101c9610c,0xf193a0f73a0f2383,0x824a0f05a0f294a0,0xf0201010f05a0f23,0xaca06a0f26a0f6a0,0x69249a0f339dacad,0xa0f169030102aa0f,0x2ba0f02109a0f19a,0xf2ca0f099171210,0x5929ca0faa0f7ba,0xa0f30da0f5907959,0x900913913913936d,0x1651015104101013,0xfea0f5054101515,0xa6954545010414ea,0x54fa0ffa0f505024,0x404ea5ea6906954,0x50760fea45054505,0xf02021b0f020250,0xf3b0f020202022b,0x243b0f25b0f024b,0x7b0f594b0f026b0f,0x20427b0f40402402,0x2b4fa040241b0bfa,0xcb0ffa2b1b40b040,0xb25b5a1b4b0b3b5a,0x242c0f1c0f5b4b3,0x24c0f02023c0f02,0xf6c0f45c0f20202,0x9cb0f390407c0f6c,0xf2b9c0f0698c0f06,0x99c0f7c0f6b5a8c0,0xcc0f06b4bc0f3b0c,0xc0f4b0960f04dc0f,0xb0f6b5b0d0ffc0fe,0xa21d0fca19202191,0xf5c0f4c0f2b0f0d,0x22d0f02023d0f2d,0x4d0f0bc0f3d0f202,0x26d0f05d0fec0f2,0x203c0f1c0f27d0f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 250 [0x1039ac7194610396,0x397461039b96346,0xb425106bd77a3461,0x510ba7425106bd66,0x6897972503977932,0x25b50ba6372507bd,0x392c737503992d63,0x734510ba59737250,0x10bafa73425108bd,0xba737510ba597325,0x2510ba3c73258a10,0xc1e732510ba54d73,0x893250ba632510ba,0x10bae973510ba596,0xd789375039597325,0x425100973725108b,0x96194261009719,0x634560d90973464a,0x746100973460d909,0x5009737801d51073,0x963761009689378,0x8934610097361069,0x90a71948510097,0x9719456100973561,0x61009e9745610b90,0x96194861009734,0x973610090a63ca61,0x6100c09734eb6100,0x1d7351d461009734,0x3461009734610096,0x9ac719461009619,0x974610b909634610,0xbc4261077a346100,0xd610734610a2d619,0x76b342610734263,0x76b4261066b42561,0x6e1e107342d1e610,0x5c719426105c7342,0x97978250742610b9,0xa251077937261078,0x779326106977932,0x7942610789794261,0x4c734241d61071b,0x7197942610734561,0x46104c6342610c4d,0x251071b485104c73,0x19426102b779470d,0x725b60637825b607,0x3d5063782d3d5073,0x5073782502c7372d,0x32a25b506382a25b,0x610b9719425b6107,0x9b73426102c7425b,0x260699b7382580d0,0x109b73260699b638,0x6426109bb9719426,0x370b25607378256c,0xb2a2506370b2606,0xd610737825011d73,0x73426f1e10734273,0x2610b971940b2610,0xd9734261011d740b,0x734260d96342560,0xa2564a071948254a,0x4a0732564a00a73c,0x42564a0b97194256,0xa0e9734264a000d7,0x61948264a0734264,0x264a00a63ca264a0,0x61d7351d4264a073,0x934264a0734264a0,0x4a0ac7194264a061,0xa074264a0b963426,0xca24a0aa67a34264,0xe4d73ca254a0e973,0x9475d26107325610,0x1090d732610e4d61,0xd973261090d63256,0x9637260d96372560,0x2580d0d9632a250d,0x69d963256069d973,0x971942610d973260,0x60d9e3d742610d9b,0xd73260d9e3d6325,0x60d990d632560d99,0x9aa71948250d9732,0x3ca2560d9734260d,0x560d9732560d90a7,0x9742560d9b971942,0x260d9e971b34260d,0xd961948260d9734,0x973260d90a63ca26,0x94260d961934260d,0xd9b9634260d9ac71,0x73470d250d974260,0x50d1073485d250d9,0x734251023d73425,0x3456109a73428a61,0x650d107342a26107,0x10734261023d7342,0x6742610b97197426,0x3426103c7346109a,0x1057d7342a210aa7,0x6342533d1073425,0x49bd2510734233d1,0x510fa7372610fa73,0x60789372560732a2,0xa789372606893782,0x382a25078937820a,0xd25078932a250689,0x7197825107378f3,0x372eb560732a2561,0x1023d7372550d107,0xb971972561073725,0x73728a6107725610,0x7fb56107372610e9,0x2eb6073756109a73,0xb97197826107378,0x7378fb610778261,0x732a26106372a261,0x2f96107372610c0d,0x50d107372eb60637,0x737261023d73726,0x7197261061937261,0x72610b96372610ac,0x376109a637fb6106,0xfb10aa73726103c7,0xaa6372a210aa7378,0x3858a109a732a210,0x510e9732a258a107,0x7378510a6d732a2,0x2510c0d7382afb51,0x3c737251057d732a,0xbd2a2510732a2510,0x7d732a2550d1073a,0x32a2510732a25105,0x732a251012e702e,0x7233d106372533d1,0x80d07379bd251073,0x97326180d0632561,0x560690c719825106,0x9b97192561069732,0x3261069e97256106,0x61069738260690c7,0xd78261069b971982,0x96106973261069c0,0x6973260690c632f,0x7192610696193261,0x1069b963261069ac,0x26107342ec610726,0x198942610734f3d]
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 235) (nx := stop_x_5) (decH stop_P_6 854 [0xf9d0f8d0fcae919,0x9ad0f21902fc0fcc,0xf690d0fdc0fda21,0xfbd0fea15bd0fcb,0xcd0f5451545a61a6,0xf1601cd0f514dd0f,0x50545046dd0fea0,0xd0f8c0f504054504,0x43904ed0f50b60fb,0x950ed0f105ed0f69,0x1e0f42028b027b01,0xab06a49b1e0f06a1,0x2e916aebdbcb04bb,0xc02fb00cfb8b7b89,0xe0f020cbbe0f9b20,0x9e92dbab192de0fc,0xee0f0ee0f19ebbbe,0xffe0f35903596142,0xfe0f1f0f2fe0f0f0,0xf0f11c5a3f0f2f0f,0x5f0f0c931c3b0165,0x641c5b0960f4b09,0xf22c196f0f1c0f21,0x8f0f122c06f0f2c0,0xf487a13c0f28f0f,0xbf0faf0f304039f,0x409df0f487acf0f3,0xcf0f61091090097a,0x1df0f799f0f1ef0f,0xf09001f079ff0f0,0xbacf0fbf0faf0fef,0x34101f83a3101f8,0x201f49301f201f48,0x9080c961610301f2,0x1f3501f401f3a0c,0x801f0701f790f906,0xf6801f1601fd50f1,0x1f501f401f62901,0x9b01f3c7120a0216,0x3c0a0492492b01f4,0x2c01f0d01fc01f7b,0x2e01f028a02d01f0,0x10b92727277b4c0f,0xf01f29090f3c0a2,0x3070f103012f01f,0x80170f185c4c0303,0x903311f211f03030,0x95900900900900,0x1f411f03270f107a,0xa9411f211f4c2951,0xf10301511f311f5c,0x301711f611f03370,0xf811f030303070f1,0x1299219910a49911,0xb11fa11f8b17212,0xf611f2b11f02a11f,0x11f0a0a8b5c0f811,0x91018121d91911f7,0x11f0580f80259035,0x11f29e11f0d11f2c,0x1f2a9f11f19e11fd,0x59021ff11f359002,0x9f900903c9030d90,0x1f3121f6a1861610,0xa321f01a1c6a6b22,0x61521f3030421f31,0xf09621f521f121f1,0x9721f0790870f5f0,0x4909621f16221f00,0x1f9f0f009821f171,0x9308921f10870f82,0x921f16af0f71361d,0x3a21f1831b9bf0f6,0xa13a21f10319a310,0xb1211f73b21f9b87,0xbb6311fb94cc21fa,0x6ce21f39a5cd21f,0x21f59b21f6c03598,0xc936cd21fc21f01,0x9bbc0f03031f03a3,0x331f30231f131f3,0xf531f1a431f580f3,0x37321f731f380631,0x1fabcc0f790f71a0,0x31f7831f29401f13,0x3a31f931f1a731f5,0xc0f890fb91a71a70,0x31fa9501f231fbbd,0xa3c99a3039ac31fb,0x303030b31f931f9,0x130c31fa31f3631f,0x21f090521f590d90,0xd31fe21f0091090a,0x90d90090d31f6c09,0x1fd9ff0f00900900,0x90090d9009870fe3,0x1f0090103030300,0xff31f0590810f491,0xf10171491141f041,0x1f616201f7149241,0xf31f33a0301fb924,0xb1411f7041f29cb1,0xeb6511fb9141fa9d,0x3030830960f341f8,0x30541f441fcbec0f,0xf441fdbfc0f729a9,0xfa9b9a97a97a9641,0x221f0541fb9eb0d0,1948201503]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 250 [0x10d4d7342622e107,0x7194f1d261073426,0x1095d74f1d2610b9,0x6107342613b63426,0x194261059771d342,0xd2610742610b9597,0x71942610aa719467,0x56100a719ca25610,0xaa7194826107192,0x948264d107194821,0x100a7198ca251071,0x19470d2510719825,0x10b9aa7194825107,0xa7ca25610b97426,0x34260c6d625610b9,0x10d6d6342610d6d7,0xa0a732610e6d6342,0x77d342610732610a,0x6100a7348260a0d7,0x702d1b4261071b32,0x2610e973485d2610,0xa7326100ae973ca,0x304d256107325610,0x14d10734256015d7,0xd7342560f4d73256,0x42560cc732561005,0xb2d71942f951073,0x742eb510b9732561,0x100cb9713d425610,0x5a7fc4256107425,0x342560d1d7194251,0x5610751d42510b97,0x42510b961d782d42,0x610e971b19426107,0x719d0d4261071942,0x4d6107194261000d,0x194261032e719426,0x900d7d0d42610b97,0x634260a0d642610b,0x42610e2d7346107c,0xd61077b1b4261073,0x713d482610734283,0x4826107348260d1d,0xa7193ca2610782d,0xd194261071932610,0x1071942610c0d702,0x19ca26106198ca26,0x100a719a5d426107,0x619426100a719826,0x70d261071926100a,0xc7194261042e7194,0x6100aac73ca2610a,0xb90a7ca2610b9632,0xa62610b90a642610,0x6304d26106326100,0x2614d1063426015d,0x1099d734260f4d63,0xcc63261005d63426,0x61942f9610734260,0x42eb610732610b2d,0x59d742eb610b9719,0x13d3426107342610,0x26100c713d426106,0x107426100cb97194,0xa7fc426106fc3426,0x610b95a719426105,0x2610734260d1d642,0x1d42610b971951d4,0x1052e734610f6d65,0x682d34261073426,0x4261061d782d4261,0xac742610b961d719,0xb194261071942610,0xb5d77a194261077,0x9d19426107194261,0x87d7194261039d72,0xd194261071942610,0x107194261079d769,0x194261071920d426,0x7194261097d762e,0x61082e772e194261,0x720d42610b971942,0x610c5d7342692e10,0x71b4825181d7342,0x25100a77b470d251,0x2d470d25107370d,0x6c096385d25100a7,0x6bbd372500973725,0xb2e10096342a2e10,0xb107370b258b0734,0x8937258b073428a8,0xa8b1073725c2e107,0x97342ec8b1073728,0x40d0968912d72500,0x77934518c0973410,0x969097793751c909,0x79451c909779351c,0x973701d510c9789,0xd2e25107893750c9,0xd6897972500976b4,0x75092d09637250cb,0x911d737250092c73,0x401d510597372500,0x10097342510dbd73,0x701d5a9107348aa9,0xdbd73701d5105973,0x9375a90097372510,0x97893750590978,0x72510e2e7378aa91,0xd09734eca9100973,0x372508c71b425181,0x4c789797250c9789,0x7250ebd61b4510c9,0xa7d0737250c92c73,0x58a10c99a73258a1,0xf2e66b42f951073,0xd6797250d5d64251,0x7fbd2506797250e5,0x2505f5d725093d63,0x6725093d0cd6f5d7,0xd72506c6372501cd,0x6c2cd606d7250506,0xc632506c03e67250,0x37506c596375a906,0x7d013e7372503cd6,0x63425e1d1074251b,0x207d5107342e1d10,0xa107342f951dc734,0x342a1d5107342f98,0x104cd734f95109a7,0x107342105cd63425,0x372e1d1063725e1d,0xd51073c7d258a107,0x7372f951dc737207,0xdc47d7328aa910dc,0x372a91021d732510,0x6cd73251021d9a7,0x74d5a91073774d51,0xfa7372523e10737,0x1025d16d737233d1,0x7351025dfa9a7375,0x51043e737233e510,0xd7372f951fa7372,0x10fad7d737251fa3,0x635a910fa9a7325,0x9372f9507377cd25,0xab07893725030d78,0x89372503b7893725,0xf950cc7372508cd6,0x107372f98a107372,0x2a1d510732f9a1d5,0x9cd732a1d510637,0x37f95109a732f951,0x9109a637253e5107,0x73725104cd738aa,0x2573e1073763e251,0xe5107372105cd637,0x32f951b6d0737283,3502898584775]
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 235) (nx := stop_x_5) (decH stop_P_6 613 [0x741f421f2832020,0x841f390941f841f4,0xfb41fa41f72941f1,0xe910a72c41f294a0,0x18914917c13c2a29,0x9917c2999b01f199,0x199189149892a149,0x1f0b41f2a41f0199,0x89623843a3212c4,0x301021400f180121,0x14919212121b70f1,0x1f4921921f219919,0x41f638ae41f15224,0x19f41f789299212e,0x1f897151f299051f,0xf2451fb929351f25,0x451ff41f38438551,0xf1372551f051f380,0x38ace0f13a38abe0,0x1f72329de0f1e01f,0xf2851f292c751f65,0xd0f2afb7ca11fc01,0xca51f7229951ffb2,0x11fd01f292aee0f7,0xc3d0f4cb51f0c1b,0x2a9c51f22922a292,0x803022a02a5cd51f,0xa51f23c51f951f03,0x51f2d51fb51f3030,0x51f232851f0751f6,0x1f29e919e51f719e,0x231f131ff51f23f5,0xb927be0f4d0f331f,0x841f890541f7441f,0xe0f6d0f8a941f192,0x9061f7161f061f3c,0x361f2161fb9261f1,0xf7d0f361f261f340,0x8d0fa9229a989de0,0xf292c196f0f461f7,0x831f19899d0f2561,0x7661f892641f741f,0x961f861f19a9761f,90143911884820242,0xa02a61f020206141,0x70faa2baa1b0baaf,0xf4010d00f0aa4f,0x69141014010f101d,0x5051aa06080f104,0xf10101401045151,74599699383083461,0x90154180f0410161,0x180f010439101013,0x1391039139139139,0x1fc61f0210410139,0x3054369d918515d6,0xf61fe61f03030610,0x71f1f9071f016093,0x171f169071f1f91,0x1f271f1271f280f1,0xf3471f0301380f37,0xf901015f9471f371,0x1571f271f51571f5,0x6671f18351096060,0x5350565146150161,0xf9871f18171f771f,0xd91791031f771f79,0x79671ff9d9d90f79,0x1871f0571f531495,0x10451871f5ba1569,0x80f7901054613010,0x71f5341f971fba14,313]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 14 [0xf9ec107342d9d106,0xcd063421093e6342,0x950cca3e732bcd5a,0x732f950cc9cd732f,0xf9510732b3ef9510,0x32f95c3e107ccd42,0x3e6ccd2f9510b2d7,0x451059e3e734251d,0x4e73451059f3e73,1112608381]
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 235) (nx := stop_x_5) (decH stop_P_6 43 [0x5971f790156a71f0,0x9317953549771f13,0x9519913149250f17,0x13149250f9913814,5008]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 764 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[135,116,136,104,119,91,54,101,61,79,97,102,109,16,111,98],[124,108,56,13,96,82,117,58,143,8,4,0,75,89,68,60],[17,126,134,53,66,110,198,137,125,70,21,55,65,41,95,100],[99,105,73,663,142,173,194,59,25,426,496,497,118,679,730,78],[92,40,215,281,408,67,535,120,657,671,141,149,175,178,186,187],[189,190,204,208,45,46,234,237,249,256,263,267,268,282,289,292],[293,295,103,315,364,365,366,377,401,64,107,417,421,422,423,424],[427,428,429,431,434,436,437,446,457,468,520,521,72,649,760,777],[782,795,796,797,799,801,802,812,813,819,86]]
def stop_d_7_0 : List (List Nat) := decS stop_W 186 [0x10997342f7d10297,0x834851042d73429c,0x269c107342569c10,0x4e734510c942d734,0x2a9f7d1073425101,0x42d7342524e10734,0x5105942d7345a910,0x44e73434e2510734,0x342554e107342510,0x3d10834243d10497,0x2543d10c98348254,0x59734251064e734,0xd251029834243d1,0x973460d510397346,0x60d25063460d5100,0x398342574e10737,0xc348251081c34251,0xc981c3425100981,0x71c3725061c34251,0x5049ea7342510e9d,0xea73725029ea7372,0x725039ea73421099,0x610ea8378250ea73,0x97342610ea73425,0x7250c9ea737250ea,0xea5973725a90ea73,0x8342f9d510737250,0x100ad7342f9510ea,0x742535d104b73425,0x510497372535d049,0x425104bdcd784e42,0x10297343a2510298,0x42104929e981a425,0x295a7343a2102973,0xa342104929834210,0xb2971a4210492971,0x3421492974210494,0x298342149292b779,0x2104929737421049,0x2983210492969737,0x1049298893421049,0x734210492977a342,0x425106a734cb2510,0x105a734210295973,0x7342514930d73425,0x4999734251ad049,0x732ad25104973421,0x10c2d794e4251049,0xa342510c2d8343a5,0xd4b71a42510c2d71,0x25149c2d842510c2,0x8343a5105a77934,0x3a251071a343a251,0x49843a25104b71a4,0xa91049879343a251,0x343aa910497343a5,0x6104973425610498,0x397343a2db107342,0x43a510097343a510,0x510879343a251083,0x7373a251073743a2,0x3a2510833a251069,0x97343a5a91078934,0x3a256108343a5105,0xa261073425610734,0x510e983426106343,0x43a25106ad8343a2,0xb4977a343a251083,0x3428b10497342513,0xd2d5a7fc42510497,0x1a3425105a834510,0x4b5a71a425105a7,0x7934251495a84251,0x5103b7342513b5a7,0x1073428b105a7342,0x8343a2510734258b,0x5105a7fc3425105a,0x5a7fc425106fc42,0x42db105a74a4e251,0x5a8793425105a83,0x73725105a7374251,0x25105a832510695a,0x83425105ae988934,0x10d2d87a3425105a,0xa42510d2d71a3425,0xd2d8425104bd2d71,0x25104b7793425149,0x734263d10497ecd4,0x4bfcd7b4e4251049,0xa342a91049842510,0x4971a42db104971,0xa2510496971a7251,0x4971a425a9104981,0x104926d71a42a910,0xa4217d5104981a42,0x51081a3425103981,0xa3425100981a3482,0x97d71a342510c981,0x1a42510497342510,0x8251071a42510397,0xc971a425100971a4,0x42510b5d71a42510,0x5106961a7251061a,0x5971a425a91071a2,0x4217d51071a42510,0x4971a4251097d71a,0xc4e2510734208d10,0x494b71a42510634,0x742510494b842db1,0x94b69772510494b7,0x25a910494b825104,0x26d742a910494b74,0x104924d74210494b,0x4963421024d6342,0x42544d04973445d1,0x497318d25104973,0x42513949831d4251,0x498342510d4e7793,0x25049d9779348251,0x909832510490a734,0x9104909779342514,917975793169226]
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 1420 [0x90f070125702017,0x692020217260101,0x15017190f219090f,0x1712071521525010,0xa50f181010171070,0x213290f390914013,0x1810301490101039,0x1013390f13023210,0x3030a90490f53d95,0xd490f0390f1020d,0x5320f10f910720f2,0x690ff9015f910150,0x4154515302391015,0xf420f104d91790f,0x41d9a90f990f1489,0xf0120b90f210141,0xfb90f990f890f1c9,0xd90f17c12a17cc90,0xc10103102ad90f10,0x3130501390f40137,0xe90f572790f57101,0x890f490f5310700f,0x1f90f515e90f313,0xf29520f060507c4,79392438807072921,0x960142a0f2902901,0xa0f19010290f600,0x90f194a0f3a0f041,0xf5a0f1a0f801902a,0x3410a9103700f6a0,0xf03a90b90fa920d0,0x150150c90f509720,0x8a0f01517a0f5450,0xa0f01517c1515305,0x2021010102a1019,0x910b517a0f513935,0xf10101308a0f1030,0x7410aa0f101049a0,0x18301017aa0f1010,0x318a50f105940134,0x410131304a72060a,0x10200a2024902692,0x4212102024712012,0xf031ba0f3101381,0xb14102a30cb301ca,0x610696040128710c,0x7a187130200a202,0x10ea0f1018203131,0x1b0f0b0f330d0369,0x3b0f1018740d7b2,0x30d301341018201,0xb0f4105b0f74b0f,0xb0f3590107a413a1,0x27b0f6b0f0d93101,0xf87b34ea0f08b0f,0xf413a140d4101a3b,0xd0650d325b0f9b0,0x70dcb0f014140696,0xf04b18cfb0f8180d,0x5b0f2820790790c0,0xfcb0f201db1c0f4b,0x31c0f069069600c0,0x6904167970d21369,0xdb069079280d60d8,0x902692024c0f3c0f,0x3695c0f03030d326,0x69215c0f2da0306,0x7c0f514906919814,0x903908c0f6391060,0x1ac0f9c0f0398903,0x9060610398060140,90521421972848744,0x60650d013693039,0x260694bbc0f3616,0x979190d260239326,0xc0fdc0f206907966,0x28da6902fc0f028e,0x7969a0d79b96989,0x1011a1b90fc0f792,0x1830201201350d03,0x11d0f74b0f013410,0xf7a08b0f2d0f8724,0x23d0f41207a877b0,0xaa350d03107a1d0f,0x9060232701203213,0x18307a877a04b826,0x90704d0f30317a07,0x4910412a20f2126,0xf1074010345d0f1,0x107309c30740106d,0x12419c4141030340,0x14a0201413a10414,0x28120204a04a0148,0x18133a21d0f02020,0xd93a0133a1830138,0x7108d0f31260d107,0x17410759019d0f0,0xf4a70d013403101,0x4a0bd0f10ad0f2cb,0x3104a0104a02080d,0xb0f408c0104acd0f,0x3a10b0f4108c24af,0x141d960d147a1041,0x1010141421041014,0x1359010134831010,0xd0f010d93101b0f3,0xd70d0105903ed0fd,0x18c010d93010180,0x14814a030fd0f183,72436994630752304,0xf14a101314a0e0f,0x101408c01010101e,0x2018102010101010,0x1a10413e0f242e0f,0x74aa0f04134e0f10,0x30714303075e0f10,0xc0f2079046e0f10,0x3020792020207e0f,0x8d0f13030128e0f,0xa287123022a2e0f2,0xf49d0f1369012492,0x1821692a23203e0,0xf1018769013b20f1,72973493699951648,0x3a140d4125c0f169,0xb1420128aa090241,0x1b0d101820413ad,0x12101c0d10102081,0x6902020da2013202,135810]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 193 [0x497793425149c98,0x9342a914976b4251,0xf4e7342a91492b77,0x342510aad7342510,0x910497370b250497,0x34273d10497340ba,0x1015e73425105e07,0xd83425100dd73425,0x10b0d734251049b0,0x834251049fa83425,0x100dd73742a91049,0x37251049b0d83725,0x49fa8372510b0d7,0x7893725049737251,0xb510498372a91049,0x832a91049697372f,0x1049889342a91049,0x342f951497342f95,0x49e9822d42510497,0x42f910497342a910,0x4987b34a9104973,0x251ab4977a342a91,0xd06342134d049734,0x4211dd0497342134,0x35e734251025e73,0x34283d1049734251,0x1055e734251045e7,0xe734251065e73425,0x28d1049734251075,0x73425102dd498342,0x51085e73425102dd,0x73425184d0498342,0x510cad7342db1099,0x1d7348db51397342,0xb10395973425039b,0xd7345103910d734d,0x250b1d73251039c1,0x10d7342db6107348,0x382510c1d7348510,0xb1d097342dad5107,0x34db105909734250,0x9c1d73451010d097,0x342db108c7325100,0xc9b1d734251ab07,0x734510c910d73425,0xb103b732510c9c1d,0x634227d10597342d,0x1ab010d734227d10,0x973451010d6a7345,0xd5103973436d2102,0x83436d5100973436,0x25108f0d34251039,0xd342510098f0d348,0x97f0d342510c98f0,0x1099bb73421024d2,0xbb73485139bb7342,0x3428b10bb7342610,0x10bb734a910bb097,0x42552d106a8342f9,0xead8372552d02973,0xd102959834251029,0x8342f95129734252,0x8c2973425108c29,0x795e425102973421,0x2946d834cb51046d,0x102946d698372510,0x59734cb5106a7325,0x48cb510734cb1029,0x2510834cb510c973,0x9737cb25107374cb,0x4cb251083cb25106,0x59734cb5a9107893,0xcb2510e9834cb510,0x2977a34cb2510834,0x2562d029734251ab,0x297342561029834,0x372d251029734261,0x106a8345138d06a7,0x2510296a8348d425,0xa73251029696a837,0x562d06a734251ab6,0xa83425fad06a7342,0x426106a734256106,0x6a7372d25106a73,0x4510396a730bd251,0x106a834510096a73,0xa73725106a737425,0x425106a832510696,0xa83425106ae98893,0x1bd02977a3425106,0x9734210992973425,0xd0295973a5e25102,0x8d42102959834138,0x9734251029b5e834,0x510c5e734258d102,0x734241d10297342,0x544d02973489d251,0x97318d2510297342,0x392959731d425102,0x983425029d973410,0x5102969837825102,0x9732510290a7382,0x510c929834102959,0x832510c929698372,0x1029734f2d251029,0x793421295976b425,0xd5e7342129592b7,0x7342512bd0734251,0x1029597370b25029,0xe7342510e5e7340b,0x13dd0297342510f5,0x734102994d597342,0x5137d0734251053d,0x9737421029598342,0x510299a83428a102,0x73725102953d8342,0x5137d0737251053d,0x97372510fa298372,0x2102959789372502,0x2983728a1029737,0x2510299a8372fb51,0x5983210296959737,0xec10297893421029,0x97342512930d7342,0x34d029722d425102,0x734210a3d2973421,0x2959e98342513b29,0x4210992959834210,57319210178931]
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 1510 [0xf2db10133a187202,0x91202821214211c0,0x9e0f18140149310,0x1f20f1019e0f0101,0x69069012ad0d010,0xf181016914d0d121,0x8201010390101030,0x1010401310710401,0x1015024e0f10ba0f,0x10be0f9910ba0f13,0x74010249be0f8192,0xf99101010104010,0x105051995e0f10ca,0xce0f19910ca0f199,0xf5cb1230f591010,0xe0d141cb41419c8c,0x10eace0f089ea014,0xea2ae0d49d0d0ea,0xf19c0f50ee0f091,0x898b01049ea10143,0x9e0d141918b108b0,0x921301032020e0f0,0x9fe0f397e0fad0f0,0xf169210f0f636266,0xa207942122f0f1f0,0x120120212492020a,0xd0f1870090090219,0x2074187018e0f20c,0x6a4010201692a213,0x1818101815140131,0x8142183040187818,0x1694b12020101014,0x7a182012124b169,0x3f0f099a20232101,0x25f0f32b34f0f20a,0x92134931090a3124,0x154520a20926f0f0,0x421249313f0f0917,0x12496f0f310aa092,0x9314f0f313401207,0x4217134930942124,0x929324215f0f0913,0x202296267f0f2623,0x6928f0f07f0f3989,0x9012af0f6b96f0d2,0x6292106f0d060103,0x31726af0f2612392,0x32723672321bf0f2,0x230cf0f702bf0f30,0x920a092aa2032737,0x10926a2092810900,0x920a320925c9020,0x2014902104902aa,0x212492a249cf0faa,0x4010280903a1249,0xa02aa2392610f0d6,0x90104901310130a,0x491df0f410201497,0xf0f1ef0fef0f4141,0x141202101414149f,0x92df0f87032320,0x2ff0f8201d03ef0f,0x2201f101f01d0090,0x20cf0f201604d0f,0x1909412392aa2692,0x131301f3534301f3,0xf3231239501f401f,0xa20a262501f1401,0x2020a1093262392,0x7601f2021212121,0x4106700954104139,0x30230201011d3030,0x49302801f02111d0,0x7901f30401071201,0x40730301401a01f0,0x1030132071901f41,0x910920120120137,0x2019216302121201,0xd26261926911d206,0x2121201d01f31d21,0x195917232693601f,0x1fe01f121d410953,0x31d710951997030,0x1011ff01f0400901,0x1f8590890102d950,0x11f339f01f090211,0x8689011f02311f62,0x2511f02b9411f11d,0x26411f211f05901,0xf02160b96111f0d9,0xda3010202693801,0x26611f10491b941,0x11f711f010890401,0x65941d0ac6060418,0x4160641089604010,0x17941791ac410519,0x271a104919414149,0x27232327b11f2131,0xb11f72c11f092131,0x1324902323027149,0x3120101012121012,0x3127213127d11f21,0xd11fbf0f7e11f012,0x901212010e11f249,0x99f11f21d139e902,0xf0f7012031d14653,0x3650415050502026,85903507760177712,0x1091328212092121,0x1f12149310913090,9553868334565634,0x3121014151d0131,0x21249010101251d1,0x1212121231212020,0x1f8513131502130b,0x3149150991024922,0x3014910149991491,0x91321f3101505102,0x1991750561d99179,0x5051991771d19917,0x1f41759621f19917,0xcb41ac901f5cb132,0xe9701414981d141,0x1d01070501f1821f,0x50991921f081d495,92773591670759793,0x41d5b21f709a21f1,0x921fc21f141621f,0xf0171d0501014505,0x51030104903b3a21,0x7692301415081d14,0x2a2322a21212121,0x2013201b40910971,163872]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 173 [0x3b29734213b29597,0xd342102959834210,0x1d77b34102959771,0x1029598341029599,0x734251006e77a342,0x51026e73425116e0,0x29734251036e7342,0x251046e73424dd10,0x66e73425156e0734,0x34251076e7342510,0x100973425dd10297,0x9634510590973485,0x109965d834544d05,0x7793425109983425,0x10999b73425b1099,0x9973742510998342,0x3251099697372510,0x1099789342510998,0x42109900d73d0d42,0x99e981b342109973,0x3421099e97342510,0x995a77a342510998,0x7342103b99734210,0x995bd73424bd1099,0x386e421099734210,0x10997342109996e7,0x42109965d7a6e342,0x995c73bc42109973,0x7793421099734210,0x421099734210992b,0x996963721099637,0x9978934210997321,0x42510e0d77a34210,0x69631d72510631d,0x31d451059631d251,0x4510da6348510da7,0x392b779348513973,0x734854a039734851,0x85103983485039d9,0x9697378510397374,0x9348510398385103,0x1039734856103988,0x3963486103973456,0x83481039aa734610,0x51039734851039e9,0x9838510390a738ca,0xd5103977a3485103,0x76b34251039834f2,0x25103986b4251039,0x7932510396987937,0x9598897942510398,0x41d1039879345103,0x73432d5103973425,0x5b503973425107bd,0xc8345103992d7372,0x39699b7342510392,0x598342510ba73250,0x58a1039837451039,0xa7342510393c8342,0x832510ba6372510b,0x25039737251039fa,0x9837510395978937,0x1039e9837258a103,0x6372510393c83725,0x39695973251b6e0,0x8325103969e98351,0x1039889345103959,0x451c6e05973425ec,0x59e983451ab03973,0x4510395983451039,0xd7342510d6e77a3,0x510397c73425039a,0xe734251039e2d834,0x103956d7342510e6,0x9834250d9097345,0x3426100973425610,0x90a734210aa097,0x9734854a00973251,0x4851009834850d90,0x6909737851009737,0x8934851009838510,0x6100973485610098,0x96348610097345,0x9834810aa0973461,0xa51009734851009e,0x9838510090a738c,0xc42561087a348510,0xa2d73bc4261073b,0x3482563d10834851,0x8251076b34825108,0x5c734256105c86b4,0x7937825108342610,0x2510879382510698,0x7934256108897948,0x4825108793426107,0x73482541d1081b79,0x256102b83485104c,0x5b5073426102b734,0x734825b61083782,0x82d3d51083425b61,0xf6e7342d3d510734,0x34825102c8342510,0x6109b838250699b7,0x6c73426109b73482,0x34825168d7348251,0xb256108370b82507,0xd108340b26107340,0x8251011d83482573,0x64a08348250d9734,0x7342564a0734825,55060042]
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 1786 [0xf30903013d21f03,0x91241012010904d,0xa12157526a102c91,0x2121261262991816,0x2121210121201218,0xa01212121212121,0xf10a0701371da030,0x3240d317a2132d11,0x31f52f21f572e21f,0x9131f57509570a0,0x1f5c953231f51493,0x4091431f099a1733,0x9531f3099af21f71,0x31f0991d095631f0,0x99a7140913430937,0x1414831f3eb131f0,0xa093931f531f59a3,0x32a1dc90aa31f099,0x3c9326a5030ac31f,0x21b31b6a723c93c9,0x23c931b0502021b3,0x11a149831f731f23,0xf30d87c93ebc92b3,0xf31f037b2e31fd31,0x141f57092041f303,0x341f575095241f72,0x90a441f099a09309,0x326a50541f32a1dc,0x31b6a723c93c93c9,0xf2323c931b050202,0x72823c93741f641,0x2a41f941f30a841f,0x32b41f32f31f037b,0x520e41fd41fc41f2,0x5c953023287c9232,0x52b52505c903f41f,0xf7051f52c95c959a,0x1d095151f099a141,0xf50e90f9a641f099,0xa2be991dc41f0251,0xb451f591de9351f9,0xeb09341f9a32be92,0x3b9aebd41f0741f7,0x507be41f3551f59a,0x3ebc92b052351f52,0xc950502bc92023c9,0x10159101591281eb,0x651f0202e11f10a0,0x1f83951f851f751f,0xd51f02c51fb51fa5,0x61f3061ff51fe51f,0x1f2372361f261f81,0x3761f661f7561f46,0x61f3232961f0861f,0xc1db1d461f2b61fa,0xf2323071ff61fd1d,0x20651f171f230561,0x1f202751f271f070,0xf3571f661f471f37,0x871f771f761f0671,0x1f070e1d307b1d09,0x303c1d03861f03a7,0xfe1dd1d961fb71f0,0x371f70202851fc71,0x1d769e71f32d71f,0x323081ff71f0f61f,0x271f020951f2181f,0xf381f82281f3471f,0x1d06920da692481,0x581f0171f071f232,0x71f3a71f671f681f,0x881f781f32c71f0b,0x81fb81fa81f981f2,0xa51f2690323d81fc,0x3b51f181fa61f020,0x2c51f80381f8302,0x81fb61f481fe71f2,0x9910710841f3590d,76481002080998431,0x101a310a41f31359,0xc41f413f81fe81f0,0xf1db1da60f4091f1,0x1dfb41d41f415950,0x41e30f1a1e41f41c,0xf30f13a120f1dd1d,0x4d9e21f17a10412,0x91f3091259a54712,0xf51291f51f21f312,0x1f491f5093431391,0x91f5310493131359,0xf41491031f410144,0x1313993091545591,0x2d51353431131f09,0x1f321205b5231f30,0xf55b502d535c9557,0xf0491c95c95c9691,0x31f231f104131691,0x201791fc9341493,0x1545a94d91051f41,0x771f55b4145431f4,0x1f55b502d55bbc50,0x91f512d509a91f99,0xc91f502d5e9bc50b,0x90f5bd91f512d509,0x2d091f0e9871f07f,0x9e91f5be9391f5b1,0xe90a1f0912df91fe,0xf1bc251f99105a9,0x351f531f515a9523,0xe1d4515451e91f51,0x5322d50f70ff1d5,0x371f91f991f01017,0x631f431f1041022d,0x410514535054a91f,0x2a1f140a1f1731f,0x54b91f1451f41503,0x3103130599959099,0x1831f41590143101,0x1931f41422d13a14,0x9010130a00a054d9,0x13433a0149149140,0x45371234931092b3,0x134931a31f091715,0x1a1d313401309343,0x1f41014094010493,0x71346a7b741491c3,0x8210104931313092,0x23a1f32606020202,0x1f20206928202020,0x20210a903287284a,0x252d42d0132d0704,0x39a1f01062d3201,0x30303172d0700c3,0x1f42d7692d0c182d,0xb1f0b1f07a2d32ea,0x52d32d069b2d3231,0x692d2dc2d823b1f3,0xb1f0232020232020,0x82d372d62d7b1f6,0x1f29b1f8b1f3292d,0x2ddb1fcb1fbb1fab,0x850fb2d1da03123e,0xd2da2d2180c2d830,0x819836282131e2d6,0x120c1f8692fb1f62,0xc1f6515910c1f030,79395334168598801,0xc1f03c1f2959011a,0x11a291a302981014,0x3793c1f1c1f60560,0x96c1f5c1f01981a1,0x81907924c1f2c1f1,0x14b1d08c1f7c1f19,0x1f0e91ac1f290f2d,0xf1c1d591014141bc,0xd1d1d4141403bcc1,0x2db101411adc1ff2,0xc1f2ec1f4141f61f,0xf071f2db0d1f696f,0xf1920dc1fcc1fac1,0x1f2692d1f26921d1,0xdec1f1403019283d,73205509174596355,0xd1f010101d91fc1f,0x6026121203d3d1f0,0x1f20282020213202,0x1f65353026d1f017,0xf9d1f290298d1f7d,0x1fcd1f293bd1fad1,0x8917d1f1939414dd,0x1f19393260196360,0x92602fd1fed1f08d,0x368909d1f290e1f3,0x689ad1f293932296,0x2610696039121263,0x9490e1fbd1f14010,0x353991e1f6392902,0x9041433e1f2e1f65,0x19fa712e1f193901,0x2193919202089392,0x1f63919391971939,0x905e1f4e1f39193e,0xe96e1f0106e1f290,0x29061018e1f7e1f0,92853699254776335,0x47e1f19010ae1f29,0x1906be1f0694141,0xf39ce1f0698e1f19,0x4fe1f0219ee1fde1,0x420f01d9be1f1391,0x401d9fe1fae1f14,0x1c229d9501012c1c,0xf1f3f1f73922f1f4,0x9820239720202024,0x246f1f595f1f282,0x8f1f3927f1f3982,0xf1f832d29f1f392c,2879994]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 169 [0x254a06a734264a06,0xd834824a0aa734,0x254a0e98348254a0,0xa0638ca254a07348,0x38254a00a73ca254,0x8254a083254a00a6,0x73475d2561087a34,0x56dd1083475d2610,0xe734826dd1073482,0x2510e4d734821007,0xd9738251090d738,0x83825069d9737825,0x2610d973425610d9,0xd738250d9e3d734,0x82560d9838250d99,0x60d97342560d9734,0x96a734260d963482,0x48250d9aa834250d,0xd9aa634820d9aa73,0x81b348250d983420,0x250d97348250d9e9,0x9738250d90a738ca,0x7425610834250d95,0x4261073748261083,0xa1083748210aa837,0x83485109a7348258,0x2a251073482a2510,0x3c834251016d734,0x3782510fa8348251,0x8256108893782507,0x8261073725610737,0x8210aa7372610637,0xe98378258a10837,0x7378fb5107378251,0x82a251083785109a,0x25107382a2510737,0x16d732a25106372a,0x782510c0d8372510,0x80d0737825103c83,0x98325180d0638251,0x2561069738256106,0x6106963826106973,0x9e983821069aa732,0x51069c0d83825106,0x1088934256108382,0x8934261078934826,0xec10889348210aa8,0x348f3d2510834825,0x5178d7348251a3d7,0xd834f1d261073482,0x8251ab7348251095,0x251083482513b734,0x342561059871d348,0x10590a7342610597,0x1081948256108325,0x1948251071934825,0x610b983482510ac8,0xa83467d261074825,0x42610aa73482610a,0xd83d0d48261083,0xb348261083482610,0x561083482610e981,0x83ca25610738ca2,0x56100a83a5d42561,0xa734256100a8382,0x2d34256108325610,0x61083425610c0d80,0x8348256108342f95,0x56100c8342eb5610,0x10834256105a8342,0x561061d8351d4256,0x1071934256108342,0xc819425106194256,0x25610b973425610a,0xd73d0d4261074,0x981b342610734261,0x42610e973425610e,0x6108320d42561083,0x7a342561087b3425,0x6100c83482eb6108,0x108348210aa73482,0x261061d8351d4826,0x1071934826108348,0x3482610ac8194826,0xca26107482610b97,0x4261073ca2610638,0xa73826100a73a5d,0x7326100a6342610,0x2610c0d702d34261,0x61077a3482610834,0x10734826107342f9,0x73426100c7342eb6,0x1d4261073426105a,0x610734261061d735,0xac71942610619342,0x742610b96342610,0xb3426107320d4261,0x50c6d77a34261077,0x7382510e6d73482,0x2d8251073482562d,0x6a734210aa6a737,0x325106a0a73ca251,8234333262088]
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 2463 [0x2892832d271f2020,0xef1f2df1fcf1f820,0x2f28102f002fff1f,0x2ba0590890102820,0x99302f8010890390,0x59ba47f1f1cc0292,0x9059402f48f1f140,0x2f89baf1f03f1fd,0xcc025a2820202593,0x10ba0ba28402fcc2,0x9299099bf1f04f1f,0xf29ba4202f129929,0x60892141c0290540,0x2602f392c0502f67,0x392702f19b96090f,0x9298901d91089391,0x906906229d950398,0x1059062922960293,0x292101702f0502f,0x3d13d0295902905a,0x2940601070f01012,72532787612025488,0x901170fc02f29029,0x2fe02fd02f029402,0x193901270f0101f0,0x190190101013d606,0x6890b0d1e02fa02f,0x19019023d19b960,0x190f02fb02f19019,0x2f029112f012f20,0x1312f212f05a029d,0xc02f02981370f010,0x12f412f029059029,0x12f3901070f01015,0x1912f812f42ddc26,0x12f212f019019010,0x42d371f20202124,0xd2b12f1a12f2515,0x12fc12f28198202b,0x52d2e12f1dc0890d,0x1901902022ff12f8,0x20190512f312f190,0x198202852d471f20,0x2f322f222f122f28,0x12c1c04028192842,0xc10b0dc41c02d950,0x41812100b8042c0d,0x1522fb0d1d91c12f,0x1d91d12f4622f010,0xb00bf12f812f05a0,0x912f0590a40f2180,0x516410102101022f,0xfa19b941822f722f,0x81989a22f696922f,0xb22f0190b90262d1,0xb919062d671f819,0x8919b91988919202,0x2fd22fc22ffa19b9,0x691920190f22fe2,0x193cb919032ffa02,0x32f014902614132f,0x2f010722f6146012,0x32fa22f01014992,0xfb22f8295a018298,0x52802905a0102232,0x29ba295a8ccba290,0xf29ba332f1722f5a,0x12029ba290ca0a40,73184604657458082,72700814030750511,0x2911a132f14632f,0x832f0732f15929e9,0xf0740ff2d0c5e1d1,0x2fac1b32fa32f932,0x29d32f0290ca96c3,0x294f32f740fe32f,0x42fa02f397d1f029,0x13d142f7390740f0,0xf1721d39050a0f39,0x67e1f898d1f39242,0x2f342f101039932f,0xea4642f1542f444,0x2f393c3919742f39,0x9b42f0a42f942f84,0x2f390a32f8b02f08,0x2fe42f72d0d42fc4,0xf03c023d19052ff4,0xea252f01a0f89152,0xf0732f1972d0a71f,0x98e1f352f893cac1,0x452f390eab32f89b,0x752f652f3c552f19,0x90a52fea952f852f,0x193c0ea0eab52f01,0x610390890396c52f,0x52fe52fd52f0c32f,0x2f6142902901401f,0x162f062f742f1034,0xd262f842f1401029,0x3de933d290502933,0x2fe42f942f33d293,0x9362fe9d52f41da5,0x90290290101462f2,0x29062fb52fa42f02,0x52ff42f8295a6010,0x8cd1f029462f029e,0xf142fd32fc02f05a,0x29462ff52f09b052,0xf2905295a562f0ec,0xf5a29ba5a295a832,0x9b29162f662f1342,0x29ec4140290ca029,0x11f9b02a0f5a762f,0xaecbc1f0ca862f0f,0x32f5aba9e1fdd1f5,0xeca62f962f9b0cae,0xa0ca0290ca262f9b,0x4010c62fb62fec0c,0x4105ae62fd62f010,0x52f1594290290290,0x914f62f0160562f1,0xf02980762f1c52f2,0x2f072fd02f0591e1,0x98590810f0990617,0x290072f659995909,0xf272fe02f392e1f0,0x31d6056396360810,0x3e1f6891372f393,0x8b4572f1472f436,0x72f0b908672f68a6,0x72f6f02f089772f1,0xa72f88a82d0972f8,0x71f8bb72f0b989b9,0x72f898acc1f82d0b,0xfe72fd72f8a608bc,0x6890608b0082ff72,72409507435221088,0x2f15914672f15914,0x141932f1989140a7,0x32f19896196182f4,0x1f0282f19fa92d1a,0x9202079dc1f92dc7,0x79382f192b32f198,0x190202582f19482f,0x141413ac32f14190,0x2f29401d9182f104,0x6029a40f14282ff3,0xf682f20602601010,0x41b401882f028782,0x9009010149882f1,0x1d9a82f1400943d8,0x3d064162009017a0,0xfb82f602a82f8264,0xf5f1f10101690c82,0xe82f511fd82f2a12,0x9159092ff82f0b1f,0xd71f4791791d9217,0x15912f1f59ea1f4a,0xc90d272f042f612f,0x392f292f311fa0df,0x1d9492fea1f3a1f2,0x9ab479692fd9592f,0x2f6f1fab1d917915,0x992f1b1f892f24b1,0xc92fb92f0890a92f,0x6b96f0d2d82fd92f,0x2292fdc39092e92f,0xa2f6202390200d63,0xf263390930932620,0x2f019394892f1e82,0x601906b91960231a,0xc12f391963197f1f,0x906793a2f2a2f632,0x49d12f8f1f4a2f07,0xf3f1f6a2f5a2fb2d,0x60264c362492f812,0x268a2ffa60505032,0x1a2992fd9f82f260,0x39a2f395a2f62602,0x2f4f1f64c360b921,0x196a2d00d2592f91,0xaa2f8198c0d16186,0x21281981968113d,0x901010a2de71f202,0xa92f1092f2021901,0x96a2f2a2f202c0d2,0x7923a2f421ba2f3,0x2679261ca2f0d1f6,0xa2fda2f396926921,0x2ab1c39fa2f6362e,0x242f19891394c636,0x1791b2f0890b2f10,0x92b2f1372f891939,0x37a4b2f0793b2f20,0xb96b2f13165b2f39,0x61797b2f8360b919,0x2f79179b9198b2f1,0xf4aea2f12ab2f9b,0x1fd01f101f8f0f3c,0x1fbb1591590b1ff7,0x1f472f542f4e1fed,0x94b2fbc0f1311f51,0xb82f682f4a79d91d,0x2fdb2fcb2fbb2f6b,0xa1fab4a179eb2f9b,0x479190d79190d213,0xf081f201f4c0f242,0x1f2b2f0b2f10d1b1,0xb2572f642f5e1ffd,0x2f28b2f6b2f3a7a4,0xc2ffb2f8ac82f78,0x961c2f1989192603,0x66962fb2fbb2f81,0x190203c2f622c2f6,0xf619632196260286,0x1f36196190c2fcb2,0x29b2f793926079ec,0x2416796062794c2f,0x9620279019020641,0x72f842fb2d181f61,0x81a136149ab2f796,0x4c2f0212165c2f19,0x968a198a11a41602,0x1f6891b42f198961,0x98926c2f3919fa6b,0x619fa7b1f1772f1,0xcf1f210601039069,0xb9028b1f17c2f019,0x19df1f28c2f6b919,0x22fef1f19b99b1f1,0xac2f9c2fab1f7911,0x4a281f06cc2fbc2f,0x2fff1f9f1fbb3b1f,0x2f222fe12f012f60,0x21292fe82f872fc4,0xdc2fbb1f3b1f4a1f,0x2f0d2ffc2fec2f6b,0x2fbc2f3d2f2d2f1d,0x2f002ffc4a2f794d,0x26d2f5d2fcb1f132,0x2f112f102f210dfc,0x24892f972fd42f42,0xf8d2f27d2f8adb1f,0xc2f6f12faf1f09d2,0x81f202025c8c2d2d,0xfb90fa0fa028c2d3,0xc2f2b96020fa0bd2,0x9287d2f5d2fec2f9,0xf2fc2f6cd2f0890b,0xbf1f0b9025c190c1,0xd2d20d2f100d022f,0x1981981982868198,0x19828198d2f1d2f8,0x21982819823ddd2f,0x90190d2d481f2020,0x2d2fac2f20201901,0xed2f08909d2f6d2f,0x93d1f84fd2f2bc2f,0x26790192020e2f8b,0xc2fa72f152f21926,0xa19b9e2d119202fc,0x2892026926901908,0xb72f252f1e2f219,0x192b96da26922e2f,0xda2fc62c08923e2f,0x1f581f202025c8b9,0xf4e2f0352f19896b,0x26e2f19219025e2,0x8e2f7e2f19202019,0x97b1f681f1989792,0xe2f89c72f1989198,0xfbe2f8243d0ae2f9,0xee2fde2f30792ce2,0x920208b1f781f690,0x2f619b9fe2f19891,0x19020691921f2f0f,0x619023f2f1922f2f,0x7925f2f4f2f19202,0x2fb919b99b1f881f,0x1fb919b9197f2f6f,0x6d1f1d1f79ab1f98,0x2fbbd72f652f2020,0xf53d791901907938,0xf2f6b0202794a9f2,0xbb53d7919619679a,0x2e2f3c0f5a0f190f,0x4a1ffca81f4a101f,0x2f7c1ffb1f6bbb1f,0xbbef2fdf2fcf2fbf,0xbb4ade1f9e2f4e2f,0xbbe72f6b752fe22f,0x2fdc0f4a003fff2f,0x4a796f2f0f2f6bde,0x303f203f4a6b103f,0x19020503f403f6b,0xfa0d7953d6196202,0xdf72f852fcb1fb81,0xc0f6a0f210da0d53,0x28adb1fc81f201f4,0xfae2f5e2f10d8c1f,0xa952ff22f10d2ee1,0x8aee2fec0f2082f8,0x8a2603f7f2f1f2f,0x603f103f6703f198,0x2029f2f02803f028,0x9192020e2dd81f20,0xa208a198aaf2f19b,0x9606b92f06039298,0xe92f061039062922,0x1011f0f01f293926,0x1f29590229d95010,0x622960101411f021,0xd9026104010d92f,0x9010602160b9605a,0x14160a2f145c4c25,20]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 232 [0xaa0a8348210aae98,0xd348210aa8382510,0xa0a738ca210aa777,0x83210aa0a638210a,0x50a0d77a348210aa,0x1083485107c73482,0x7dd251073487dd25,0xe2d83425108dd734,0x1b48251083482510,0x1081b3825100a87b,0xd2510802d1b4825,0xe73470d251073487,0x85d2510834251017,0x9838ca2510e98348,0x25188d73825100ae,0x10834825198d7348,0x2510c5d83482583d,0x1d7348251e0d7348,0x4d8251073482518,0x5015d73825100a73,0x7348259dd1083482,0x21027e734829dd10,0x4d7382514d107348,0x82564d108348250f,0x37e7348264d10734,0x38251005d7348210,0x516c09734264d106,0x7bbd342510098342,0x13b0973725009add,0x7fc3425100983425,0x8d105a7fc4251009,0x12d3425105a8342a,0x7e09734a910095a7,0xa8d1059097342504,0x97325100957e734,0x4251009834251a3d,0x73428b10b8d767e3,0x5909734a91009b8d,0x40b258b108348b10,0x8b107374258b1083,0x83258b106973725,0xd28b1078934258b1,0x734258b1059834f1,0x8b10e983428b1059,0x320d4258b1083425,0x8d0977a34258b108,0x4f2d510097342518,0x97bdd3425100983,0x72510098bdd42510,0x2d325106909812d3,0x988912d425100981,0x1009812d34510590,0x251e0d097342577e,0x973432d51009734,0x45108c09734510da,0x92b7793451c90973,0x4510c90983451c90,0x909737510c909737,0x4510c90983510c96,0x834510c909e98893,0x100987a34510c909,0x6b425100976b3425,0x6909879372510098,0x9425100987932510,0x8793451059098897,0xcbd7342541d1009,0x734287e510734251,0x92d0973725b5009,0x7342510092c83451,0x68d0973250699b09,0x8370b25009734251,0x911d8342573d1009,0x42510cdd73425100,0x100983401d251073,0x74510590983745a9,0x93c834258a100983,0x72510cdd73425100,0x1073701d25100983,0x2510fa0983701d25,0x97893725009737,0x3751059097375a91,0x9e9837258a10098,0x72510093c8372510,0x909735a910690973,0x106909e983510695,0x889345a910098325,0x1009889345105909,0x4597e100973425ec,0x9e9834f95100973,0x45a910098345a910,0xd83425178d0977a3,0x1ab0973425100995,0x71d3425100983425,0xb00973451ab59097,0x34513b590973451a,0xe9871d3451059098,0x1059098345105909,0x7342510ddd77a345,0xa0d09734a7e2510,0xd8345107c0973425,0x10b7e734251009e2,0x9834c7e251073425,0x56d0977b1b425100,0x3425198d09734510,0xc5d8342583d10098,0x5181d09734251009,0xc8793425108c8342,0x725108c737425108,0x108c8325108c6973,0x425108ce98893425,0xa2d77a3425108c83,0x563d10c9834510c9,0x976b342510c98342,0x72510c986b42510c,0x87932510c9698793,0x10c98897942510c9,0x541d10c981b79425,0xbd734510c94c7342,0x725b50c97342510e,0x99b7342510c92c83,0x4251a7d073250c96,0x99a734258a10c983,0x42510c93c834510c,0xfac9837251a7d073,0x8937250c97372510,0xc9e9837258a10c98,0x37510c99a7372510,0x69e98372510c93c8,0x25ec10c9832510c9,0xa0d734251d7e0734,0x4510c97c734250c9,0xe07342510c9e2d83,0x42510f7e734251e7,0xa2d734258da91073,0x4251008e7345a910,0x2d5973418e251073,0x342528e10734510a,0x1048e73438e25107,0x734263d105973425,0x51059734f2d5a910,0x7342558e10734f2d,0x25a9107342510edd,0x1076b425105976b4,0x2510edd76b4268e5,0x5c8342578e1076b4,0x251088e7342f9510,0x50679432d2510734,0x73725104c7897972,0x510d5d732510694c,0x77942510e5d77942,0x1da910734251098e,0xb8345a9104c73424,0x510a8e7793425103,0x59734b8e25107342,0x42510b5d7345104c,0x56d71b425104c779,127149328]
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 1583 [0x1994c31491479401,0x414149140a2f000d,0x2180b302f0b90601,0x121210995c000d60,0x33929013a1491419,0x29631c2f1a2f6535,0x2c2f062939010414,0x6b90293929014296,0x636b929392632963,0x2610696039121229,0x3d091493c2f14010,0x24a03f11a24c2f16,0x1b03fc0d2a2f1593,0xd903d3a2f15963d0,0x90522f39ab4c03f1,0x79c03fb03f6ab367,0x627939795d1f263,0x791692f2679a03f,0x22f4026106960391,0xd9d03f3a144a2f06,0x1495a2fd9402f3a0,0x506a2f15949d03f0,0xc2f1055910101029,0x15803f159fb01495,0x295a060263d0120,0x5a290101bd2f8a2f,0xc04c105906011a29,0x2f9a2f0402921015,0x6159229d950101cd,0xb906b929590160b9,0x2960293906906229,0x9590295902902902,0xf0101dd2f0aa2f2,0xd2fba2f0402901b7,0x79159229d950101e,0x105901d921079ab1,0x6210d92392f61790,0x6292106010390690,76049975031694736,0x2173d3090a918121,0xa920d073d340f03f,0xd50f10a9103f03f,0xa18747a10aa09313,0xa02421270013f307,0x72367202320da20a,0x13273113f7023032,0x90013f3210690103,0x13f102720113f206,0x3f71249149303122,0x413f3213f7430131,0x13f04147513f1017,0x413f031401737376,0x103206902713f712,0x1231232320201203,0x87fb1030a9307813,0x90813f4015930fb1,0x21202102813f040a,0xf702913f32307217,0xd83da13f461f2a13,0x661f0561f23a3d93,0x383d7e13f761f032,0x1f93d303861f0b3d,0xb61fa61fb3da3d96,90916571853565873,0xf0a90c3d83df70f,0xc3da3d0c40f93d71,0x40187202102d40f1,0x31d3d32327d3da93,0x323f0a9353413a96,0x23fa930d97423fa9,0x30341363423f7213,0x410a940213f1035,0x3fa90e9a970e973d,0x10523f7202021052,0x623f2a92a9287213,0x23f32352012723f1,0x13f4921623f34918,0x40410202823f0313,0x7a9307410a907a9,0xa96c0a909a1fa96c,0x6ca90105e13f9a1f,0x923f6ca96ca96ca9,75193338138960447,0x9c5a90a901595414,0x813f4a9290c413f1,0xdb3d0c5a940a60f1,0xa90f3de3d3a60fc3,0xd3e971923f739717,0xf71017e23fe907e3,0xf10140f3d3701a23,0x3f3a90a97613f513,0xf23f140a90141e2,0x7313635a9414e903,0xd1014730173103b0,0x3f410f3d13033fe3,0x2da327230a033f71,0x202023da2723120a,0xf009202104120920,0x73a0910aa3072801,0x5741367232a97218,0x187410270413013,0x712133f094123272,0x1a10202021087013,0xa13f241412133f02,73923484883095562,0x3f80904100910094,0x904100908009023,0x9104101b233f410,0x1c9012011a062032,0x3d014041c98011a8,0x3d0593d0140504d8,81138731964237018,0x106a02433f018202,0x533f51096533f505,0x3f50633f50935041,0x1510535410966a63,0x5491501241c95105,0x104020c95018506a,0x295733f050510510,0x233f152950505059,0xf04db3d54515415,0xf150154105095005,0x501833f6a505733,0x3f05050105105041,0x501405415050583,0x935416a60918109,0xa10f6a04009016a0,81929325323034928,0x2013132109301021,0x8101610401010101,0x1601016c90123010,0x1010184c91013026,0xc910130c9933f010,0x901a0101010a33f1,0x302610101010101c,0x933f51604c91c912,0xf1d1210101301032,0xf1b33f404dc3df2d,0x101591014012ac33,0x1b33f341350f1810,0x2121214212c33f14,0x2101212121212121,0x7a0121020107a121,0x481010101016a109,0x1010433f03d14181]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 127 [0x8e1077942510e0d7,0x7342510d8e73425c,0xd2510734208d1059,0x8332d25106973732,0xd1073432d25fdd10,0x3425e8e1073425fd,0xd25107342510f8e7,0xf5d4251093d734fb,0x93d0cd7f5d425106,0x73725093d642510,0x725092d63409e251,0x5119e07372502c63,0x9e73425101cd7342,0xd425106c73425102,0xc2cd706d42510606,0xc7372506c6425106,0x5106c597345a9106,0xa90634251039e734,0x6370b250597370b5,0x725011d6370b5059,0x9e0734273d105973,0x3425103cd7342514,0xd07342510edb7d08,0x4251059e734251b7,0x69e7345101ed5973,0x34251079e7342510,0xd251073425102ed7,0x83425a910dc834c7,0x21d734251021dfa,0x83474d2510734251,0xf95108342510fa59,0x7374251030d83742,0x8aa9107342510d7d,0xb08345a9109a7342,0x7425103b8374251a,0x251073425103ed73,0x7345109a5973455d,0x5105ed7342514ed0,0xd0734256ed107342,0x425108ed7342517e,0x2ed7349ed251073,0x737c7d2510737251,0xa910dc832510dcfa,0xc73258a10dc73725,0x10fa53d832fb510d,0x37251021dfa83725,0xfa6cd837251021d7,0x74d2510fa8372510,0x16d83774d2510737,0x1025dfa8372510fa,0x83725a910fa83725,0xfa9a7372510fa59,0x90737250d5d63251,0x937250597893725a,0xf9510737250e5d68,0x7d737251030d7372,0x22d725106372510d,0x9109a73728aa9107,0x3b737251ab07375a,0x725aed0597372510,0x251073725103ed73,0x737fb5105973755d,0x8a109a7375109a59,0x9e737abd25107325,0x7251047d73725108,0x5ed7372514ed073,0x737256ed10737251,0x51081d7372510e0d,0x6d73725184d07372,0x72517ed073725106,0x251073725108ed73,0x732f9510697379ed,0x510696325106930d,0x973251ab069722d2,0x10e0d697325103b6,0x973251081d697325,0x66d697325184d06,0x7347cd251073251,0x42f951083499e251,0x78934251030d8893,0x251ab08342eca910,35124]
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 1321 [0x42101212e30f181,97126528408748289,0x2107912130202321,0x3f29390101242121,0xf1483012866906d3,0x3f3a484f33f18e33,0x10f9d3dd33f04904,0x49043f4f33fe33f,0x871414f949410f91,0x410f949143fd3d02,0x10f91323f491f049,0xf591f141414f9494,0x51090633f423fbd1,0x43f3092150a30a02,0x410d931091071091,0xf0343f18243f1090,0x901a3180f109180,0xf90e50f3131443f3,0xf343f243f10543f,0x173d6e1f03443f45,0x3f643f09450f10f9,0x71490910109f9174,0x313109643f109009,0x1e90109743f17149,0x1e912ae9643fd0d,0x12ae9012a1e9012a,0x912a843f743f51d,0x2a0f20f1523fae1f,0x392843f183012101,0x3f15021213910b01,0x8717071272391494,0xf040101302012121,0x490298101b43fa43,0x43f1302c43f01229,0x20b12313550f13d,0x20200b1299172315,0x5010a01200920120,0x16e43f196142d43f,0x49103053f2f43f5,0x2a1c951515232021,0x51991823f50e43f5,0x5153149151515149,0x14151515105053f1,0x1049158282104910,0x1f1810181018153f,0x1010101090202022,0xf313402510101010,0x203040104951253,0x9107101812101502,0x2901019917150509,0x101453f353f02940,0x14295a029029553f,0xf540f9031f907f90,74120215390389843,0x17ca853f550f1ca1,0xa171f917171553f7,0xa0f905aca01853fc,0x3fca0f90f90f910c,0x91761d9917591095,0x561d991591761d9,0x3f19917321f19915,0x3f09505929b53fa5,0x59a95c53f0a950c5,0x3fd53f0a94010a90,0x5014a9380fa901e5,0x3f029832ff53f991,0x5910063f09502906,0x63f263f09163f5bc,0x3f463f1d53fa53f3,0x63f230f663f15956,74592350869915911,0xfb53f71d0f90e9bc,0x63f0f90f90f91163,0x91042a4f9863f417,0x3f963f54f9b33f4f,0x141541e3d51e0da6,0xacb63f9c15149154,0xf3d22d81d415c63f,0x4f9d63f41415141,0x8a0f3945c33f4f91,0x9463f753f57e9390,0xf39963f6e91e63f3,0xf739f63f03989252,0x373f1273f173f073,0x40473fe9414363f,0x63f07410573f1071,0x14363f50a63f3035,0x1591515663f19915,0xf50f63f52a1591e9,0x514951991853fe23,0x951571673f515151,0x9763f10473f59910,0x40090673f1515019,0x3f80910091010910,0xf10e9091040090b6,0x40c63f3090410773,0x5401010912a0109,0xf0821f1091010101,0x9101091991009873,0x921f109109141d0,0x1010101010101991,0x71d1991515199710,0x91f9833f062fa21f,0x52914d1673f51519,0x14d2914de914d290,0xa862fe9b21f1973f,0x10a907a940414295,0x1b21f097a930a904,0x953fc21f10910999,0x5101045010915199,0xa73f710401050510,0x990750504010e951,0x10151991050b73f5,0x4010710101014015,0x9159515915910101,0x591591010140591e,78829868758144401,0x1591010710101014,0x533b6059c73f6396,0xb689b72f61d73f39,0xb130734107341433,0x106a101090090813,0x101010934103b340,0x1813b1510101310,0x73f04863f2940101,0x963f14528404294e,0x2141214156f73f19,0x1033f505f73fa63f,782743192901]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 77 [0xa9e07893425103b8,0x73425108cd734251,0x510cc8342f95acd0,0x8342f950cc7342f9,0xcd5107342f9510e9,0x42f9510b2d832f9b,0x510832f9510b2d73,0x51030de987a342f9,0x77a34251030d8342,0x51087d7342510bed,0x722d42510bed7342,0xe0d722d4251087d,0xd42510a3d7345a91,0xdb9e7ced425106ce,0xc4251059742510a3,0x105a834251ab5a7f,0x595a91d871d3425,0x834251ab0e983451,0x2d05977a34251ab0,0x372d251059734256,0x5106a8342513b6a7,0x10596a91d871d342,0x83bd3425103b8345,0x5103b83425103be9,0x34283d105977a342,0xc9e7342510ded598,0x342510ded7342510,0xd9e0734228d10597,0x7342510e9e734251,0x66d59734510e0d59,0x734f9e2510734510,0x51eed07340ae2510,0xdd7342510fed7342,0x1eed07c7345107cd,0xc7345107c8dd7345,0xae2510734510fed7,0xfd7342ae25107341,0x251081d77b425100,0x9d7342513ae071b4,0x425104ae7342510a,0x6ae7345ae251073,0x73425107ae734251,0x5109ae73425108ae,0xae734251aae07342,0x5c8d0cae7342510b,0x34251c8d0e7d8342,0x10dae7342510e7d7,0xe7342510eae73425,0x25100be7342510fa,0x1fd83425101be734,0x5101fd73425184d0,917340635951938]
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 764) (nx := stop_x_6) (decH stop_P_7 511 [0x4540c63f4141541,0x90d63f5045083f34,0x8923912392750f23,0x2592183fcc24239,0x73fe63f2395373f6,0x2383f283f391519d,0xe2fda2f2a00ffe0f,0x1b421212d9521211,0xf2850f2621497914,0x6d925183f29b6483,0x2583f32612626b92,0x73f683f2619159c9,0x2150f0f0f2783f63,0x2f2fa2f121259259,0xa1491914c921213e,0x2121218121021211,0x13a1212121212121,0x4183010348312012,0x2883f0101030382,0x2120941983f24109,0x83f0101010102104,0x82f410903043d098,0x16941a83f7a13a1a,0x104917b012041f6a,0x400920401584901a,0x2102010121010181,0x1701013101818181,0x2960669062939010,0x3401028109283012,0x130304010498100a,0x60391009106a0704,85674225312541743,0x740104931a1d3134,0x21092874b8669060,0x810920133f63d141,0x3a009a20f80a302,0x742840418243a204,0x830121016a08716a,0x2105989925917101,0x24b83f1602162199,0x8121830712761216,0xa10f82101013021,0x2721279150212101,289]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1157 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[116,135,136,119,104,16,8,61,0,91,143,54,101,79,102,58],[82,13,4,98,111,75,39,109,65,62,40,21,38,11,7,117],[12,209,211,60,15,6,76,14,94,2,37,53,124,57,22,20],[24,99,23,108,96,25,134,17,74,49,196,41,458,45,46,83],[207,208,210,242,244,257,259,260,308,3,395,539,540,55,63,27],[85,50,10,194,200,201,202,203,204,205,206,229,230,56,392,466],[644,645,646,647,653,656,31,51,32,42,5,92,222,256,258,265],[266,267,268,269,270,271,272,294,429,450,453,454,457,459,460,461],[462,463,464,77,692,71,791,792,806,827,844,894,81,106,26,1163]]
def stop_d_8_0 : List (List Nat) := decS stop_W 58 [0x1029834259c10498,0x4259c1039834259c,0x10098348259c1083,0x4259c10c9834259c,0x42d73425f7d1073,0x83425103be734251,0xc105983425a99c10,0x7342543d10734259,0x34251073460d2510,0xea834251049ea81c,0x51039ea834251029,0x983482510ea8342,0x510c9ea8342510ea,0x10ea837250ea6342,0x42510ea5983425a9,0xcd8342535d104983,0x104929834251049d,0x9734210492973425,0x51049c2d83425102,0x7343a2510498342,0x2510495a8343a251,0x9d2d83425105a734,0xd425104983425104,0x834251049fcd83ec,0x5104971a34251049,0x1061a34251071a42,0x42510492fd81a425,0x494b73425102fd73,0x8342db1049742510,0x5104983425103949,0x8342510490983482,0x51049834251049c9,0x342510495c83bc42,0x5149779342510498,0x342510492b879342,0x51049834251492b7,0x425104994d8340b2,0x1049737425104983,14117]
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 1382 [0x13903912d0101231,0x90f390390218020,0xf39015a18101025,0x112d2026a0900919,0x16229159d9120939,0x90f390f259d9290f,0x895a2596a0910104,0x1289139120139fa1,0x1212091021b011b0,0x90f8082590f0962,0x5a790f690f060801,0x9890f20690f11961,0x90f290f739320311,0x90a90f1990f21925,0x2d0106b90f038020,0x90f2060908020201,0x2990f09625790f0c,0x10690f1009012d20,0xa90f1618010d90f,0xa0ff90f4e90f801,0x1d9192a0f1a0f060,0xd95a0f4a0f13a0f0,0x19d919d9900f0761,0xa0f091096a0f19d9,0x4b10091901a0f107,0xa0f8a0f031030919,0x36c06cba0faa0f9,0x508da0f0606cca0f,0x6c010748107e90f0,0x23a0f03ea0f71039,0xf02039041091080,0x4a0f139db01fa1fa,0xf404810128a0f46,0x916c31016a40090b,0x91b1f90f2911b0f0,0xf59d9159129a0f5,0x410104b0f13b0f2b,0x818990d5a103596a,0xa0f465a0f1393074,0x491d915b0f41412a,79678008734583311,0x8086b0f091037009,0xf0ea0fca0f6a0f19,0xf5b0f2b0f1b0ffa0,0x7b0f22d022d196b0,0x3022d022d198b0f0,0x90090609b0f090,0x90841091ab0f092,0x906c009017b0f0,0x9810101a0fbb0f1,0xf08107012a0f0510,0xf0101393081018b0,0x3101db0f01039cb0,0x8101aeb0f07e90f0,0x1a98101fb0f01074,0xc0f0420c0f393034,0xa0d52412805ca241,0x3c0f1524a92a9239,0x7c0f26c0f5c0f41c,0xe0dd0d1c0db0d241,0x2411d27201d1f0d4,0xc8ca568a8c2627c8,0xf9a1ca59c830427,0xd0f76d0f485d0f4d,0xf1391a318d0f0157,0xf2bd0fad0f469d0,0xc0f0c0f1dd0f39cd,0xffd0f7632d9d0f3,0x2e0f12911e0f2c0e,0xa931d21d4e0f3e0f,0xf0c0f7e0f291037,0x296159e0f8e0f13c,0x10131e92cae0f761,0xf29ce0fbe0f1013,0x1fe0fa92cee0f1de,0xfac1f0fa9290f0f,0xc29a9298a129bc3f,0x1a932d9a75f0f292,0xf012c290701291a9,0x9612c297f0f2c6f0,0x1af0f079f0f8f0f3,0xfbf0f32d71c391a3,0xf39ef0febdf0fcf0,0x3101013cc42d1ff0,0x1045ec32d1dc52d4,0x1f0601f501f31540,0x2d3999801feb0170,0xd82d139eb72d71c6,0x41a9ebb2d1a2d492,0x7a91a97c2d4eb4a9,0x103751a9ec1ebd2d,0x211f111fbf0f7a92,0x7a9411f149311f2,0x704511f04050574,0x1a711f07611f0507,72481039175713081,0xcf0ffd0fad0f5c0f,97969791550755103,0x10a9101a911f031a,0xc0f6c0f4b910b910,0x1fdf0f0e0f1bd0f1,0xa11f011a6a406a21,0xb11f0101a076c0f4,0x1f01e11fd11fc11f,0x1f121f010021f7f1,0x31a01a421f321f22,0xb9521f0601a01a0,0x1f721f1c0f0e2db9,0xf6a06aa21f921f82,0xc21f0b90b901ab21,0xa06af21fe21fd21f,0x7231f03131f031f6,0x1f031041a074e2d0,0x3fce2d1a07fc0633,0xa7c0f43fb0fcb0f1,0x1fef0f1e0fcd0f1c,0x199811f511f49931,0x31f1377c0f4531f3,0x1f931f831f4731f6,0x1fc31f87b31f41a3,0x3a11f062d7e0f7d3,0xe31fa98277c8531f,0xf13909a15161025,0x1da2721f121f468e,0x41f76d0f4548f31f,0x1f141a31141f0150,0xf221f341f721a924,0x18441f12914a2821,0x75151031d21d541f,0x51a90159a103641f,0x69e0f1393079f0f4,0x1f140a2921f321f4,0x51a9941f841f1474,0xa2a21f421f721037,0x405720a41f1491e,0x611f050507020499,73466313694256903,0x72dae0f20410499,0x41f241fb0d02031a,0x1020301a41f741f4,0x2e0fdd0fb0d070a9,0xc41f031a411fff0f,0x7207231f0503501a,0x1a10107c0d391a0,0x181d41f01a07c0d,0xf010f41f70e41f1,0x51f1051f01010121,0xf10351f108251f01,0x1310f01012010451,0xe0f09d0d80a91010,0x51f551f0150582db,0xd0d5499631f751f6,0x51f0541d851f0150,0x19db0f8010a91059,0x992dce0f1691e0d8,0x3c51fb51f0a51f16,0x6b731f3c21fb11f0,0x1d51f01e0dea0f8,0xf51fe51f85051f83,12936283679]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 59 [0x5104983251049697,0x3425a91049889342,0x49598342a910497,0x342104926d734251,0x1049834251049e98,0x51049d8d8320d425,0xd87b342510498342,0x5104983425104991,0x342db5103987a342,0x5100983482db5108,0x342db510c98342db,0xdb1059734250b1d6,0x10d73445d5106342,0x63451010d6342510,0x25104be732510c1d,0x2510734251049734,0x7f0d34251073436d,0x1039bb83421029bb,0x983482510bb83425,0x10c9bb8342510bb0,0x98342a910bb73425,0x295be8342552d102,0x25102946d8342510,0x10734cb251029834,0x42510296a834cb25,0x8d02983425106a73,0x8d42510298342513,0x98342510296be834,0x4251073fd3425102,0x342510294fd83fd3,0x392983425104fd7,0x8348251029834251,0xc92983425102909,0x3bc4251029834251,0x10298342510295c8,0x7934251297793425,0x292b7342510292b8,0x340b251029834251,0x2983425102994d8,3621457]
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 1337 [0xdde0f1f91f0d8585,0xf3d21fc11f03f9a2,0x61f8301f0d899831,0xb2dee0f0901d3031,0xe51f0303001d3030,0xac21da980303261f,0xfe0fa93e0f29aa91,0x2931fe21f0d11f25,0x91461fa9361f100d,0xa9351804254d0fa,0xf525a951a3a9561f,0xe0fbc31da9150661,0x1a31f2e11f911f74,0xc41f27841f761fa9,0xf951f1151fa9d41f,0xa92261f1161f5f51,0x9a12961f5861fa95,0x958f0fa61f168a16,0x760f0f19c513015a,0x9051015ba31f21f0,0xa98d61fc61fb61fa,0x82041b31f3f11f04,0xd0c91030303030a9,0xa0d30c2d5f0f2aa0,0x10e61f150101661f,0x1f0101099010f61f,0x271f70171f707507,0x2170709907072070,0x471f10371f11a07,0x15571f0861f10101,0x871f1771f671f070,0x1a0a9203010971f,0xf0f7911d010a9202,0xc9011dc90c90d2d7,0x43202c90a9961f0,0x202540b71fa71f49,0xd71f49fac71f4943,0x1f40b4f71f26e71f,0xe9d921c71f229208,0x281f2291e902181f,0x298a2296381f2629,0x39202292481f293a,0xa212424581f2062d,0x1d26781f2681f395,0xf490492981f47a45,0x49210daa02026a81,0x81f26c81f491b212,0x1f82e81f7925b09d,0x35c81f681f181fd7,0x5f81f62d1c903530,0xf79c8301191f091f,0x8c9025682781fe71,0x610656830356e31f,0x1f783035868a10d1,0x582d81f51d381ff7,0xf391f291f51dc903,0x9583035830358f71,0x1f981f481f081f51,0x3030303038303e8,0xaec1617c803020c9,0x3077c8fce2d1a569,0x591f1491f81a5a98,0x8301569a16cc691f,0xc9035c90352b52b,0xa91f991f891f791f,0xfb91f8c903030303,0x42b22b2491f7cd31,0x9610cc1602582412,0x1012791f46591f13,0x3101540c91f49043,0x941f7212bd91f494,0x1e9d91f12912891f,83618540345698576,0xf4012b9a16101031,0xf46691f139307f91,0x341f0a1f14142991,0x1037012b12a91faa,0x2b8191f2b5a95149,0x252b8250a1f1a1f,0x402a1f4094308c9,0x5a1f4a1f023a1f02,0x8020202802090f03,0x1f7a1f2306a1f8a2,0x49092ca9a1f2408a,0x92097926aa1f2a92,0xa1f239ca1fba1f24,0xea1f23924246f2da,0xffa1f1392421c454,0x31392451610160b1,0x42b1f1b1f1013101,0xf15b1f24b1f13b1f,0x1f42409a40dc46b1,0x51020152f2d8a77b,0x2628b1f431020132,0xb1f2832ab1f09b1f,0xa1f252db1f0cb1fb,0x29fb1feb1ff2d212,0xd03d1c1f0c1f2292,0x1f1011903c1f1310,0xd1bcac23d13d834c,0x9011907c1f758cf2,0x913201023158c1f2,0xd43d1e9273c33d22,0x2291273d163d2953,0x98c22993d2783d29,0x392424eb1f262a93,0xd1f4261d45481d1f,0xf479394d1f239253,0xf025d1f040505fb1,0x25024027d1f056d1,0x20430ca04239204,0xca050ca02020239,0x2029d1f038d1f06,0x6ad1f030202ca202,0x2433d26581f39020,0xf4261d4548bd1f39,0x23924cadd1f25cd1,0x9626fa1f2159ed1f,0x2322922959258a22,0x1e1f0e1ffd1f2028,0xf0252520cb1fbb1f,0x24251c39b71f22e1,0xe1f23924243c2639,0xb1f2109208a25263,0xa1f2523020979260,0xf4e1f2492408a1f7,0xd1f02042502405e1,0x7e1f026e1f050257,0x20410405417939ca,0x2b0d020520ca020,0xb0d0259d1f020202,0x30ca8e1f0ca0ca02,0x320202c0d4021020,0x1091089e1f02c0d0,0x12be1f04ae1f0209,0xde1f1ce1f0202040,0xf08fe1f20ee1f208,0xf1f18020218020f1,0x543d1b1f09d0d801,0xd43f1f042f1f0250,0x1f0541d0204505d0,0x6f1f025055f1f4f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 56 [0x1029697372510297,0x9889342510298325,0xd2102973425a9102,0x73425102959834f1,0x1029e98342102959,0x320d425102983425,0x29834251029d8d8,0x5102991d87b34251,0x977a342510298342,0x342544d063425100,0x25109973427be106,0xd251063421099634,0x10631d3425107318,0x834851039731d425,0x395c83bc4251039,0x7934251039834251,0x10398342510392b8,0x42510399b83425b5,0x1039737425103983,0x9832510396973725,0x1039597893425103,0x83d0d42510398345,0x103983425103900d,0x4251039e981b3425,0x987a3425103983,0x8348510097348251,0x25105c83bc482510,0x2b87934825108348,0x4825b51083482510,0x2510834825109b83,0x8348254a07340b8,0x2510d983475d8251,0xd96348250d97348,0x1073748251083425,0x838251069737825,2301919825]
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 1932 [0x9ba1fe0d8193a1f8,0x6953d0c1f2b1f396,0x39f1f3908f1f7f1f,0xe1f39e0dfa0f830,0xe1f8303af1f04e1f,0xfdf1fcf1fbf1f85c,0x85850303ff1f0ef1,0x1f3b1f4f9ca1ff0d,0xf4f0d8303f963d1c,0x3002f8305e1f1e1,0x3073d4b1f0901d3,0x2fbf1f0303001d3,0xdc262803025202f1,0x1f2565b1f2a9268a,0x2f29c52820302f6a,0x2f5626280425ca40,0x2025602f12c61f50,0xa416468a210259c8,0xf4499b1f24946269,0x1f14610302528702,0x252804513035646b,0x161d6902f10802f5,0xfb02fa02f1c1621c,0x5a1f252d02f75c02,0x1f264d1fea1f2621,0xf273e1fed1f1255d,0x1f1fde1f19e1f8e1,0x2f1002f5cf1f4f1f,0xff02fe02f2575210,0x30303030ca25012,0x83d7b1f2aa0d0c9,0x50910910802fa0d3,0x201212f04112f020,0x20312f2050510204,0x20202512f050412f,0x2f29920210205250,0xe02f1020712f2061,0x50912f20812f2020,0x2f202020202a12f0,0x993d8b1f7911d0f0,0x2012f02011dc90c,0xddc20109a45a6c9,0x5a2420d6390a7a62,0xf31f190a60a430d6,0x20f0b20f196bd1f0,0x3568060d12f619b,0x4dbcc45409a40683,0xb540404546340490,0xf6d0f3934e12f048,0xf12f4661dc91fa71,0x22f49db022f4db8b,0x49422f4322f222f1,0x622f440d468b522f,0x2f822f48b40d722f,0x8bb22f468ba22f92,0xbd22f61da71fc22f,0x32f40d6f22fe22fd,0xb332f232f8b132f0,0x32f40d60b0f190fd,0x6732f632f8b532f4,0x32f40d932f832fdb,0x32f40d68bb32fdba,0x96cd1f0041f198bc,0x60619c20f0c20f1,0x90b906030da0da02,0x6a06a6dd1f0141fb,0x32fe32f060dad32f,0x42f20d6060042f6f,0x6d91fc71f39242f1,0x542f39442f342f24,0x2f4842f742f642f1,0xc42fb42f2a42f194,0xf42f433de42fd42f,0x2252f7152f052f42,0x32f404b92024352f,0x797992027a254024,0x2f1390b010b27424,0x1da2652f552f4645,0x15401532f404b910,0x2b9320239419910,0x2029920632ff12f2,0x2f342f2241f0a299,0xf20921952f852f75,0x17924242b52f4a52,0x246c52f139da01da,0x99401732f404b910,0x9039442f2499202,0xf0904046022f4043,0x2f44943404540d52,0x62f092f52f096e5,0x4909393090093090,0x22f4900930903909,0x4939430900950901,0x90095a0949162f09,0x832f222f6900980,0x90262f0969069569,0x1097909742f49930,0x2f09fa090b094209,0x979094462f097936,0x95a691562f092790,0x322f698069fa1906,0x62f662f69190932f,0xb0ffa6b369e32f07,0x862f091842f69391,0x9e52ffaf70f752f1,0xfa62f69962ffa0b6,0x62f49f70f4909b62,0x90bd62f09f70f69c,0x5af910b690be62ff,0x422ff95f9fa190f9,0x39993f9f32f0a32f,0xffa9b852f1942ff9,0x72f49bf62ff9162,0x90093090095a09f9,0x999090b32f522f0,0xf309009009309da0,0xa2091da952f09a42,0x2f172f092962f09f,0x472f16372f109427,0xf030d6491497633d,0x396042f065656d12,0xa3da52f4ed1fe71f,0x1f62f4a62f362f49,0x572f4a3d4a3d172f,0xf49043404a3d672f,0x72f4040464540622,0x72f49fa394943407,0x72f42972f7964248,0x42aa09145404540a,0x722faa048340479,0x9479479499340454,0x540822f490434047,0x9b72f4040464da04,0x42ac72faa6492394,0x91212a02a032a32a,0x2a30a2a479091210,0x22f922f2a02a32a0,0xa052fda02a352a0a,0x242572f072fc62f2,0x79b937907938979,0x7930b0c32fb22f79,0x352f9979010799b0,0x910910b79212179,0x47949b790b672f79,0x15a1627229169b79,0x4f72fe72f212d72f,0x62182f77a42082f7,0x282f392463924639,0x191d481d71d382f1,0xa82f982f882f2a1d,0xb1d42c82f43cb82f,0x724c1d2f82f7e82f,0x292f2192f59b9259,0xa595392f26727020,0x1492f29121229023,0x14a2692f592f595b,0x892f1792f59b9129,0x1f10995951597010,0xf0202b923342f244,0x59212b92fa92f992,0xe92f020d92f2c92f,0x990a2f26229f92f2,0x9274a024a024a202,0x1442f2127ea22915,72799702695870905,0x9409422912019941,0xf4a2f293a2f59e90,0x17a2f6a2f29125a2,0x2949a2f292298a2f,0xe959212e92130359,0x959e9259e959e959,0xf59e959e90939093,0xb39ca2fba2fe9aa2,0x9ea2fda2f130359f,0xb2f16fa2f59d915,0x912912b2f0101b2f,0x2f1270359fb3101d,0x2f1750f542f2123b,0x919b3dd927750f28,0x7b2f6b2f5b2f212d,0xab2fe99b2f138b2f,0x1cb2fe92bb2fe978,0xdb2f240f27282f5a,0x2fb9fb2f7b91eb2f,0x1b92b9132240f10c,0x59d9ea2f271c2f23,0xf0103c2f12c2fb3d,0xf6c2f1295c2f14c2,0xf593a29259fb3290,0x3a291312959127c2,0x15915915918c2f59,0xac2f9c2f59d959d9,0x10cc2f1bc2f21591,0x9159104c596a0910,0x91ec2fdc2f59d915,0x82f190d642f21215,0xd2ffc2f212790d3,0x2f3d2f102d2f1d2f,0x275976d2f5d2f04d,0x382fd72f8d2f7d2f,0x9ad2f594b9d2f727,0x7594c02014c26a11,0xd90dfd1f0541f192,0x90d4c04c19d72fb3,0x2f704c04c19bd2f0,0x21213a59171d0974,0xd2fd9593a59d9729,0xd2f43d0ed2fdd2fc,0x929590e2fe9593af,0x21659215916971d8,0xf2e2ffb591e2ffb1,0x3a13034e2f5913e2,0xfd95e2f592593a59,0x9842f10e1fe912b0,0xf16e2f5916981d16,0xfa2f3a2fd9c3d992,0x697e2fd93a199c2f,0xfae2f9e2f8e2fe91,0x2f8ce2fe953d1be2,0x1ee2fe9c3de959de,0xf1591fe2f6981d5a,0xf2f1f2f1691690f2,0x98c2f594f2f3f2f2,0x16f2f01c3d5f2f11,0x3ad93a7f2f59c3d3,0x11e1f2919f2f8f2f,0x92f1f991d1f9942f,0x919ac2faa2fd97ba,0x2fbf2faf2f291f9d,0xef2f2963d1df2fcf,0x991d5a1ff2f297b5,0xf31003f017b1f91f,0x214ab92fa1d09a42,0x927e2f59d959d921,0x3d0303f203f103f5,0x9295929503f403f7,0x3f4a59fb1212a1d8,92661977952]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 60 [0x1059834f1d825108,0x734825610834825,0x634826107342561,0x3467d82510834261,0x510aa834825106a8,0xaa6348210aa73482,0x3d0d482510834210,0x25108348251000d8,0x83482510e981b348,0x825108320d482510,0x10838ca251077b34,0x825100a83a5d4825,0x100a63825100a734,0x702d34825108325,0x2510c0d802d34251,0x108342510c0d7348,0x58be100987a34825,0x834251009add8342,0x510098342510095a,0x251009b8d8342a8d,0x10734258b1009834,0x983482510734258b,0x9abe839be425100,0xd342510098342510,0x5fd812d342510712,0x25105fd734251009,0x9834510c909734,0x2510095c83bc4251,0x2b87934251009834,0x5b51009834251009,0x983425109b098342,0x2510098340b25100,0x9097372510097374,0x9342510098325106,0x10098345a9100978,0x25105909834f1d25,0x98345105909734,0x100900d83d0d4251,0x1b3425100983425]
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 2057 [0x101e9803f703f161,0x129ec129903f1296,0xa03f12703101298a,0x8a109a12c03fb03f,0xf6bd2f1812d03f75,0x630d7510f03f1e03,0x121212103013f751,0x91591882fa9b42f2,0xf5b2fba2f4a2fab5,0xffc2fbc2f2c2f6b2,0x92912af2f8e2f0d2,0x313f213f113f2295,0x1292124a513f413f,0xdd3d2923d13d613f,0xb13f2a13f913f7e3,0x982f882fe72fc13f,0x3ff13fe13f29d13f,0x323f3b223f123f02,0x1d3b0f390fe9423f,0x1d21da9296523f52,0xfbb1fe91f281f293,0xe72ff3dc42fa9cb1,0x3b792f192f29982f,0x90723fe91a2fc92f,0xab5a2f29ab0823fe,0x2f29a90b2fca2fe9,0xe9bf2f29e99e2fcd,0xa98a23d13d3b103f,0x3f299a923fec1f0f,0xfc23f3b29b23f0a2,0x3f3bf23fe23f0d23,0xe03f903f29a99903,0x133f29bb29a9f03f,0x3f333f293bbb233f,0xa9633f293b533f43,0x29833f3b733fa929,0x82f1a9d42f21213b,0xaba33f933f127a9a,0x1ab3c2f18b2f7b2f,0xdd2f2d2f1d2fcc2f,0x12203f1cf2f7ae2f,0xc33f7504de3dd3d2,0x43ff33fe33f2d33f,0x82fa82ff72f143f0,0x3f7343f243fbb27b,0xbb743f643f543f44,0x3f3b943f843f23b2,0x1d4b0f490fab27a4,0xde42fa9e91fb43f3,0x292fbbb82ff72f14,0xab2a2fd92f3b892f,0xaba91b2fe43fd43f,0xabdf2fbbbe2fed2f,0xf43f3f0fa93b303f,0x253f3b153f053fbb,0x3fa9553f453f353f,0x853f3b753fa9bb65,0xd9101e9803f13bbb,0x4d29613f129953f1,0xa29201298a381f10,0x53f1b03f2a53f293,0x29fa1f14df3d1d9b,0xd2f9b2f123ac53f7,0x3cd53f72923d13d3,0x21e91212f53fe53f,0x22912063facf3d29,0x2e904d2fe9494494,0x29d53f1e3dd3d291,0x40263f294163f292,0xe3dd3d21e9121303,0x42f12363f29bc14d,0x2f31272bc82f12bf,0xd2f5d2f0131018ab,0xef2f29ce2ffd2f16,0x27c82f082f2403f1,0xf0563f7015463f29,0xf293102013229663,0x35082f04d2b82763,0x91494494c9035830,0x3f863fe9d959e922,0x1296292429133f91,0xb63fa63f59963f29,0xf29229303c63f291,0x5929122959121d63,0x4794259292295929,0xf29598bb2f592979,0x35929594233fa13,0xae92f49449429593,0x3fe907d2fe922914,0x4ae63f4292333fb1,0x73f340f63f291292,0x91273f29173f4a00,0x2159121294a373f2,0x3f3010313413f021,0x1d2a052f29592947,0xe2f8d2f030cb2f3b,0x33fc13f433fff2fe,0x1d0a2292163f83d5,0xf14a5673f05573fb,0x1633f59b9873f773,0x29973f597010653f,0x12709929013a5957,0xb9c73fb73f16a73f,74120240068370689,0x24a20199212e63f,0x152f22912731014a,0x5b7850fe82f1850f,0x73f3a1fb2912850f,0xa1eb2fdb2f440f1d,0xfb19d2f4b1440f16,0x43fe13fd13f29121,0x463f29e53f1343f2,0x2e82f7a7573f2925,0x16a26a17b1924d3a,0x3f1d959b9873f199,0x83f010443ff13ff7,0x92f283f129183f10,0x224d59229593a293,0x9759759725729597,0x7070643f7123f59b,0x759705c3a593a759,0x75978c2f383f5972,0xd252f2121259723a,0x91591234df82f134,0x91010c2ffb2fb915,0x212159119ad2f01b,0x743f543f223f023f,0xf563f0263ff53f10,0x182f673ff63f2663,0xf195c102015cf82f,0x2f24d34d2e1f0641,0x13f034d195c05c18,0x101b9c73f15c05c0,0x843f323f483f1d9,0x9683f583f2073f01,0xa2016a0a2f783f12,0x2883f73a12931024,0x5983f019080ea070,0xf2592120190500a0,0x2b92592293229413,0x3f003f6f2f0202b9,0x2026a2020943f242,0x4a020304a0304a0,0x32121c1d79352f4a,0xa43f833f59b91c2f,0x593a763f93d0853f,0x212c1d892959297b,0x1895a17b597b597b,0x9312891391201393,0x12b83f5a0f7a83f3,0xf4141420f0745a10,0xf9e0f7d83f390c83,0x93f390a2f83fe83,0x93f141eb193f752d,0xa2124dc20093f392,0x1d26493f2393f395,0x3f9a392593f47a45,0xf4012793f691f769,0x39993f141307893,0xc2639242893f52d4,0x6202639a93f14243,0x43242f91f9f0f452,0x93f42b93f3902340,0x93f2e93f439d93fc,0xa8c2529a52d4239f,0x202325402045208,0x2a3f1a3f0a3f4232,0xa3f2424a3f3a3f42,0xdd92720d62291245,0xc14dacf3d6d919b3,0x4a29504d298a129b,0x44a291924d3a20d6,0x7489252897a42420,0x3f7a3f76a3f39512,0x7a401390a29a3f8a,0x193f20b9241cb01,0xaa3f232020a206a2,0xa3f28921ca3fba3f,0x2018924242ea3f4d,0x100a00a0300a00a0,0x73920b3f7fa3f393,0xa0704a0da0410a20,0x62439242f1b3f600,0xf3b3f24392b3f20d,0x3f46b3f5b3f394b3,0xf9b3f42428b3f17b,0x420b289524892ab3,0x3f1397a897a27489,0x90a2cb3fbb3f467a,0x324891990154013,0xda2020a2099272d3,0xb3fdb3f3b3f2741f,0xf40c3f28921fb3fe,0xa010a189242421c3,0x207392460b3f1390,0x892c3f394b3f2499,0x439094304293c3f4,0xf89245c3f1464c3f,0x39893398931326c3,0x3989212393038959,0xc3f4398939093989,0x1b93f01810139897,0xc3fa83f130781893,0x9ac3f169c3f71898,0xd895a09bc3f12763,0x897a5971dc93f082,0xdc3f892cc3f8917a,0x8915b3f71d094303,0x5a897a897421217a,0x3f39897afc3fec3f,0xa12121691694890d,0x691d3f892897a897,0x3992d13119c83f5a,0x1d981d1d93f39010,0x314d3f3d3f892d3f,0x5b0f5a44d010aa3f,0x91696b3f81d16939,0xf5a44ddb3f15d3f8,0x96d3f5a7a9c3f4c3,0x9d3f398d3f17d3f6,0x169ad3f3944d3989,0x3f8944d169169169,0x4010a2d45af97abd,0xba3f31d991d1e93f,0x1f9397a5a7acb010,0xcbeb3f1f97b3f91d,0xd3f1cd3ff97c3f5a,0x91f91f9ed3f4cb4d,0x59a1df93f0b2d890,0x3289310a0ca3f389,0x10afb3f8b3fa1d09,0x3f8926d3f895a212,0x9121241e3f0e3ffd,0xf462e3f204024618,0x254540993f40293,0xf841f43e3f639202,0x47d3fec3f39620a1,0x30d6239fd3f2cd3f,0xf40125e3f4e3f424,0xf1308c40109a10a3,0xf1230d7466e3f693,0xa3f758a10159a7e3,0xd83f8e3f1302a3f1,0x16167461629e3f72,0x41010163c101551d,0x1545a93f4010493f,0xfae3f150d010da3f,0xdde3f76ce3f3cbe3,0xc3f43e1f781f3950,0xf48d3ffc3f3950d0,0x450d450d0e3f1dd3,0x4293950dfe3fee3f,0x494301f3f4890f3f,0x1464242f3f395a39,0x89524f3f8923f3f4,0x3048942412489451,0x894794304897a294,0x40a0429394894894,0x39496f3f40405f3f,0x3f4146420a7f3f42,264847]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 54 [0x1009834251009e98,0x342510098320d425,0x8c77a3425100987b,0xbbe3425107342510,0xc95c83bc42510c98,0x9342510c98342510,0xc98342510c92b87,0x2510c99b83425b51,0xc973742510c9834,0x832510c969737251,0x510c9889342510c9,0x2510c900d83d0d42,0xe981b342510c9834,0x42510c98342510c9,0x983bc425a91087a3,0x558d1073bc425105,0xbe7342510a2d7342,0x42563d107342510c,0x2510734f2d251073,0x5c86b4251066b34,0x2510595c83425a91,0x510779425102b734,0x7793251069779372,0x25a9108897942510,0x7793425105987934,0x541d1071b7942510,0x1087b79425107342,0x25104c879342dbe5,0x1073425104c77934,0x2d25102b8342508d,0x2b83432d25107343,0x25102b7342ebe510,0x2b832510692b737,0x2510592b83425a91,0xfbe734251093d734,3417360]
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 1296 [0x9121313020323010,0x2d3032a489421218,0xa0a5054ab1d3a3fc,0xed3fad3f9b3fb1d2,0xa3f01242ee3f4e3f,0x3f1990151897a014,0x4af3f897169f3f6a,0x10a0720bf3f12767,0x12cf3ffa3f1610a0,0xd2d8979212127f3f,0x9289cb3ac1d5a3f0,0x892121ab3fc1d799,0x94cb897afe3f5e3f,0x8a10d151cb21248,73347416488739121,0x4913490104931549,0xb3f68a1f7a1fa81f,0xfef3f4954ddf3f72,0x54d104f1004f7ff3,0x4f76204faa54daa6,0x60ea0ea07054d30,0x9725b025b0702702,0x12404f7672709277,0x4f604f7504f4913a,0x99101510791ea270,0xf3f0230279710910,0x41fea02ea029902d,0x4f904f804f3b3f2a,0x9c04f2b04f0921a0,0x14a17927d04f2624,0x4b3f212702127212,0x900900964929091,0xa49409209130e04f,0x3090014f092f04fa,0x949094921309009,0x949309009e9092,0x9114f09493909493,0x3f009809009d9094,0xf0969069569069ef,0x9795b3f09730214,0x1b095b091b092091,0x96949314f097909,0x14f092790979414f,0x691b19069d96915,0x690614f690ff3f69,0x694e1f4916b0f1b3,0x804f1714f0916b3f,0x1b5b69f04f1b050f,0xf4909914f49814f,0xfb14f69a14f4905,0x915b695bc14f0905,0x90004ff90f91bd9f,0x17b3ff95e1f4913f,0xd49114f1b60d904f,0x9d909f9d14f4960,0x90093093009104f0,0xaa04f8b3f0930900,0x92814f091b2091e,0x949294910949e14f,0x9430f14f49020167,0x4f491b4921214944,0x4f792124f796aa02,0x912164010514022,0xa3032979279aa2aa,0x95b7947943035b0a,0xaa4929495b79aa7,0x324f4902016492ea,0x2492121eab04f494,0x2a0103132a492aaa,0x4909790912109121,0x2a204f02a3034a2a,0x4fa14f9b3f2aea50,0x7930359792492d1,0x991020160d79304f,0x915b792121ab3f79,0x9497960d795b0910,0xf2062502020260d7,0x25524f0209920424,0x24f72070624f2625,0x606502070824f707,0x60577d1f50924f7,0x19617a05524f724f,0x3119a24f20724f4,0x192404f392f74132,0x902190924f1624f2,0x1f50990706b24f09,0x4f060504f492f461,0x52f16e1f01d24fc2,0xb013a19613a7a3f4,0x90f24f1e24f79197,0x193a0c24f10034f7,0x379193a1079193a0,0xbb3f592f552f07b0,0x99099099099604f,0xe1f0b41f19134f06,0x4fcb3f692f652f7,0x4f0234f1999c10f7,0x434f19019c10f33,0x9060634f7905534f,0xf100d234f06e24f7,0x790510504179734,0x24f10834f1051099,0x4f06f24f1d24f05c,0xf09905170501ba33,0x752f0b9099705934,0x306b804fdb3f992f,0x906b01908a34fb90,0x3fa92f852fb34f06,0xf909903099904feb,0xb3fb92f952fc34f0,0xfa34f0d34f3a04ff,0x20202c41f0208e34,0x44f020f34f206299,0xf272d0144f262050,0x49344f01ba020244,0xfa52f8e1f02444f0,73753110227456195,0xf03b04fe92f4544f,0x31afc844f744f644,0xc3ff92fb52f9d1f0,0x44ffc344f06c04f1,0x609906944f09970,0xa02020200a299202,0x31610a020206200,0x6aa44f20344f131,0x7d04f0a2f2010acb,0xf2c34fb34f010102,0x20a744f0544f1144,0x602231f050300a10,0x4f06101c44fb44f0,0xa0b3fc52f2010293,0x103104a934f27614,0x44f012e44fd44f03,0x6a4a70b44f1054ff,0x3020104a1014a7b0,0x10b969d44f019080,0xf9e44f030b906b0,0x2060154f20309901,0x920102d41f020090,0x5b44f10254f10209,0xe1f01010701c44f0,0xc3f354f161801019,0x4f3554f454f03562,0x5754f19830789965,0x8a2f854f2628c903,0x52583042830356]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 45 [0x251092d73725b506,0x699b63425102c734,0x8d73425106c73250,0x7370b25063425106,0x2510598340b5a910,0x7340b510597340b,0x251011d7342573d1,0x1ed7342510ed0734,0x342513dd07342510,0x94d5970ce3425107,0xa7342510dc734510,0x7425a9108342510f,0x8a10737425105983,0x3c73425109a73425,0x7372510dc7342510,0x89372506372510fa,0x25105973725a9107,0x10e9737258a10737,0x9a7372fb51073725,0x77b3725107372510,0x25103c737251091d,0x9597325a91069737,0x3251069e97325106,0x6991d77b32510697,0x7342510d5d732510,0x25a91083425101ce,0x893425105988934]
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 1092 [0xc3f3a2fe52f754f5,0x4f519530319f04f4,0xc3f10303a54f1995,0x358c54f8a2fb54f2,0x98305c3ff52f7830,0x303030c9035954f1,0x6c3f9a2f062f0c90,0x162f5819a54f014f,0x5303114f7c3faa2f,0x4f40e41f4fa19303,0x54f0314b1961fad5,0x999064fd10ff54fe,0xf0a83fda2f74fa1,0x49164f19fa19fad1,0x91049190364f264f,0x611b464f10ae1f21,0xea2f201193103219,0xf021904919278c3f,0xc3ffa2f69ce1f051,0xf20f0f20f164f199,0x9764f664f0564f69,0xf19f20f069198051,0x8264f151f0680864,0x84981010686564f0,0x8964f06664f0810,0x364f0de1f8086801,0x251fae1fe41f764f,0x64f080ac3f2b2f49,0x2f49038b64fa64f9,0x210f864f0bc3f3b,0xf19d9219620119d9,0x4b6fe1f10d64fc64,0x19606d9193103219,0x31196e64f20451f4,0xf64f619246419320,0xf1f08fe1f451f060,0xf0310f0106806010,0x4f0601306174f074,0x551f4191f1f08f6,0x6cc3f374f16274f4,0x19141970d0314b19,0xb01474f1970d014b,0xc191070d194b0194,0x2674f574f02f1f20,0x24b1964e2f774f26,0x4b20851f190c3203,0x9874f020c1920219,0xa74f974f098024b1,0x4f090ec3f090951f,0x9505090509080247,0x90990090b74f0906,0x74f0695095c74f00,0x8f74f43de74f82dd,0x4f049084f0150509,0xfc3f362f4f1f5718,0x5090541d874f0150,0x40f8284f01060650,0x62f5f1f2f1f551f6,0x50314f0d3f0e2f4,0x74f08084f060541d,0x4e2f384fcc3f105c,0x4f090084f119484f,0x1f01309031691958,0x14b19414f1e2f16f,0x4f1d74f0919e10f0,0x1009194b0194b028,0x196884f784f684f0,0x14f1d3f5e2f562f0,0x90a51f119d1d0995,0x2d3fa84f169984f3,0xd1d70d03164d1969,0x970d0164d1913919,0x4fd1d19d1d19d1d1,0x84f19019d84f01c8,0x1ff84f0c191070de,0x9294f194f094f08f,0xf2f594f494f394f6,0xd080d64d19694f5,0x2faf1f0d51f190c8,0x19714f5d3f6e2f86,0x190c1980d080d64d,0x9894f0794f0c190c,0x51f080d080d994f1,0xd3f7e2f962fbf1fe,0xf19a34f6b19814f6,0x9519c94f0b94fa94,0x697b0f8d94f196b1,0xf69f51f8f94fe94f,0x303794f0c84f7d3,0x94f85564f6981969,0x4f00a4f69069869b,0x2a4f86986b36931a,0xa4f92d10303a4f69,0x8196a4f85a4f53d4,0x38a4f4907a4f1069,0xa62f1cf1f8b0f830,0x64f8301894f08d3f,0x49869c94f85764f6,0x80303aa4f109a4f,0xb62fdf1f8f1fa51f,0xd84f914f9d3fde2f,0x4f0690541d019819,0x819303ba4f2a4f7a,0xfee2fc62f0b93030,0xf19e1d0b9a14fad3,0x4fca4f69ef1f0061,0x430fe84f19fe2fda,0x9e1d19e1d19430f0,0x4f69069e1d19e1d1,0x6919690909a4fea,0x2d3f106906919369,0x9f1d0b4f5f2ffa4f,0x6901b4f0907a4f11,0xf1f0119f1d309031,0x994f19b14f0f2f1f,0xf1d19f1d19e10f01,0xaa4f13a4f09f1d19,0x9196909019ba4f0,0x4f2b4f06b010b910,0xf06b06b08019b93b,0xb969080195b4f4b4,0x4f6b4f06b0b90690,0xb9698b4f0196b7b,0xc14fbd3f7f2fd62f,0x4ff98585019b906b,0xd3ff9161f5ab4f9b,0x3bb4f0f95f98303c,0x2d15c903f95993f9,0x3f98db4f63dcb4fa,0xff62f1002f858530,0x30c9035f9830dd3,0xfff2f072f0c90303,0xeb4f09901d14fed3,0x4f0c4f099099fb4f,0xc4f319990f90f91c,0xf19d34f373831962,0x963c4f3193193a94,0xf4c4f09319319231,0x30fd3f090261f5c4,0x9303009b94f030,0xfb2d009009056c4f,0x3030098c4f73d7c4,0x30300e3f172f102f,3311430046960]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 52 [0x510e5d73425ec107,0x30d7342f95107342,0x7342510597342510,0xd42510622d342510,0x1073425a910e9822,0x3425a91087b345a9,0x78d7342510a3d77a,0x34251095d7342510,0xb0598342510595a8,0x834251ab0734251a,0x3b598342510596a,0x983425103b734251,0x592ce83425aed105,0xce42510598342510,0x98342510594ce833,0x42510771d3425105,0x342510596fd871d3,0x59e983425106fd7,0x20d4251059834251,0x5977b3425105983,0x45105991d77b3451,0xdd077a3425105983,0x3425105ce7342511,0xce2510634256ce06,0x9ce78ce342510737,0x342510ace7342510,0xbce510634250a0d6,0x107c63425107c734,0x5d7342510e2d7345,0x425100fd7342510b,0x56d77b1b4251073,0x734251cce0734251,0xce25107342510dce,846]
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 1027 [0xf503f272f202f303,0x6c4f03030e14f1e3,0x4f37319ac4f9c4f3,0xf2e93093d94f19e3,0x9461f761f361fab0,0x93e3f66a1f21a1f2,0x2028bc4fe9734f22,0xf29619dc4f0cc4f3,0x29b4f29e9e94f974,0x43fac523f2e94c4f,0x2961a1f298a20bcb,0x4f293e3f6ec4f292,0x9191d4f0d4f025fc,0x2d4f296320202322,74771399205532002,0x231520102516dc2,0x46302f4d0f393201,0xb4f4f94fa74f1392,0x63d4f424625c4f1a,0xcc8a10d9a124d4f4,0x8ba530d69c8ba568,0xf000d000d020ba56,0x1fb90b9066d4f5d4,0xd4f6a06a6402f056,0xbb4f1a4f0608d4f7,0xa02a303030320606,0x2a0661f3d4fec4f2,0x1f0202a302a04e3f,0x9906069d4f000d86,0x61f4d4f2d4f790c9,0x79020c95e3f7909,0x2f8c979c979c90c9,0xd4f03569aec16160,0x2f899cd4f3bd4fa,0x5a9830693f703f76,0x3568a8c1618c903,0x258306e3f803f783,0xa03f2a0c90303030,0xa3f1a3f8a1307e3f,0x1ba31dd4f070f0f2,0xebfd4f7a942ded4f,0xcc03ded4f0e4f741,0xf1a02f4912149749,0x9149075161615ae3,0x1f212a61f03d8a14,0x3fbe3fb03f472f9b,0x26131010131278e,0x91f1016472f16201,0x231520102516152,0xf74a4fe74f493201,0x4faa2aa27c4f1cb4,0x3e4f9a1272e4f21e,0x4f6b1ff03fe03f78,0x725e4f03d130154e,0x10d7e4f729126e4f,0x4914972b15e4f42d,0x2f49130701616151,0x42d149149ce3f1b0,0xf81f46131010139a,0x10151616d22f4010,0x8e4f31540104516,0xff81f8f0f3902d01,0xd83fc03f7702fc02,0xa4ff74f4902d244f,0x2b02d8c4f1db4f45,0x919e4faa02d42b41,0xaa308102dae4f74,0x13049086a4faa101,0x70104981010964f8,0x4f51505497050549,0xf49fd4f0105010be,0xf49d02f030ba06e4,0x490ce4f491ba0de3,0xa09e3fd03f490aa0,0xba0baee4fde4f0b,0xf01ba0103fe4f013,0x303070c91f4f0f4,0xd1e4fc2dc9030303,0xf802f302a09e4f83,73466079957218674,0x1510ba010515be4f,0xba06107605fe4f06,0x32f4f0bae02f0ba0,0x67e4f490e4f3f4f0,0xf93d2e4fd2df02f0,0x2f012fc90c979ae4,0x90c9790c90fe3f67,0x6d61f83046d61f8c,0x8303568025683035,0x9683035680683046,0x6303020683035651,0x560f3f4f4f1618b9,0x8c90358301518303,0x30356c63f5f4f262,0x872f519258302528,0x5303024f2f3f863f,0x3f1068303568c903,0x587f4fc63f6f4f0f,0xf3f963f972f78303,0xf4fc9035830124f3,0x358bf4faf4f9f4f8,0x9030303083035830,0x4f4f3fd63fa72f0c,0xf3fcf4f1618b9322,0xf1a78fcb21f1a565,0xfdf4f26281a58644,0xca5830428ca56373,0x7f3fe63f490ef4f,0x1060c906ff4fef4f,0x105f373f005f5f3f,0xba8f3fc72f78ba58,0x963c9230ba58844f,0x6305f3b9c93205fc,0xfc9405f13c9373c9,210777349]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 16 [0x1098d734251088d7,0xd7342583d1073425,0x251c8d07342510c5,0xd107342510fce734,0xde342510734254d,0xe0d77b342510e0d8,0x34251081d8342510,0xd10734251081d77b,0x3425184d07342528,0x5dd10734251066d7,13349]
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1157) (nx := stop_x_7) (decH stop_P_8 337 [0x10b605f40e61f419,0x73f1399b0310b196,0xa199b010b196a3f7,0x99b009190b0190ba,0x615b705f10112f21,0x3f873f2013103219,0x1f02090aa192199f,0x973f09071f112fe6,0xf805fbe4f050af3f,0xbf3fa73f09099905,0x193a620719990990,0x5fb05f198a05f192,0x32193a6412f20c0,0x20271f4196061932,0x963932031196d05f,0x412f271f06061921,0x907050605056512f,0x920706f05fe05f09,0x310b92010102ea19,0x161da015f40371f4,0xf739da6d32f09b05,74666725192498035,0x4f19d4f2eb4f2b4f,0x2da10ea70da702f,0xf10612f2310b9201,0x1ea60d05261ea115,72629130700996384,0xaff4f012fb4f3b4f,0x71f612f371f0ea7e,0xb9fe4f06000d025,0xb920206a620971f2,0x12f20315f215f320,0x4b4f0604a7b06a69,0x71f4310b96060c4f,0x90acb0516415f208,0x1c4f5b4f01020463,0x912f871f0603f4f6,25870901551]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 400 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[143,116,16,8,0,4,119,34,1,33,111,38,12,40,6,39],[11,7,62,15,5,83,169,170,94,2,76,299,300,37,22,14],[409,57,20,3]]
def stop_d_9 : List (List Nat) := decS stop_W 35 [0x2510ea734259c107,0xb510734251049734,0x297342510bb7342d,0x7342510397342510,0x3425100973482510,0xc425107342510c97,0x251073425105c73b,0x1073425102b77934,0x73425109b73425b5,0x251094d7340b2510,0x7251063742510734,0x3425107325106963,0x251073425a910789,0xd734251059734f1d,0xd42510734251026,0x510734251000d73d,0x7342510e971b342,0x2510d8d7320d4251,0x91d77b342510734,0x7a342510734251]
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 400) (nx := stop_x_8) (decH stop_P_9 1496 [0xf290f190f090f407,0x91b90590f490f390,0x790f0302690f070b,0xa90f1990f890f05,0xfb90f04070b91b9,0x1e90f705d90f03c9,0x2a0f1a0f0a0ff90f,0xf0707c91c903a0f,0x91c906a0f15a0f4a,0x9d948a0f07a0f41c,0xfda0f3ca0fba0fe,0xf21b0f0b0ffa0fea,0xf4b0f4923b0f02b0,0xf8b0f7b0f6b0f5b0,0x90f090f48ab0f9b0,0xb0fcb0fe9d9bb0fe,0xf0c0f2fb0feb0fd,0x4c0f3c0f2c0f491c,0xc0f7c0f6c0f45c0f,0x9bc0f4ac0f29c0f8,0xfec0f2dc0fcc0f4,0xd0f1d0f0d0f249fc,0x25d0f4d0f3d0f492,0xf6d0fba0fbb0f449,0x461629d0f8d0f7d0,0x2cd0f3bd0fad0f47,0x5fd0f209ed0fdd0f,0x1e0f4b40f160e0f2,0x4e0f453e0f232e0f,0x8e0f7e0f6e0f5e0f,0xb40f1629e0f46162,0xfe9d94be0f0ae0f4,0xee0fde0f3ce0f1e0,0xf0f21f0f0f0ffe0f,0xf0f4f0f5923f0f02,0xf190f47f0f6f0f5,0xf8f0f4e0fe9d9f9,0xfcf0f2bf0faf0f9f,0x1fff0fef0f59df0,0x1f301f201f4101f0,0x701f4601f2501f40,0xfa01f901f2801f59,0x1fd01fc01f259b01,0x111f011ff01f59e0,0x373311f0211f3592,0xf0611f511f3411f2,0x911f811f30923711,0xfcb0f0a0f290ff98,0xa11f38f0f5e0f6d0,0xd11f1ac11fb11f0a,0x93021ff11ff9e11f,0x9321f0a221f121ff,0x1f0a521f31a421ff,0x921f821f1a721f62,0xf390f691aa21f0a3,0xf6e0f7d0fdb0f1a0,0x1f293a2aa11f39f0,0x31ff21f79e21fd2,0x93331f231f131f69,0x31f690531f7431f6,0x931f69831f731f06,0xc31f69b31f29a31f,0xff31fe31fd31f379,0x2341f241f141f041,0x641f541f0f0f441f,0x79941f841f29741f,0x3a211f2ab41fa41f,0x2979d41f329c41f3,0xf051f0f41f09e41f,0xf351f7929251f151,0x9751f651f551f451,0x9951f0851f893792,0x1f2b51f0b0fa51f8,0x1f3a2ae51fd51fc5,0x939161f0061f39f5,0x61f461f361f261f9,0xfeb0f2a0f490f895,0x3a2a3af0f7e0f8d0,0x99861f761f39661f,0x1fb61f89a61f961f,0x61fe61f893d61fc6,0x399171f89071f39f,0x571f471f371f271f,0x871f99771f671f39,0xb71f339a71f3971f,0xf51f39939c71f99,0x71f3230d71f32343,0xfb0f3a0f590f4a5e,0x61f3bf0f8e0f9d0f,0x81f6a081ff71f5a6,0x3481f381f4a281f1,0x781f5a681f581f4a,0xf981f5a36a881f4a,0x5a3c81fb81f6aa81,0xcf0f20c0f06ad81f,0xf71f761fd21fb11f,0x81f1e81f05152009,0x1f030090120091ff,0x202291f05051519,0x1f591f03491f391f,0x11fdf0f21c0f0869,0x90081f861fe21fc,0x9891f1791f0515,0x2c0f191195150091,0x11fff0fef0f13c0f,0x515181f961ff21fd,0x1fa91f11911917a8,0xf014101418c91fb9,0x1f18f91fe91f1d91,0xa1f851527f0f120a,0x3a1f3451f132a1f1,0x1210121c10f84a1f,0xb0f1410101417a80,0x1f6a1f35a1f12129,81408536527106426,0xc0f1911987a12101,0x1f101f001f15c0f4,0x15281fa61f031fe1,0xf9a1f11911917a85,0x48515ca1fba1faa1,0x131ff11fea1fda1f,0x1f046162381fb61f,0x61b1f250b1f232fa,0x4030434040b40f1,0xfc61f231f021f404,0x42b1f04046160481,0x3201f16c0f706160,0xb1f3b1f0d61f331f,0x1f0707210f1210f4,0x8b1f7b1f16b1f35b,0x210f13041209b1f,0x34cb1fbb1fab1f05,0x7c0f075eb1f0db1f,0x310f1310f03301f1,0x8c0f07131fb1f370,0x61f931f121f401f2,0x1f0c1f8a009581fe,0xc1f700970705151c,0x24c1f8a0093c1f12,0xa5155c1f038a0091,0x4a0f76c1f09a0908,0x31f221f501f49c0f,0x1f07c1f681ff61fa,0xa1f79a1fa91f9a8c,0xac1f9c1f7095b1ff,0x1f49a40cc1fbc1f4,0xd1f9afc1f0ec1fdc,0x7097092d1f01d1f0,0x31f321f601f2ac0f,0x1fb91f5781f071fb,0x4d1f23d1f2b1f7aa,0x7d1f6d1f55d1f25,0x31f421f701f1bc0f,0xc91f80881f171fc,0x79c1f079d1f8d1f,0x20cd1fbd1f1ad1f,0xa0f990f4dd1f0368,0xfcc0ffd1fed1f35,0x271f3801f9e0f2dc,0xfd91faa791fe81f2,0xf26b1f3434303ba1,0x1f43d1f24ac1f2c1,0xe1f32300e1f3aaad,0x3e1f2aa23282e1f1,0xf4aa5e1f24e1f323,0xe1f2371fd31f3901,0x60e1f2346167e1f6,0xb0f9e1f8e1f25261,0xf0fce1fbe1fae1f0,0xf0fe1f4ee1fde1f0,0x22f1f01f1f2340f1,0x1f5f1f4f1f3f1fa9,0xfec0f6a0fa90f46f,0x521f3b01fa01fbd0,0x81f2571f471fe31f,0x4ca1fe91fa9891ff,0x1f2fb1f38b1f7b1f,0xd1f44d1f24bc1f3c,0x1f7f1f2a92323a9b,0xf1faf1f9f1f3238f,0xfdf1f4a92cf1fa9b,0x9002f2327ff1fef1,0x1623fc0f45102f20,0xf841f621f4132346,0x302f202f2981f671,0x2f232402f470616,0xf052616702f602f5,0x2020202320202802,0x1f771f941f721f20,0x42051520205150a8,0xb81f871fa41f821f,0x8a02f902f4f91f82,0x128c02f232b02f82,0xf67f0f1d02f69b0f,0x2f63154101014e02,0x6201012366f1f1f0,0x1f921fc01f0d0f61,0x168212c81f971fb4,0x1f3e1f5d1fdc1f16,0x1f11d0f08215287f,0xf0090a71fc41f3d0,0xf1f130515112f012,0x13200912212f0098,0x512f412f312f0505,0xd0f05712f0612f32,0x1305150093e01f12,0x1f13d0f191191323,0xf8515b71fd41f3f0,0x451f1912f812f1a1,0x1913b12fa12f561f,90354871205679601,0x2faf1f9f1f14e1f3,0x326f1f12c12f18b0,0xd12f301210153851,0x30f12f323430e12f,0x11f14d0f19119832,0x1f1d1f1315151530,0x25d0f0531bf1f37d,0xc71f751fa21f111f,0xf1f15e1f0505d81f,1347440732]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 35 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[33,1,34,144,145,146,147,148,149]]
def stop_d_10 : List (List Nat) := decS stop_W 1 [54677766]
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (decH stop_P_10 48 [0xf790f690f8765432,0xb90fa90f0990f890,0xfe90f2d90fc90f1,0xf2a0f1a0f0a0ff9,0xa0f15a0f24a0f03a,0xf09a0f8a0f7a0f6,0xda0fca0f1ba0faa,0xb0f0b0f1fa0fea0f,16953585]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 12637029634459351594
def wit : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.or, [6,5]⟩, ⟨.and, [0,3]⟩, ⟨.or, [0,3]⟩, ⟨.or, [1,4]⟩, ⟨.not, [10]⟩, ⟨.or, [8,11]⟩, ⟨.and, [2,9]⟩, ⟨.or, [0,13]⟩, ⟨.and, [12,14]⟩, ⟨.not, [13]⟩, ⟨.and, [16,7]⟩, ⟨.or, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 19) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_129686__k13

theorem PEqualNP.Outside.V_meta_129686__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12637029634459351594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12637029634459351594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129686__k13.upper, PEqualNP.Outside.V_meta_129686__k13.lower⟩
