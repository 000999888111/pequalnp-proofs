import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130317__k13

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
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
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
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.beq (Nat.land p0 p1) p0 &&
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

def s1_T : Nat := 0x1818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x3030303030303030,0xc0c0c0c0c0c0c0c,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0x4444444444444444,0xecececececececec],[0xa8a8a8a8a8a8a8a8,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8,0xeaeaeaeaeaeaeaea,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xf4f4f4f4f4f4f4f4,0x3232323232323232,0x5454545454545454]]
def s1_P2 : List (List Nat) := []
def s1_D2 : List (List Nat) := decS s1_W 15 [0x3891032179326903,0x9031a90305639910,0x1e9320d932c9132b,0x211a3200a3f91032,0x14332873]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 0) (nx := []) (decH s1_P2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 15 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[14,4,13,0,8,6,11,1,12,7,9,2,3,10,5]]
def s1_D3 : List (List Nat) := decS s1_W 12 [0x2104421034210094,0x9210421054192104,0x1074210642139042,0x594210494281042,33]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 15) (nx := s1_X2) (decH s1_P3 18 [0x2211909871650043,0x59493929]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
def s1_X3 := toC16 s1_D3
set_option maxHeartbeats 0 in
theorem s1_N3 : 12 = s1_D3.length := by decide +kernel
def s1_P4 : List (List Nat) := [[8,9,10,11,0,3,1,2,6,5,7,4]]
def s1_D4 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep_fast (nl := 12) (nx := s1_X3) (decH s1_P4 12 [0x291909876543210]) s1_cfg s1_I3 s1_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_I4 (by decide +kernel)
def s2_T : Nat := 0x606060606060606
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [5514802]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[1,0]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x163501340230233]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 3 [1]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[1,0,2,3]]
def s2_D3 : List (List Nat) := decS s2_W 1 [531]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x2c2c2c2c2c2c2c2c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0]]
def s3_P1 : List (List Nat) := []
def s3_D1 : List (List Nat) := decS s3_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s3_I1 : LevelN true s3_T 1 s3_D1 := levelStep_fast (nl := 0) (nx := []) (decH s3_P1 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_X1 := toC16 s3_D1
set_option maxHeartbeats 0 in
theorem s3_N1 : 2 = s3_D1.length := by decide +kernel
def s3_P2 : List (List Nat) := [[0,1]]
def s3_D2 : List (List Nat) := decS s3_W 4 [0x1063150310431033]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 2) (nx := s3_X1) (decH s3_P2 2 [16]) s3_cfg s3_I1 s3_N1 rfl (by decide +kernel)
def s3_X2 := toC16 s3_D2
set_option maxHeartbeats 0 in
theorem s3_N2 : 4 = s3_D2.length := by decide +kernel
def s3_P3 : List (List Nat) := [[2,3,0,1]]
def s3_D3 : List (List Nat) := decS s3_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := levelStep_fast (nl := 4) (nx := s3_X2) (decH s3_P3 4 [12816]) s3_cfg s3_I2 s3_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_I3 (by decide +kernel)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P2 : List (List Nat) := []
def s4_D2 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := levelStep_fast (nl := 0) (nx := []) (decH s4_P2 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_I2 (by decide +kernel)
def s5_T : Nat := 0x25c025c025c025c
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x3333333333333333,5,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,3,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0x3333333333333333,5,[0,3,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y1 : SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,4,[1,3,2],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y2 : SliceProp true s5_R s5_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y3 : SliceProp true s5_R s5_T (0xff00ff00ff00ff,3,[1,2,0],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,s5_y1,s5_y2,s5_y3,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[(1,0,2),(1,1,2)]),(2,[(0,0,2)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(1,0,2)]),(2,[(2,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,64,512]
def s5_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 18 18 2047 5 11 2048 0x100200400801 0x7fffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xcccccccccccccccc,0xfff0fff0fff0fff0,0xaaa0aaa0aaa0aaa0,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa,0xfc00fc00fc00fc,0xfc00fc00fc00fc00,0xaa00aa00aa00aa00,0xa000a000a000a,0x300030003000300,0xfaf0faf0faf0faf0,0xff0aff0aff0aff0a],[0x5550555055505550,0xa8a8a8a8a8a8a8a8,0xf000f000f000f00,0xa0aaa0aaa0aaa0aa,0xf0faf0faf0faf0fa,0x202020202020202,0xfffcfffcfffcfffc,0x2aa02aa02aa02aa,0xaaa8aaa8aaa8aaa8]]
def s5_P2 : List (List Nat) := [[5]]
def s5_D2 : List (List Nat) := decS s5_W 2 [0x3196336093]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 1 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_X2 := toC16 s5_D2
set_option maxHeartbeats 0 in
theorem s5_N2 : 2 = s5_D2.length := by decide +kernel
def s5_P3 : List (List Nat) := [[5,3,19,18,6]]
def s5_D3 : List (List Nat) := decS s5_W 14 [0x3784032e94035914,0x1640313946903140,0x9453191450379403,0x4038974036321490,0x32f945036453109]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 2) (nx := s5_X2) (decH s5_P3 10 [0x3320420101]) s5_cfg s5_I2 s5_N2 rfl (by decide +kernel)
def s5_X3 := toC16 s5_D3
set_option maxHeartbeats 0 in
theorem s5_N3 : 14 = s5_D3.length := by decide +kernel
def s5_P4 : List (List Nat) := [[0,4,22,6,20,7,8,3,18,23,21,28,26,27,25,30],[24,29,10,19,5,1,13,2,14,15,31,9]]
def s5_D4 : List (List Nat) := decS s5_W 21 [0x3950321850321295,0x5031740241650241,0x4640592415032149,0x7550314031921502,0x9024150247855041,0x5032109550247956,0x4650b924150241a9,0x321c950321895502,0xd9032150]
set_option maxHeartbeats 0 in
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep_fast (nl := 14) (nx := s5_X3) (decH s5_P4 60 [0x6292191009524238,0xa964937538739994,0x9792496909b95901,0x9107971940501895,0x9291069e9d9c9398,0x2a61a0af]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_X4 := toC16 s5_D4
set_option maxHeartbeats 0 in
theorem s5_N4 : 21 = s5_D4.length := by decide +kernel
def s5_P5 : List (List Nat) := [[0,1,2,20,12,28,10,27,22,18,19,11,6,29,16,17],[7,21,35,25,31,36,8,37,4,26,38,32,23,24,34,30],[33,9]]
def s5_D5 : List (List Nat) := decS s5_W 6 [0x4129503214502415,0x9502417502418502,9241]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 21) (nx := s5_X4) (decH s5_P5 80 [0x62b93a999897950,0x1909e9d9c9801067,0x1213a2a1a0a70f90,0x290912392394a129,0x419214924235a041,0x8059492036a12590,0x1069018a17a6915]) s5_cfg s5_I4 s5_N4 rfl (by decide +kernel)
def s5_X5 := toC16 s5_D5
set_option maxHeartbeats 0 in
theorem s5_N5 : 6 = s5_D5.length := by decide +kernel
def s5_P6 : List (List Nat) := [[4,0,2,22,20,21,19,18,23]]
def s5_D6 : List (List Nat) := decS s5_W 1 [9236]
set_option maxHeartbeats 0 in
theorem s5_I6 : LevelN true s5_T 6 s5_D6 := levelStep_fast (nl := 6) (nx := s5_X5) (decH s5_P6 11 [0x87160543210]) s5_cfg s5_I5 s5_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_I6 (by decide +kernel)
def s6_T : Nat := 0x1a801a801a801a8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s6_y0 : SliceProp true s6_R s6_T (0x3333333333333333,5,[0,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_y0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,128,256]
def s6_QM : List Nat := [1,2,4,16,64,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s6_P5 : List (List Nat) := [[0]]
def s6_D5 : List (List Nat) := decS s6_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s6_I5 : LevelN true s6_T 5 s6_D5 := levelStep_fast (nl := 0) (nx := []) (decH s6_P5 1 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_I5 (by decide +kernel)
def s7_T : Nat := 0x3e3e3e3e3e3e3e3e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32]
def s7_QM : List Nat := [1,64,128]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xcececececececece,0xf2f2f2f2f2f2f2f2]]
def s7_P1 : List (List Nat) := []
def s7_D1 : List (List Nat) := decS s7_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s7_I1 : LevelN true s7_T 1 s7_D1 := levelStep_fast (nl := 0) (nx := []) (decH s7_P1 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_X1 := toC16 s7_D1
set_option maxHeartbeats 0 in
theorem s7_N1 : 2 = s7_D1.length := by decide +kernel
def s7_P2 : List (List Nat) := [[0,1]]
def s7_D2 : List (List Nat) := decS s7_W 4 [0x1063150341031033]
set_option maxHeartbeats 0 in
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := levelStep_fast (nl := 2) (nx := s7_X1) (decH s7_P2 2 [16]) s7_cfg s7_I1 s7_N1 rfl (by decide +kernel)
def s7_X2 := toC16 s7_D2
set_option maxHeartbeats 0 in
theorem s7_N2 : 4 = s7_D2.length := by decide +kernel
def s7_P3 : List (List Nat) := [[2,3,1,0]]
def s7_D3 : List (List Nat) := decS s7_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep_fast (nl := 4) (nx := s7_X2) (decH s7_P3 4 [12816]) s7_cfg s7_I2 s7_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_I3 (by decide +kernel)
def s8_T : Nat := 0x3e003e003e003e
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s8_y0 : SliceProp true s8_R s8_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_y0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s8_P4 : List (List Nat) := [[0]]
def s8_D4 : List (List Nat) := decS s8_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep_fast (nl := 0) (nx := []) (decH s8_P4 1 [0]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_I4 (by decide +kernel)
def s9_T : Nat := 0x2e002e002e002e
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s9_P3 : List (List Nat) := []
def s9_D3 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_I3 (by decide +kernel)
def s10_T : Nat := 0x344ea000344ea
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[1,0,4,3],false),(0x55005500550055,5,[1,2,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xcccc0000cccc,4,[2,0,3],false),(0x505050505050505,5,[1,3,4],false),(0xcccccccccccccccc,5,[2,0,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0x3333333333333333,4,[0,4,2,3],false),(0x33003300330033,3,[0,4,2],false),(0xf0f00000f0f0,3,[1,0,3],false),(0xf0f00000f0f,4,[1,0,3],false),(0xf000f000f000f,3,[0,4,1],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s10_y0 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f,7,[1,0,4,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y1 : SliceProp true s10_R s10_T (0x55005500550055,5,[1,2,4],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y2 : SliceProp true s10_R s10_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y3 : SliceProp true s10_R s10_T (0xcccc0000cccc,4,[2,0,3],false) := mkSlice (w := 2) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y4 : SliceProp true s10_R s10_T (0x505050505050505,5,[1,3,4],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y5 : SliceProp true s10_R s10_T (0xcccccccccccccccc,5,[2,0,3,4],false) := mkSlice (w := 2) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y6 : SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y7 : SliceProp true s10_R s10_T (0x3333333333333333,4,[0,4,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y8 : SliceProp true s10_R s10_T (0x33003300330033,3,[0,4,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y9 : SliceProp true s10_R s10_T (0xf0f00000f0f0,3,[1,0,3],false) := mkSlice (w := 4) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y10 : SliceProp true s10_R s10_T (0xf0f00000f0f,4,[1,0,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y11 : SliceProp true s10_R s10_T (0xf000f000f000f,3,[0,4,1],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_y12 : SliceProp true s10_R s10_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_y0,s10_y1,s10_y2,s10_y3,s10_y4,s10_y5,s10_y6,s10_y7,s10_y8,s10_y9,s10_y10,s10_y11,s10_y12,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(8,[]),(9,[]),(1,[]),(10,[]),(7,[]),(11,[]),(1,[(1,0,2)]),(12,[]),(3,[(1,0,2)]),(5,[]),(0,[]),(1,[(0,0,2)]),(6,[]),(1,[(3,0,2)]),(1,[(2,0,2)]),(0,[(2,0,1),(1,4,2),(1,1,2)]),(1,[(0,0,2),(1,3,1)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(2,0,1)]),(1,[(1,0,2),(2,3,1)]),(3,[(1,0,1)]),(2,[]),(0,[(1,1,2)]),(0,[(1,2,3)]),(1,[(3,1,2)]),(1,[(0,1,2)]),(0,[(2,0,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(2,0,1)]),(1,[(1,1,2)]),(0,[(1,1,2),(2,0,3)]),(4,[(0,1,2)]),(2,[(1,1,2),(0,3,4),(1,0,5)]),(0,[(1,2,3),(3,0,3)]),(1,[(3,0,1)]),(1,[(2,0,1)]),(2,[(1,1,2),(0,3,4),(2,0,5)]),(2,[(1,1,2),(1,3,4),(3,0,5)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,0,1)]),(1,[(0,0,1)]),(0,[(2,0,2),(1,2,3)]),(2,[(1,1,2),(1,3,4),(0,0,5)]),(2,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,0,1)]),(0,[(2,0,1),(1,4,2)]),(0,[(2,0,1),(0,0,2)]),(0,[(2,0,1),(3,0,2)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(2,0,4)]),(0,[(1,1,2),(1,2,3),(3,0,3)]),(0,[(1,1,2),(2,2,3)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,0,3)]),(0,[(2,0,3),(1,4,2)]),(2,[(0,0,3),(1,1,2),(3,4,5)]),(0,[(1,0,2)]),(0,[(1,0,2),(2,4,1)]),(1,[(1,0,2),(0,3,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,10,14,16,17],[0,2,4,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,1024,16384,65536,131072]
def s10_QM : List Nat := [1,4,16,256,512,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 63 63 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xff00aa00ff00aa,0x444400004444,0xcccc8888cccc8888,0x4444444444444444,0xcc00cc00cc00cc,0xffff4444ffff4444,0xeeeeaaaaeeeeaaaa,0xfcfcf8f8fcfcf8f8],[0xbbbbaaaabbbbaaaa,0xffccff00ffccff00,0xcccc0000cccc,0xcccc0000cccc0000,0xccc0ccc0ccc0ccc0,0xcc000000cc,0xcccccc00cccccc00,0xffffffaaffffffaa,0xf0f04040f0f0404,0xffffccccffffcccc,0x3333000033330000,0xffff00ccffff00cc,0xfcfcfcf0fcfcfcf0,0x555000005550,0xf0f000c0f0f000c,0xff00ff44ff00ff44],[0xfff0aaa0fff0aaa0,0x3330777033307770,0xc444c000c444c,0xff000000ff0000,0xfcfcf0f0fcfcf0f0,0xfff00000fff0,0xfff00000fff00000,0xff33ff00ff33ff00,0xfffcfffcfffcfffc,0xff00cc00ff00cc,0xfffcfff0fffcfff0,0xccccc000ccccc,0xee00aa00ee00aa,0xbb00aa00bb00aa,0xf000c000f000c,0xaaafaaaaaaafaaaa],[0xffccff88ffccff88,0xfffaaaaafffaaaaa,0xffeeffaaffeeffaa,0x3330fff03330fff0,0x5555000055550000,0xeeeeeeeeeeeeeeee,0xffccffccffccffcc,0xaaaa0000aaaa,0x5555444455554444,0xc000c000c000c,0xaaffaaaaaaffaaaa,0xf0000000f0000,0xfffffff0fffffff0,0xf0f0c0c0f0f0c0c,0x3330333033303330,0xccccccc0ccccccc0],[0xff33aa22ff33aa22,0x4400000044,0xcccccc88cccccc88,0xcc008800cc0088,0xcc00cc44cc00cc44,0xffbbffaaffbbffaa,0xfff0ccc0fff0ccc0,0xffffaaeeffffaaee,0xffffccc0ffffccc0,0xfffcccccfffccccc,0x3333333033333330,0xfc00f800fc00f8,0xaf00aa00af00aa]]
def s10_P3 : List (List Nat) := []
def s10_D3 : List (List Nat) := decS s10_W 5 [0x9a454926941689a4,0x7508a4108a84756]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P3 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_X3 := toC16 s10_D3
set_option maxHeartbeats 0 in
theorem s10_N3 : 5 = s10_D3.length := by decide +kernel
def s10_P4 : List (List Nat) := [[2,64,67,7,66,65,63,52,18,3,9]]
def s10_D4x0 : List (List Nat) := decS s10_W 32 [0x5512020d516084a5,0xa057560095756019,0x526905704ab47523,0x957560b957642b47,0xd95765904512690,0x8390957560c95756,0x60794b5757b30513,0xd575604a578b6041,0xb5756a3051606b30,0x955166a05165903,0x198551208a51608,0x2692955492319573,0x51629a5160198551,0x554920f957308095,1473032]
set_option maxHeartbeats 0 in
theorem s10_I4x0 : LevelN true s10_T 4 s10_D4x0 := levelStep_fast (nl := 5) (nx := s10_X3) (decH s10_P4 18 [0x4114230980710320,1637]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4x1 : List (List Nat) := decS s10_W 1 [0x7567a05]
set_option maxHeartbeats 0 in
theorem s10_I4x1 : LevelN true s10_T 4 s10_D4x1 := levelStep_fast (nl := 5) (nx := s10_X3) (decH s10_P4 2 [1305]) s10_cfg s10_I3 s10_N3 rfl (by decide +kernel)
def s10_D4 : List (List Nat) := (s10_D4x0 ++ s10_D4x1)
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := (LevelN_append s10_I4x0 s10_I4x1)
def s10_X4 := toC16 s10_D4
set_option maxHeartbeats 0 in
theorem s10_N4 : 33 = s10_D4.length := by decide +kernel
def s10_P5 : List (List Nat) := [[2,1,9,6,0,7,16,17,3,21,88,4,20,72,87,92],[12,73,15,76,85,90,8,14,71,65,66,74,75,18,62,89],[70,83,78,19,80,63,68,93,95,40,11,13,25,77,79,69],[82,94,84,67,37,43,30,81,32,64,5,86,59,26,91,33],[38,34]]
def s10_D5x0 : List (List Nat) := decS s10_W 32 [0x5753085512690196,0x95168904511b8904,0x296123a04512ba42,0x90516242b5512319,0x9951235903b61625,0x451230794b67604,0x6c45123080961269,0xc2306516204a6162,0xb5b612301986517,0x196512308c61204,0xc6e91230096e9123,0x305760a945512309,0x865492302965492,0x9651230ac6e9513,0x9651230bc6512339,0x7560451620b]
set_option maxHeartbeats 0 in
theorem s10_I5x0 : LevelN true s10_T 5 s10_D5x0 := levelStep_fast (nl := 33) (nx := s10_X4) (decH s10_P5 110 [0x2127126959804649,0x1947074740107901,0x108a17a030bb36a,0x12992129928a8901,0xb69b9a91091099a2,0x59c9cabadbaa010c,0xa0107989079605d9,0x605ea65194560e9d,0xa2a1a0a2f9f90a95,0x824aba0fa3]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x1 : List (List Nat) := decS s10_W 32 [0xfa2b9451cc230796,0x3083962a12045a61,0x7604ca511b204551,0x5517b230616206b5,0x967523019618b620,0x2045516085752300,0x30096516a23061dc,0x795491204f965492,0xc9675230d961620,0x30619b8930467523,0x90465126905ec512,0x90519b2359065126,0x196189342957235,0x4ab5516200965162,0x3086512319096120,0x12045a396751]
set_option maxHeartbeats 0 in
theorem s10_I5x1 : LevelN true s10_T 5 s10_D5x1 := levelStep_fast (nl := 33) (nx := s10_X4) (decH s10_P5 113 [0x297a941b00b0100b,0xeb3b0303030292b1,0xa6b5b03fb34b6029,0x691a457b590a84b4,0x5a25aca8bb9c98aa,0xa1b1957b9b25a202,0xa2a44aab09ae939e,0x6b0c049099940613,0x4891011c0976a097,0x91a59bc90a2c0141,0x4919da0103c10b]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5x2 : List (List Nat) := decS s10_W 15 [0x51204f95fc162046,0x5120429f9676da04,0xb55167a20612045a,0xd624575160512045,0x3a046162410d5100,0x4c967160d946712,0x60b94616ea045716,113]
set_option maxHeartbeats 0 in
theorem s10_I5x2 : LevelN true s10_T 5 s10_D5x2 := levelStep_fast (nl := 33) (nx := s10_X4) (decH s10_P5 55 [0xa015b04c09392b30,0x8bfa685c20393b7,0x3030306c3802039,0x18c2a291ab0d907c,0x301f90d90e93a5]) s10_cfg s10_I4 s10_N4 rfl (by decide +kernel)
def s10_D5 : List (List Nat) := (s10_D5x0 ++ (s10_D5x1 ++ s10_D5x2))
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := (LevelN_append s10_I5x0 (LevelN_append s10_I5x1 s10_I5x2))
def s10_X5 := toC16 s10_D5
set_option maxHeartbeats 0 in
theorem s10_N5 : 79 = s10_D5.length := by decide +kernel
def s10_P6 : List (List Nat) := [[0,2,1,9,3,7,4,12,14,5,6,15,8,13,18,10],[11,26,35,89,124,19,25,28,30,94,99,86,82,73,90,51],[87,134,24,133,39,104,105,112,113,64,67,71,66,61,111,93],[96,141,83,84,16,50,121,80,91,122,76,69,36,106,45,98],[125,31,100,120,88,119,138,139,129,47,140,17,123,95,74,41],[127,85,63,116,102,108,109,117,132,78,92,53,42,115,79,44],[48,75,101,118,72,114,65,68,58,97,131,77,136,126,20,103],[135,70,110,128,29,130,137,107,27,81,49]]
def s10_D6x0 : List (List Nat) := decS s10_W 32 [0x5752305512304097,0xb61620a94612ba04,0x946123079512304f,0x3061620b94612307,0x19616204996e9512,0x9475123009651230,0x46162040c6512301,0x3086516205189230,0x2301c55230aa5512,0x230499612304c961,0x6204ca6512303967,0x301946123a942961,0x42c612343999612,0x3590551230296162,0x3040961235904612,0x189304512]
set_option maxHeartbeats 0 in
theorem s10_I6x0 : LevelN true s10_T 6 s10_D6x0 := levelStep_fast (nl := 79) (nx := s10_X5) (decH s10_P6 388 [0xa0ca404590092950,0xb4590a4594faead,0xb271a6020d61b040,0x1230d1a1273b2172,0x54b05054b02a1212,0x669650d40d866950,0x868669868686985b,0x19170d192196b60d,0xab9b38b19127b192,0x9a941bb1bb43a80d,0x293293232293293a,0xcb0b94a329629323,0xbb905ab0d7a0d90d,0x6a0b97eb9b0cacbd,0x6a7a0d0d3ac0d29,0x91cab0da6a0cb9fb,0x3c2090c9e0d72c02,0x6267121213c12392,0xcdb316b461a263b2,0xdf0d14c0a8a4c940,0x6c4a95c11d05a401,0xa90b7c4c45c1ceb,0x929040460421d404,0x2020229009079490,0x1d5a08c404a231d0,0x1916c4fb0451d3a4,0x9161914191191191,0x90709c119161d1,0x20270ac701b71d07,0x2020279281d4920,0xad9391dd93202102,0x349349d93d934939,0x2c040c97abc04c94,0x2be90b1da1d2e904,0x90707e907e97cc0,0x2909029009297949,0x1d602c1d76ac0290,13]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6x1 : List (List Nat) := decS s10_W 21 [0x1230d9467230a946,0x972a123046716045,0x467512306712304c,0x2a123043973c1620,0x12044c50a1234396,0x4912304616da2046,0xa230464912304297,0x45c671230d9471e,0x62046162041a6162,0x40b61fa620460a1,0x1234291a6123]
set_option maxHeartbeats 0 in
theorem s10_I6x1 : LevelN true s10_T 6 s10_D6x1 := levelStep_fast (nl := 79) (nx := s10_X5) (decH s10_P6 248 [0x762a26282727cc27,0x9077909e1d49090,0x2a3138b0a8a47070,0x39a9c19afcecdc4a,0x512d02df1d50504,0x8a459ec02fa5009,0x1f91f9407c404059,0xf91f932d1322d123,0x2d8c090090090161,0x52daa39050508014,0x72d13918962d1890,0x1897918911982d12,0x50500d7a050fc189,0x905a2d92d00d50,0x68c2db2d009bc009,0x20d2dea610d8669,0x93193993993dc202,0x5b83199931939939,0x51813918110d8391,0x1e2d319536531353,0xba1397b1391baaa3,0xaa03d3951f2d1ba1,0x80813d805050505,8]) s10_cfg s10_I5 s10_N5 rfl (by decide +kernel)
def s10_D6 : List (List Nat) := (s10_D6x0 ++ s10_D6x1)
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := (LevelN_append s10_I6x0 s10_I6x1)
def s10_X6 := toC16 s10_D6
set_option maxHeartbeats 0 in
theorem s10_N6 : 53 = s10_D6.length := by decide +kernel
def s10_P7 : List (List Nat) := [[0,3,4,23,54,27,82,15,93,29,12,60,7,24,14,10],[5,84,103,88,72,83,46,90,86,115,78,66,112,111,11,97],[95,100,64,80,55,102,98,56,107,106,70,113,76,110,105,101],[85,89,92,91,65,77,94,73,74,71,79,75,87,63,57,81],[67,104,114,109,96,99,69,68,22,108]]
def s10_D7 : List (List Nat) := decS s10_W 15 [0x1230499612304396,0x123cb04612304bb6,0x4616204512304296,0x30465123051230a9,0x30eb51db23046512,0x12304612304aa612,0x23041a671230460a,1]
set_option maxHeartbeats 0 in
theorem s10_I7 : LevelN true s10_T 7 s10_D7 := levelStep_fast (nl := 53) (nx := s10_X6) (decH s10_P7 246 [0x58910679daca0151,0x48070151a9990101,0x90b94a9040746070,0x1010101010ea031c,0x101010d9010d9010,0x910108790bfa0109,0xb1a10910af90109e,0xa4ab93a2a4b3b2b1,0xb9b08b7b6b5b6a15,0xabb20192f901019a,0x37a2a20119dbcb05,0x9a8a01a3fbeb8901,0x13e9101c0c1aa01,0x1013184c3c2c013,0xba101ba310105c01,0x90101aa01206c101,0x29990297c0390392,0x99a8a19c0398c03a,0x6ccbcacc97a01014,0xecdc2101496a1491,0x6925900d2692fc59,0x4a26925920a]) s10_cfg s10_I6 s10_N6 rfl (by decide +kernel)
def s10_X7 := toC16 s10_D7
set_option maxHeartbeats 0 in
theorem s10_N7 : 15 = s10_D7.length := by decide +kernel
def s10_P8 : List (List Nat) := [[3,11,66,67,71,70,73,65,72,63,69,75,64,77,68,76],[74]]
def s10_D8 : List (List Nat) := decS s10_W 1 [1192005]
set_option maxHeartbeats 0 in
theorem s10_I8 : LevelN true s10_T 8 s10_D8 := levelStep_fast (nl := 15) (nx := s10_X7) (decH s10_P8 22 [0x1909801765401320,0x79690591493929]) s10_cfg s10_I7 s10_N7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_I8 (by decide +kernel)
def s11_T : Nat := 0xad80ad80ad80ad8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x3333333333333333,5,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s11_y0 : SliceProp true s11_R s11_T (0x3333333333333333,5,[0,3,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_y0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,64,128,512,2048]
def s11_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s11_P5 : List (List Nat) := [[0]]
def s11_D5 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_I5 : LevelN true s11_T 5 s11_D5 := levelStep_fast (nl := 0) (nx := []) (decH s11_P5 1 [0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_I5 (by decide +kernel)
def s12_T : Nat := 0x3ea03ea03ea03ea
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,256,512]
def s12_QM : List Nat := [1,4,16,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P5 : List (List Nat) := [[0]]
def s12_D5 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep_fast (nl := 0) (nx := []) (decH s12_P5 1 [0]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_I5 (by decide +kernel)
def s13_T : Nat := 0xacacacacacacacac
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128]
def s13_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P2 : List (List Nat) := []
def s13_D2 : List (List Nat) := decS s13_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s13_I2 : LevelN true s13_T 2 s13_D2 := levelStep_fast (nl := 0) (nx := []) (decH s13_P2 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_I2 (by decide +kernel)
def s14_T : Nat := 0xaefcaefcaefcaefc
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,256,4096,16384]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xfcfcfcfcfcfcfcfc,0x5500550055005500]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 2 [0x1035414024]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 2 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[0,3,2,1]]
def s14_D4 : List (List Nat) := decS s14_W 1 [66340]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 2) (nx := s14_X3) (decH s14_P4 4 [12816]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0xafe0afe0afe0afe
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s15_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := []
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0xaffcec00affcec
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x3333333333333333,6,[2,0,4,3],false),(0x5555555555555555,6,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,4,2],false),(0xa0a0a0a0a0a0a0a,3,[1,4,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x55005500550055,3,[1,4,2],false)]
set_option maxHeartbeats 0 in
theorem s16_y0 : SliceProp true s16_R s16_T (0x3333333333333333,6,[2,0,4,3],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y1 : SliceProp true s16_R s16_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y2 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,5,[0,1,4,2],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y3 : SliceProp true s16_R s16_T (0xa0a0a0a0a0a0a0a,3,[1,4,3],false) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y4 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_y5 : SliceProp true s16_R s16_T (0x55005500550055,3,[1,4,2],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_y0,s16_y1,s16_y2,s16_y3,s16_y4,s16_y5,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(2,[]),(1,[]),(0,[]),(1,[(1,0,3)]),(5,[]),(2,[(3,0,3)]),(2,[(1,1,2)]),(0,[(2,0,1)]),(1,[(1,1,3)]),(0,[(1,1,3),(3,4,0)]),(0,[(1,0,2)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(1,1,3),(2,4,2)]),(0,[(2,0,2)]),(1,[(3,1,3)]),(0,[(2,0,1),(1,0,2)]),(0,[(2,0,1),(2,0,2)]),(0,[(2,0,3),(3,4,2)]),(1,[(3,2,3)]),(0,[(2,2,3)]),(1,[(3,2,3),(1,4,0)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(1,[(3,1,3),(1,4,0)]),(0,[(3,0,2),(1,4,1)]),(1,[(2,1,3)]),(0,[(1,0,2),(2,4,3)]),(0,[(2,0,1),(1,4,3)]),(0,[(1,0,2),(2,4,1)]),(1,[(0,1,3),(1,4,2)]),(1,[(0,1,3),(1,4,0)]),(1,[(0,1,3)]),(0,[(1,1,3),(0,4,0)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,3)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,4,1)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(2,2,3)]),(0,[(1,1,3),(0,2,3)]),(2,[(0,0,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,4,8,9,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s16_QM : List Nat := [1,2,16,256,512,1048576,4194304,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 46 46 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffffccccffffcccc,0x5050505050505050,0xff000000ff0000,0xffaaffaaffaaffaa,0xfffff0f0fffff0f0,0xf0f00000f0f0,0xff50ff50ff50ff50,0xf0f00000f0f0000,0xffffff00ffffff00,0xff00f000ff00f0,0xf000f000f000f0],[0x50005000500050,0xccffccccccffcccc,0xf0a0f0a0f0a0f0a0,0xfff0fff0fff0fff0,0xf0f00000f0f00000,0xfff00000fff0,0xafafaaaaafafaaaa,0xcfcfcccccfcfcccc,0x5550555055505550,0x5555505055555050,0xfffffcfcfffffcfc,0xff00cc00ff00cc,0x303000003030,0xfff00000fff00000,0xffffffccffffffcc,0xff00fff0ff00fff0],[0xff0f0000ff0f0000,0xff0fff00ff0fff00,0xf0f0c0c0f0f0c0c0,0xffff5050ffff5050,0xafaf0000afaf0000,0xf0f0c0c0f0f0c0c,0xfcfcccccfcfccccc,0xffff00f0ffff00f0,0xfff0ff00fff0ff00,0xaf00aa00af00aa,0xff55ff50ff55ff50,0xff00fc00ff00fc,0xffcfccccffcfcccc,0x5555545455555454,0xefefccccefefcccc,0x55005000550050],[0xfffcccccfffccccc,0xf0ff0f00f0ff0f0,0xff005000ff0050,0xafafaeaeafafaeae,0xffaff0a0ffaff0a0]]
def s16_P3 : List (List Nat) := []
def s16_D3 : List (List Nat) := decS s16_W 1 [766260]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_X3 := toC16 s16_D3
set_option maxHeartbeats 0 in
theorem s16_N3 : 1 = s16_D3.length := by decide +kernel
def s16_P4 : List (List Nat) := [[46,44,18,19]]
def s16_D4x0 : List (List Nat) := decS s16_W 32 [0xb508289755012995,0x379501b123501230,0x2913550245950901,0x29937550822a5090,0x812e95019933950,0x9550242b55016195,0x163a55082755124c,0x23779503b124550,0x5029131950128965,0xb6550124b554a124,0x596b509501650125,0x292355029125023,0x7b12455012d9549,0xb550120a55012f95,4936]
set_option maxHeartbeats 0 in
theorem s16_I4x0 : LevelN true s16_T 4 s16_D4x0 := levelStep_fast (nl := 1) (nx := s16_X3) (decH s16_P4 3 [528]) s16_cfg s16_I3 s16_N3 rfl (by decide +kernel)
def s16_D4x1 : List (List Nat) := decS s16_W 5 [0x9502369b51a50165,0x2ab5501279508235,1281]
set_option maxHeartbeats 0 in
theorem s16_I4x1 : LevelN true s16_T 4 s16_D4x1 := levelStep_fast (nl := 1) (nx := s16_X3) (decH s16_P4 1 [3]) s16_cfg s16_I3 s16_N3 rfl (by decide +kernel)
def s16_D4 : List (List Nat) := (s16_D4x0 ++ s16_D4x1)
theorem s16_I4 : LevelN true s16_T 4 s16_D4 := (LevelN_append s16_I4x0 s16_I4x1)
def s16_X4 := toC16 s16_D4
set_option maxHeartbeats 0 in
theorem s16_N4 : 37 = s16_D4.length := by decide +kernel
def s16_P5 : List (List Nat) := [[0,1,5,7,8,4,6,81,63,50,69,60,11,3,57,15],[9,59,73,76,51,71,52,65,72,56,75,66,55,78,47,53],[19,61,10,80,64,46,43,54,45,77,48,27,41,30,26,17],[18,40,39,49,31,67,58,16,62,20,14,12,79,13,70,29],[68,82,33,23,35,36,74,32]]
def s16_D5x0 : List (List Nat) := decS s16_W 32 [0x1234c9650124696,0x6490234760123d95,0x9650124760950124,0x3549501246023476,0x1365012e94502912,0x124650a91246090,0x1230a50123f955a5,0x812339606a123460,0x123795029123660,0xa91341961a501246,0x8a1234607a123460,0x1242a6012894760,0x129a465012b9465,0x501243a601361955,0x9081236aa012366,19088790]
set_option maxHeartbeats 0 in
theorem s16_I5x0 : LevelN true s16_T 5 s16_D5x0 := levelStep_fast (nl := 37) (nx := s16_X4) (decH s16_P5 104 [0x21901992b1b08972,0x3c94b81293bb94a9,0xd955b0a13f9e9d90,0x2a1a2017b1916b09,0xa9ab011a9b308b89,0x739303a60390a0bb,0xebdb4cb24a83009,0x1c6a5a54900cfb49,0x8a2c7a590e9107a0,0xa06906aa093c39a0,1690]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_D5x1 : List (List Nat) := decS s16_W 19 [0x5012419649012366,0x6023459550124396,0x550124ca60123ba6,0x265012894501da24,0x5082375508125501,0x76ea012346012993,0x4601343919601236,0x460fa1234604a123,0x901346960901b93]
set_option maxHeartbeats 0 in
theorem s16_I5x1 : LevelN true s16_T 5 s16_D5x1 := levelStep_fast (nl := 37) (nx := s16_X4) (decH s16_P5 73 [0xb915c694c29959f9,0x59c028c09a797c6c,0x4a59197c9254baac,0x396a294247ca798a,0xcca68eada296da5a,0xcc049eafa3a0fa0b,0x12a5dc0b80179ba1,0x6090bec]) s16_cfg s16_I4 s16_N4 rfl (by decide +kernel)
def s16_D5 : List (List Nat) := (s16_D5x0 ++ s16_D5x1)
theorem s16_I5 : LevelN true s16_T 5 s16_D5 := (LevelN_append s16_I5x0 s16_I5x1)
def s16_X5 := toC16 s16_D5
set_option maxHeartbeats 0 in
theorem s16_N5 : 51 = s16_D5.length := by decide +kernel
def s16_P6 : List (List Nat) := [[0,1,2,49,3,64,6,7,21,22,91,88,51,52,16,73],[79,66,92,17,14,62,80,86,87,57,46,71,50,53,76,10],[56,96,95,9,78,37,13,25,69,85,61,28,48,55,68,5],[8,72,65,74,83,58,70,4,42,89,60,12,77,81,63,54],[75,82,90,67,59,38,93,47,34,84,94,24]]
def s16_D6 : List (List Nat) := decS s16_W 11 [0x6012341960123476,0x2355012450123439,0x1236509012346081,0xa912346012346960,0x9012346012b93460,4]
set_option maxHeartbeats 0 in
theorem s16_I6 : LevelN true s16_T 6 s16_D6 := levelStep_fast (nl := 51) (nx := s16_X5) (decH s16_P6 199 [0x2198230100bfa098,0x1b05903492390929,0x908959792b690102,0x125b14bb913ba919,0x6b991d9b91a9c910,0x793a2a1a0a7bf9e9,0xcb394abbab9b8bd9,0x95a50c02f9fbebdb,0x7a16a1060629242c,0x9a8a12c3a1c16a5a,0x5c040aa04c3c1212,0x10e9aa8c7c0756c,0x4019ba716907a107,0x1aca2ac9c020ca50,0x1014162149208a20,0xcdc12891210accbc,0x2ada00d0da0fc0e,0xea2baea09a10210d,0x332101020d4a]) s16_cfg s16_I5 s16_N5 rfl (by decide +kernel)
def s16_X6 := toC16 s16_D6
set_option maxHeartbeats 0 in
theorem s16_N6 : 11 = s16_D6.length := by decide +kernel
def s16_P7 : List (List Nat) := [[3,52,50,4,49,2,54,53,55,51,47,48,56,46]]
def s16_D7 : List (List Nat) := decS s16_W 1 [74565]
set_option maxHeartbeats 0 in
theorem s16_I7 : LevelN true s16_T 7 s16_D7 := levelStep_fast (nl := 11) (nx := s16_X6) (decH s16_P7 14 [0x9291909876543210,1171]) s16_cfg s16_I6 s16_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_I7 (by decide +kernel)
def s17_T : Nat := 0xab80ab80ab80ab8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y1 : SliceProp true s17_R s17_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_y2 : SliceProp true s17_R s17_T (0xff00ff00ff00ff,3,[0,2,1],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,s17_y1,s17_y2,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(1,0,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,128,512,2048]
def s17_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffccffccffccffcc,0xf000f000f000f0,0xfff0fff0fff0fff0,0xaa88aa88aa88aa88]]
def s17_P3 : List (List Nat) := []
def s17_D3 : List (List Nat) := decS s17_W 2 [0x4207440154]
set_option maxHeartbeats 0 in
theorem s17_I3 : LevelN true s17_T 3 s17_D3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P3 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_X3 := toC16 s17_D3
set_option maxHeartbeats 0 in
theorem s17_N3 : 2 = s17_D3.length := by decide +kernel
def s17_P4 : List (List Nat) := [[4,3,5,0,1]]
def s17_D4 : List (List Nat) := decS s17_W 3 [0x315542014620315,2]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 2) (nx := s17_X3) (decH s17_P4 6 [262945]) s17_cfg s17_I3 s17_N3 rfl (by decide +kernel)
def s17_X4 := toC16 s17_D4
set_option maxHeartbeats 0 in
theorem s17_N4 : 3 = s17_D4.length := by decide +kernel
def s17_P5 : List (List Nat) := [[1,2,5,0,4,6]]
def s17_D5 : List (List Nat) := decS s17_W 1 [131860]
set_option maxHeartbeats 0 in
theorem s17_I5 : LevelN true s17_T 5 s17_D5 := levelStep_fast (nl := 3) (nx := s17_X4) (decH s17_P5 7 [88285200]) s17_cfg s17_I4 s17_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_I5 (by decide +kernel)
def s18_T : Nat := 0x3c803c803c803c8
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,256,512]
def s18_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P5 : List (List Nat) := [[0]]
def s18_D5 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_I5 : LevelN true s18_T 5 s18_D5 := levelStep_fast (nl := 0) (nx := []) (decH s18_P5 1 [0]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_I5 (by decide +kernel)
def s19_T : Nat := 0xbfac8000bfac8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x5555555555555555,6,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false),(0x3333333333333333,6,[0,3,2,4],false),(0xff00ff00ff00ff,6,[1,0,4,2],false)]
set_option maxHeartbeats 0 in
theorem s19_y0 : SliceProp true s19_R s19_T (0x5555555555555555,6,[2,1,3,4],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y1 : SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y2 : SliceProp true s19_R s19_T (0x3333333333333333,6,[0,3,2,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_y3 : SliceProp true s19_R s19_T (0xff00ff00ff00ff,6,[1,0,4,2],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
theorem s19_Y : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_y0,s19_y1,s19_y2,s19_y3,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11,12,13,14,15,16,17,19],[0,1,2,4,5,8,10,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Y (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,65536,131072,524288]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s19_PM s19_QM (toC16 s19_t.cuts) (toC16 (s19_t.kws.map mkKwM)) := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s19_P7 : List (List Nat) := [[3,2,0,1]]
def s19_D7 : List (List Nat) := decS s19_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s19_I7 : LevelN true s19_T 7 s19_D7 := levelStep_fast (nl := 0) (nx := []) (decH s19_P7 11 [0x3010120321]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_I7 (by decide +kernel)
def s20_T : Nat := 0xe33f0000e33f0
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s20_y0 : SliceProp true s20_R s20_T (0x5555555555555555,7,[1,2,3,4],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
theorem s20_Y : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨s20_y0,by simp⟩
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,6,7,8,9,12,13,17,18,19],[0,1,2,3,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Y (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,128,256,512,4096,8192,131072,262144,524288]
def s20_QM : List Nat := [1,2,4,8,1024,2048,16384,32768,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s20_PM s20_QM (toC16 s20_t.cuts) (toC16 (s20_t.kws.map mkKwM)) := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s20_P7 : List (List Nat) := [[0]]
def s20_D7 : List (List Nat) := decS s20_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s20_I7 : LevelN true s20_T 7 s20_D7 := levelStep_fast (nl := 0) (nx := []) (decH s20_P7 1 [0]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_I7 (by decide +kernel)
def s21_T : Nat := 0x2ae02ae02ae02ae
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s21_y0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
theorem s21_Y : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨s21_y0,by simp⟩
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Y (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,128,512]
def s21_QM : List Nat := [1,16,64,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s21_PM s21_QM (toC16 s21_t.cuts) (toC16 (s21_t.kws.map mkKwM)) := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s21_P4 : List (List Nat) := [[0]]
def s21_D4 : List (List Nat) := decS s21_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s21_I4 : LevelN true s21_T 4 s21_D4 := levelStep_fast (nl := 0) (nx := []) (decH s21_P4 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_I4 (by decide +kernel)
def s22_T : Nat := 0x1e1e1e1e1e1e1e1e
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Y (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16]
def s22_QM : List Nat := [1,32,64,128]
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 4 4 16 4369 65535 s22_PM s22_QM (toC16 s22_t.cuts) (toC16 (s22_t.kws.map mkKwM)) := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xeeeeeeeeeeeeeeee,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0x2222222222222222,0x4444444444444444]]
def s22_P1 : List (List Nat) := []
def s22_D1 : List (List Nat) := decS s22_W 1 [18]
set_option maxHeartbeats 0 in
theorem s22_I1 : LevelN true s22_T 1 s22_D1 := levelStep_fast (nl := 0) (nx := []) (decH s22_P1 0 []) s22_cfg (LevelN_nil true s22_T 0) rfl rfl (by decide +kernel)
def s22_X1 := toC16 s22_D1
set_option maxHeartbeats 0 in
theorem s22_N1 : 1 = s22_D1.length := by decide +kernel
def s22_P2 : List (List Nat) := [[0]]
def s22_D2 : List (List Nat) := decS s22_W 5 [0x3034301230133012,37]
set_option maxHeartbeats 0 in
theorem s22_I2 : LevelN true s22_T 2 s22_D2 := levelStep_fast (nl := 1) (nx := s22_X1) (decH s22_P2 1 [0]) s22_cfg s22_I1 s22_N1 rfl (by decide +kernel)
def s22_X2 := toC16 s22_D2
set_option maxHeartbeats 0 in
theorem s22_N2 : 5 = s22_D2.length := by decide +kernel
def s22_P3 : List (List Nat) := [[2,1,0,3,4]]
def s22_D3 : List (List Nat) := decS s22_W 1 [803]
set_option maxHeartbeats 0 in
theorem s22_I3 : LevelN true s22_T 3 s22_D3 := levelStep_fast (nl := 5) (nx := s22_X2) (decH s22_P3 5 [274960]) s22_cfg s22_I2 s22_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_I3 (by decide +kernel)
def s24_T : Nat := 0x2fc02fc02fc02fc
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s24_y0 : SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s24_B s22_B s22_L (by decide +kernel)
theorem s24_Y : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨s24_y0,by simp⟩
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Y (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,512]
def s24_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s24_PM s24_QM (toC16 s24_t.cuts) (toC16 (s24_t.kws.map mkKwM)) := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P4 : List (List Nat) := [[0]]
def s24_D4 : List (List Nat) := decS s24_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s24_I4 : LevelN true s24_T 4 s24_D4 := levelStep_fast (nl := 0) (nx := []) (decH s24_P4 1 [0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_I4 (by decide +kernel)
def s25_T : Nat := 0xabbf8000abbf8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xffff0000ffff,5,[0,2,3,1],false),(0x3333333333333333,5,[0,2,3,4],false),(0x33003300330033,4,[0,2,4],false)]
set_option maxHeartbeats 0 in
theorem s25_y0 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y1 : SliceProp true s25_R s25_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y2 : SliceProp true s25_R s25_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y3 : SliceProp true s25_R s25_T (0xffff0000ffff,5,[0,2,3,1],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y4 : SliceProp true s25_R s25_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_y5 : SliceProp true s25_R s25_T (0x33003300330033,4,[0,2,4],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
theorem s25_Y : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨s25_y0,s25_y1,s25_y2,s25_y3,s25_y4,s25_y5,by simp⟩
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[]),(5,[]),(4,[]),(3,[(1,1,2)]),(0,[(1,1,3)]),(2,[(1,0,2)]),(0,[(2,0,3)]),(1,[(1,1,2)]),(0,[(2,1,3)]),(0,[(3,2,3)]),(0,[(1,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,15,17,19],[0,1,2,10,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Y (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,64,128,256,512,2048,4096,8192,32768,131072,524288]
def s25_QM : List Nat := [1,2,4,1024,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 14 14 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s25_PM s25_QM (toC16 s25_t.cuts) (toC16 (s25_t.kws.map mkKwM)) := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xcccccccccccccccc,0xfff0fff0fff0fff0,0xf0f0f0f0f0f0f0f0,0xffffccccffffcccc,0xffffff00ffffff00,0xfff00000fff0,0xaaaa0000aaaa,0xcccc0000cccc,0xfffffff0fffffff0]]
def s25_P4 : List (List Nat) := []
def s25_D4 : List (List Nat) := decS s25_W 2 [0x743085641085]
set_option maxHeartbeats 0 in
theorem s25_I4 : LevelN true s25_T 4 s25_D4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P4 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_X4 := toC16 s25_D4
set_option maxHeartbeats 0 in
theorem s25_N4 : 2 = s25_D4.length := by decide +kernel
def s25_P5 : List (List Nat) := [[6,8,10,1,4,15,3,14,7,12]]
def s25_D5 : List (List Nat) := decS s25_W 4 [0x1306624105724305,0x24130862924]
set_option maxHeartbeats 0 in
theorem s25_I5 : LevelN true s25_T 5 s25_D5 := levelStep_fast (nl := 2) (nx := s25_X4) (decH s25_P5 22 [0x7021081214650403,91631762]) s25_cfg s25_I4 s25_N4 rfl (by decide +kernel)
def s25_X5 := toC16 s25_D5
set_option maxHeartbeats 0 in
theorem s25_N5 : 4 = s25_D5.length := by decide +kernel
def s25_P6 : List (List Nat) := [[0,4,1,2,7,15,5,9,13,14,11,8,3,6,16,17]]
def s25_D6 : List (List Nat) := decS s25_W 5 [0x621530096621505,0x5019524130572153,33]
set_option maxHeartbeats 0 in
theorem s25_I6 : LevelN true s25_T 6 s25_D6 := levelStep_fast (nl := 4) (nx := s25_X5) (decH s25_P6 48 [0x7636030305430294,0x180918102020272,0x1695949091395121,0x119101190]) s25_cfg s25_I5 s25_N5 rfl (by decide +kernel)
def s25_X6 := toC16 s25_D6
set_option maxHeartbeats 0 in
theorem s25_N6 : 5 = s25_D6.length := by decide +kernel
def s25_P7 : List (List Nat) := [[1,5,2,3,0,15,14,18,17,16]]
def s25_D7 : List (List Nat) := decS s25_W 1 [2183941]
set_option maxHeartbeats 0 in
theorem s25_I7 : LevelN true s25_T 7 s25_D7 := levelStep_fast (nl := 5) (nx := s25_X6) (decH s25_P7 25 [0x2101203504030201,0x4090832716]) s25_cfg s25_I6 s25_N6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_I7 (by decide +kernel)
def s26_T : Nat := 0xeac8eac8eac8eac8
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Y (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s26_QM : List Nat := [1,2,4,16,32,256,1024,4096]
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s26_PM s26_QM (toC16 s26_t.cuts) (toC16 (s26_t.kws.map mkKwM)) := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s26_P3 : List (List Nat) := []
def s26_D3 : List (List Nat) := decS s26_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s26_I3 : LevelN true s26_T 3 s26_D3 := levelStep_fast (nl := 0) (nx := []) (decH s26_P3 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_I3 (by decide +kernel)
def s27_T : Nat := 0x2ee02ee02ee02ee
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := []
theorem s27_Y : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Y (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64,128,512]
def s27_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s27_PM s27_QM (toC16 s27_t.cuts) (toC16 (s27_t.kws.map mkKwM)) := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P3 : List (List Nat) := []
def s27_D3 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_I3 : LevelN true s27_T 3 s27_D3 := levelStep_fast (nl := 0) (nx := []) (decH s27_P3 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_I3 (by decide +kernel)
def s28_T : Nat := 0xefe0efe0efe0efe
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_y0 : SliceProp true s28_R s28_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
theorem s28_Y : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨s28_y0,by simp⟩
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Y (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s28_QM : List Nat := [1,256,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM (toC16 s28_t.cuts) (toC16 (s28_t.kws.map mkKwM)) := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P3 : List (List Nat) := [[0]]
def s28_D3 : List (List Nat) := decS s28_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s28_I3 : LevelN true s28_T 3 s28_D3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P3 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_I3 (by decide +kernel)
def s29_T : Nat := 0xa32fe000a32fe
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,4,3],false),(0x5555555555555555,4,[2,1,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true),(0x3333333333333333,4,[0,2,3,4],false),(0x33003300330033,3,[0,2,4],false),(0xffff0000ffff,4,[0,2,1,3],false)]
set_option maxHeartbeats 0 in
theorem s29_y0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,5,[0,1,4,3],false) := mkSlice (w := 0) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y1 : SliceProp true s29_R s29_T (0x5555555555555555,4,[2,1,3,4],false) := mkSlice (w := 0) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y2 : SliceProp true s29_R s29_T (0xaaaaaaaaaaaaaaaa,4,[3,4,2,1],true) := mkSlice (w := 1) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y3 : SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y4 : SliceProp true s29_R s29_T (0x33003300330033,3,[0,2,4],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_y5 : SliceProp true s29_R s29_T (0xffff0000ffff,4,[0,2,1,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
theorem s29_Y : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨s29_y0,s29_y1,s29_y2,s29_y3,s29_y4,s29_y5,by simp⟩
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,17,19],[0,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Y (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32,64,128,512,4096,8192,131072,524288]
def s29_QM : List Nat := [1,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 8 8 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s29_PM s29_QM (toC16 s29_t.cuts) (toC16 (s29_t.kws.map mkKwM)) := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xffffccccffffcccc,0xcccccccccccccccc,0xffffff00ffffff00,0xff00cc00ff00cc,0xcccc0000cccc,0xff00cc00ff00cc00]]
def s29_P4 : List (List Nat) := []
def s29_D4 : List (List Nat) := decS s29_W 4 [0x754210754209105,0x643105215]
set_option maxHeartbeats 0 in
theorem s29_I4 : LevelN true s29_T 4 s29_D4 := levelStep_fast (nl := 0) (nx := []) (decH s29_P4 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_X4 := toC16 s29_D4
set_option maxHeartbeats 0 in
theorem s29_N4 : 4 = s29_D4.length := by decide +kernel
def s29_P5 : List (List Nat) := [[11,1,6,8,9,3,0,10,7]]
def s29_D5 : List (List Nat) := decS s29_W 4 [0x5064231506423105,0x2310856231]
set_option maxHeartbeats 0 in
theorem s29_I5 : LevelN true s29_T 5 s29_D5 := levelStep_fast (nl := 4) (nx := s29_X4) (decH s29_P5 11 [0x81076543102]) s29_cfg s29_I4 s29_N4 rfl (by decide +kernel)
def s29_X5 := toC16 s29_D5
set_option maxHeartbeats 0 in
theorem s29_N5 : 4 = s29_D5.length := by decide +kernel
def s29_P6 : List (List Nat) := [[0,2,4,5,1,9,8,11,10]]
def s29_D6 : List (List Nat) := decS s29_W 1 [2299141]
set_option maxHeartbeats 0 in
theorem s29_I6 : LevelN true s29_T 6 s29_D6 := levelStep_fast (nl := 4) (nx := s29_X5) (decH s29_P6 23 [0x5031212021030210,75510902]) s29_cfg s29_I5 s29_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_I6 (by decide +kernel)
def s30_T : Nat := 0x1a1a1a1a1a1a1a1a
def s30_R : List Nat := [0,1,2]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := []
theorem s30_Y : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Y (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16]
def s30_QM : List Nat := [1,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 31 3 5 32 1057 32767 s30_PM s30_QM (toC16 s30_t.cuts) (toC16 (s30_t.kws.map mkKwM)) := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x4444444444444444,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b0]]
def s30_P1 : List (List Nat) := []
def s30_D1 : List (List Nat) := decS s30_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s30_I1 : LevelN true s30_T 1 s30_D1 := levelStep_fast (nl := 0) (nx := []) (decH s30_P1 0 []) s30_cfg (LevelN_nil true s30_T 0) rfl rfl (by decide +kernel)
def s30_X1 := toC16 s30_D1
set_option maxHeartbeats 0 in
theorem s30_N1 : 2 = s30_D1.length := by decide +kernel
def s30_P2 : List (List Nat) := [[0,1]]
def s30_D2 : List (List Nat) := decS s30_W 4 [0x1063150310431303]
set_option maxHeartbeats 0 in
theorem s30_I2 : LevelN true s30_T 2 s30_D2 := levelStep_fast (nl := 2) (nx := s30_X1) (decH s30_P2 2 [16]) s30_cfg s30_I1 s30_N1 rfl (by decide +kernel)
def s30_X2 := toC16 s30_D2
set_option maxHeartbeats 0 in
theorem s30_N2 : 4 = s30_D2.length := by decide +kernel
def s30_P3 : List (List Nat) := [[2,3,0,1]]
def s30_D3 : List (List Nat) := decS s30_W 1 [4611]
set_option maxHeartbeats 0 in
theorem s30_I3 : LevelN true s30_T 3 s30_D3 := levelStep_fast (nl := 4) (nx := s30_X2) (decH s30_P3 4 [12816]) s30_cfg s30_I2 s30_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_I3 (by decide +kernel)
def s31_T : Nat := 0x35a035a035a035a
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s31_y0 : SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_y1 : SliceProp true s31_R s31_T (0x3333333333333333,4,[0,3,2],false) := mkSlice (w := 0) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_y2 : SliceProp true s31_R s31_T (0x5555555555555555,4,[2,1,3],false) := mkSlice (w := 0) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_y3 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false) := mkSlice (w := 0) s31_B s4_B s4_L (by decide +kernel)
theorem s31_Y : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨s31_y0,s31_y1,s31_y2,s31_y3,by simp⟩
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[(1,0,1)]),(0,[]),(1,[]),(3,[]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Y (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,64,256,512]
def s31_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s31_PM s31_QM (toC16 s31_t.cuts) (toC16 (s31_t.kws.map mkKwM)) := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffaaffaaffaaffaa,0xfff0fff0fff0fff0,0xf000f000f000f00,0xafaaafaaafaaafaa]]
def s31_P3 : List (List Nat) := [[6,1]]
def s31_D3 : List (List Nat) := decS s31_W 3 [0x210744106454104]
set_option maxHeartbeats 0 in
theorem s31_I3 : LevelN true s31_T 3 s31_D3 := levelStep_fast (nl := 0) (nx := []) (decH s31_P3 2 [16]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_X3 := toC16 s31_D3
set_option maxHeartbeats 0 in
theorem s31_N3 : 3 = s31_D3.length := by decide +kernel
def s31_P4 : List (List Nat) := [[5,8,7,3,1,9,0,10,2]]
def s31_D4 : List (List Nat) := decS s31_W 3 [0x1036542104521035,2]
set_option maxHeartbeats 0 in
theorem s31_I4 : LevelN true s31_T 4 s31_D4 := levelStep_fast (nl := 3) (nx := s31_X3) (decH s31_P4 16 [0x5837651040402321]) s31_cfg s31_I3 s31_N3 rfl (by decide +kernel)
def s31_X4 := toC16 s31_D4
set_option maxHeartbeats 0 in
theorem s31_N4 : 3 = s31_D4.length := by decide +kernel
def s31_P5 : List (List Nat) := [[2,0,9,3,4,8,10]]
def s31_D5 : List (List Nat) := decS s31_W 1 [135220]
set_option maxHeartbeats 0 in
theorem s31_I5 : LevelN true s31_T 5 s31_D5 := levelStep_fast (nl := 3) (nx := s31_X4) (decH s31_P5 9 [0x654030210]) s31_cfg s31_I4 s31_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_I5 (by decide +kernel)
def s32_T : Nat := 0x3ee03ee03ee03ee
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_y0 : SliceProp true s32_R s32_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s32_B s30_B s30_L (by decide +kernel)
theorem s32_Y : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨s32_y0,by simp⟩
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Y (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,32,64,128,256,512]
def s32_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s32_PM s32_QM (toC16 s32_t.cuts) (toC16 (s32_t.kws.map mkKwM)) := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s32_P4 : List (List Nat) := [[0]]
def s32_D4 : List (List Nat) := decS s32_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s32_I4 : LevelN true s32_T 4 s32_D4 := levelStep_fast (nl := 0) (nx := []) (decH s32_P4 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_I4 (by decide +kernel)
def s33_T : Nat := 0xf33ee000f33ee
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s33_y0 : SliceProp true s33_R s33_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s33_B s31_B s31_L (by decide +kernel)
theorem s33_Y : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨s33_y0,by simp⟩
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,8,9,12,13,16,17,18,19],[0,4,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Y (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,64,128,256,512,4096,8192,65536,131072,262144,524288]
def s33_QM : List Nat := [1,16,1024,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff s33_PM s33_QM (toC16 s33_t.cuts) (toC16 (s33_t.kws.map mkKwM)) := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s33_P6 : List (List Nat) := [[0]]
def s33_D6 : List (List Nat) := decS s33_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s33_I6 : LevelN true s33_T 6 s33_D6 := levelStep_fast (nl := 0) (nx := []) (decH s33_P6 1 [0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_I6 (by decide +kernel)
def stop_T : Nat := 0xf00bf0f0c0ab8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[5,4,1,3,2],false),(0xff00ff00ff00ff,8,[0,5,1,4,2],false),(0xffffffff,8,[0,1,4,3,2],false),(0x3333333333333333,8,[0,4,5,2,3],false),(0xffff0000ffff,8,[0,1,5,2,3],false),(0xcccccccccccccccc,7,[0,5,4,3,2],false),(0x2222222222222222,6,[5,4,3,2],false),(16711935,6,[1,0,2,4],false),(65535,6,[0,1,2,3],false),(0x33333333,6,[0,3,4,2],false),(0x505000005050000,4,[1,3,5],false),(0xaaaaaaaa,5,[1,3,4,2],false),(0xaaaaaaaaaaaaaaaa,7,[1,5,4,3,2],false),(0xa0a00000a0a0000,4,[1,3,5],false),(0xa0a00000a0a,4,[1,3,5],false),(43690,4,[1,2,3],false),(0x55555555,6,[4,1,3,2],false),(0x55005500550055,6,[5,1,4,2],false),(0xff000000ff,5,[0,5,2,1],false),(0x30300000303,4,[0,5,3],false),(0x1111000011110000,4,[3,5,2],false),(0xcccc0000cccc,5,[0,5,2,3],false),(0x5500000055,3,[5,2,1],false),(11141290,3,[1,2,4],false),(0xc0c00000c0c,3,[0,5,3],false),(0xcccccccc,4,[0,4,3,2],false),(0xcc00cc00cc00cc,4,[0,5,4,2],false),(13369548,3,[0,4,2],false),(0x4444444444444444,4,[4,5,3,2],false),(0x22002200220022,3,[5,2,4],false),(0x404040404040404,3,[4,5,3],false),(0x8888888888888888,4,[2,3,5,4],true),(13107,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0x5555555555555555,9,[5,4,1,3,2],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y1 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,5,1,4,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y2 : SliceProp true stop_R stop_T (0xffffffff,8,[0,1,4,3,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y3 : SliceProp true stop_R stop_T (0x3333333333333333,8,[0,4,5,2,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y4 : SliceProp true stop_R stop_T (0xffff0000ffff,8,[0,1,5,2,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y5 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,5,4,3,2],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y6 : SliceProp true stop_R stop_T (0x2222222222222222,6,[5,4,3,2],false) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y7 : SliceProp true stop_R stop_T (16711935,6,[1,0,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y8 : SliceProp true stop_R stop_T (65535,6,[0,1,2,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y9 : SliceProp true stop_R stop_T (0x33333333,6,[0,3,4,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y10 : SliceProp true stop_R stop_T (0x505000005050000,4,[1,3,5],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y11 : SliceProp true stop_R stop_T (0xaaaaaaaa,5,[1,3,4,2],false) := mkSlice (w := 1) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y12 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,5,4,3,2],false) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y13 : SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[1,3,5],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y14 : SliceProp true stop_R stop_T (0xa0a00000a0a,4,[1,3,5],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y15 : SliceProp true stop_R stop_T (43690,4,[1,2,3],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y16 : SliceProp true stop_R stop_T (0x55555555,6,[4,1,3,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y17 : SliceProp true stop_R stop_T (0x55005500550055,6,[5,1,4,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y18 : SliceProp true stop_R stop_T (0xff000000ff,5,[0,5,2,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y19 : SliceProp true stop_R stop_T (0x30300000303,4,[0,5,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y20 : SliceProp true stop_R stop_T (0x1111000011110000,4,[3,5,2],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y21 : SliceProp true stop_R stop_T (0xcccc0000cccc,5,[0,5,2,3],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y22 : SliceProp true stop_R stop_T (0x5500000055,3,[5,2,1],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y23 : SliceProp true stop_R stop_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y24 : SliceProp true stop_R stop_T (0xc0c00000c0c,3,[0,5,3],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y25 : SliceProp true stop_R stop_T (0xcccccccc,4,[0,4,3,2],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y26 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[0,5,4,2],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y27 : SliceProp true stop_R stop_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y28 : SliceProp true stop_R stop_T (0x4444444444444444,4,[4,5,3,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y29 : SliceProp true stop_R stop_T (0x22002200220022,3,[5,2,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y30 : SliceProp true stop_R stop_T (0x404040404040404,3,[4,5,3],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y31 : SliceProp true stop_R stop_T (0x8888888888888888,4,[2,3,5,4],true) := mkSlice (w := 3) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_y32 : SliceProp true stop_R stop_T (13107,4,[0,2,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,stop_y1,stop_y2,stop_y3,stop_y4,stop_y5,stop_y6,stop_y7,stop_y8,stop_y9,stop_y10,stop_y11,stop_y12,stop_y13,stop_y14,stop_y15,stop_y16,stop_y17,stop_y18,stop_y19,stop_y20,stop_y21,stop_y22,stop_y23,stop_y24,stop_y25,stop_y26,stop_y27,stop_y28,stop_y29,stop_y30,stop_y31,stop_y32,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(19,[]),(24,[]),(7,[]),(29,[]),(14,[]),(20,[]),(8,[]),(21,[]),(9,[]),(30,[]),(22,[]),(27,[]),(13,[]),(18,[]),(25,[]),(5,[(1,1,4)]),(5,[]),(6,[]),(11,[]),(8,[(1,2,3)]),(5,[(1,1,4),(3,3,5)]),(7,[(1,1,3)]),(23,[]),(10,[(1,0,1)]),(26,[]),(1,[(1,1,4)]),(32,[]),(16,[]),(31,[]),(28,[]),(5,[(1,3,4),(1,1,4)]),(6,[(1,0,3)]),(3,[]),(8,[(1,1,3)]),(1,[]),(1,[(1,0,3),(1,1,4)]),(17,[]),(18,[(1,1,2)]),(0,[]),(4,[]),(0,[(1,2,3),(1,0,4),(3,3,6)]),(1,[(3,3,4),(1,5,1)]),(4,[(1,2,3),(1,4,5)]),(15,[]),(3,[(1,2,3),(1,4,5)]),(9,[(1,1,3)]),(12,[]),(3,[(1,2,3),(2,5,4)]),(4,[(1,3,4),(1,2,3)]),(8,[(2,2,3)]),(4,[(1,2,3)]),(2,[]),(3,[(1,3,4),(1,2,3)]),(4,[(1,1,4),(1,2,3)]),(2,[(1,1,3),(0,4,5)]),(5,[(1,3,4)]),(13,[(1,0,1)]),(3,[(1,2,3)]),(0,[(1,3,4),(1,0,4),(3,3,6)]),(8,[(1,1,3),(2,2,3)]),(2,[(1,1,3),(3,4,5)]),(1,[(1,0,3),(3,3,4)]),(1,[(1,1,4),(1,2,5)]),(1,[(1,1,4),(3,3,5)]),(7,[(1,1,3),(2,2,3)]),(1,[(3,3,4)]),(5,[(2,1,4)]),(4,[(1,3,4),(1,2,3),(3,4,6)]),(1,[(1,0,3),(1,1,4),(3,3,6)]),(1,[(1,3,4)]),(2,[(1,1,3),(3,4,5),(3,3,4)]),(1,[(1,0,3),(3,3,4),(1,6,1)]),(1,[(1,1,4),(2,2,5)]),(4,[(1,3,4)]),(7,[(2,2,3)]),(9,[(1,0,2)]),(4,[(1,2,3),(3,4,5)]),(4,[(1,1,4),(1,2,3),(3,4,6)]),(0,[(1,0,4),(1,3,5)]),(2,[(1,1,3),(3,0,5)]),(1,[(1,1,4),(1,3,5)]),(0,[(1,3,4),(1,5,0)]),(7,[(1,2,3)]),(1,[(1,0,3)]),(2,[(1,0,2),(1,1,3),(0,5,6)]),(2,[(1,0,2),(1,1,3),(3,2,4)]),(9,[(3,1,3)]),(2,[(1,1,3),(2,5,0),(3,4,5)]),(1,[(1,1,4),(3,3,4)]),(1,[(1,2,4),(1,1,4)]),(0,[(1,2,3)]),(3,[(1,2,3),(0,4,5)]),(6,[(3,1,3)]),(1,[(1,0,3),(1,1,4),(3,3,4)]),(0,[(1,2,3),(1,0,4)]),(2,[(1,1,3),(3,0,5),(1,2,6)]),(1,[(3,2,4),(1,1,4)]),(0,[(1,3,4),(2,5,0)]),(0,[(2,2,3),(1,0,4)]),(0,[(1,2,3),(2,0,4)]),(8,[(2,1,3)]),(14,[(1,0,1)]),(1,[(1,1,4),(3,2,5)]),(1,[(3,0,2),(1,1,4)]),(2,[(1,1,3),(0,4,5),(3,3,4)]),(3,[(1,3,4),(1,2,3),(3,4,6)]),(5,[(1,1,4),(0,3,5)]),(1,[(1,3,4),(1,1,4)]),(2,[(1,0,2),(1,1,3),(3,5,6)]),(7,[(1,0,2)]),(1,[(1,1,4),(0,2,5)]),(3,[(1,3,4)]),(2,[(1,1,3),(2,5,0),(3,4,5),(3,3,4)]),(6,[(2,0,3)]),(2,[(3,1,4),(1,5,3)]),(2,[(1,0,2),(3,1,4)]),(1,[(1,0,3),(1,1,4),(0,3,6)]),(1,[(1,2,4)]),(0,[(1,3,4),(1,0,4)]),(10,[(2,0,1)]),(1,[(2,2,4)]),(0,[(1,2,3),(1,0,4),(0,5,6)]),(0,[(1,0,4)]),(1,[(0,2,4),(1,5,1)]),(4,[(1,1,4)]),(6,[(1,2,3),(1,0,3)]),(10,[(1,0,2)]),(1,[(1,3,4),(2,5,1)]),(3,[(1,2,3),(2,4,5)]),(1,[(3,0,2),(1,1,4),(2,2,6)]),(7,[(3,2,3)]),(1,[(1,1,3),(1,5,4)]),(1,[(3,2,4),(1,5,0),(1,1,4)]),(15,[(1,0,2)]),(1,[(2,2,4),(2,1,4)]),(1,[(3,2,4)]),(1,[(1,1,4),(0,2,4)]),(1,[(3,3,4),(2,5,1)]),(5,[(1,1,3)]),(2,[(1,0,2),(3,1,4),(2,5,6)]),(1,[(2,2,4),(1,1,4)]),(4,[(1,1,4),(2,2,3)]),(11,[(1,0,1)]),(2,[(1,0,2),(1,1,3),(3,3,4),(2,7,2)]),(1,[(1,2,3),(1,1,4)]),(9,[(0,1,3)]),(9,[(1,0,2),(3,2,3)]),(9,[(1,0,2),(1,1,2)]),(3,[(1,2,3),(2,5,4),(2,4,5)]),(1,[(1,3,4),(3,3,4)]),(2,[(1,0,2),(0,4,5),(1,1,6)]),(1,[(3,0,2),(1,1,4),(1,2,6)]),(0,[(1,0,4),(3,3,5)]),(2,[(1,1,3),(3,0,5),(3,3,4)]),(1,[(1,1,4),(3,2,5),(1,0,6)]),(1,[(0,2,4)]),(1,[(3,0,2),(1,5,3)]),(0,[(1,2,3),(1,0,4),(3,3,6),(2,5,6)]),(1,[(1,1,3),(3,3,4)]),(1,[(2,1,4),(3,3,4)]),(1,[(3,3,4),(3,5,1)]),(0,[(1,2,3),(3,1,4),(1,6,0),(3,3,7)]),(0,[(1,2,3),(3,1,4),(1,6,0)]),(0,[(1,2,3),(2,5,4)]),(0,[(1,2,3),(3,4,5),(3,0,6)]),(1,[(2,2,4),(1,5,1)]),(0,[(1,2,3),(0,4,5),(1,0,6)]),(1,[(3,0,2)]),(0,[(1,2,3),(1,0,4),(2,5,6),(1,4,7)]),(0,[(1,2,3),(1,0,4),(2,5,6)]),(0,[(1,0,4),(2,5,3),(1,2,3),(2,7,0)]),(0,[(1,0,4),(1,2,3),(2,6,0)]),(1,[(2,2,3)]),(0,[(1,2,3),(2,5,0),(1,4,6)]),(0,[(1,2,3),(2,5,0)]),(1,[(2,1,4),(1,0,3),(0,6,2)]),(2,[(1,2,3),(0,5,4)]),(1,[(1,0,3),(3,3,4),(3,6,1)]),(1,[(1,0,3),(0,5,2),(3,3,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,2,4),(1,0,4)]),(6,[(1,0,2)]),(3,[(1,2,3),(3,0,4),(2,6,1)]),(0,[(1,3,4),(1,0,4),(3,0,5)]),(1,[(1,1,4),(1,0,3),(0,6,2)]),(2,[(1,0,2),(1,2,3),(0,6,4)]),(1,[(1,0,3),(2,1,4),(3,3,4)]),(0,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(1,0,4)]),(0,[(1,0,4),(1,2,5)]),(4,[(1,2,4),(2,5,3)]),(1,[(1,0,3),(1,1,4),(0,3,4)]),(1,[(1,0,3),(0,5,2)]),(6,[(1,2,3)]),(2,[(1,0,2),(2,1,3),(3,2,4)]),(4,[(2,1,4)]),(7,[(2,0,2)]),(1,[(1,2,3),(0,5,4),(1,1,4)]),(1,[(1,0,3),(1,2,4)]),(0,[(3,2,4),(1,5,0),(3,3,6)]),(1,[(3,2,4),(1,5,1)]),(0,[(3,2,4),(1,5,0)]),(2,[(1,0,2),(1,1,4),(2,6,2)]),(1,[(1,0,3),(3,2,4),(1,6,1)]),(1,[(1,0,3),(3,2,4)]),(1,[(1,2,4),(2,5,3)]),(0,[(1,0,4),(3,2,5),(1,3,6)]),(0,[(1,0,4),(1,2,5),(3,3,6)]),(0,[(3,0,4),(1,5,3)]),(0,[(3,0,4)]),(0,[(2,0,4)]),(0,[(1,2,3),(1,0,4),(3,3,6),(0,5,6)]),(0,[(1,0,4),(1,0,3)]),(0,[(1,1,3)]),(4,[(1,2,3),(1,2,4),(2,6,3)]),(0,[(1,0,4),(1,3,5),(3,3,5)]),(3,[(1,2,3),(1,2,4),(2,6,3)]),(0,[(3,2,4),(1,5,0),(1,3,6)]),(0,[(3,1,4),(1,0,3)]),(0,[(1,0,3)]),(0,[(1,0,4),(1,0,3),(3,3,5)]),(1,[(1,1,4),(1,2,4),(2,6,3)]),(1,[(1,2,3),(2,5,4),(1,1,4)]),(1,[(1,2,3)]),(0,[(1,0,2)]),(0,[(2,2,3),(2,0,4)]),(0,[(1,0,2),(1,3,4)]),(0,[(1,0,2),(1,3,4),(1,0,4)]),(0,[(1,0,2),(1,0,4)]),(0,[(1,3,4)]),(0,[(2,2,3)]),(1,[(1,2,4),(2,5,0),(1,1,4)]),(0,[(1,2,3),(1,0,1)]),(0,[(1,3,4),(1,2,5)]),(0,[(1,3,4),(1,2,5),(1,0,4)]),(0,[(3,1,4)]),(0,[(1,3,4),(3,2,5)]),(0,[(1,3,4),(3,2,5),(1,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,3,4),(1,0,4),(1,2,6)]),(0,[(1,3,4),(1,0,4),(1,2,6),(3,3,7)]),(0,[(1,3,4),(1,0,4),(3,2,6)]),(0,[(1,3,4),(3,0,4)]),(0,[(1,3,4),(2,0,4)]),(0,[(1,3,4),(1,5,0),(3,3,6)]),(0,[(1,3,4),(1,5,0),(3,0,5)]),(0,[(3,3,4)]),(1,[(1,1,4),(2,2,3)]),(0,[(3,1,4),(1,5,3)]),(4,[(2,0,4)]),(17,[(3,2,3)]),(2,[(1,0,2),(3,2,4),(0,4,5)]),(2,[(1,0,2),(3,2,4),(3,4,5)]),(16,[(2,0,2)]),(11,[(3,2,3)]),(4,[(2,0,3)]),(4,[(1,2,3),(2,0,4)]),(4,[(1,2,3),(0,0,5)]),(4,[(1,2,3),(2,0,5)]),(4,[(2,0,4),(1,5,2)]),(1,[(1,0,3),(0,3,4)]),(0,[(1,2,4)]),(0,[(1,2,4),(1,3,4)]),(0,[(1,2,4),(1,3,4),(1,0,4)]),(0,[(1,2,4),(2,0,4)]),(0,[(1,2,4),(2,5,3),(1,0,6)]),(5,[(3,1,3)]),(0,[(1,2,4),(2,5,3)]),(2,[(1,1,4),(2,5,2)]),(0,[(1,2,4),(2,5,0),(1,3,6)]),(3,[(1,0,1),(2,2,4)]),(5,[(1,0,2)]),(1,[(1,0,3),(1,2,4),(2,6,3)]),(6,[(1,1,2)]),(4,[(1,2,4)]),(2,[(1,0,2),(1,1,4)]),(1,[(1,0,3),(3,2,4),(2,5,6)]),(2,[(1,0,2)]),(12,[(1,1,3)]),(1,[(1,0,3),(0,2,4),(1,6,1)]),(5,[(1,1,4),(1,0,2)]),(0,[(1,2,4),(2,5,0)]),(1,[(0,2,4),(1,0,3),(0,6,2)]),(1,[(2,2,3),(2,5,0),(3,3,4)]),(1,[(1,1,4),(2,2,3),(2,6,0)]),(3,[(2,2,3),(1,0,1),(0,6,4)]),(3,[(2,2,3),(3,0,4),(2,6,1)]),(1,[(2,2,3),(2,5,0)]),(3,[(1,2,3),(1,0,1),(0,6,4)]),(6,[(1,0,3),(2,4,1)]),(3,[(1,0,1),(1,3,4),(0,5,6)]),(1,[(3,0,2),(3,1,2)]),(1,[(3,0,2),(2,2,4)]),(1,[(3,0,2),(2,2,4),(1,1,4)]),(1,[(3,0,2),(2,2,4),(2,1,4)]),(1,[(3,0,2),(3,3,4)]),(1,[(3,0,2),(3,3,4),(1,6,1)]),(3,[(3,0,4),(1,2,3),(2,3,4)]),(2,[(1,1,3),(2,5,0),(2,1,4),(1,7,3)]),(1,[(3,0,2),(1,1,4),(3,1,2)]),(1,[(3,0,2),(3,1,4)]),(1,[(3,0,2),(2,1,4)]),(1,[(3,0,2),(2,2,4),(1,6,1)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(0,4,5),(1,1,6)]),(0,[(1,2,3),(0,5,4),(1,1,6),(3,0,5)]),(0,[(1,2,3),(0,4,5),(1,0,6),(3,3,7)]),(1,[(0,2,4),(2,1,4)]),(0,[(1,2,3),(0,5,4),(3,0,5)]),(0,[(1,2,3),(1,1,4)]),(0,[(1,2,3),(1,1,4),(0,5,6)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,2,4)]),(0,[(1,2,4),(1,0,3)]),(8,[(1,1,2)]),(1,[(3,2,4),(1,5,0)]),(0,[(3,2,4),(1,5,3)]),(0,[(3,2,4),(1,5,3),(1,0,6)]),(0,[(3,2,4),(1,5,3),(3,0,6)]),(2,[(3,1,4),(1,5,2)]),(1,[(3,2,4),(1,5,3)]),(0,[(3,2,4),(1,5,0),(1,0,3)]),(1,[(2,2,3),(3,3,4)]),(3,[(3,3,4)]),(3,[(1,2,4),(2,5,3)]),(0,[(3,2,4),(1,0,3)]),(0,[(1,2,3),(1,4,5)]),(1,[(3,0,2),(2,4,5)]),(1,[(3,0,2),(2,4,5),(1,1,6)]),(1,[(3,0,2),(1,5,3),(2,2,4)]),(1,[(3,0,2),(1,5,3),(1,1,4)]),(1,[(3,0,2),(1,5,3),(3,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,7,9,11,18,19,24,25,26,27,32,33,34,35,36,37,39,48,49,50,51],[0,1,2,6,8,10,12,13,14,15,16,17,20,21,22,23,28,29,30,31,38,40,41,42,43,44,45,46,47,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,128,512,2048,262144,524288,16777216,33554432,67108864,0x8000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000]
def stop_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768,65536,131072,1048576,2097152,4194304,8388608,0x10000000,0x20000000,0x40000000,0x80000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 333 333 0x1ffffffffff 23 41 0x20000000000 0x4000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xfffffffff0f0f0f0,0xffffaaaaffffaaaa,0xffccffccffccffcc,0xff00ff00f000f0,0xfff0fff0fff0fff0,0xf0f00000f0f0,0xfffffffffff0fff0,0x5544554455445544,0xffffffff0000f0f0,0xffffff00ffffff00],[0xffccffcc,0xffff0000f0f0,0xffffffffff00ff00,0xfff0fff0,0xf0c0f0c,0xf0f0f0f00000000,0xff00fff0ff00fff0,0xf0f0f0f0fffcfffc,0xfffff0f0fffff0f0,0xff00ff000000f0,0xffffffffcccccccc,0xf0c0f0c0f0c0f0c,0x3333333330303030,0xfffffffffcfcfcfc,0xf000f000f000f0,0xffffffffffff0000],[0xfffffffffffff0f0,0xffccffccf0c0f0c0,0xffccaa88ffccaa88,0xffffaaaa,0xcc00cc00cc00cc,0xf0c0f0c0f0c0f0c0,0xf0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffff5544ffff5544,0xfff00000fff0,0x3330333033303330,0xfffcfffcfffcfffc,0x3030303030303030,0xffcc0000ffcc,0xff00aa00ff00aa,0x554400005544],[0xffffccccffffcccc,0xbabababababababa,0xffffffff30303030,0xff00ff00ff00f0,0xffffaaaaf0f0a0a0,0xf0f0a0a,0xffffffffff00fff0,0xffffffff00f000f0,0xfffffffff0c0f0c0,0xf0f0a0a0f0f0a0a,0xf0f0a0a0f0f0a0a0,0xbbbbbbbbbabababa,0xff00ff00fc00fc,0xff000000f0,0xff00ffffff00fff0,0xfffffffff0f0a0a0],[0xfffffff0fffffff0,0xff00ff00ff0cff0c,0xff00fff0,0xffffff00f0f0f000,0xff30ff30ff30ff30,0xff00ff00fff0fff0,0xcccc8888cfcf8a8a,0xffff0f0f00000000,0x5554555455545554,0xfffc0000fffc,0xffcc0f0c,0xffff00ffffff00f0,0xff33ff33ff30ff30,0xffffffffa0b0a0b0,0xfffcaaa8fffcaaa8,0xf0f0c0c0f0f0c0c0],[0xfcfc0000fcfc,0xf0f0c0c0f0f0c0c,15728880,0xfffffff0,0xffff0000fff0,0xffffffffff30ff30,0xffffffff0000fff0,0xffffffff000000f0,0xff00ff00300030,0xffffeeeefcfcecec,0xff00ff00f000a0,0xff00ff00b000b0,0xfffff0f0,0xffffff00,0xf000a000f000a,0xffffffff33303330],[0xff30ff30,0xccffccffccfcccfc,0x33003300300030,0xffffffff0f0c0f0c,0xffffffff00ff00aa,0xa0b0a0b0a0b0a0b0,0xf5f4f5f4f5f4f5f4,0xffccffcc0f0c0f0c,0xfff0ffc0fff0ffc0,0xfff0aaa0fff0aaa0,16711850,0xffcc0f0cffcc0f0c,0xfffcfffc,0xff00ff00c000c0,0xaabbaabbaabaaaba,0xff00ff00ff0fff0a],[0xf3f0f3f00300030,0xffffffff0000f0c0,0xffccffcc0000f0c0,0xfff0fff0fffcfffc,0xf0f0f000f0f0f000,0xffff0000fffff0f0,0xffff3030ffff3030,0xf0000000f0,0xf0f0f000f0f0f00,61680,0xf0f0f0f0fffffff0,0xf0f0f00,0xfffffffff0f0f000,0xfffffffffffcfffc,0x3333333333303330,0xfffffffffffffff0],[0xcfcf8a8acfcf8a8a,0xffffffffccfcccfc,0xffffffffccccfcfc,0xfffff0c0fffff0c0,0xffff0f0cffff0f0c,0xffffffff55445544,0x3333333300300030,0x3333333300003030,0xfcfcececfcfcecec,0x3300333033003330,0xffccfffcffccfffc,0xffccffccffccf0c0,0xf5f40000f5f4,0xffff0f0ffff00f00,0x5555555555545554,0xffcc0000ffcc0f0c],[0xf0f0f0f000f000a,0xfffffffffff0ffa0,0xffff0000fffc,0xfffceeecfffceeec,0x55440f0c5f4c,0x5f4c5f4c,0xfcfcfcfc,0xffffcccc,0xff00f000ff00f0,0xffff00f0ffff00f0,0xff00cc00ff00cc,0xfc00fc00fc00fc,0xff0fff0f00000000,0xffffffffffffff00,65520,0xbaba0000baba],[0xfffffffff0f0c0c0,0xffff0000ffffffcc,0xf3f0f3f00000000,0xffffffff00fc00fc,0xf0c0f0c0,0xffffffff00ff00f0,0xfff0ffa0fff0ffa0,0xff00ff00fffcfffc,0xff00ff00ffffffcc,0xf0c00000f0c0,65484,0xff00ff00fffffff0,0xff00ff00ff00fff0,0xf0f0f0f000300030,0x3300330033303330,0xf0fff0faf0fff0fa],[0xffccf0c0ffccf0c0,0xccccccccfffcfffc,0x33303330,0xf0c00000f0c,0xffccffccfffcfffc,0xffff0000fffffff0,0xf0f0f0f0f0f0f00,0xf0f3f3f00003030,0xf0f0f0f0f0c0f0c,0x4444444455545554,0xff000a00ff000a,0xffffaaaafff0aaa0,0xff00aa00ff0faa0a,0xffffffaafff0ffa0,0xffffffff000f000a,0xff00aa00f000a0],[0xf0f00000fffc,0xffff0f0c,0xfffffffff0fff0fa,983050,0xff00ff55f000f050,0xff0fff0ffc0cfc0c,0xff33ff33ff00ff30,0xcfcfcfcfcfc0cfc0,0xf0c5f4c0f0c5f4c,0xfffffffffff0aaa0,0xffffffffffccf0c0,0xff00ff00cc00fc,0xffffffff00300030,0xffccaaa8ffccaaa8,0xff00ee00fc00ec,0xff00ff000000c0],[0xf0f0a0b0fffcaab8]]
def stop_P4 : List (List Nat) := []
def stop_D4 : List (List Nat) := decS stop_W 23 [0x21dc4d5fa0109795,0x4095502178d50149,0x95669193dc508ae9,0x8a9a1095608ce94,0x9ca409501096bb95,0x9b9560e9490950e,0x50a2d8a40950e949,0x602e96b570109b4d,0x14909560a2d49095,0xd5014921d7950e9,0x1490a79501490a1,0x50d193501096b795,0x2e95fa0109b95669,28576]
set_option maxHeartbeats 0 in
theorem stop_I4 : LevelN true stop_T 4 stop_D4 := levelStep_fast (nl := 0) (nx := []) (decH stop_P4 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_X4 := toC16 stop_D4
set_option maxHeartbeats 0 in
theorem stop_N4 : 23 = stop_D4.length := by decide +kernel
def stop_P5 : List (List Nat) := [[346,0,336,340,3,113,1,352,21,355,342,341,348,343,339,338],[333,32,337,38,350,351,152,130,354,353,347,12,345,144,18,334],[117,6,183,344,2,349,298,299,127,107,335,94,24,4,60]]
def stop_D5x0 : List (List Nat) := decS stop_W 32 [0x2e9495608c149096,0x9b9608a1409b9660,0x66089a109608e940,0x213dc89667021b4d,0x49b96602e949b966,0x6597810a296608c1,0x7810929657810a29,0x913096689a218965,0x30a657d9130a657d,0x14094bb96597d91,0xa021b96608e94096,0x9b965fa0810965f,0xb67088a109601ca4,0x70862d16013095bc,0x309cb66701933c66,0x40d02149c4d67019,0x702374d667082e96,0x923dc67bb0810966,0x67193094c6601]
set_option maxHeartbeats 0 in
theorem stop_I5x0 : LevelN true stop_T 5 stop_D5x0 := levelStep_fast (nl := 23) (nx := stop_X4) (decH stop_P5 33 [0x22190092a81aeada,0x34a86949693a5949,0xa89159294795a219,0x7a993a06]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x1 : List (List Nat) := decS stop_W 32 [0x92a0966719309896,0x926701309b966014,0x701962d36601d701,0x409b96675c130966,0x40d0814921d60e93,0x4910d64a66971936,0x6590214979659021,0x216bb96708109cb,0x9b95548dd921366,0x96708109b960149,0x602e944b608a8c14,0x4909b96609a13096,0x9660193fc096601,0x8a9a2166019352d,0x193096502e916b66,0x9466fa0217967bb0,0x66088ce946608a2e,0x8111d6fb708142d,0x933a66702e9366c7,420209]
set_option maxHeartbeats 0 in
theorem stop_I5x1 : LevelN true stop_T 5 stop_D5x1 := levelStep_fast (nl := 23) (nx := stop_X4) (decH stop_P5 37 [0xb98a1a96a89fa581,0xe93949d90b39a0c9,0xb59519d90aa33f95,0x996927909101]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x2 : List (List Nat) := decS stop_W 32 [0xa2138966702158d6,0x8b096669213dc669,0x6601932c09660193,0x81094c660a2d8409,0x2d09667810989667,0x6021472db9608147,0xe93409608a142a09,0x96b660f1d3409660,0xa466ac7193560810,0x6509a13096602e9c,0x49097955014909b9,0xd192670130979601,0x65f9fa21796670a4,0x3095baa65708111d,0x98965781094c601,0x9160e91340965781,0x65081096b65fa02e,0x40a10d666971931b,0x8140a796081]
set_option maxHeartbeats 0 in
theorem stop_I5x2 : LevelN true stop_T 5 stop_D5x2 := levelStep_fast (nl := 23) (nx := stop_X4) (decH stop_P5 29 [0x9a6464a7a4aa1a99,0x9d952a291a92ba93,0x9b974b093b77939e,12]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x3 : List (List Nat) := decS stop_W 32 [0x94b79608e914096,0xb66719309296014,0x1ca4097966719309,0x140a661a69719360,0x608a14097960892d,0x149097966744d213,0x19366697193a9660,0x6501492a09665ac7,0x2130b6619340900d,0xd6575c13096550d,0x1340a79601340a1,0x1490a650814921d6,0x965081490a65908,0x14934d796508c149,0x9640d0214979652,0x65213dc8965089a1,0x972b193660216b79,0x9682d081468d666,0x708109796e0d0814,0x56950d19136]
set_option maxHeartbeats 0 in
theorem stop_I5x3 : LevelN true stop_T 5 stop_D5x3 := levelStep_fast (nl := 23) (nx := stop_X4) (decH stop_P5 27 [0x819ba22946742939,0xcae9c9b98aca5a5,0xba0a7610a7]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5x4 : List (List Nat) := decS stop_W 9 [0x810929667d913096,0x9aa6521296b79667,0x36589a2189670810,0xfa0810966050d192,0xe914966fa021b966,1538]
set_option maxHeartbeats 0 in
theorem stop_I5x4 : LevelN true stop_T 5 stop_D5x4 := levelStep_fast (nl := 23) (nx := stop_X4) (decH stop_P5 8 [0x39f909f9890a5b6]) stop_cfg stop_I4 stop_N4 rfl (by decide +kernel)
def stop_D5 : List (List Nat) := ((stop_D5x0 ++ stop_D5x1) ++ (stop_D5x2 ++ (stop_D5x3 ++ stop_D5x4)))
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := (LevelN_append (LevelN_append stop_I5x0 stop_I5x1) (LevelN_append stop_I5x2 (LevelN_append stop_I5x3 stop_I5x4)))
def stop_X5 := toC16 stop_D5
set_option maxHeartbeats 0 in
theorem stop_N5 : 137 = stop_D5.length := by decide +kernel
def stop_P6 : List (List Nat) := [[2,0,1,24,21,4,11,12,10,3,20,6,60,9,22,69],[23,38,94,15,32,7,31,71,30,86,68,72,78,18,36,5],[19,96,88,8,85,87,65,41,63,73,149,109,93,169,185,28],[127,16,105,106,463,154,335,455,59,14,434,373,462,410,469,334],[130,377,422,395,396,107,388,179,370,404,365,46,347,344,360,444],[439,76,426,412,351,456,382,391,431,425,176,400,401,375,461,104],[366,384,379,421,102,429,158,380,353,349,411,403,364,57,408,348],[342,343,346,350,432,389,358,376,407,178,362,285,440,187,357,361],[423,367,418,390,355,294,111,354,92,126,290,283,331,433,430,436],[459,464,416,441,171,415,300,438,420,414,148,333,467,340,341,468],[458,445,446,399,339,451,336,409,186,117,17,393,437,371,386,289],[383,398,424,345,143,356,363,369,405,406,449,280,281,394,192,329],[147,374,427,428,368,352,435,151,303,381,337,387,330,62,133,392],[155,198,140,232,385,195,29,419,460,452,332,453,413,450,442,466],[448,295,417,34,443,465,454,40,222,25,13,162,50,215,217,191],[307,284,378,54,372,359,83,157,397,338,212,142,241,402,49,114],[199,271,447,306,457,90,286,297,97,291,37,287,89,254,42]]
def stop_D6x0 : List (List Nat) := decS stop_W 32 [0x38b0974a66972137,0x7c3d021497966021,0x192347608140929,0xd7602132c097661d,0x1329aa73960234d6,0x7502149297979972,0x814097620d081409,0x9760824d21477a60,0x234e6d66a608140,0x4f6d760d91340976,0xb70213f0d7396023,0x130b739572132979,0x7db5721329739572,0x213297db59721329,0x9660814909699597,0x814094c7602149b,0x410d750814098975,0x5902134797590213,0x72133a75702e9137,0x4d6672133a897669,92411027]
set_option maxHeartbeats 0 in
theorem stop_I6x0 : LevelN true stop_T 6 stop_D6x0 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 117 [0x21d4792418915d2c,0x473c395858585858,0x614ad0931d4798b9,0x390939bba941d5a9,0x51d2717394933989,0xdda19c96ad45ad09,0xdea61db925d4cb61,0x1d81d4cb71d44c35,0xb97c55d6c5c45d89,0x1d7c9a7c8c65d87c,0x9c3aa1d0975d91d8,0x5610ac595d885d28,0xdf9b1db5dbca5d10,0xc5df929b1df9b1]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x1 : List (List Nat) := decS stop_W 32 [0xd34097081409b96,0x9750213fca976026,0x2134a975902134a,0xc75021307da97d0d,0x9b70213759021349,0x796999b702137c0d,0x759a21329650216b,0x2912d79957230c29,0x4c76ac7213657213,0x7213098976721309,0x442d6502138ba976,0xd760814ab6fb081,0x602e934660814099,0xd021347608134ab7,0x17d75821296b6644,0x72130a29757d9213,0x9297572130a29759,0x6081409b97572130,0x60d347602e934b97,0x6030d13409739602]
set_option maxHeartbeats 0 in
theorem stop_I6x1 : LevelN true stop_T 6 stop_D6x1 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 133 [0x90b4dbc1dd5dfacc,0x1de1d91d4d1d41be,0x51e5d47202d4f1dd,0x2bebbbaa5aa5aadc,0xd8918903bec0ec05,0x6d1891891f5d112,0xfcc9132d22dda1fc,0x454a16d10d00dc91,0x94939354947ad26d,0xbac74b7093942d30,0xd14952d74b720d74,0xb08ad03b00949036,0xd72d62dda161bb03,0xc40d292dc982d230,0x20d74dbe981da2dc,0x872046d7]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x2 : List (List Nat) := decS stop_W 32 [0x352d09760213d346,0x9660cc1340976021,0x7609a213657820c2,0x42a097995721c329,0x75714dd921376013,0x2138b739602138b,0x32c7502e91496996,0x96021354d7396021,0x9a21799602132c73,0x1376701930966708,0x727d02137397bb02,0x2137670237d1376,0xcb767821896647d7,0x67019233a7670821,0x1472d767062d2137,0x37608a2142a76082,0x821b9799502173d,0x921366708a213767,0x9767030d21377ecd,0x7bb02130]
set_option maxHeartbeats 0 in
theorem stop_I6x2 : LevelN true stop_T 6 stop_D6x2 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 136 [0x956d4798b941891,0x6d066d5b06326363,0x86d076d5bba05b06,0x92079209ad29e946,0x6c75c58dc96d7877,0x132d1a37b9079b90,0xd1afb1a5ab2d1a5a,0x2796b201d2dc2d10,0xa3692369312026b,0xc6db6d3a6d00d692,0x6dbcd6d13e2d0359,0xd74978b92179e6dc,0x359250df2d007df6,0x911911903d8ce1d0,0xc2d13d1201]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x3 : List (List Nat) := decS stop_W 32 [0x21497601d7bb0217,0x6505c13409759508,0x7ec821296fb70821,0x19130976c708216,0x6b66019345aa9757,0x976c701923660821,0x6701309739670130,0x40a782d508214799,0x191340a75901913,0x2389665ac0193475,0x1377821c92966719,0x64d2134757d5702,0x4a97651923400d76,0x57082e9176690193,0x923cb74a67019237,0x9667021367d76701,0x89a2129640d08214,0x3b0d739672138975,0x9967213897396721,0x57021374d7]
set_option maxHeartbeats 0 in
theorem stop_I6x3 : LevelN true stop_T 6 stop_D6x3 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 142 [0x60d541d817d527b0,0x7d26d27d337d27d3,0xa003d30a303d33,0xa36347d6306360a3,0x3023d2b323d3035,0x916161638c04c23d,0x169189133d1a1495,0x1c910d691692157d,0xa30a343d3aad0a3,0xd70d16aa9043d303,0x3d592cdc05630550,0x1217a59e6d1280d5,0x7d067d0f96b20d2d,0x3b0ec0eccad0bad6,0x3d161dac969da06d,6]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x4 : List (List Nat) := decS stop_W 32 [0x4d2147608142a097,0x1b75821477d66086,0x60134ab766901934,0x70d79960134ab739,0x5702f3d179957213,0x9b964a6721389799,0x1913409a9701340,0x1343c739601343c7,0xc9657d921c369960,0x75f9fa82167d9213,0x21487d7502e91ca4,0xa7590821410d7508,0x821479759508140,0xc29657021371d759,0x667bb01923757821,0x9135baa657d9230c,0x29659092d2134756,0x9569719137597821,0x2d214765fa082173,0x4a60193409759089]
set_option maxHeartbeats 0 in
theorem stop_I6x4 : LevelN true stop_T 6 stop_D6x4 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 111 [0x7342df2de971d4e9,0xfacc77d2dad90d73,0xb4e90b473d46d1b4,0x97091b41bd1d83d1,0x1243d19219629674,0xd8b02993d0290290,0xd097d87d2a2952a0,0xd63b060604aa7d41,0x179629612c2d12b7,0xd2a02a30a32a0179,0xdead8a119595a072,0x92a0303b0da3d0c7,776146]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x5 : List (List Nat) := decS stop_W 32 [0x9213657d921304d7,0xb797d6702137597d,0x19340977021309c,0x77a601934097620d,0x3095b76a60193409,0x2a6601d702166701,0x5f90814097602149,0x2129766902b19347,0x3767bb082175789a,0xc70213784d6c7021,0x496a1d5021496996,0x88a1409650e1d21,0x89a216602144bb97,0x92137657d9213760,0x65230c5b296db57d,0x81d340975fa0212a,0x6019340991d76019,0x40990d7601934ab6,0xd765782129760193,0xb7d2137670213a7,103]
set_option maxHeartbeats 0 in
theorem stop_I6x5 : LevelN true stop_T 6 stop_D6x5 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 130 [0xd02c92a162d2a12a,0x89b3dd2de2d12163,0x7be7d07bb7db3d1,0x8b0c3d807b07bfad,0xa171dc3d9a0c3d08,0xbd013d3b621c0d6,0x505f7d0f7d80163,0x8d4d3d49bd3d505,0xdbf2d49b41bde3d,0x5bba05b02d8c2d0d,0x92a6d028d318d5b0,0x2962930d1992d0c1,0x6d0338db0d038d06,0xd0911a1091d3dfb5,0x126b7940d48d0a2b,89]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x6 : List (List Nat) := decS stop_W 32 [0x1312d73970213cb7,0x6395213400d76702,0x782138976019343c,0x21366c7021311d76,0x976019238b6675c,0x8a214b976088a14,0x14b976082e94b976,0x966019232c66088c,0x7670813097670810,0x702133c7670213b9,0x140976bb0213cb76,0x4b76082e9466088c,0x24d21347502e914,0x1934760f1d23466,0x9760213dc661a69,0xc7d23466019343a,0x4094b767088a2176,0x896601923fc66081,0x602135bcb76721ba]
set_option maxHeartbeats 0 in
theorem stop_I6x6 : LevelN true stop_T 6 stop_D6x6 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 189 [0xfaab1fad9ab79159,0xabd9ab3bd53dabd9,0x916947d16186d2d9,0xd958d12691fc6911,0xf3d47a21d58d2d92,0x68ddbf3de0ddb49b,0xf3d68dd5d45de0d7,0xd904dd978d6a455d,0x95a7a31d78d6a04d,0xd593c3a5922d3a25,0x3aea3ae1de3d4c18,0x83d76d2e2d13d00d,0x80d080d83d012ac0,0x44921b917a53d010,0x74b708d4094bd25d,0xda2d74b74b50d6c,0x288d210d0ddce0dd,0x1ca9e5d88d2d92d9,0x5d0a5d98d0d6db90,0x2490202020fb31db,0x2d24cea28de3d259,0x7ab8da8d6aa8d6a0,0xd26914d69214d692,0xb3d17a5914dc8]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x7 : List (List Nat) := decS stop_W 32 [0x3494d76013409b97,0x5657192329739621,0x5719230b76697193,0x21c9650bc1340976,0xfb081ca442d7fa08,0xca4b976081ca4097,0x7601934092976021,0xd92137601934090b,0x76019343b0975957,0x9a21ca6fb570821,0x821759578212975,0x656972b191376c57,0x21ca47976fa0821,0x3f0d7602144b7976,0xb765782189757021,0x21311d767019231,0x821497575c213657,0x975fa02179640d50,0xd0821465a3d02147,0x5088a1409782]
set_option maxHeartbeats 0 in
theorem stop_I6x7 : LevelN true stop_T 6 stop_D6x7 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 128 [0x2c917e941b52d4cc,0x5bd1bc2c2190dc0d,0x8a08a1912d1595a1,0xbf6d254957906bd0,0xf1d07d2a0d49f1d9,0xb21dc930db2df0d1,0xd3d8d24d38bd7bdf,0x2d48d0a24d3d8d24,0x21f8d2c0d536e8d8,0x35d34d034d8a334d,0x44da9a0d490365d0,0xd9c690a54debd0d0,0xbd79169e8d66b690,0xd8ab0d96d509df99,0xd8aa3d93daa5aa19,0xbbd525abd8a5aa19,6608027]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x8 : List (List Nat) := decS stop_W 32 [0x7081309757081096,0x34a9765701930975,0x5f9021497979b021,0x1409752144b29797,0x396023480d75088c,0xda97602b1934097,0x1d02134a97521340,0x3c96590d7d213476,0x76702b1923709a21,0x92139c7395701309,0x7976021e7d34757d,0x19ea340975782129,0x934750814094b760,0x6508216b74a66901,0x1497976c57019237,0x5022d21496502d1d,0x129aa75013409b97,0x9765719238975782,0x9213aa756971913a,0x49660bc13409757d,5834785]
set_option maxHeartbeats 0 in
theorem stop_I6x8 : LevelN true stop_T 6 stop_D6x8 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 98 [0x95a40d395aa1d392,0x4d39ea74d01d29d3,0xbb93d49194d39d28,0xbdb8dfb20949d0b4,0xba0200b0959d1ac,0xd2011d0dbd11d0ba,0xdea2bb490969d1c0,0x1d52b1892c54d201,0x9c5daaf91305eb00,0x19c916e90975050f,0x9829809061970d0c,0x87d879debd2]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x9 : List (List Nat) := decS stop_W 32 [0x41b0975081ca4097,0xb667192329660193,0x970213aa76719230,0x1329739672132973,0x702149c92a699672,0x1409796508142a09,0xa213757b3d821608,0x9661a72138976509,0x6702137976021497,0x72137570a4d19217,0x977021309aa765ac,0x8140975021c1d497,0x1d7650814ab77a50,0x70213a9767019235,0x29aa63970213a976,0x52135b29aa7521c3,0x2147976bb0213aa7,0xc73950213fc7608a,0x3409897601934094,0x60193409a976019]
set_option maxHeartbeats 0 in
theorem stop_I6x9 : LevelN true stop_T 6 stop_D6x9 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 137 [0x7d1991fbd44d9b42,0x9991f0d991991915,0x2d99199191219911,0xc9da36d19119991b,0x89a09a89d809a0da,0xbfae9a4d4e9089d0,0x4dc4d4b4d4cac1d0,0xba05354d444db4d7,0xc5ca9877d29039d5,0xeba3d8b8d4da98b6,0xc4de4dd4da9d4d8,0x5d33d36399d94dac,0x9df95a9f4d84d1f,0x9591213909390ca9,0xd1b97ac962962962,0x132d1a18964d49e0,37133]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x10 : List (List Nat) := decS stop_W 32 [0x2129660193409da7,0x975050d192137678,0x193409767b019340,0x76019234a0d761a0,0x3409a976013409a9,0xbaa767d921363901,0x39502138b7602135,0x3432d76013409797,0x395021354d760192,0x3095b739502132c7,0x976a5fa82165701,0x5081490976f90814,0x217976502149b976,0x9761a69721376708,0x1923fc76023480d0,0x966d0d0192347650,0x6650213dc7578218,0x9343a7502c1d492a,0x36670821aa766901,0x57213b0d76569719,57]
set_option maxHeartbeats 0 in
theorem stop_I6x10 : LevelN true stop_T 6 stop_D6x10 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 110 [0x99a9d399a9d3993,0xdf8d69d00cd03c99,0x9119199199096ab9,0xdf4d1791999151d9,0x14a724ca52d44a16,0xb938a3aa8a293f4d,0xb9a905de4d4cb1cd,0xeb74d050d05d59a0,0x2a091a1794115d1c,0xd098d3c9d2693693,0xdb6dbc216a0505d9,0xa591195921c59384,0xe9d33d15970d5]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x11 : List (List Nat) := decS stop_W 32 [0x2e91473957213897,0x976f901934097608,0x134ab767c019340,0xa7db501340a7395,0x901340a7db590134,0x7d6605c134097995,0x65721ba89757021f,0x2138976701913097,0x3739501343c74a57,0xd5702137c0d57021,0x213784d570213708,0x765019238b76575c,0x23400d618d508214,0x9765019232c7619,0x70821c96b6657081,0x31b0b71a56971913,0x76701902d2375721,0x91343c76701923a9,0x3c76701923aa7601,0x65089a2176501934]
set_option maxHeartbeats 0 in
theorem stop_I6x11 : LevelN true stop_T 6 stop_D6x11 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 76 [0x3049a9a0d5cb930c,0x60606fc89096ac1d,0x91612f0d1a1c8d65,0x149792d91960d691,0x4dd9a959df9d1f9d,0x32b3032b9c395970,0x21299d1c032cd32b,0x9d5ba17ad9ab70d1,826626]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x12 : List (List Nat) := decS stop_W 32 [0xd492a66b1d702137,0xb76ac019346502d1,0x212a6b66501934a,0xb097b1d572132975,0x908140a297502138,0x9297508140a2975,0x9701340979650814,0x57d92137502132c0,0x97520d08140971a,0xd91340a750d9134,0x30b7590d91340a75,0x5721329a97572b21,0x3299c7572130ba97,0x96502149b965721,0x60814094c7508149,0x409da76081409897,0x2d7602e913476081,0x213494d739021343,0x7977089a21c97395,0x72133a8975721329,5]
set_option maxHeartbeats 0 in
theorem stop_I6x12 : LevelN true stop_T 6 stop_D6x12 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 107 [0xf95f95f9566b263d,0x18918913cd8912d1,0x414a44cd50505050,0x93a82d393a72d39,0xca473dca4cafa40d,0xadca4cab4d94dca4,0x2d130d92d41ad4a0,0x54a5a950c1b9d26,0xd4a49d459a8b5b0d,0xcba4d401dc7dea61,0xd22d3989c4dcb4,0x473d1220d720d7a8,14274819]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6x13 : List (List Nat) := decS stop_W 25 [0x40979760213471d7,0x73902134a0d76081,0x21349c76021349c,0x989757213094c7db,0xa650814ab6572130,0x7508140a65908140,0x81340a759081340a,0x1b7590213428d750,0x2130929756971913,0x92a76501d7021767,0x5081409b97650214,0x2d0975030d134097,0x8d02134097502135,0x1c96e0d021340973,0x7501342a097089a2,0x61a701923]
set_option maxHeartbeats 0 in
theorem stop_I6x13 : LevelN true stop_T 6 stop_D6x13 := levelStep_fast (nl := 137) (nx := stop_X5) (decH stop_P6 77 [0x64de4d4a2d490949,0xdc9a1d160de9d109,0x2ad2a242d299c160,0xd2997dd7d393a79d,0x7d393a3917d2ad5c,0x3ad90d895d85d29a,0xe7df0d3c3ad251d,0x905d7a4d59a8b07b,0xd0940941ad4a0ade,0x311d011d0ba0ba75,0x80d1ce94]) stop_cfg stop_I5 stop_N5 rfl (by decide +kernel)
def stop_D6 : List (List Nat) := (((stop_D6x0 ++ (stop_D6x1 ++ stop_D6x2)) ++ ((stop_D6x3 ++ stop_D6x4) ++ (stop_D6x5 ++ stop_D6x6))) ++ ((stop_D6x7 ++ (stop_D6x8 ++ stop_D6x9)) ++ ((stop_D6x10 ++ stop_D6x11) ++ (stop_D6x12 ++ stop_D6x13))))
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := (LevelN_append (LevelN_append (LevelN_append stop_I6x0 (LevelN_append stop_I6x1 stop_I6x2)) (LevelN_append (LevelN_append stop_I6x3 stop_I6x4) (LevelN_append stop_I6x5 stop_I6x6))) (LevelN_append (LevelN_append stop_I6x7 (LevelN_append stop_I6x8 stop_I6x9)) (LevelN_append (LevelN_append stop_I6x10 stop_I6x11) (LevelN_append stop_I6x12 stop_I6x13))))
def stop_X6 := toC16 stop_D6
set_option maxHeartbeats 0 in
theorem stop_N6 : 441 = stop_D6.length := by decide +kernel
def stop_P7 : List (List Nat) := [[0,1,2,4,3,10,11,8,24,16,6,22,12,20,5,21],[7,31,9,34,57,36,23,18,42,48,32,50,46,14,19,62],[38,26,53,45,43,55,27,102,54,49,80,17,41,61,64,13],[63,81,89,120,30,15,77,75,87,103,104,44,37,59,73,124],[90,97,141,134,108,128,33,129,56,29,76,92,143,110,135,28],[111,47,67,115,83,68,114,65,138,78,166,93,193,122,101,350],[174,39,170,137,72,82,439,644,132,106,603,172,699,534,436,471],[522,559,627,352,377,35,753,560,709,548,131,79,374,542,388,674],[91,654,437,126,163,683,435,653,659,660,738,292,663,643,98,690],[86,446,25,526,623,116,69,610,147,708,100,721,773,625,742,691],[184,302,701,402,532,133,155,396,550,343,498,345,499,483,645,376],[703,599,492,204,400,516,514,94,392,354,340,743,385,763,336,567],[40,749,762,464,369,752,397,333,362,538,670,741,539,695,472,697],[734,465,685,399,626,494,488,744,606,673,258,454,502,594,575,504],[486,569,732,371,615,682,686,544,417,529,503,573,602,581,452,419],[412,624,445,523,450,373,260,248,593,341,426,729,440,646,634,431],[755,358,747,635,609,735,678,433,661,475,662,469,301,748,467,457],[459,633,736,656,651,489,617,259,157,577,578,616,696,380,167,681],[751,555,200,580,351,363,710,561,707,589,590,443,628,160,607,765],[570,591,712,714,640,693,145,657,698,139,146,689,406,182,293,687],[308,726,288,767,60,468,508,405,334,537,408,338,342,497,203,482],[474,592,552,422,533,511,337,372,349,485,361,347,319,547,395,366],[274,378,58,740,355,565,461,553,393,365,403,557,470,540,208,541],[713,528,566,684,518,519,386,383,520,384,521,205,562,473,353,390],[649,527,410,466,451,506,484,413,428,140,423,574,434,407,477,545],[411,513,424,418,401,425,148,725,711,642,453,500,556,430,480,758],[481,760,360,444,604,586,509,722,717,512,658,476,737,680,639,612],[585,335,754,357,266,381,718,327,676,449,665,692,583,505,456,611],[438,554,367,442,404,493,515,618,510,375,458,525,631,368,650,597],[622,688,568,496,517,490,576,96,563,669,379,432,242,356,427,723],[159,52,637,177,702,531,572,716,85,771,150,632,161,677,571,668],[638,620,757,759,596,715,647,296,613,165,629,720,142,746,619,733],[608,235,705,206,598,724,641,671,750,588,766,630,648,664,614,621],[719,579,652,706,667,728,88,675,197,731,739,672,756,772,730,601],[255,238,391,727,447,252,253,346,198,543,394,564,421,398,551,387],[409,348,558,339,429,501,416,323,121,277,694,463,761,495,524,257],[279,305,460,216,221,328,584,455,770,267,325,364,240,218,322,194],[251,389,700,275,51,414,478,344,546,74,420,309,507,530,415,382],[535,536,207,600,273,151,549,261,270,491,479,487,359,764,441,587],[311,704,228,318,462,191,655,223,636,605,370,245,679,448,109,582],[666,745,264,246,595,768,769]]
def stop_D7x0 : List (List Nat) := decS stop_W 32 [0x211c3857021351d7,0x496602138b699570,0x98602132c660213,0x21340986021343a,0x87a602134098620d,0xbc21376a60213409,0x30c85721c3296570,0x5019213489957021,0x147650192343b89b,0x7a60214ba76088a2,0x9213486a60214ba7,0x192134a9861d501,0x98390192134a986,0x9b7021364a602134,0x721329757230c296,0x1347995721329765,0x60213409298502e9,0x60d34650213471d7,0x75690191341b8602,0x4a955d8502134a0d,328211]
set_option maxHeartbeats 0 in
theorem stop_I7x0 : LevelN true stop_T 7 stop_D7x0 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 349 [0x679bde67606e976,0x6dfd60d7910dcfd6,0x91091016a5d2995d,0xfdefdc5d15ab5d10,0x1a091a591c1a591f,0x1a591c595a591c59,0x95a00e591a091a09,0x29925920e10ed5d5,0x694e5d3b20e99299,0xe30e2a0db2a0f5d,0xd06d7a0592a02a44,0x36d26d2a02a02a16,0x2d50e07017017170,0xd6046d1970e060e3,0x606793c56d0cdea5,0x80eaa399a09a66d0,0x19a14c76d393aa39,0x1d90e0941d391894,0xdcaa0e09ca0970d4,0x2dc0eb0e70d20d70,0xb18b142d09282094,0x1ab8b1ab51dab8ba,0x51dab4ab4ab141ab,0xd39d0e1ab1ab41ab,0x62d62d52d4391486,0x96d6920dfb56920d,0xe0ea6d07017069fb,0x6c6db6d1901e0f0e,0x172d79d6d0dde66d,0x6d79e6d92d79082d,0x60de0d790f6d61de,0xd17e0d1a2de0d07d,0xd161d92d66da5de0,0x1d39e0db2d017de0,0x393a71d11e80d397,0x137d3927d33a393a,0x21e2a41393a39039,0x7d57d47d102a12a4,0xc2d39c2d3931e396,0x931e60e3977d0390,0x41e10910910187d3,0x97d161e51efdeede,0xcc0cc0cc0190a7d,0x490b7d49]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x1 : List (List Nat) := decS stop_W 32 [0x349c7569213431d7,0x3750213d13475021,0x6697213656972ea1,0x365d6650192ea348,0x4097608140965021,0x98602134b9760813,0x191348650214ba8,0x986021343c71a569,0x821ca474a5021348,0x134660821ca47fb0,0xb875d021346fb02,0x2134b0d8502b2134,0x9860213423d73950,0x991d8602181d340,0x8602134ab7602134,0x990d83950213489,0x633d021346602134,0xbc213485721ba29,0x2341b85fa0213665,0x4a602345a765019]
set_option maxHeartbeats 0 in
theorem stop_I7x1 : LevelN true stop_T 7 stop_D7x1 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 394 [0xd81d1cc6b1cc16b,0x9f0d49dc2bdc81d8,0x9c7df0dd2d49f0d4,0x4a2bdc2bdc0f0d4,0x7171714a04ad7d49,0x7171717171717171,0xde7d10c9071e171e,0x90c90790e2dc90f7,0x9099189189181e0c,0xa48a3b2c02c1971,0x1e30e01d91e0ee69,0xe69c1e08db1e3b4a,0x901d457d18d01dd1,0x2ef1ec0eb0ee1e6,0xa0a690a28d06d01d,0xd690a690a40a6948,0x690a690a690a3b38,0x412e690a690a690a,0xc5cec91d32e22e69,0xd2025c37d27d1eee,0x9ec09ec09ec42e91,0x8d132e22e5c4b5c0,0x3df2d1ab1ab51d4,0x9097bfb7b097b52e,0xe52e097bfb7b5905,0x2e090a097b090a62,0xbb17b58dfb82e7b7,0xee353ca1353568d1,0x90d3ee15a1d15352,0xe5c1ea1d1ca15a1d,0x91016c16c16c1092,0x981878d59818da10,0x7a9927a0490a2e4,0xa7a13d07a07ad7d,0x2e69fb469fb50a69,0xa270de5d3b4ee0ab,0x992990c2e693920,0xe8bd2e08b2a8b02a,0xb88d02a0f2e8b0e2,0xe03ea8d498d4aba8,0x6a14a14a14a10113,0x9196a1911916a191,0xe23ea0d410910910,0x99423e487daa433,0x4d0e892c02c19719,0x5ee53957b5399a89,24858961]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x2 : List (List Nat) := decS stop_W 32 [0x3429839602134298,0x94a6021348996021,0x13487a4a60213483,0xa602134843d39602,0xb66a4a6021348994,0x657213e2d6572130,0x2b2134859721329,0xa8396021343a8395,0x13453d87a6021343,0x7a39602134839602,0x43a863d396021348,0x6021343a89960213,0x3487a9960213486a,0x708217976a396021,0x2142a767bb021375,0x348582144b297608,0x2b19134861a69021,0xda7502173d365690,0x5697213aa7570821,0x2134857b02134098,0x65019345a7602b19]
set_option maxHeartbeats 0 in
theorem stop_I7x2 : LevelN true stop_T 7 stop_D7x2 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 296 [0xbaeb79ebb8d6ee49,0x8d4393a59992deb1,0xe23d101da2153a55,0x58d698ee3969aa7e,0x243e439995c9eeba,0x6a0da02da0da2124,0x16a06a01906a190,0xd1079c8d06a016a1,0xc1d063e53eb1d0d8,0xe8d83e496939173e,0xec2ec23d10e39139,0x6939aa69da105939,0x98b05988d8b49b0d,0xe7a0ba88daeeb0d4,0x93999242aa260d93,0xeb0d79b0dda0da05,0x49049049449410a3,0x9df8d7373732b3e3,0x1ac3e3733d373290,0x19d05a0d3eceebee,0xd0f3ee3e29ddee29,0x9c543d43d019d019,0x259c239d50954b25,0x7a0e25d1e9c59c4b,0x19219253d192eee2,0xda203dda63d49d2,0x9710169dfee59d59,0x4e0fe14e04e70e,0x229829fa29828298,0x19d919d901982298,0x19d919d91979dd90,0x1899a59069139139,0x8a4101414019c189,83245]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x3 : List (List Nat) := decS stop_W 32 [0x211c75950d921348,0x147570821aa75708,0x957b0213485082e9,0x213471aeb0213473,0x83deb0213471a590,0x821693d59021347,0x9721376708213767,0x9865f90821481a56,0x7019236595082142,0x2135b7eb57021376,0x2147595082147670,0x59508213485c2d08,0x1340976569019347,0x850d921349c85019,0x923da7995702133b,0x2147670235a65701,0xa1d50821475a3d08,0x34f2d8585d082147,0xb1d57021371a5021,0x6082144b7]
set_option maxHeartbeats 0 in
theorem stop_I7x3 : LevelN true stop_T 7 stop_D7x3 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 472 [0x9a9dba7999d4a89d,0x626590590794aba7,0x24e673d671fe2672,0x26262646d262934e,0x630d630d630d6e96,0x9d30db9d630d630d,0x971d30d630d6e96c,0xb3e44e3971d39e93,0x9e9dd9d3954e371d,0x999392fe19397399,0x24525239139164e3,0xa2da219219212421,0x92127b215252192d,0xc9193fe2b1d21921,0xdc91c9298283dfa2,0x293d8284e74efa08,0xef9dfa3bfa94e90e,0x21a21a21a2a4e8c3,0xe1a238dc91a292c9,0x90ad21a42e2c4eb4,0xe2963d1f2d291971,0x1929192919d4e7d4,0x8181818181ad4aa9,0x119119e4e4a2ada9,0xa3d0b4ad3ada3dc9,0xe2d0bc91c96ad5ad,0xa3df4e8ad0b7adc9,0x9ad0b4c0b29c905e,0x29012915ea3dd3e,0xfe29dc90c9012101,0xc90c905a05feaad4,0x5eb3d35e06fe025e,0x9f9a92faa9b3da94,0x5e2a965e55ef9a91,0x192192192a923237,0x1515159192192192,0x35395e57985e3515,0x49049103d49c3d05,0xb4908a49bad8a490,0xcd3d8a04a5e04900,0xd2db5e62d44c4694,0x32d29cad14e7fe49,0x29c9290290e97297,0xc91290c902901290,0xe19719010c901010,0x711911911911918f,0x52d5e52191191c5e,0x3983211d211d211d,0xad39929919398398,0xad9fe315af5ee5ed,0x3b835a360d3dad3d,0x98ead282828293d8,0xe28e1eead282eada,2054]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x4 : List (List Nat) := decS stop_W 32 [0x9234865f90192348,0x5019134098657c01,0xc973950191340986,0xf908214977019213,0x1348508214297985,0x7d921329761a0192,0x40971a50d9213485,0x9960134097396013,0xc1d497572135b297,0xd750214979650821,0x34094c80821ca495,0x7502134098985021,0xd502134757021379,0x43b850192138b7a5,0x82d1d14973950213,0x1347a1d502134750,0x5950214ba750e1d2,0x1341b850f1d21347,0x74a6019234760192,0x70213a975708210c,0xc0d9b0213475]
set_option maxHeartbeats 0 in
theorem stop_I7x4 : LevelN true stop_T 7 stop_D7x4 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 402 [0x495905905979590,0xf3d8ae3d44a4916e,0x9129c902962d04d4,0x1926eb92b9012902,0xcbb92b9fad2b92b9,0xbdcb75e73197cb3,0x93a23a893a49df8d,0x8d89d06a103a23a8,0xea2d49016a1bd49c,0x48a995995192bd36,0xfe3bd8a469afed1d,0x6a03c08a48a469b,0xb2de5e796a01903c,0x92e94bd06ac6d06a,0x3c22b2cfe2e9bb2e,0x2e946e21befedfe2,0x44ecb31b3c31b56e,0x3cbac24d1bcb14d3,0x4d56e66eac2b1bac,0x4d1b86e33d76eac2,0x4d5bd1b0bdfadac2,0x313535095ca531b2,0x6e02a0ffe6bd2a35,0xdb46bddb0dba6e9,0x211e3738bd7bd0db,0xabd9bd7373737373,0x140d1b6e1b6e3729,0x1fc1fc0140d1000f,0x34d5ab5d76d131fc,0x100f4aac1d34dc6e,0xbbeabbeabbeaaa39,0xeae6ebbeabbead6e,0xbb200fea7eae6ebb,0xd525266ebbe9bbea,0x2d323211d211d211,0x191f91232323232c,0xa1da1fc1fc101f91,0xa59a899a899a41ed,0xa7b895ad300f8959,0xd7bbbd17b899a899,0x13a7b3a7b82e8996,0x687873d868681089,0xe9868e96b6d86868,0xe1d6e96492949e97,0x492944dcbd492949,0x39aa39400fe0e54d,0x397039aa]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x5 : List (List Nat) := decS stop_W 32 [0x14b5d7999b021347,0x9750821431d75082,0x2b1923485082148,0x23477a6019234765,0xd0d50213476a6019,0x21347e0d5021347,0x7595021340a8c5d5,0x57821296505c2134,0x214c975701921c37,0x475019213fc7f908,0x19230c759019213,0x21329657d9213657,0x147502135baa77ec,0x578213297508e1d2,0x5d213757002d2137,0x3484a6702137570d,0x82149da739502ea1,0x1b85021342979850,0x1343a89839502134,0x995702ea138502]
set_option maxHeartbeats 0 in
theorem stop_I7x5 : LevelN true stop_T 7 stop_D7x5 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 424 [0xaa399939500fcad,0x923232390391039,0x2192cc219e923232,0xb932b95bb92cc2cc,0x95bdbdb919fab9fa,0x9391f6e4cfab9fa1,0x18b034917e8907e4,0xbf2e016d8b0890,0x4940100b498b498b,0x4904936d4490490,0xf9019f9049049049,0xf1d1f1d591f91f90,0x64d27e55ef90f91,0x86a878490195b37e,0xd8d2ad873d873d27,0x846d2786a8ebd74d,0xa84d74d83d72db6d,0xd753d857e47e6a16,0x636b9d874df8d774,0x8a98a9606077e67e,0xfc5918181a981282,0x7ef6e5994d59600f,0x1f91f9097e73e5a8,0x97aba791a7ef910b,0x7e196a1060606067,0xa16a16a492bdc7eb,0xbdd6d01e01970e16,0x700f6a196a0cd49f,0xb5ed7e493c800f19,0xebd10791bd0e7e19,0x96d95ad979079079,0xcd4bd6d96d96d96d,0x23232f7e379d6d91,0x717121d16a132323,0xe21d7121d1717171,0xe96376769bd77908,0x60679900f6067606,0x7995d60616061761,0x10d5ad21a21a2606,0x2cd21a62e2292e7d,0x52be92be92b1a021,0x5091b2f7e50953cd,0xcb51b53cd1b53cd2,0x999bdcb95e730753,0x4cd10591bb169139,0x71715cda00f]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x6 : List (List Nat) := decS stop_W 32 [0x67021377213c9296,0x8214799670213739,0x477a60821475b3d0,0xa608213486a60821,0x348986a608213487,0x213429a9861a021,0x40985021340ba985,0x2134299c85f90213,0x1913660193409650,0x216670213cb75697,0x75021ca47975fa08,0x21342a7502144b79,0x1366501923489860,0x466702130976c702,0x191345aa98fb0821,0x3a7395f902134850,0x57c0213486019234,0x13409867021ba639,0x95d2d021348502ea,0xc3d508214979]
set_option maxHeartbeats 0 in
theorem stop_I7x6 : LevelN true stop_T 7 stop_D7x6 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 461 [0x907910cd0b00f790,0xac92121c9084d107,0xbad1dd1dc929b8db,0xee3e018e6cdba23d,0x91229c9aadc00f28,0x3bd290c92992d792,0x4d02967cd7960d79,0x9238e192290c929a,0x8d00f29921921231,0x6d8b818ba988bb9,0x98a98fa2e00fe2e8,0xd4a98994a98a984b,0x590a98a98a98a926,0x2f00fd2e4a92121,0xa202a92992995902,0x8e44a48cdda2da2d,0xcd4b7d590590cbd4,0x4a491ad590590599,0xb2e02d4c36ea9d49,0x58e040ec0d48ac2e,0x68e02d7ad4c8ac0d,0xd96d02dc0dacd78e,0xd48a98e88ec0df5,0x97d59d10bcd16dc,0xfe2dc3d0291f2d29,0xa1a0dcdccd290010,0x3decd0aad110f295,0xcd05a015e1aa4e04,0xd0ecda8e28e35e0e,0xc8e826eb8e7fcd43,0xcd7fcd7f8ee8ed8e,0xa8e8e09e7e976e7f,0x210f3ca54e3ca38e,0x93ca0dd3cac5e373,0x3733d3a93a9364ea,0x29c531dd49da93a9,0xc2129c250924b29c,0xb6b0b6b12e9c4b29,0xe34e100b6bda2dd0,0x10410f310f601077,0xedbc9d1d29c91210,0xdc9510f029ddb019,0x47ddb7ad3dd08d38,0xdb3bdbd1d25ec929,0xdd095dda8ef3e4dd,0xc09ca098096c29e5,0x4818109610f6c096,0x9e8905905905952d,0x89a1d4890c8900e3,0x9a890c8939e6ad10,0x9f5d0c6dd10c9a89,0x1c9104a07dd404a9,0xa8dd11a1c91291c9,0x2b60d5a691691691,0xd95d95d95d939101,0x93c52b586ed95d95,55645]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x7 : List (List Nat) := decS stop_W 32 [0x8a21347608214b97,0x40b7601923429760,0x6030d21347601923,0x130c5b760cc21347,0x485021343b098502,0x134d3d7657b01923,0x34760d921347eb02,0x2134e3d76a5d921,0xf0d70bc2134c9759,0xfa08214979b02134,0x2134865082148985,0x65ac021348db5950,0x1370d66505c21348,0x1386570192138572,0x702f3d1639570192,0x2142976702133a75,0xb86a58214297608,0x19134a985021341b,0x96602343a5a75690,0x60821496672138]
set_option maxHeartbeats 0 in
theorem stop_I7x7 : LevelN true stop_T 7 stop_D7x7 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 466 [0xf5ce9dd9d710f91d,0x2820942d5c91e810,0x91d94e49e0991d09,0xe5c095c4b0992e5c,0x41d42d06e0902ef1,0xd0970d0920d09c4e,0xdca0970d20d0920,0x17a19b19b1012027,0xb167d9b19bb4d049,0x9b09b0189010499,0xb00b9b8ad0499b01,0xf0b0499b0b098e9,0x90c090caa0959e91,0xc394aa0caa090c0,0xaa0c79079e5d0c09,0x60641a8d41414140,0xc6d06063c60606e9,0x3b69e00a39994396,0x1391896940a433e,0xc2120c2052595201,0x19b19b19bfbd0120,0x10499b121e9b149,0x2591924a089e079e,0x192192b1da10f219,0x90d10a0d0a0d2192,0x9099399dd39190d1,0x90a399ddf0e39703,0xbeae9eabbeabbea3,0xbeabbeae9eabbeab,0xd5badda98faa9acb,0xa9d64df9a98fa88b,0xa9ea5e990906b99e,0xb49b9e6b7a6b7a6b,0x495bc7dba496bd5,0x1d17121d171490ba,0x9021d50e5cdb10f2,0x49d3dc9049082d4,0xc9049c94944dc949,0xe1dbdd49d3dccd29,0x20c10fcfd6070170,0x2d10f1a21a22959e,0x2f7dc4d26ad1a21a,0x58a98589b8cdd21a,0x7d9b59ba989b83d8,0x9b9a9b979eb91855,0xbb1a9b9a919b919a,0xbaddcd0494ddd101,0xc5055953950c549,0x9d0ad1c9e0151515,0xcdd2cd10d4d8ddf,0x4dd6cdd4d0799ad,0x93dd8eb93b091cb9,0xc1bb939d091c5b95,0xb9249e09b1e1c091,2962]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x8 : List (List Nat) := decS stop_W 32 [0x192132975089a216,0x479857192130b757,0x191345a85f90821,0x985f9d921347395,0x6570821739650134,0x213cb7657082138,0x429757021312d757,0x9501921348ec0821,0xca7d0d5019213485,0x97eb702136570821,0xe5d213475702130,0x8214608214c92a75,0x34750821403d7590,0x967b021348590821,0x13479967b0213483,0x961a02134850f5d2,0x23487a61a0213483,0xd92134c974a65019,0x21381a572132970,0x602ea134098657bb]
set_option maxHeartbeats 0 in
theorem stop_I7x8 : LevelN true stop_T 7 stop_D7x8 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 379 [0x257e7d9e300d231d,0x731d0aef9e84ee9e,0x700d300d37e9731d,0xd06a16a0e10f06a0,0x6a0cbd61d79b4d82,0x6a0ddd78d16a010,0x929cdbdd498adedd,0x11ae048a473fad21,0x29272da929f3d410,0x2e4de9e0edfdd291,0xda9293ba9232309d,0x2293636c9d8dbdad,0x2ae1ed2921212121,0x6e97192323abd25a,0x96d9606060676060,0x4db2d6d96d96d96d,0xfaa923ae21926d9a,0xba92192a9ebd192,0x948eba792ed4a0b0,0x2ed4904ae794aba7,0x832929e5ae838b7d,0x10c910837d9e383,0x2d29e97e9010c901,0x9296e962a096e2a1,0x6d2ad3d0ed1ed29c,0xae293b2a6ae29c9f,0xd140d140d1f10f7,0x524b24b250d54b24,0xeb3d250d250d23ed,0xf9a9fa5f9b3dfa8a,0x5020ffa9aef9fa19,0xfa2f0d2192fa120f,0x2192192192592192,0x320f220f2aaef919,0x9da212139bae51e1,0x180d3981d2da2da3,0x3a43a23a39139139,0x199cae41da2123a2,0x2bd14ed0cd049049,0x4d1191f4d1717119,0x5a1420ff4d7f4d7f,0x919916916dae0601,99445014]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x9 : List (List Nat) := decS stop_W 32 [0x1406d75082149297,0x2a8508214b975082,0x5082142a86508214,0x16d75f982142976a,0x5022d21347508214,0x192348508a21347,0x475026d213477a65,0x36d21347ec0d9213,0x43b09870821c9650,0xd9213404d860213,0x212a7590d9213475,0xb870213c95b75708,0x82146d4765082144,0xd7602b19234750,0x6901913485192134,0x750cc213456d8395,0x702135b865701923,0x4297396570213865,0x7a65082148590821,0x35a75701921351d8,415490]
set_option maxHeartbeats 0 in
theorem stop_I7x9 : LevelN true stop_T 7 stop_D7x9 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 384 [0xb9fae7b97b9eaeb9,0x53db97b91b8ae45e,0xf13137b90bd7eae,0x93cb371399620f52,0x30be14d321933c3e,0x4b20924b30934b09,0x237b921be36ed4b2,0x921921921aeb92b9,0x3531373138783821,0x930930930941d35,0x6b093093203ca093,0xd0491cc591da2be4,0xd04914913ae491b,0xd3be2829fa29491f,0x80ae4be229129884,0xfb46915d3be8205d,0xfb45be3bffdfb169,0xc8d195c7e197ed69,0x21079f916bef91f9,0xd323232323738e23,0xd90d92d91d93225,0xd3b0d90d90d90d91,0x7be3a928282828e4,0x2b39139158231dd2,0xe898be8939599395,0x9a897c898be3ad87,0x8e7c69d17c899a89,0xbe0890b189cb7c16,0xabefc0895c894899,0xecb9be07e0abe0fc,0x4904948accdbbe83,0x29029135d291510,0xdc9edd498ed29c3d,0x2dd490294c49299e,0xdf5e5a010296aed0,0x66aed90d96d96a4,0xd098d4912d2961cd,0x192a92f921922944,0x92192cbef9192d8d,0x119a9dbe4bedf1da,0x290290606005e103,1059073]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x10 : List (List Nat) := decS stop_W 32 [0x2138964a65702138,0x6d137697213c9657,0x708214c94b757026,0x70213aa7670213aa,0xbda850876d214799,0x7019213750192341,0x9898602134094c86,0x213409da86021340,0x1409765697213760,0x986082147976508,0x502134b986508134,0x9234767b01923476,0x502b2134a9861a01,0x343a857c021341b8,0x502134d3d8601921,0x9859502134e3d8eb,0x21343c84a5021340,0xa48c0d5021347650,0x821ca48fb50821c,0x14da760821489765,24706]
set_option maxHeartbeats 0 in
theorem stop_I7x10 : LevelN true stop_T 7 stop_D7x10 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 408 [0x937e01068d110d21,0x290290290790dbd1,0x703030373e930290,0xd815d8a98030d903,0x128a98a98a98a905,0x5a2905a01aa98a98,0xaed1ac9d0790a4d,0x97ae45d1cd079079,0x6d965ad96d9dae07,0x720f3d9645dd917d,0x8937199820f1313,0x29b4d00b0c91c91,0xa01029c9013ddc91,0xa1e19edb02a0ced7,0x7907904ced79058e,0x55da8d4bcd28d4dd,0x717129163d29e3d,0xe0290290290c3d29,0x3b03e8a499404a99,0xefbe6955d4fddebe,0x1d401d26d41ce0c,0xcb122d55d48bdbed,0x918141cb09e9dd9d,0x422d09d5bd0922d0,0x92cefbe4094090dd,0x690a6940a3ce1dd0,0xce4ce694690a690a,0xce34b093299cb095,0x16b189189ded6b15,0x199ded16b1acdded,0x920f35d3a896b16b,0x403d54893a893a89,0xa893a893a893aeed,0xbbe4997e54d99893,0xa89ec459a49a0591,0x9591515105959a59,0x7b69313911921921,0x90a097b997b17b99,0x2dfed7b43e39cae0,0x4aaa0daa0fda20f3,0x77d077dcb94da0d,0x51fd3ca3ca94da0d,0xe3cacbca50953ca3,0xb20f585b830dd56c,0x5ba985bf9db98fa8,0x41545fa8fa28d5b1,0x55d45415]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x11 : List (List Nat) := decS stop_W 32 [0x2134298fb5021347,0x47db5021347995f9,0x59021347db590213,0x213476ac02134799,0x8650213423d8605c,0x134ab87a50213409,0x3733d50213476502,0x7021c9ba69b57021,0x13429865088a2148,0x7601923489739502,0x9234da76019234a9,0x98395021340b8601,0x2134298db5021342,0x95902134298db590,0x38b7570192131b89,0x799502138b765021,0x213453d865021349,0x7669021343a83950,0x21343a86502132c,0x377a5021343a8395,0x61a7021]
set_option maxHeartbeats 0 in
theorem stop_I7x11 : LevelN true stop_T 7 stop_D7x11 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 341 [0xd497916c16c10901,0xbdcf980d81d80d81,0x4df949449ba2bdc2,0xf9590590bad2d496,0x5df9ebbaebba2121,0xb02ceb79f9ba65d6,0x7927eeb0baebda2e,0x6b7a81e0eb0baeb,0x7a997a99097a097a,0x7a07aa9e07ce7a0,0x5b2992995bc9e07a,0xba025b0ced5b0490,0x2abed4a07913d049,0xe2a2bedbe8b2a18b,0xa14a14a012fd8ba3,0x4da6dcadc4d70174,0x9129108ce32da6dc,0xcad0d12912912912,0xa33ce091090ce314,0x5b0189061dc20f4b,0x5b9ad0107a405b0,0x89175d0b079bcd5b,0x52d475d9ed410141,0x41414141019cebad,0x449ba4a0bdd79e3d,0x7deb1ba53eeba2d,0x1090ddd97d4ad121,0xd2c76d10912c092c,0x69e34dc5d2cc5d3f,0x4fdd94fd0fd2cd90,0xdd93fd4fdd90fdd9,0xa1a1c59d92cd9134,0xc5a591c1a091a095,0x2105969aa39aa591,0xa1a09596ddf7d7a0,0x5a59ace1a091a095,0xcebced5d5ad5d93e,0xaa393aac1dbce59c,0x5d21a21a21a21059,0x210d210d263d10d3,0x21a8cd21a]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x12 : List (List Nat) := decS stop_W 32 [0x492a65702b192138,0x2b192134c985021,0x348986021343a898,0x602134b0d8396021,0x89839602134da839,0x2134a9899602134,0x9c9602138bc96396,0x57b02134a9802134,0x348986f902134098,0x757089a2174a6021,0xf908214757bb0213,0x2d21386023480d66,0x96021343b8570190,0x4c97996021343b83,0x7b021340980821ca,0x4da861a021340986,0x1341bc98502b1923,0x502186d34a980192,0x921348650d921348,0x37657213897db50d,0x21343ba98570cc21,80]
set_option maxHeartbeats 0 in
theorem stop_I7x12 : LevelN true stop_T 7 stop_D7x12 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 326 [0xf078d59d13ad321,0x5fd32b533c33c3d2,0x6e514d3d5e535353,0x53525d3b8e5346ed,0xdce39d6ed255fd53,0x7cdce2b925fd33ed,0x591210150d391590,0xba5beb6cd7acdd10,0xcdeb1ba4ba0eb18e,0x102c02c0f3d04d47,0xd595a595a59190d,0x913913959d0d15dd,0x1216fd18d5905907,0x3647e7300d3da2cd,0xd300d3734be74e6,0x976763636373e930,0x828606067606e96e,0x8dbc28282bca98bc,0xf109101018282821,0xe6f20f1ecebaee20,0x3a23defd606010f4,0x960d3fd39992030f,0xca5ea3999242aa29,0xea5eaca5eaca09ea,0xea5ea7fdea5ea7fd,0xacd69169139157fd,0xfb69fb69fbece61e,0x7cfcefb69fbeed69,0xa393a13918901590,0x4a490d6d130f54d3,0x494a49c7dba490de,0xd2d99dd7e490590,0x918cd48dadd79b9e,0xcd7902dd4cd68d17,0x7bd98dd4d79d4d7,0xe92b340290290129,0x480e54dc6e]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x13 : List (List Nat) := decS stop_W 32 [0x821497650821497,0x3a839501340976a5,0x5082142986570213,0x345a660821348986,0x66502343a5a86019,0x395702137508216b,0x213757019213a98,0x4765702130986c57,0xb50821479b019213,0x82147502142a4b7f,0x476f901923477a50,0x192343a867c01923,0x6d86019134097650,0x7021ba7502134a99,0x34839602ea134865,0x8214b9899602ea1,0x42986508a2134865,0x192340b86501923,0xcb865030d2134865,0x213470d86570213,2453]
set_option maxHeartbeats 0 in
theorem stop_I7x13 : LevelN true stop_T 7 stop_D7x13 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 393 [0x91bb951be4dc8e3b,0xb91b6ed091c5b95b,0x1deebe1c1b091c1b,0x4d2de095bd1b091b,0x19b92b921b2b91b1,0xcb9acb919b909eac,0x69230f12d8aacb9a,0x12121330f004d48a,0xa72da98fa4cd1c4d,0xf20121a98188fd4,0x1418a010ad59043,0x7e915105999148a1,0x253d25d79fde97e9,0xfd705d530f93de4d,0xe97e92933d79fd79,0xd4912d29c961d497,0xe9645d290a2e49c1,0x49dcd9ede1d29e96,0x61067e124ee1d9cd,0x10630f95d65adfd,0xd8edfdd291290129,0xfc107bd2a12dc93b,0x99ecaa9919a194d1,0xa109ca6c5dd5ae09,0x91fd6c096cca09c,0x5d32728181ca18ca,0x9b91932323232322,0x2bb933deb9f1da91,0xc10101bc01b9a9b9,0x10179bc101016fdb,0xbc10bc08901bc010,0x7a04049bc100b88e,0x899a899a894cace0,0xdd4c8a08a48a399a,0xd8a697ed5ed02d3,0x986d3a8a467d6fdc,0x11a12912912913a3,0x9940d211a291948d,0xe249940d1240d992,0xd0920d091ce34b2d,0x4590b5909009ca20,0xd494ae6b5907982d,0x9aa090b6b496bed,0x87daaafd39aa39aa,0x706065a0105aaa39,380273]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x14 : List (List Nat) := decS stop_W 32 [0x1342a865021342a8,0x861a02345a76a502,0x213aa85021341ba9,0x6508214a6d757019,0x193409766901934,0x479850211c3aa765,0x650214ba85f90213,0x485019213432d87a,0x2134843d3950213,0x394a50213484a669,0x3a0987a4a5021348,0xd02134098502134,0x29aa7708213c9752,0x475697135b657213,0x822d214760bc213,0xa214708214c92975,0xb702134c92a75088,0x2134a9860192341,0xd857c02134a985f9,0x2134850192134a0,0xa39502134863d395,7]
set_option maxHeartbeats 0 in
theorem stop_I7x14 : LevelN true stop_T 7 stop_D7x14 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 346 [0xb510954b50954b09,0x995420797074de34,0x2b12b14515151545,0xaed65a65a60486d1,0x2323235a45d06060,0x10a7d69d1e2d0323,0x48a00b00b6ddbbd,0xed13e8a4047ce00b,0x9ce8a402deed44c8,0x65a6e3d4c0d36d4,0x17656d065a606e9,0xe393a311951d7991,0x39aa730fc1de8d17,0x8d830f49fed69fce,0x27adabbd12e7daae,0x1399939fed439990,0x3bcce10a390a1012,0xde02a02a690a4afd,0x2d0d292292292295,0x6ded0d2292292d0d,0xb2d7de4a0190d0d2,0x4bd56d019b9de7e0,0x636193c0197de17d,0x1091098c179d0193,0xe8c1a0d18c18c109,0x23232fae3998c15b,0xa95a954ed5faa923,0x1d354eda9584da95,0xc2d3ca0930930934,0x4b30930932193193,0x524b24b250d250d5,0x898de89250d250d2,0xa8c89590899a899a,0x99a899a898de4ad3,0x3a78e8ca7d58c9a8,0x16e494a6b7959059,0x492fd13d497dd6b,0x90590592fd13d7dd,5]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x15 : List (List Nat) := decS stop_W 32 [0x329750b6dcc21348,0x75721b2d36595721,0x213479760192ea34,0x134860214ba89760,0x4dd92134857c02b2,0x859021340a298501,0x4092985021340a29,0xa7082149c9650213,0x2134a975021ca42,0x441d73902134a976,0x502ea134a9860213,0x43b7502ea13441d8,0x9750814096601923,0x508134097502134b,0x5021348590214ba6,0x396f902134883deb,0x21348996f9021348,0x5702132a793d5950,0x134a98502134f0d7,0x7e0d0213465c6d02,0x502134ab]
set_option maxHeartbeats 0 in
theorem stop_I7x15 : LevelN true stop_T 7 stop_D7x15 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 383 [0x12ad79089d151590,0x2db1d79b1d07d790,0x4a0794a104a09dea,0x918917c1930f04a0,0x8918917c17c17c18,0x9990922d995ed7c1,0x959cb0937d27dcb5,0x22dabd9909590599,0x4ce4099909990999,0x15b1ab5bab1abade,0x1ab51dab5b8ddab,0x19b7e59191012159,0xf96be79f91959192,0xaf92acbe63e7902a,0x9def92a02af999d2,0x4a04db40de794e4e,0xd521b091b8fdf6d0,0xdd9f8e5215d90d85,0x5d23ed90d285d205,0x3232322b285d90d8,0x420249929975d232,0x30fe1df3d475d44d,0xd07a0da27a004d4a,0x2b997ada07a07ad7,0x4cb5d012b1192b99,0x8918c13a1a1d18c1,0xa43b3a7ed8c1891,0x6e5debfde9b30f69,0x6ce0ed1de3b48a4a,0xb48fd1adbfd1be69,0x932ce47be69bfd43,0x930be3203dc3cb30,0xa690a34b0930930,0xed690a690a8a0a69,0xa690a690a690a3b1,0xade46944de694690,0x9b0d151f91191f91,0xb0d20b0d05905905,0x3237202327219219,0x39080d3932323232,0x8ce390391039089e,0x149049390a399dd,0x1902a01901f91f91,0x2a03def1d]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7x16 : List (List Nat) := decS stop_W 9 [0x1340a759021340a7,0x8502181d34098502,0xa21365021340991d,0x384a6502345a8509,0x72132961a5701921,0x4a6019213486]
set_option maxHeartbeats 0 in
theorem stop_I7x16 : LevelN true stop_T 7 stop_D7x16 := levelStep_fast (nl := 441) (nx := stop_X6) (decH stop_P7 113 [0xbf965d0791210590,0xa7e9aef9aaedbf9d,0xdc080d065df92adb,0xf92af964d02adc2b,0xadb2ed65ef985e2a,0xf0a6920a690af92,0xa394d30fafd3bc3,0x1d7e9731d7e97692,0x4e2ae208e7300d23,0x300d3731d6def9eb,0x9f2d35d211fd700d,0x1079fbd010d210d1,0xb8de6d0790b4d83d,0x2e43a59a899a047d,14935]) stop_cfg stop_I6 stop_N6 rfl (by decide +kernel)
def stop_D7 : List (List Nat) := ((((stop_D7x0 ++ stop_D7x1) ++ (stop_D7x2 ++ stop_D7x3)) ++ ((stop_D7x4 ++ stop_D7x5) ++ (stop_D7x6 ++ stop_D7x7))) ++ (((stop_D7x8 ++ stop_D7x9) ++ (stop_D7x10 ++ stop_D7x11)) ++ ((stop_D7x12 ++ stop_D7x13) ++ (stop_D7x14 ++ (stop_D7x15 ++ stop_D7x16)))))
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_I7x0 stop_I7x1) (LevelN_append stop_I7x2 stop_I7x3)) (LevelN_append (LevelN_append stop_I7x4 stop_I7x5) (LevelN_append stop_I7x6 stop_I7x7))) (LevelN_append (LevelN_append (LevelN_append stop_I7x8 stop_I7x9) (LevelN_append stop_I7x10 stop_I7x11)) (LevelN_append (LevelN_append stop_I7x12 stop_I7x13) (LevelN_append stop_I7x14 (LevelN_append stop_I7x15 stop_I7x16)))))
def stop_X7 := toC16 stop_D7
set_option maxHeartbeats 0 in
theorem stop_N7 : 521 = stop_D7.length := by decide +kernel
def stop_P8 : List (List Nat) := [[1,0,3,7,9,6,16,8,26,17,18,27,2,56,5,10],[13,12,66,58,84,14,20,51,24,22,70,34,67,19,74,112],[4,46,136,48,125,45,42,156,76,36,83,118,121,75,37,77],[32,49,35,15,99,52,95,53,61,103,43,39,153,28,110,54],[201,324,168,64,139,173,755,428,79,89,63,175,11,62,626,102],[97,684,702,315,272,686,164,250,182,180,471,81,98,827,405,33],[40,765,433,44,482,758,609,699,519,550,119,352,196,751,595,825],[114,55,50,454,189,527,773,737,612,838,398,532,530,349,499,115],[680,852,582,559,583,833,826,655,333,598,553,465,507,515,505,392],[618,590,356,525,357,47,441,733,786,565,145,562,116,452,599,346],[494,623,627,851,578,662,646,443,453,539,82,424,776,687,704,652],[181,370,90,524,716,440,368,439,438,369,461,108,468,450,593,268],[671,787,666,421,449,783,771,697,816,594,831,312,622,753,804,100],[799,766,757,80,665,219,672,549,596,634,597,376,316,723,396,586],[581,675,551,712,408,338,409,720,526,772,736,611,399,837,397,411],[721,531,529,348,400,498,340,402,413,472,415,724,403,414,416,341],[342,393,802,570,567,359,568,190,518,853,489,794,353,730,282,479],[790,521,817,491,829,748,728,808,534,495,365,654,496,830,828,256],[490,510,355,563,344,818,719,742,430,506,343,334,789,547,620,635],[373,372,739,769,538,729,664,746,573,375,533,378,523,545,389,478],[361,469,511,814,406,512,473,800,815,310,466,592,426,205,696,354],[726,470,435,431,785,658,425,513,659,708,564,326,709,555,493,475],[417,542,467,668,543,717,707,591,404,579,759,747,239,447,520,601],[509,383,584,777,560,703,535,188,444,434,448,446,486,689,741,661],[429,442,706,604,554,780,320,577,445,587,588,380,419,460,683,336],[544,754,536,463,351,407,522,644,552,202,762,642,807,767,700,269],[840,781,806,782,734,637,632,335,744,617,649,608,600,621,420,727],[610,819,674,462,809,91,718,749,824,750,791,101,237,488,395,362],[784,761,669,667,740,678,797,788,693,427,823,481,345,850,756,752],[768,714,715,638,624,607,764,625,497,616,701,630,614,615,234,422],[673,603,653,647,648,605,639,801,682,832,640,650,233,710,834,657],[585,835,795,796,812,458,304,738,142,337,561,401,410,412,722,388],[213,317,360,377,265,606,358,613,743,770,842,364,631,504,367,244],[580,517,760,546,502,386,387,339,663,576,487,382,695,391,660,423],[278,485,432,641,457,194,735,516,651,514,602,836,676,839,677,574],[503,846,243,822,314,321,363,199,276,418,540,347,557,558,374,464],[480,492,571,575,692,206,484,537,209,813,645,249,820,636,745,451],[366,803,685,381,628,810,483,474,572,541,556,263,350,793,711,811],[384,844,690,385,390,25,713,778,528,456,229,508,643,792,731,589],[849,841,619,732,779,656,459,698,805,774,775,629,670,371,394,227],[679,500,501,843,705,821,725,694,131,226,691,455,681,379,763,548],[476,436,566,150,437,569,688,845,633,847,848,798,477]]
def stop_D8x0 : List (List Nat) := decS stop_W 32 [0x21345a8602345a6,0x213476021343a765,0x3477a60213473960,0x76a6021347996021,0x213429750bc2134,0x213476a521342976,0xd702ea134c974a60,0x2134797502134d4,0x4e4d750214bada75,0xd7502134a9750213,0x213489750213431,0x441d76902134c975,0xa65702130c750213,0x192134c9760214b,0x134c97502345ada7,0x5a7570211c37f902,0x2134f4d7eb02134,0x1348986021340975,0x502160d3476502]
set_option maxHeartbeats 0 in
theorem stop_I8x0 : LevelN true stop_T 8 stop_D8x0 := levelStep_fast (nl := 521) (nx := stop_X7) (decH stop_P8 754 [0x8591591259dc8059,0xd0591598b2da2d59,0x2020159159869d59,0xd6020ec202010208,0xc1be6a96a960be01,0x679d01da96596160,0x99d89d39a96a96a9,0x90ca9d394390c69d,0x9dd9d39c9db9d0c3,0xa81ad0adcaf9dfce,0xbeb9d3adca1c2adc,0xad4ad1c863beca62,0xad6ad1c11d11d825,0xad01815be1c14be7,0xdbad0121daad9ad8,0xd21de913cad161d9,0x7be01e96be1dad6a,0x3f2d42e2dd2d4c2d,0x3d324262fadead4,0x1bd30bd212fc213d,0xd21212fc232122bd,0xd3bd41243d433d23,0xbd23131353d1314b,0x9a16a13131316bd5,0x9a6a096a17bd8be1,0x6a096a9a096a9a09,0xd9bd8bd19a19a19a,0x7179a19a19aabd63,0x7163d9be73d8963d,0x83d103000dbbd01,0xbd5ad00d03a3d93d,0xb3d51313dbd1010c,0x6a96a96fbdebd631,0xd59d1cd0cd396a9,0xd3910d2cd394391,0xbad39abe63cd3ad1,0x3a0bbe40461634cd,0x9bcbe05cd03a03a0,0x420d40090405cd40,0xabc3d7adbeab17a2,0xcd20d4717a1ab741,0x8cd7cd7240940946,0xb2020bb019029cd4,0x529792920202020b,0x957950299bebe029,0xe8a31d2902909297,0x11ced928a0ce09fb,0xaacd31d41d2d92ce,0x2d9dcd8a2ccdbcd8,0x590d3d2fcdecdd9,0xdd0dd0590309b3ce,0x31e9319b4ce15131,0xd79279313dd52dd1,0x792793a7929792e3,0xc909c95c979c9792,0xc97953c9795cec95,0xd3c93c97954dd793,0x2cf3d15b1191c95d,0x7dd1904d14a16dd1,0x4aadd16dd9dd8dd1,0xa98a9bb14a30dbdd,0xcddaad0840814dbb,0xaddd02024d6ce282,0x212020203aedd03,0x2020202082020201,0x34d0593593015920,0x1fdd197ce0591591,0xce9ce15b1315b8ce,0xd4a101ed0ed134aa,0x20803ed14a30d2e,0x1a0590808080801,0xa01a05901a0cbbce,0x8aadce6cceaa3c01,0x6bfce1ece6b11d82,0xd86ed5edaa4ed3c8,0xcdaa6b9edaa8ed7e,0xced6bbedaed8c9d3,0xdeddad6b11d82cbd,0x131e931ac0de1061,0x301fd30fdfedeed,0xac2bd314fd3fd2fd,0x131e9316fd5fdac3,0x9b1de0290090090,0x7fd290cb2de29]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x1 : List (List Nat) := decS stop_W 32 [0x21b2d34757213296,0x213485f908214750,0x8657b0213485f908,0x134da89957b02134,0x975702133b750cc2,0x2134298021343bc,0xaa75082134da81a5,0x65021343b8570213,0x14797995021343b8,0xda75701921375082,0x8508214da7570213,0x1340b85019213429,0x47eb502134750192,0xc2d0213475950213,0x213475019234da75,0x59502134298569f9,0x2ea13485702135a7,0x4899502ea1348650,0xd0213476a502ea13,0x5f90214ba75d2]
set_option maxHeartbeats 0 in
theorem stop_I8x1 : LevelN true stop_T 8 stop_D8x1 := levelStep_fast (nl := 521) (nx := stop_X7) (decH stop_P8 926 [0x540d51d9fd8fd535,0xcfd3bfdafd52c52c,0xd540d64d54d44d05,0xdd1ed140d84d1374,0xd540da4d383d94d9,0x10efd5340db4d3df,0x90ffd102c10c4d,0xbc9071dc90c9061d,0xc90c90cb4de3de09,0xba10e00ef91af901,0xba397f91af900ef9,0x34d2ae4dd4df950d,0x5de60df960d1a51a,0xe72a760df4df97f9,0xf92a60d50dbaf920,0x7502af90dd60d81d,0x61d07061d0705059,0xd730505050707070,0x60630679050507c,0xd30790302902905d,0x30e91d15d315df2,0x9892979079079079,0x9298929891a1d892,0x89f2d29892989098,0x929891892989191d,0x2125d2020108918,0x40e7bd0202020202,0xd60e50e6de101910,0xd10107010707de35,0x9041035d40e45d35,0xabd04c70e104041a,0x90969296903a0102,0x90e29692969280e6,0xd296929695690969,0x6929692969296974,0x3963963919693929,0x3903963903923919,0x95969394c69628de,0xa239239239023923,0xd4a5b04d4a14a194,0xdb0e1a0e194a355,0xe3c0e3ed4aefd33,0x4a34a3f0ee0e4ad,0x94070d8bd04c01e1,0x65d060640601040a,0x1eb1d70d470de2d4,0xe8948931e21e8901,0x3d89089451e89341,0x8948921e45d28907,0x890b1d89e2d48909,0xdeab75d7a20d8901,0xeab72adeab85d7a9,0x61e0920d795d7abd,0x20e781e09271e20d,0x2b1e09209a1e291e,0x7d1e07c1e0b90209,0xb90b90aa5dcde10,0xb5d8dd10ed084d5a,0x4d0af5de5dd5dc5d,0xe5a0b906d1b90b92,0xdfde1ededdef1ee1,0xacd12ec1d02e0af3,0xb0e10a101016d5a1,0xd26d01e9315b22e0,0x5d39232e131013f5,0x42e3970ee3973977,0x52e32edb80d27d1d,0x2392080d239226d,0x2e62e0c909909901,0xd36d09909984d127,0x1049101fcde1d3a3,0x9e1e1d91ee15a15a,0x2e19915a92e82e09,0x2ec2ed95a15ab2ea,0x3e2020f2ee2e5a1d,0x2093ee0092ee0200,0x9510102021202820,0x5953535935955955,0x3da33e23e13e0595,0x95ee5094ee53590e,0xe3593e93da62e590,0x7ee46d6eeda3da43,0x1030101042e538ee,0xd9ee890d20201010,0x2120263e53e02f5,0xa11a11a1511a1201,0xfd130da73e01dd11,0x6dda3da93e3083ea,0x1d131b901010aee5,0xb901b9013a3ef2e5,0x6061b910a2d66d1,0x60486d0606076d4,0x96dd2d4606060606,0xbeebc0b3ef1d96d4,0xd2d4bc5cbc4bca6d,0x5cc3ebc35c0f1d5c,0x707015c015c05cbc,0xd1010a0d010a0d70,0xc4d10a0d1a0d01a0,0x1010090090102c10,0x10d3ecee41ed3e0,0x501a05050501a01,5]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x2 : List (List Nat) := decS stop_W 32 [0xc0213471a5702137,0xa137505d02134757,0x214667021365702e,0x34c9760821347608,0x850213415d77b021,0x902134865f902134,0x486501921348995f,0x1921348395019213,0x4650213425d76a50,0xa7601923469b0213,0x6902134802134c95,0x42a750213470d765,0x850213480d750213,0x21ba61a5021345a,0x34298602ea134757,0x750cc2134750d921,0x21344b76021343b,0x21429750d9213475,0x5021ca347508]
set_option maxHeartbeats 0 in
theorem stop_I8x2 : LevelN true stop_T 8 stop_D8x2 := levelStep_fast (nl := 521) (nx := stop_X7) (decH stop_P8 869 [0xa0a5d0afa7fa7fa,0xd7fa7b6dfa1974d7,0xa7fa197fa7fa19c6,0x1a11a1511a51fa7f,0xa010101a0dee1cb1,0xb0d0190b0d010101,0xd019e3e071d0b0d0,0xdeee19d6d0b0d0b0,0xe6d01190190feea6,0xdfbd7b100b14df6d,0x910ba2de5dc5d179,0x10be9007d13183de,0xbbe914edf9d0bf3e,0xedb1fe10fe04ee90,0xd6c34e624e8f6d14,0x66c8ed8a98293de4,0x4e9ad6c3fe2fe44e,0xa96e6ddb64e6db65,0x6a96a96a98686a96,0x62074e60686a96a9,0xfe4fe616067ed868,0xa010303184e8ad05,0x9061d010790103,0x90290791791029,0x1317d0d4d1029029,0x2d27d327d03d3010,0xc3101010101094e0,0xb1a1d1ba1d4ca1d4,0x1b2971b892989291,0x31b102d1b03dc0d3,0xd1b01b011b11bc0d,0x60265d86debb5d12,0x124904902037d260,0xd21236d17dd9ec2,0x4e8201047da4e219,0xe16d1010201d3d2b,0x90490d4ec4eca202,0x6fee4e57d2857d24,0xd22d2c2ef4ed947d,0x70702122d2101041,0xd9153dd9121d91d9,0x2b067d0d91d91d91,0x7d067d0cb7fe02b0,0xe05ea902b0092b06,0x917c15e1a909a960,0x179fe8fe7c717c4a,0x5e25eeb8e5d12d17,0xc899d1cdeb8b77d3,0x8b2e45e8bbed87dd,0x201082055ecad8b2,0x97d1020202028020,0x21707020a7d26102,0xe91e921212121b7d,0xfe1c9afe15dd2121,0x3e10707070701c9b,0x5ecfec3e65e1070e,0x9398c3b8cd0d0106,0x13913971d393b8c0,0x3d7adfe39fb71d39,0x98c75ed0d8cfb39c,0x4e85e393b8c098c0,0xfba5e393b95efb7,0xe290090101010101,0x20692690969469b5,0x469069096906903e,0xd269269069269069,0x2db919b9190269c7,0xd0a14dd7d01964d3,0x2d1932d19b932de7,0x606076d076d0193,0x96d0606060604f7d,0xe08d0990105ed0ad,0x998fd1d5ed9c5e73,0x2effe01efe56dd90,0x9100f009000f0202,0x10212025d2020200,0x70d9bd0bbe5e1020,0xd0418d060601040,0x5c4d52c506ed1ad7,0x57957575757795cc,0x9599595cc7795757,0x5959fd5a200f5955,0xf509300f5990595,0x995999d980e50940,0xf5e595a08d599959,0x9959959906ed9bbd,0x600f46d500fd9995,0x99ba28d5adbd700f,0xba50d800f39738d0,0x26e23e16e83e2a0,0xa46e28d236e2ad1d,0xdba39709928d54db,0x9958d2a93d48d050,0xba91e72a56eba990,0xa0090ea0ea010b3d,0xea0cba00f900f0e,234]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x3 : List (List Nat) := decS stop_W 32 [0x21345a7082134c97,0x485082134298035d,0x19213485f9019213,0x13485082149657c0,0x650214ba750192ea,0x1341b86a50214ba7,0x4739502134750192,0x6690213477a50213,0x9213476502134098,0x4745d50213476a56,0x5021342986019213,0x3429802134c92976,0x6902ea1348995021,0x45a7501921343b85,0x765021343a865023,0x82142a76f902134,0x1345a76501923475,0x34767b0213475019,0x2b192134861a021,0x57082165]
set_option maxHeartbeats 0 in
theorem stop_I8x3 : LevelN true stop_T 8 stop_D8x3 := levelStep_fast (nl := 521) (nx := stop_X7) (decH stop_P8 899 [0x8d66e3a68d43a464,0x3a43a43a43a478d6,0x3a2095e3a03a23a4,0x2082020103a13a0,0x6976946920820202,0xf6976906999694,0x5969569476e13e0b,0x906906906944d069,0xa01a1058cd693506,0x101010188d17d01,0x6e01a1010ecd02d3,0x6e1c911a149196e8,0x6ef4ed9015a045ea,0xfd00f19c00f1d91b,0xf00f19c6e099ce00,0x8d110f19798d010f,0xd46e10e7d6e099ca,0x9cf6e52e14ee6ea8,0xa8d07e761e099c09,0x490490210f049049,0x49049f7d86d02b0,0xf1d4049049049049,0x240402d7dbb42bcd,0x450fd0517e04043d,0x543d2527e525250,0x4937e495252527e5,0x4901496a496a496a,0x96a49d1e37e2310f,0x9a09a6a496a496a4,0xedd63e35e57e47e,0x4eab92e96e09a67e,0xdf1dcac1d16d77ed,0x10fca2d991dca2b1,0x2dd9209510fca094,0x10fd942d2fc2e1d0,0xd5141d21710fd916,0x7d13810f19b13181,0xd81a9d2cd0610180,0x10f1e91818183187,0x52d2aa6aa3ca10f9,0x7e212b10f826b16b,0x2aab7ea7e297e3c8,0xde7e2a4ed7ec7eaa,0x6bd242d52d80bdb8,0x1b8d26fdf7e6b26b,0x1212121212121212,0xeb0c5d12d121215,0x608e0818d0ebf7d,0xdc80889d0cd0647e,0x80828ba3d88d08b0,0xe0101028010aed81,0xd94d130e93000df5,0xd300d13d336d048,0xe930101018ee1d0,0xa4d1030310206e01,0xd4b34894c8d58d0,0x46d56d4b43e93e3c,0xd4bb4d3c8d4b04b0,0xb13dc0d34b074bc8,0x70d6d14b34b0e1d4,0x1707071010707010,0x6a05b28e4dd14010,0x1215e38e0ea0ea0,0x5d0c10f049049049,0x20b2dccdb1d418d6,0x266db2d202820ec,0x21258e48e020c7d2,0x46d10f01d6101020,0x6a94640160ce10f6,0x6a946464601d68e4,0xc40cfad4058e78e4,0x8e0404bd4d7e88e0,0x10388de4d013fd9,0x1010ced4ad27d01,0x73962d093b09d0d1,0xf39fb7f4df10f39,0x9d0dfb3985d7a02,0x62d093ba8ed0dd6e,0x93bc8efb34eb8e39,0xdfbe8e39d8e093b0,0x5d57ef8eeb2d5d12,0xe09eeb2ebd8d28b0,0xa6e8be7eb7dec278,0xb28b53d19e282a2e,0x102090d24fd29e8,0x790e8d57d2dcec02,0x3b5e7fd77d06060,0x7909ed2ad15d079,0x646464b6d120f479,0x46402c7dd8d37d0,0x4b7e39e246402a7d,0xe4964641fd49e046,0x6a59ec1e220f4959,0xb02b6a496a492b49,0x25ef8e08e3b493b2,0xe02b69e02bddd53e,0x4979ec4eab82e86,0xf49249320f1495a,0x54dbaa8e789eb942,0xf6df8d0a7dd19fdd,0xfbab919b909d26d,0xe70a798d19620f52,0xa0e190abac6eba71]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x4 : List (List Nat) := decS stop_W 32 [0xb502134757082137,0x2135b7657021379,0x8214799570213757,0x13486a5082147650,0x76a5082134865082,0x901913475082144b,0x8b657b0192134856,0x2975021349650213,0x50192134850214ba,0x348eb5021345a81a,0x192134da84a65021,0x34a985021340b750,0x502134e2d7501921,0x213485902134297,0xd77a650213483965,0x214c9ba6502134f2,0x48971a5f90213480,0x36602134da760213,0xa569021348569721,1]
set_option maxHeartbeats 0 in
theorem stop_I8x4 : LevelN true stop_T 8 stop_D8x4 := levelStep_fast (nl := 521) (nx := stop_X7) (decH stop_P8 900 [0x7197197197197197,0x9d01944d75e707b9,0x7b9719778d0ae6d1,0x7196cd70a7720f19,0x8e1409450e05e419,0x1e4010414a9417c3,0xf897c73d897c47c5,0x19d0101040414820,0xbb6d37b30bd7df8d,0xb768e7b799e7b37,0x94d30b66d0d5db5d,0x9e7b0b97d30317b0,0xc1db9e0b30bc2d3a,0x2ddeed34c3c9e87e,0x7ba20f920fc0e37b,0xf7a1190304db20f,0x5be0db91f3d30dc2,0x4a55d30dd20f7a4a,0x19dfde0db919b919,0x9e4a1f3ea9e4aadd,0x919b919e9ee0db9d,0xe0e19e0d19e0d19b,0xaf0d30a45da6df0d,0x2edb4d30af0d0a70,0xa0c1dc2d0abddf0d,0xaf0d0af0e30a5b30,0xf9e2f8de6edb55d0,0x80d248dd4d6cb8e6,0x621ae66c0aea7e24,0x30f6f20fe20fa1e2,0x2ae6c26c33d285d0,0x3ae80d23ddfed81d,0xae8e7f923ae2a07e,0xa52d1d81d33db3d2,0x6db46495d2a72a22,0x64646464db19d4ae,0x2646464a94642464,0x5ae97e240485e60,0xf130f69cd464616,0x4023d4c3d330f23,0x5757575797504505,0x5a5e7792a545752a,0xa52a52a52a52a23d,0x4d38d798d1975b72,0x7a57a595d72a7ccf,0x56ed8e7cc7a57a57,0x76ae2a3944e1ae2a,0x9e006d1b1e7cc7cc,0xdb7d12029d2167e6,0x17aee4e215a15a87,0xd0c904904904915a,0xd91d407907977d05,0x9430f19790790dc,0x9d28e11909190919,0x39d70e4ae5e01e13,0xf191014a31e39d01,0xc1909199c1909530,0x9c66e4a64e4ae799,0x3e09905079597959,0x99064d5099048ae3,0x8aa5d630f8a49050,0x8d37d2028a498a49,0x50229d028a498ad,0x2020108a498a498a,0x9e46020820202120,0x48e09e646464ebd9,0x9ae10d410dead404,0xe0403bd4730f6c7e,0x82020104162fdaa,0x91512090d2020201,0x1995f1e1cb830f19,0x2049031d5a19915,0xe8a212e31d222d01,0xd19eb4ee8d277e79,0x22dd2eb6ed97aee8,0xf930f09901041d2,0x99099051d10cba3,0xbfd1030dac5e0101,0x10c30fb30fda16e0,0xeca2ca39e2fcb9e0,0x52d49d26ca688e9a,0xae1c21c5bd52d42d,0xd30f49d211c15fdb,0x3049e317e2ae1d3d,0x313129e6198eaae0,0xf7ebae21d321d1bd,0xc91c9101313e30f1,0x30fcae5c91c91c91,0x40f4bb424c91c91f,0x70290705202e7d0,0x5050297290505029,0x1ac140f101615050,0xccdd54e84e004e10,0xc1355e1e9d4cd01a,0x25d010e91ded7ada,0xd20290d80d010202,0xd5b915d6d10b8d49,0xd51dffd106db93c6,0x93e9eb9e3d307d97,0x1c913d0e13b92c1b,0x5229d2975297c6d5,0x529729a7dcae5029,0x29729529529729]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8x5 : List (List Nat) := decS stop_W 11 [0x821ca4770213c96,0xb02134608214c965,0x345a750213490d7e,0x465f921342976021,0x50213403d7590213,0x2134297502134097,3776]
set_option maxHeartbeats 0 in
theorem stop_I8x5 : LevelN true stop_T 8 stop_D8x5 := levelStep_fast (nl := 521) (nx := stop_X7) (decH stop_P8 248 [0x7d09d78d072d3e93,0x4d30a24d072d30ae,0xe72d0ae3d3172d0a,0x9ef909daef94c3d9,0x2d09eaf909f9dae8,0xf9738d240ff97f96,0xf540f440f340f82d,0x2740f82d75df9640,0x4ef9ef962d09eaf9,0x9ea09ea09eae82d2,0x2db2f97f982d81e0,0xe3aeae209df6e68d,0xae24258d34dfaec8,0xf080a3ee2e6ae3af,0x101082808940f840,0x102020202082020,0x8020dc808010208,0xfc0d350d010308d,0x95955955950103a4,0xae26e76e0595595e,0x59c40fb40f5e9da8,0xd40fdae93e9da72e,0x9bf40f010e9e40f,0xfaa3c3d1d010e93,0x2d42d2aa150f0905,0x28292d350f1250f9,0xae211eb3eaac9e3c,0x47d292d30eaa0ae5,0x1023c218e94e92d,0xe03cfd10e9302d5e,197430]) stop_cfg stop_I7 stop_N7 rfl (by decide +kernel)
def stop_D8 : List (List Nat) := ((stop_D8x0 ++ (stop_D8x1 ++ stop_D8x2)) ++ (stop_D8x3 ++ (stop_D8x4 ++ stop_D8x5)))
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := (LevelN_append (LevelN_append stop_I8x0 (LevelN_append stop_I8x1 stop_I8x2)) (LevelN_append stop_I8x3 (LevelN_append stop_I8x4 stop_I8x5)))
def stop_X8 := toC16 stop_D8
set_option maxHeartbeats 0 in
theorem stop_N8 : 171 = stop_D8.length := by decide +kernel
def stop_P9 : List (List Nat) := [[17,0,6,7,9,5,33,40,3,1,35,52,18,26,51,58],[13,112,70,66,74,456,136,39,224,123,490,118,499,84,398,439],[482,497,501,444,47,440,91,125,236,380,435,450,472,476,432,383],[408,445,455,413,479,388,356,471,410,313,372,377,424,373,378,397],[419,488,374,458,492,369,457,404,370,247,391,334,498,451,333,357],[414,401,421,403,402,355,453,341,441,210,381,375,382,347,214,491],[449,389,415,352,443,400,392,344,393,394,368,367,396,406,358,407],[211,493,429,495,487,447,231,420,196,475,436,437,461,460,365,463],[465,427,466,467,8,431,468,469,446,448,342,338,339,230,459,438],[433,384,480,409,481,349,473,340,395,462,412,225,364,418,405,348],[399,477,360,385,496,430,343,335,336,362,337,489,371,423,387,366],[486,14,353,262,411,416,345,361,350,359,354,464,376,434,494,454],[470,379,474,428,417,425,346,422,426,390,483,386,500,503,478,452],[484,442,502,485,363,351,220,28]]
def stop_D9 : List (List Nat) := decS stop_W 19 [0x21343b7501921347,0x213471a502134750,0x3465021345a757b0,0x347502134da76021,0x7502ea1347569021,0x2134c965f902134,0x6570213650214ba6,0x9750821347508214,0x7650213475021342,0xa502134799502134,6]
set_option maxHeartbeats 0 in
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep_fast (nl := 171) (nx := stop_X8) (decH stop_P9 814 [0xd89192b1b890b44d,0x9b93b89064d89054,0xb86b5bb9c91984b8,0x919dbcbbbab9b8b7,0x94d84d5a74db9ebc,0xb9fbc4db4d6aa4d8,0xd9e4d060d4d0c08,0x1029415d05d07f4d,0x1d92b16060601c0c,0x5cd9091d94c43c2c,0x404046c25d410914,0x840ac49c8c37c4b8,0x23923920404043bc,0x2392390e90739239,0xf9093bf960606039,0x409dccc445d35d07,0x74fcf955d0f907ec,0x10096100d165d040,0xa75d171c91916090,0xb5da5d95d85d8177,0x10d00d129c5d88a1,0xd1c91987c0919091,0xd860d50d40d30d20,0x80d0a10910919170,0xc0db0da0d3c90d69,0xe5dd5d6959dc6949,0xd5950d30dab8b49,0xd4959f0d4929e0dd,0x1d526d16d5906df5,0x8529560905009650,0x56d57588a546d36d,0x15151510a1a2979a,0x31d21d09501d11d5,0xdcbbb529515841d,0x51d2295151a29586,0x927971d251d261d7,0xb193bc2026202621,0xa5a66d797381d23e,0x19a1d3f0d91d76d7,0xd86daa237b1d3193,0x6060c1da6d03296,0x490dd1d092a1b096,0x4c6d07b6d02a0e1d,0xd2a092a71d09d6d0,0x752525240902d4f1,0x5252ba2e92ba2e92,0x2629932d22d12d09,0x75995b538c202620,0x1d252d3d0d42d53a,0x9e6d5995a2995758,0xd5ca2353a72362d9,0x72d290a2972d32f6,0xda2d92d4ce1d482d,0x2d370ddb83ec48b2,0x6196d2d38a1dc2d5,0x3d32df2d19e2dd2d,0x19b2d41dc0d13d40,0x3d1cc1d39423df2d,0xa36c3974ae2d43d3,0xd3907d53d710d0b4,0x782d11d80d63d317,0x373d4a27d394a61d,0xd47dda37d3937e97,0x22dea67d057d1943,0xa2d31db0d93d883d,0x87d0877d0ea19619,0xdda97d0da08a3dea,0x606190190606033,0xdb7da7d019060606,0xda0dd3d4c3d12db3,0xd04c7d0701992d21,0x961fa14b3de3d4d7,0xde7da91716090100,0x8d3173a1a97a1f7,0x48d39a138d28d18d,0xd091fa153d7fa129,0x39c097a903d83dc3,0xe0df3d13a71a96b1,0x714d304da971c2d3,0xdd3d2cd1d6963d0a,0xc2959cc694913d93,0x68d69058d692969a,0xd5940d20d9b7b490,0x5991d491a29f3d42,0x6a78d49294924d29,0x9295934d2998d88d,0x1a29c8db8dcaa8d5,0xfc485cf1d473dd8d,0x4d804d62d3848083,0x279279283aa8a6a2,0x202d793e8d3ba379,0x303823da3de3d279,0xca34d14d38fb7934,0x38aab1d9a]) stop_cfg stop_I8 stop_N8 rfl (by decide +kernel)
def stop_X9 := toC16 stop_D9
set_option maxHeartbeats 0 in
theorem stop_N9 : 19 = stop_D9.length := by decide +kernel
def stop_P10 : List (List Nat) := [[35,40,52,33,39,345,341,334,347,346,344,336,335,333,337,342],[348,349,338,339,343,340,350,351]]
def stop_D10 : List (List Nat) := decS stop_W 1 [84022086]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 19) (nx := stop_X9) (decH stop_P10 35 [0x3129301909876354,0x8927969159490239,0xe92d901c90b9a999,33]) stop_cfg stop_I9 stop_N9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 18442521128467690823
def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130317__k13
theorem PEqualNP.Outside.V_meta_130317__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521128467690823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521128467690823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130317__k13.upper, PEqualNP.Outside.V_meta_130317__k13.lower⟩
