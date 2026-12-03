import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130105__k13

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

def s1_T : Nat := 0xbebebebebebebebe
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Y (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,128]
def s1_QM : List Nat := [1,64]
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM (toC16 s1_t.cuts) (toC16 (s1_t.kws.map mkKwM)) := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfafafafafafafafa,0x5050505050505050,0xeeeeeeeeeeeeeeee,0x4444444444444444]]
def s1_P1 : List (List Nat) := []
def s1_D1 : List (List Nat) := decS s1_W 2 [5514082]
set_option maxHeartbeats 0 in
theorem s1_I1 : LevelN true s1_T 1 s1_D1 := levelStep_fast (nl := 0) (nx := []) (decH s1_P1 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_X1 := toC16 s1_D1
set_option maxHeartbeats 0 in
theorem s1_N1 : 2 = s1_D1.length := by decide +kernel
def s1_P2 : List (List Nat) := [[1,0]]
def s1_D2 : List (List Nat) := decS s1_W 4 [0x2063250310433103]
set_option maxHeartbeats 0 in
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := levelStep_fast (nl := 2) (nx := s1_X1) (decH s1_P2 3 [1]) s1_cfg s1_I1 s1_N1 rfl (by decide +kernel)
def s1_X2 := toC16 s1_D2
set_option maxHeartbeats 0 in
theorem s1_N2 : 4 = s1_D2.length := by decide +kernel
def s1_P3 : List (List Nat) := [[2,3,0,1]]
def s1_D3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep_fast (nl := 4) (nx := s1_X2) (decH s1_P3 4 [12816]) s1_cfg s1_I2 s1_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0x2c2c2c2c2c2c2c2c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Y (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM (toC16 s2_t.cuts) (toC16 (s2_t.kws.map mkKwM)) := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0]]
def s2_P1 : List (List Nat) := []
def s2_D1 : List (List Nat) := decS s2_W 2 [8397170]
set_option maxHeartbeats 0 in
theorem s2_I1 : LevelN true s2_T 1 s2_D1 := levelStep_fast (nl := 0) (nx := []) (decH s2_P1 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_X1 := toC16 s2_D1
set_option maxHeartbeats 0 in
theorem s2_N1 : 2 = s2_D1.length := by decide +kernel
def s2_P2 : List (List Nat) := [[0,1]]
def s2_D2 : List (List Nat) := decS s2_W 4 [0x1063150310431033]
set_option maxHeartbeats 0 in
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := levelStep_fast (nl := 2) (nx := s2_X1) (decH s2_P2 2 [16]) s2_cfg s2_I1 s2_N1 rfl (by decide +kernel)
def s2_X2 := toC16 s2_D2
set_option maxHeartbeats 0 in
theorem s2_N2 : 4 = s2_D2.length := by decide +kernel
def s2_P3 : List (List Nat) := [[2,3,0,1]]
def s2_D3 : List (List Nat) := decS s2_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep_fast (nl := 4) (nx := s2_X2) (decH s2_P3 4 [12816]) s2_cfg s2_I2 s2_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Y (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM (toC16 s3_t.cuts) (toC16 (s3_t.kws.map mkKwM)) := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P2 : List (List Nat) := []
def s3_D2 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_I2 : LevelN true s3_T 2 s3_D2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_I2 (by decide +kernel)
def s4_T : Nat := 0x8e8e8e8e8e8e8e8e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Y (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,128]
def s4_QM : List Nat := [1,16,32,64]
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM (toC16 s4_t.cuts) (toC16 (s4_t.kws.map mkKwM)) := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P3 : List (List Nat) := []
def s4_D3 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_I3 (by decide +kernel)
def s5_T : Nat := 0x8efa8efa8efa8efa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s5_y0 : SliceProp true s5_R s5_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y1 : SliceProp true s5_R s5_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y2 : SliceProp true s5_R s5_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_y3 : SliceProp true s5_R s5_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
theorem s5_Y : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_y0,s5_y1,s5_y2,s5_y3,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,0,1)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(1,[(0,0,2)]),(1,[(2,0,1)]),(0,[(3,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,6,7,9,10,11,15],[0,2,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Y (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,32768]
def s5_QM : List Nat := [1,4,256,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff s5_PM s5_QM (toC16 s5_t.cuts) (toC16 (s5_t.kws.map mkKwM)) := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xcc00cc00cc00cc00,0xf000f000f000f000,0xfafafafafafafafa,0x5050505050505050,0x5500550055005500,0x3300330033003300,0xf000f000f000f00,0xfcf0fcf0fcf0fcf0,0x30f030f030f030f0,0x8c8c8c8c8c8c8c8c,0xbafabafabafabafa,0x4444444444444444],[0xeeaaeeaaeeaaeeaa,0xfa00fa00fa00fa00,0xdc50dc50dc50dc50,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c0c0c0c,0xf5f0f5f0f5f0f5f0,0xb0b0b0b0b0b0b0b0,0xf4f4f4f4f4f4f4f4,0xa0f0a0f0a0f0a0f0,0x5000500050005000,0xbb00bb00bb00bb00,0x500050005000500,0xaf00af00af00af00,0x3f003f003f003f00,0xafaaafaaafaaafaa,0xdcdcdcdcdcdcdcdc],[0xeaeaeaeaeaeaeaea,0xfaaafaaafaaafaaa,0xf300f300f300f300,0xaeaeaeaeaeaeaeae,0x7300730073007300,0x7350735073507350,0xf400f400f400f400]]
def s5_P2 : List (List Nat) := []
def s5_D2 : List (List Nat) := decS s5_W 2 [0x5990354593]
set_option maxHeartbeats 0 in
theorem s5_I2 : LevelN true s5_T 2 s5_D2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_X2 := toC16 s5_D2
set_option maxHeartbeats 0 in
theorem s5_N2 : 2 = s5_D2.length := by decide +kernel
def s5_P3 : List (List Nat) := [[11,12]]
def s5_D3 : List (List Nat) := decS s5_W 15 [0x4653845407465404,0x10ba489140454039,0x494214594210ca42,0x4da1304219904261,0x1359461809429530,43335746]
set_option maxHeartbeats 0 in
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := levelStep_fast (nl := 2) (nx := s5_X2) (decH s5_P3 3 [1]) s5_cfg s5_I2 s5_N2 rfl (by decide +kernel)
def s5_X3 := toC16 s5_D3
set_option maxHeartbeats 0 in
theorem s5_N3 : 15 = s5_D3.length := by decide +kernel
def s5_P4 : List (List Nat) := [[3,0,1,2,13,11,12,19,23,14,22,25,7,15,5,18],[8,21,24,4,20,16,9,17,6]]
def s5_D4x0 : List (List Nat) := decS s5_W 32 [0x1952c91305265305,0x40395213d9052307,0x22913052e9130521,0x3952130f95253075,0x9140526301952130,0x21300a5210497522,0x52131a052179405,0x7930526100952614,0x2133a0521302a521,0x4a52613695261385,0x6a0752135a052130,0x5217a30521407521,0x37528a1305153019,0x153085261]
set_option maxHeartbeats 0 in
theorem s5_I4x0 : LevelN true s5_T 4 s5_D4x0 := levelStep_fast (nl := 15) (nx := s5_X3) (decH s5_P4 52 [0x9091207969030154,0x2923139926301928,0x3918249513917020,0x4376b9101a948201]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_D4x1 : List (List Nat) := decS s5_W 8 [0x9521049429a1305,0x13aa051080942107,0x1305153405154042,649]
set_option maxHeartbeats 0 in
theorem s5_I4x1 : LevelN true s5_T 4 s5_D4x1 := levelStep_fast (nl := 15) (nx := s5_X3) (decH s5_P4 22 [0x82f9590e9d97c910,0x4919020929065159]) s5_cfg s5_I3 s5_N3 rfl (by decide +kernel)
def s5_D4 : List (List Nat) := (s5_D4x0 ++ s5_D4x1)
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := (LevelN_append s5_I4x0 s5_I4x1)
def s5_X4 := toC16 s5_D4
set_option maxHeartbeats 0 in
theorem s5_N4 : 40 = s5_D4.length := by decide +kernel
def s5_P5 : List (List Nat) := [[0,3,1,2,39,41,24,30,4,33,11,18,42,49,48,10],[37,45,13,28,46,8,27,6,32,21,38,34,16,14,26,40],[36,23,44,31,5,47,43,25,22,15,29,17,20,12,19,50],[35]]
def s5_D5 : List (List Nat) := decS s5_W 11 [0x52130695213a905,0x2100942130752153,0x3405214042130b95,0x9526130521308521,135937]
set_option maxHeartbeats 0 in
theorem s5_I5 : LevelN true s5_T 5 s5_D5 := levelStep_fast (nl := 40) (nx := s5_X4) (decH s5_P5 159 [0x10102a20101031a0,0x10093035a24a3a03,0x10392291966a310,0x1697a03544592491,0x796953aa2639a08a,0x9289a9ba21992989,0x1010da20103ca0b,0xfa0279d9c90eac91,0x2b01031b0592120b,0xe9024910101013b,0x9b92e92f935b74b6,0x9d980808f9550933,0x1077b3726b0a193a,0x4990a420]) s5_cfg s5_I4 s5_N4 rfl (by decide +kernel)
def s5_X5 := toC16 s5_D5
set_option maxHeartbeats 0 in
theorem s5_N5 : 11 = s5_D5.length := by decide +kernel
def s5_P6 : List (List Nat) := [[3,1,2,12,20,14,19,11,16,18,17,15,13,21]]
def s5_D6 : List (List Nat) := decS s5_W 1 [135940]
set_option maxHeartbeats 0 in
theorem s5_I6 : LevelN true s5_T 6 s5_D6 := levelStep_fast (nl := 11) (nx := s5_X5) (decH s5_P6 19 [0x1190980761542302,0x49139290]) s5_cfg s5_I5 s5_N5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_I6 (by decide +kernel)
def s6_T : Nat := 0x1818181818181818
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Y (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16]
def s6_QM : List Nat := [1,2,4,32,64,128]
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM (toC16 s6_t.cuts) (toC16 (s6_t.kws.map mkKwM)) := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xa0a0a0a0a0a0a0a,0x5050505050505050,0x3030303030303030,0xc0c0c0c0c0c0c0c,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c0,0x2222222222222222,0x4444444444444444,0xecececececececec],[0xa8a8a8a8a8a8a8a8,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8,0xeaeaeaeaeaeaeaea,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xf4f4f4f4f4f4f4f4,0x3232323232323232,0x5454545454545454]]
def s6_P2 : List (List Nat) := []
def s6_D2 : List (List Nat) := decS s6_W 15 [0x3891032179326903,0x9031a90305639910,0x1e9320d932c9132b,0x211a3200a3f91032,0x14332873]
set_option maxHeartbeats 0 in
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_X2 := toC16 s6_D2
set_option maxHeartbeats 0 in
theorem s6_N2 : 15 = s6_D2.length := by decide +kernel
def s6_P3 : List (List Nat) := [[14,4,13,0,8,6,11,1,12,7,9,2,3,10,5]]
def s6_D3 : List (List Nat) := decS s6_W 12 [0x2104421034210094,0x9210421054192104,0x1074210642139042,0x594210494281042,33]
set_option maxHeartbeats 0 in
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep_fast (nl := 15) (nx := s6_X2) (decH s6_P3 18 [0x2211909871650043,0x59493929]) s6_cfg s6_I2 s6_N2 rfl (by decide +kernel)
def s6_X3 := toC16 s6_D3
set_option maxHeartbeats 0 in
theorem s6_N3 : 12 = s6_D3.length := by decide +kernel
def s6_P4 : List (List Nat) := [[8,9,10,11,0,3,1,2,6,5,7,4]]
def s6_D4 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep_fast (nl := 12) (nx := s6_X3) (decH s6_P4 12 [0x291909876543210]) s6_cfg s6_I3 s6_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_I4 (by decide +kernel)
def s7_T : Nat := 0x188018801880188
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s7_y0 : SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_Y : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_y0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Y (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,128,256]
def s7_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 0x7fffffffff s7_PM s7_QM (toC16 s7_t.cuts) (toC16 (s7_t.kws.map mkKwM)) := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s7_P5 : List (List Nat) := [[0]]
def s7_D5 : List (List Nat) := decS s7_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep_fast (nl := 0) (nx := []) (decH s7_P5 1 [0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_I5 (by decide +kernel)
def s8_T : Nat := 0xbcbcbcbcbcbcbcbc
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Y (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128]
def s8_QM : List Nat := [1,2,64]
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM (toC16 s8_t.cuts) (toC16 (s8_t.kws.map mkKwM)) := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0x8888888888888888,0x4444444444444444,0x7070707070707070,0x4c4c4c4c4c4c4c4c]]
def s8_P1 : List (List Nat) := []
def s8_D1 : List (List Nat) := decS s8_W 2 [1581170]
set_option maxHeartbeats 0 in
theorem s8_I1 : LevelN true s8_T 1 s8_D1 := levelStep_fast (nl := 0) (nx := []) (decH s8_P1 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_X1 := toC16 s8_D1
set_option maxHeartbeats 0 in
theorem s8_N1 : 2 = s8_D1.length := by decide +kernel
def s8_P2 : List (List Nat) := [[1,0]]
def s8_D2 : List (List Nat) := decS s8_W 4 [0x1063105310431033]
set_option maxHeartbeats 0 in
theorem s8_I2 : LevelN true s8_T 2 s8_D2 := levelStep_fast (nl := 2) (nx := s8_X1) (decH s8_P2 2 [16]) s8_cfg s8_I1 s8_N1 rfl (by decide +kernel)
def s8_X2 := toC16 s8_D2
set_option maxHeartbeats 0 in
theorem s8_N2 : 4 = s8_D2.length := by decide +kernel
def s8_P3 : List (List Nat) := [[2,3,0,1]]
def s8_D3 : List (List Nat) := decS s8_W 1 [4131]
set_option maxHeartbeats 0 in
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep_fast (nl := 4) (nx := s8_X2) (decH s8_P3 4 [12816]) s8_cfg s8_I2 s8_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_I3 (by decide +kernel)
def s9_T : Nat := 0xaff8aff8aff8aff8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_y0 : SliceProp true s9_R s9_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_y1 : SliceProp true s9_R s9_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
theorem s9_Y : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_y0,s9_y1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1),(3,3,2)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(0,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[(1,0,2)]),(0,[(3,0,2)]),(1,[(3,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Y (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,8192,32768]
def s9_QM : List Nat := [1,2,4,4096,16384]
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 12 12 31 11 5 32 0x4210842108421 0x7fffffffffffff s9_PM s9_QM (toC16 s9_t.cuts) (toC16 (s9_t.kws.map mkKwM)) := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf000f000f000f000,0xfff0fff0fff0fff0,0x5050505050505050,0xaa00aa00aa00aa00,0xaa00aa00aa00aa,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xffaaffaaffaaffaa,0x5500550055005500,0xf000f000f000f0,0xfafafafafafafafa,0xf000f000f000f00],[0xffa0ffa0ffa0ffa0,0x5f005f005f005f00,0x50f050f050f050f0,0xfaf0faf0faf0faf0,0xa0aaa0aaa0aaa0aa,0xaafaaafaaafaaafa,0xafaaafaaafaaafaa,0xaa0aaa0aaa0aaa0a]]
def s9_P3 : List (List Nat) := [[2,7]]
def s9_D3 : List (List Nat) := decS s9_W 9 [0x389479103454034,0xb942a90342039941,0x4210d94210c94210,135401]
set_option maxHeartbeats 0 in
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := levelStep_fast (nl := 0) (nx := []) (decH s9_P3 2 [16]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_X3 := toC16 s9_D3
set_option maxHeartbeats 0 in
theorem s9_N3 : 9 = s9_D3.length := by decide +kernel
def s9_P4 : List (List Nat) := [[1,0,12,6,9,4,5,8,16,15,3,13,14,10,11,18],[20,19,17]]
def s9_D4 : List (List Nat) := decS s9_W 12 [0x365521035214035,0x9521038521037521,0x1035210319521030,0x1034952103395292,0x210369525910352]
set_option maxHeartbeats 0 in
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep_fast (nl := 9) (nx := s9_X3) (decH s9_P4 31 [0x1910987363201201,0x7969594940413929,0x99895050]) s9_cfg s9_I3 s9_N3 rfl (by decide +kernel)
def s9_X4 := toC16 s9_D4
set_option maxHeartbeats 0 in
theorem s9_N4 : 12 = s9_D4.length := by decide +kernel
def s9_P5 : List (List Nat) := [[1,0,17,22,18,14,15,19,16,20,12,13,21,23]]
def s9_D5 : List (List Nat) := decS s9_W 1 [135220]
set_option maxHeartbeats 0 in
theorem s9_I5 : LevelN true s9_T 5 s9_D5 := levelStep_fast (nl := 12) (nx := s9_X4) (decH s9_P5 17 [0x1901009876543210,4798761]) s9_cfg s9_I4 s9_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_I5 (by decide +kernel)
def s10_T : Nat := 0x9898989898989898
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Y (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [1,2,4,32,64]
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM (toC16 s10_t.cuts) (toC16 (s10_t.kws.map mkKwM)) := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xfafafafafafafafa,0x5050505050505050,0x3232323232323232,0x5454545454545454]]
def s10_P1 : List (List Nat) := []
def s10_D1 : List (List Nat) := decS s10_W 2 [1581170]
set_option maxHeartbeats 0 in
theorem s10_I1 : LevelN true s10_T 1 s10_D1 := levelStep_fast (nl := 0) (nx := []) (decH s10_P1 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_X1 := toC16 s10_D1
set_option maxHeartbeats 0 in
theorem s10_N1 : 2 = s10_D1.length := by decide +kernel
def s10_P2 : List (List Nat) := [[1,0]]
def s10_D2 : List (List Nat) := decS s10_W 4 [0x1063510310433103]
set_option maxHeartbeats 0 in
theorem s10_I2 : LevelN true s10_T 2 s10_D2 := levelStep_fast (nl := 2) (nx := s10_X1) (decH s10_P2 2 [16]) s10_cfg s10_I1 s10_N1 rfl (by decide +kernel)
def s10_X2 := toC16 s10_D2
set_option maxHeartbeats 0 in
theorem s10_N2 : 4 = s10_D2.length := by decide +kernel
def s10_P3 : List (List Nat) := [[2,3,0,1]]
def s10_D3 : List (List Nat) := decS s10_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := levelStep_fast (nl := 4) (nx := s10_X2) (decH s10_P3 4 [12816]) s10_cfg s10_I2 s10_N2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_I3 (by decide +kernel)
def s11_T : Nat := 0xacacacacacacacac
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Y (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128]
def s11_QM : List Nat := [1,2,16,64]
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM (toC16 s11_t.cuts) (toC16 (s11_t.kws.map mkKwM)) := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P2 : List (List Nat) := []
def s11_D2 : List (List Nat) := decS s11_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s11_I2 : LevelN true s11_T 2 s11_D2 := levelStep_fast (nl := 0) (nx := []) (decH s11_P2 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_I2 (by decide +kernel)
def s12_T : Nat := 0x99b899b899b899b8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,3,[2,3,0],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s12_y0 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y1 : SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y2 : SliceProp true s12_R s12_T (0x3333333333333333,3,[2,3,0],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_y3 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,3,[0,2,1],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
theorem s12_Y : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_y0,s12_y1,s12_y2,s12_y3,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(0,[(1,0,1),(0,3,2)]),(1,[(1,1,2),(2,3,0)]),(0,[(1,0,1)]),(1,[(1,1,2)]),(1,[(1,0,2)]),(0,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Y (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,256,2048,4096,32768]
def s12_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff s12_PM s12_QM (toC16 s12_t.cuts) (toC16 (s12_t.kws.map mkKwM)) := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffccffccffccffcc,0xaa88aa88aa88aa88,0x5544554455445544,0xeeeeeeeeeeeeeeee,0x2222222222222222,0xaa00aa00aa00aa,0xffaaffaaffaaffaa,0x3300330033003300]]
def s12_P3 : List (List Nat) := [[4,5]]
def s12_D3 : List (List Nat) := decS s12_W 4 [0x4310543106441054,16646]
set_option maxHeartbeats 0 in
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P3 4 [4112]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_X3 := toC16 s12_D3
set_option maxHeartbeats 0 in
theorem s12_N3 : 4 = s12_D3.length := by decide +kernel
def s12_P4 : List (List Nat) := [[1,6,7,0,9,12,11,10,13,8]]
def s12_D4 : List (List Nat) := decS s12_W 7 [0x2095310285317025,0x2541024431025310,0x10229419310]
set_option maxHeartbeats 0 in
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep_fast (nl := 4) (nx := s12_X3) (decH s12_P4 19 [0x921038721210654,12336]) s12_cfg s12_I3 s12_N3 rfl (by decide +kernel)
def s12_X4 := toC16 s12_D4
set_option maxHeartbeats 0 in
theorem s12_N4 : 7 = s12_D4.length := by decide +kernel
def s12_P5 : List (List Nat) := [[2,0,1,3,10,11,15,12,13,14,16]]
def s12_D5 : List (List Nat) := decS s12_W 1 [200740]
set_option maxHeartbeats 0 in
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep_fast (nl := 7) (nx := s12_X4) (decH s12_P5 16 [0x1920981307620541,48]) s12_cfg s12_I4 s12_N4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_I5 (by decide +kernel)
def s13_T : Nat := 0x1898189818981898
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s13_y0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,5,[0,1,2],false) := mkSlice (w := 8) s13_B s6_B s6_L (by decide +kernel)
theorem s13_Y : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_y0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Y (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,128,2048,4096]
def s13_QM : List Nat := [1,2,4,32,64,256,512,1024,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s13_PM s13_QM (toC16 s13_t.cuts) (toC16 (s13_t.kws.map mkKwM)) := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s13_P5 : List (List Nat) := [[0]]
def s13_D5 : List (List Nat) := decS s13_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep_fast (nl := 0) (nx := []) (decH s13_P5 1 [0]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_I5 (by decide +kernel)
def s14_T : Nat := 0x24e024e024e024e
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0xff00ff00ff00ff,3,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s14_y0 : SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_y1 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,3,[1,0,2],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
theorem s14_Y : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_y0,s14_y1,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Y (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,64,512]
def s14_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff s14_PM s14_QM (toC16 s14_t.cuts) (toC16 (s14_t.kws.map mkKwM)) := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xa0a0a0a0a0a0a0a,0xcc00cc00cc00cc]]
def s14_P3 : List (List Nat) := []
def s14_D3 : List (List Nat) := decS s14_W 2 [0x2105431044]
set_option maxHeartbeats 0 in
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_X3 := toC16 s14_D3
set_option maxHeartbeats 0 in
theorem s14_N3 : 2 = s14_D3.length := by decide +kernel
def s14_P4 : List (List Nat) := [[0,2,1,3]]
def s14_D4 : List (List Nat) := decS s14_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep_fast (nl := 2) (nx := s14_X3) (decH s14_P4 4 [12816]) s14_cfg s14_I3 s14_N3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def s15_T : Nat := 0x88b888b888b888b8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s15_y0 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
theorem s15_Y : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_y0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Y (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,128,2048,32768]
def s15_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s15_PM s15_QM (toC16 s15_t.cuts) (toC16 (s15_t.kws.map mkKwM)) := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s15_P3 : List (List Nat) := [[0]]
def s15_D3 : List (List Nat) := decS s15_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P3 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_I3 (by decide +kernel)
def s16_T : Nat := 0x2e002e002e002e
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Y (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32]
def s16_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff s16_PM s16_QM (toC16 s16_t.cuts) (toC16 (s16_t.kws.map mkKwM)) := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P3 : List (List Nat) := []
def s16_D3 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := levelStep_fast (nl := 0) (nx := []) (decH s16_P3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_I3 (by decide +kernel)
def s17_T : Nat := 0xaae0aae0aae0aae
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xcccccccccccccccc,4,[2,3,0],true)]
set_option maxHeartbeats 0 in
theorem s17_y0 : SliceProp true s17_R s17_T (0xcccccccccccccccc,4,[2,3,0],true) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
theorem s17_Y : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_y0,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,7,9,11],[0,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Y (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,128,512,2048]
def s17_QM : List Nat := [1,16,64,256,1024,4096,8192,16384,32768]
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s17_PM s17_QM (toC16 s17_t.cuts) (toC16 (s17_t.kws.map mkKwM)) := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s17_P4 : List (List Nat) := [[0]]
def s17_D4 : List (List Nat) := decS s17_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s17_I4 : LevelN true s17_T 4 s17_D4 := levelStep_fast (nl := 0) (nx := []) (decH s17_P4 1 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_I4 (by decide +kernel)
def s18_T : Nat := 0x18899b8018899b8
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[4,3,1,0],true),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff00ff00ff00ff00,6,[4,2,0,1],true),(0xf0f00000f0f0000,5,[0,1,3],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xf000f000f000f00,4,[4,0,1],true),(0xf0f00000f0f,4,[0,1,3],false),(0xf0f00000f0f0,4,[3,1,0],true),(0x3333333333333333,5,[2,3,4,0],false),(0xff000000ff,3,[0,2,1],false),(0xf000f000f000f0,3,[4,1,0],true),(0xf000f000f000f000,4,[4,0,1],true),(0xa0a0a0a0a0a0a0a0,4,[3,4,1],true),(0x333300003333,3,[2,3,0],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x1111111111111111,3,[3,2,4],false),(0x5555555555555555,4,[3,2,4,1],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s18_y0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,7,[4,3,1,0],true) := mkSlice (w := 4) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y1 : SliceProp true s18_R s18_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y2 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,6,[4,2,0,1],true) := mkSlice (w := 8) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y3 : SliceProp true s18_R s18_T (0xf0f00000f0f0000,5,[0,1,3],false) := mkSlice (w := 16) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y4 : SliceProp true s18_R s18_T (0xffff0000ffff,6,[0,1,2,3],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y5 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y6 : SliceProp true s18_R s18_T (0xf000f000f000f00,4,[4,0,1],true) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y7 : SliceProp true s18_R s18_T (0xf0f00000f0f,4,[0,1,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y8 : SliceProp true s18_R s18_T (0xf0f00000f0f0,4,[3,1,0],true) := mkSlice (w := 4) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y9 : SliceProp true s18_R s18_T (0x3333333333333333,5,[2,3,4,0],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y10 : SliceProp true s18_R s18_T (0xff000000ff,3,[0,2,1],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y11 : SliceProp true s18_R s18_T (0xf000f000f000f0,3,[4,1,0],true) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y12 : SliceProp true s18_R s18_T (0xf000f000f000f000,4,[4,0,1],true) := mkSlice (w := 12) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y13 : SliceProp true s18_R s18_T (0xa0a0a0a0a0a0a0a0,4,[3,4,1],true) := mkSlice (w := 5) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y14 : SliceProp true s18_R s18_T (0x333300003333,3,[2,3,0],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y15 : SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y16 : SliceProp true s18_R s18_T (0x1111111111111111,3,[3,2,4],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y17 : SliceProp true s18_R s18_T (0x5555555555555555,4,[3,2,4,1],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_y18 : SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
theorem s18_Y : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_y0,s18_y1,s18_y2,s18_y3,s18_y4,s18_y5,s18_y6,s18_y7,s18_y8,s18_y9,s18_y10,s18_y11,s18_y12,s18_y13,s18_y14,s18_y15,s18_y16,s18_y17,s18_y18,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(13,[]),(6,[]),(10,[]),(14,[]),(11,[]),(18,[]),(3,[]),(9,[]),(12,[]),(8,[]),(7,[]),(17,[]),(2,[]),(15,[]),(4,[]),(1,[]),(5,[]),(0,[]),(9,[(2,1,3)]),(2,[(2,2,3)]),(2,[(0,2,3)]),(4,[(2,0,1)]),(0,[(3,2,3)]),(2,[(3,2,3)]),(2,[(1,2,3)]),(5,[(2,0,1)]),(3,[(3,0,1)]),(5,[(0,0,1)]),(4,[(1,1,3)]),(1,[(2,0,1)]),(3,[(0,0,2)]),(4,[(1,0,1)]),(0,[(0,1,3)]),(3,[(3,1,2)]),(3,[(3,0,1),(3,3,2)]),(3,[(0,0,1)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(3,[(1,0,1)]),(4,[(1,0,3)]),(0,[(2,1,2)]),(0,[(0,2,3)]),(1,[(3,0,3)]),(1,[(3,1,3)]),(4,[(1,1,3),(0,4,0)]),(3,[(2,0,1)]),(1,[(1,1,3)]),(2,[(3,0,2)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(2,[(1,0,2)]),(3,[(3,0,2)]),(1,[(1,1,3),(0,4,0)]),(4,[(3,1,3)]),(2,[(3,0,3)]),(1,[(1,0,3)]),(3,[(0,1,2)]),(2,[(2,0,2)]),(2,[(0,2,3),(1,2,3)]),(0,[(0,1,3),(0,2,3)]),(4,[(1,1,3),(2,4,0)]),(2,[(0,0,2)]),(1,[(0,1,3)]),(1,[(1,0,1)]),(4,[(2,0,3)]),(0,[(0,1,2)]),(5,[(2,0,1),(3,4,2)]),(6,[(0,0,1)]),(9,[(2,0,2)]),(1,[(0,0,3)]),(0,[(0,1,3),(1,4,2),(0,2,3)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,3,0)]),(0,[(0,1,3),(1,4,2)]),(1,[(3,0,1),(3,4,3)]),(1,[(0,0,3),(1,4,1)]),(1,[(1,1,3),(2,4,0)]),(2,[(1,1,3),(1,0,3)]),(1,[(0,1,3),(3,4,0)]),(2,[(0,0,3)]),(1,[(3,0,1),(1,4,3)]),(3,[(2,0,2)]),(0,[(2,1,2),(3,4,3)]),(2,[(3,2,3),(1,4,0)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,1,2),(3,4,3)]),(2,[(3,2,3),(3,4,0)]),(3,[(1,0,2),(2,3,1)]),(0,[(3,0,1),(1,4,2)]),(3,[(1,0,2)]),(3,[(0,0,2),(1,3,1)]),(6,[(0,0,2)]),(3,[(2,1,2)]),(0,[(1,0,2),(1,1,2),(0,5,3)]),(0,[(1,0,2),(3,2,3)]),(5,[(0,0,1),(1,0,1)]),(1,[(0,0,1),(1,0,1)]),(2,[(0,0,2),(1,4,3)]),(1,[(2,1,3)]),(1,[(2,0,3)]),(0,[(1,0,2)]),(8,[(0,0,2)]),(3,[(0,1,2),(3,3,0)]),(3,[(1,1,2),(2,3,0)]),(0,[(3,0,3)]),(0,[(3,0,1)]),(1,[(2,0,1),(3,4,3)]),(1,[(0,0,3),(1,4,2)]),(8,[(2,0,1)]),(2,[(1,1,3),(3,0,3)]),(0,[(0,1,3),(1,4,0)]),(1,[(2,0,1),(1,1,2)]),(8,[(1,0,1)]),(2,[(2,2,3),(3,4,0)]),(2,[(2,2,3),(1,4,0)]),(3,[(0,0,1),(1,0,1)]),(1,[(0,0,1),(3,4,2)]),(1,[(0,0,1),(1,4,2)]),(0,[(0,2,3),(0,4,1)]),(0,[(0,2,3),(3,2,3)]),(0,[(3,2,3),(3,4,1)]),(0,[(3,0,2),(3,4,1)]),(2,[(0,0,2),(3,4,3)]),(1,[(0,0,3),(3,4,1)]),(2,[(0,2,3),(3,4,1)]),(6,[(0,0,1),(3,3,2)]),(3,[(2,0,1),(3,3,2)]),(6,[(0,0,2),(3,3,1)]),(7,[(1,1,2),(2,3,0)]),(7,[(1,1,2)]),(0,[(0,2,3),(3,4,1)]),(7,[(3,0,2)]),(0,[(3,0,2)]),(3,[(0,1,2),(1,3,0)]),(6,[(3,0,1)]),(1,[(2,1,3),(3,1,3)]),(3,[(0,0,2),(3,3,1)]),(7,[(1,0,2)]),(0,[(0,1,3),(3,4,2),(1,0,5)]),(0,[(3,1,3)]),(0,[(1,1,2),(1,0,2)]),(0,[(2,2,3),(3,4,1)]),(0,[(3,2,3),(1,4,0)]),(2,[(2,1,3)]),(0,[(0,2,3),(0,1,3),(2,2,5)]),(2,[(0,0,3),(3,4,2)]),(0,[(2,2,3),(0,1,3)]),(0,[(2,2,3)]),(0,[(3,0,3),(1,4,2)]),(5,[(0,0,2)]),(0,[(1,1,2),(0,4,3),(3,0,2)]),(0,[(1,1,2),(3,0,2)]),(0,[(1,0,2),(0,4,3)]),(0,[(3,0,2),(3,4,3)]),(0,[(3,0,1),(3,4,3)]),(0,[(0,2,3),(2,2,3),(0,1,3),(1,5,6)]),(0,[(0,2,3),(2,2,3),(0,1,3)]),(0,[(2,1,2),(1,4,0)]),(5,[(3,1,2),(0,2,3),(3,5,1)]),(3,[(3,1,2),(2,1,2)]),(0,[(2,0,2),(3,4,1),(2,3,5)]),(0,[(0,2,3),(1,0,2)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(2,2,4),(2,0,5)]),(2,[(1,1,2),(1,0,2)]),(1,[(1,1,2),(0,4,3)]),(0,[(3,2,3),(3,0,2)]),(0,[(0,1,3),(1,0,2)]),(1,[(2,0,1),(1,4,3)]),(0,[(2,1,2),(0,4,3)]),(0,[(0,2,3),(0,1,3),(1,0,2)]),(0,[(0,2,3),(1,4,0)]),(4,[(1,2,3),(2,0,3)]),(0,[(3,1,3),(0,0,2),(3,5,3)]),(0,[(3,1,3),(0,0,2)]),(0,[(3,1,3),(2,0,2),(1,4,5)]),(0,[(3,1,3),(2,0,2)]),(1,[(3,1,2)]),(4,[(3,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,5,7,8,11,12,15,19,23,24],[0,1,2,6,9,10,13,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Y (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,32,128,256,2048,4096,32768,524288,8388608,16777216]
def s18_QM : List Nat := [1,2,4,64,512,1024,8192,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 180 180 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff s18_PM s18_QM (toC16 s18_t.cuts) (toC16 (s18_t.kws.map mkKwM)) := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0x3030303030303030,0x3300330033003300,0x8888888888888888,0x2222222222222222,0xaa00aa00aa00aa00,0xfcfcfcfcfcfcfcfc,0x4444444444444444,0x5500550055005500,0xeeeeeeeeeeeeeeee,0xffffccccffffcccc,0xeecceecceecceecc],[0xffccffccffccffcc,0x3333000033330000,0xaa88aa88aa88aa88,0xbb00bb00bb00bb00,0xddccddccddccddcc,0xdd00dd00dd00dd00,0xcc00cc00cc00cc00,0xf0f00000f0f0,0xff000000ff000000,0xbbaabbaabbaabbaa,0x5544554455445544,0x88aa88aa88aa88aa,0xffaaffaaffaaffaa,0xbabababababababa,0xaa00aa00aa00aa,0xff000000ff00],[0xffffaaaaffffaaaa,0xba30ba30ba30ba30,0x22aa22aa22aa22aa,0xff30ff30ff30ff30,0x6666666666666666,0xaaaa0000aaaa0000,0x2200220022002200,0xaaaa0000aaaa,0x3322332233223322,0xf0f000f0f0f000f0,0xbbbb0000bbbb0000,0xff44ff44ff44ff44,0xcc00ff00cc00ff00,0x50f050f050f050f0,0x5555000055550000,0xff003300ff003300],[0xcf00cf00cf00cf00,0x7700770077007700,0xffffff00ffffff00,0x7070707070707070,0xcccc0000cccc,0xcccc0000cccc0000,0xffff4444ffff4444,0xf000f000f000f000,0x44cc44cc44cc44cc,0x1100110011001100,0xffccccccffcccccc,0xff000000ff0000,0xddddccccddddcccc,0xcc00cc00cc00cc,0xccccffccccccffcc,0xeeeecccceeeecccc],[0xee00ee00ee00ee00,0xff22ff22ff22ff22,0x8a8a8a8a8a8a8a8a,0xfaf0faf0faf0faf0,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa,0x3333222233332222,0xffffaa00ffffaa00,0x5050505050505050,0xaf00af00af00af00,0xff005500ff005500,0xf0f00000f0f00000,0xaa00ff00aa00ff00,0x5500ff005500ff00,0x2222aaaa2222aaaa,0xeeaaeeaaeeaaeeaa],[0xffff2222ffff2222,0x8888aaaa8888aaaa,0x1030103010301030,0x7474747474747474,0xbbbbaaaabbbbaaaa,0xccffccccccffcccc,0xbaba0000baba0000,0xba300000ba300000,0xfcfcccccfcfccccc,0x3230323032303230,0x55aa55aa55aa55aa,0xf000f000f000f0,0xcceecceecceeccee,0xaa22aa22aa22aa22,0x30f030f030f030f0,0xf4f4f4f4f4f4f4f4],[0xcccceeeecccceeee,0x55ff000055ff0000,0xdd88dd88dd88dd88,0xdddd0000dddd0000,0xffff2200ffff2200,0xff222222ff222222,0xb0b0b0b0b0b0b0b0,0xff000f00ff000f00,0x5050f0f05050f0f0,0xffff3300ffff3300,0x4444ff444444ff44,0xb8b8b8b8b8b8b8b8,0x54fc54fc54fc54fc,0x33cc33cc33cc33cc,0xdcfcdcfcdcfcdcfc,0x88cc88cc88cc88cc],[0xf0f03030f0f03030,0xcccccc00cccccc,0x3300ff003300ff00,0xccccfcfcccccfcfc,0x5555444455554444,0xaaaa2222aaaa2222,0xffaaaaaaffaaaaaa,0xccff0000ccff0000,0xeeccffcceeccffcc,0xf00ff000f00ff00,0xf8f8f8f8f8f8f8f8,0x4444cccc4444cccc,0xfcccfcccfcccfccc,0xffff8888ffff8888,0x3333330033333300,0xf000f0f0f000f0f0],[0xfaf8faf8faf8faf8,0xc0c0c0c0c0c0c0c0,0xdcdcdcdcdcdcdcdc,0xff00aa00ff00aa00,0xee44ee44ee44ee44,0xba00ba00ba00ba00,0xbb88bb88bb88bb88,0x5555aaaa5555aaaa,0xa0a0a0a0a0a0a0a0,0x8800880088008800,0xaaaa00aaaaaa00aa,0x330000003300,0xff00cc00ff00cc00,0x3030f0f03030f0f0,0x7777000077770000,0x8f008f008f008f00],[0xfcfc00fcfcfc00fc,0xddff0000ddff0000,0xfcfcccfcfcfcccfc,0xcccc4444cccc4444,0xff88ff88ff88ff88,0xff330000ff330000,0xccfcccfcccfcccfc,0xaa00aaaaaa00aaaa,0xd0f0d0f0d0f0d0f0,0x8888ff888888ff88,0x8888aa888888aa88,0xffccddccffccddcc,0xbaba3030baba3030,0x98b898b898b898b8,0x3300000033000000,0xfcf0fcf0fcf0fcf0],[0xfafaaaaafafaaaaa,0xd0d0d0d0d0d0d0d0,0x7744774477447744,0xddccffccddccffcc,0xbb003300bb003300,0xffaabbaaffaabbaa,0x33ff22aa33ff22aa,0x30f000f030f000f0,0xfefcfefcfefcfefc,0xaa88ffccaa88ffcc,0x3333cccc3333cccc,0x5577000055770000,0xbb33aa00bb33aa00,0xbbaa3300bbaa3300,0x3300bbaa3300bbaa,0x9988998899889988],[0xba300000ba30,0xeeeeaaaaeeeeaaaa,0xffff5500ffff5500,0xa0aaaaa0a0aaaaa,0xaaff0000aaff0000,0xaaaaaa00aaaaaa00,0x4400ff004400ff00,0xfcf0fff0fcf0fff0,0x7722772277227722,0xffcceeccffcceecc,0x30ff303030ff3030,0xff300000ff300000,0x33bb00aa33bb00aa,0xdd005500dd005500,0x5070507050705070,0x33aa33aa33aa33aa],[0x22ff222222ff2222,0xdddddd00dddddd00,0xddcc5500ddcc5500,0xff888888ff888888,0x7350735073507350,0xfc30fc30fc30fc30,0x5454fcfc5454fcfc,0xffffaa88ffffaa88,0x99aa99aa99aa99aa,0xef00ef00ef00ef00,0x5474547454745474,0x4500ff304500ff30,0x22002200220022,0xaaeeaaeeaaeeaaee,0xcc44cc44cc44cc44,0xaaaaffaaaaaaffaa],[0x3f003f003f003f00,0xff50ff50ff50ff50,0xc0ccccc0c0ccccc,0xffff00ccffff00cc,0xff00ffccff00ffcc,0x222200002222,0xffffcc00ffffcc00,0x2200330022003300,0x44cc00cc44cc00cc,0xaa888888aa888888,0xcc00dd00cc00dd00,0xfaf0fff0faf0fff0,0x22aa00aa22aa00aa,0x2222ff222222ff22,0x2222002222220022,0x2300230023002300],[0xfcfc3030fcfc3030,0x1100330011003300,0xbb00aa00bb00aa00,0xdd00ff00dd00ff00,0x7500750075007500,0x3322ffaa3322ffaa,0x4500450045004500,0x5544ffcc5544ffcc,0x5500ddcc5500ddcc,0x50f000f050f000f0,0xf5005500f5005500,0xccdd0000ccdd0000,0x22f222f222f222f2,0xff444444ff444444,0x3000303030003030,0xdc50dc50dc50dc50],[0x2200222222002222,0x7777770077777700,0xffffbb00ffffbb00,0xff70ff70ff70ff70,0x33ff330033ff3300,0xbbbb8888bbbb8888,0xffffeeccffffeecc,0xfc00fcfcfc00fcfc,0x7530753075307530,0xbbbbbb00bbbbbb00,0xeeffcccceeffcccc,0xddffccccddffcccc,0x6644664466446644,0xba30ff30ba30ff30,0x8b008b008b008b00,0xf4f444f4f4f444f4],[0xfefcccccfefccccc,0xaa000000aa00,0xcc88cc88cc88cc88,0xcccc00cccccc00cc,0xaaaafafaaaaafafa,0x3000300030003000,0x2a2a2a2a2a2a2a2a,0xaaffaaaaaaffaaaa,0xaaaaeeeeaaaaeeee,0xf030f030f030f030,0x8888cccc8888cccc,0x2222000022220000,0x33ff000033ff0000,0xc0f0c0f0c0f0c0f0,0xaa0aaa0aaa0aaa0a,0x22222200222222],[0x88aa00aa88aa00aa,0xaa88aa00aa88aa,0x44cccccc44cccccc,0x8800ff008800ff00,0x3300220033002200,0x4444554444445544,0x7700550077005500,0xf0f0c0f0f0f0c0f0,0x2222323222223232,0x3232323232323232,0x7030703070307030,0x7777222277772222,0x55ff00aa55ff00aa,0x55cc55cc55cc55cc,0xff33aa22ff33aa22,0xff002200ff002200],[0xffcc5544ffcc5544,0x1010303010103030,0xfcfcfffcfcfcfffc,0xffaa3322ffaa3322,0xccff88aaccff88aa,0xeeffaaaaeeffaaaa,0x7755330077553300,0xcc88ffaacc88ffaa,0x55ff44cc55ff44cc,0x3322000033220000,0xffff5544ffff5544,0xaabb0000aabb0000,0xfaf0aa00faf0aa00,0xfcfffcfcfcfffcfc,0x7733550077335500,0x7777444477774444],[0x3000f0f03000f0f0,0x5000f0f05000f0f0,0xdcdcfcfcdcdcfcfc,0xfcccfcfcfcccfcfc,0xbab8bab8bab8bab8,0x3230333032303330,0xcd00cd00cd00cd00,0x33ccffcc33ccffcc,0xbb30bb30bb30bb30,0x5530553055305530,0xff74ff74ff74ff74,0x7674767476747674,0x4500ff004500ff00,0xab00ab00ab00ab00,0xaaaa0a0aaaaa0a0a,0xaa000000aa000000],[0xcccc0c0ccccc0c0c,0xaafaaafaaafaaafa,0xeaeaeaeaeaeaeaea,0xcc00cccccc00cccc,0x5555550055555500,0x2020202020202020,0xecececececececec,0x8a008a008a008a00,0xaa002200aa002200,0xaa00bb00aa00bb00,0xaa22aa00aa22aa,0x8888a8a88888a8a8,0xeeeeee00eeeeee,0x2200ff002200ff00,0xffccaa88ffccaa88,0xbbaaaaaabbaaaaaa],[0xee22ee22ee22ee22,0xf2f0f2f0f2f0f2f0,0xdc00dc00dc00dc00,0xeecccccceecccccc,0xeeaaffaaeeaaffaa,0xaa222222aa222222,0xeeeeffeeeeeeffee,0x2233222222332222,0x2f002f002f002f00,0x33002200330022,0x3300110033001100,0x300330003003300,0xaaaabbaaaaaabbaa,0x2232223222322232,0x3322222233222222,0xffeeeeeeffeeeeee],[0xddddddccddddddcc,0xd500d500d500d500,0x5500770055007700,0x5500dd005500dd00,0xf2f22222f2f22222,0x5510551055105510,0xffddffccffddffcc,0xfa00aa00fa00aa00,0x202222202022222,0x3300ffcc3300ffcc,0xff33ff22ff33ff22,0xff440000ff44,0xbb000000bb00,0x8c008c008c008c00,0x10f010f010f010f0,0xddcc0000ddcc0000],[0xffff44ccffff44cc,0xffff3322ffff3322,0x88a888a888a888a8,0xdddd8888dddd8888,0x888888aa888888aa,0xddcc0000ddcc,0x4400cccc4400cccc,0xbbffaaaabbffaaaa,0x88f888f888f888f8,0x332200003322,0xaaff88ccaaff88cc,0x1133000011330000,0xffffddccffffddcc,0x2233000022330000,0xeeffeeeeeeffeeee,0xf5f05500f5f05500],[0x2200aaaa2200aaaa,0xfefefcfcfefefcfc,0xa8a88888a8a88888,0xff22ff00ff22ff00,0xeeceeeceeeceeece,0xeeeeeecceeeeeecc,0xfafaf8f8fafaf8f8,0x44ff444444ff4444,0x3330333033303330,0xfaf0ba30faf0ba30,0x11cc11cc11cc11cc,0xf0f000b0f0f000b0,0x77aa77aa77aa77aa,0x9900990099009900,0x9898989898989898,0xb0f000f0b0f000f0],[0x33aabbaa33aabbaa,0xddaaddaaddaaddaa,0xddcc5544ddcc5544,0xf8f888f8f8f888f8,0x5544ddcc5544ddcc,0x7400740074007400,0xffff6666ffff6666,0xdcfc0000dcfc0000,0xdd22dd22dd22dd22,0xbb22bb22bb22bb22,0xfecceeccfecceecc,0x11aa11aa11aa11aa,0xf0f040f0f0f040f0,0xff66ff66ff66ff66,0x54fc00fc54fc00fc,0xbb00bbaabb00bbaa],[0xbbbbaa88bbbbaa88,0xfefceeccfefceecc,0x545454fc545454fc,0x5454747454547474,0x7777664477776644,0x8aaaaa008aaaaa,0xee00ee00ee00ee,0xa000a000a000a000,0x4400440044004400,0xaaa0aaa0aaa0aaa,0xccc0ccc0ccc0ccc,0x5f005f005f005f00,0x4c4c4c4c4c4c4c4c,0xcccc8888cccc8888,0xfaaafaaafaaafaaa,0x8c8c8c8c8c8c8c8c],[0xcc0ccc0ccc0ccc0c,0xcccccc00cccccc00,0xeeee0000eeee0000,0xeeee0000eeee,0x44ee44ee44ee44ee,0xf0f050f0f0f050f0,0x2a002a002a002a00,0x2200aa002200aa00,0xaa008800aa008800,0xa00aa000a00aa00,0xea00ea00ea00ea00,0xffaaff88ffaaff88,0xaa00ee00aa00ee00,0xaa00fa00aa00fa00,0xeeeececeeeeecece,0xcceeeeeecceeeeee],[0xff55aa00ff55aa00,0xee00cc00ee00cc00,0xee00aa00ee00aa00,0xbbaaffaabbaaffaa,0x22ee22ee22ee22ee,0xfef0fef0fef0fef0,0xec00ec00ec00ec00,0xcc00ee00cc00ee00,0xcc00fc00cc00fc00,0xeeee00eeeeee00ee,0x8800aa008800aa00,0xff88ffaaff88ffaa,0x3222322232223222,0xceeeceeeceeeceee,0xa888a888a888a888,0xa222a222a222a222],[0x3232222232322222,0x2222a2a22222a2a2,0x2222332222223322,0xeeeecceeeeeeccee,0x2222aa222222aa22,0x8888f8f88888f8f8,0xdf00df00df00df00,0xffffcceeffffccee,0x7700330077003300,0x1100ff001100ff00,0x7300730073007300,0xaa00faf0aa00faf0,0x3311000033110000,0x88cc00cc88cc00cc,0x3300770033007700,0xffccffeeffccffee],[0x3300bb003300bb00,0x88aaaaaa88aaaaaa,0x3300f3003300f300,0xb300b300b300b300,0xffeeffccffeeffcc,0x55dd00cc55dd00cc,0xbaaabaaabaaabaaa,0x8aaa8aaa8aaa8aaa,0xaaaa88aaaaaa88aa,0xffaaeeaaffaaeeaa,0x2222f2f22222f2f2,0xdd00cc00dd00cc00,0xcc00fcf0cc00fcf0,0x3300f3f03300f3f0,0x5500110055001100,0x5500f5005500f500],[0xb030b030b030b030,0xaa880000aa88,0xffcc3300ffcc3300,0xaa880000aa880000,0x22a222a222a222a2,0xa2a22222a2a22222,0x222222aa222222aa,0x22aa222222aa2222,0xeeee2222eeee2222,0xaa00eeccaa00eecc,0xf888f888f888f888,0x2222eeee2222eeee,0xf222f222f222f222,0xbb000000bb000000,0xbb330000bb330000,0xeac0eac0eac0eac0],[0xeeccaa00eeccaa00,0xff22ffaaff22ffaa,0xffaaff22ffaaff22,0xfc00cc00fc00cc00,0xb000b000b000b000,0x7755000077550000,0x70f070f070f070f0,0x50f0f0f050f0f0f0,0xd5c0d5c0d5c0d5c0,0xffff88aaffff88aa,0xff001100ff001100,0xff00dd00ff00dd00,0xff55cc44ff55cc44,0xcc44cc00cc44cc,0xcc88cc00cc88cc,0xffff22aaffff22aa],[0x7050705070507050,0xf3003300f3003300,0xaaccee00aaccee,0xccee00aaccee00aa,0xd8d8d8d8d8d8d8d8,0xdd55cc00dd55cc00,0x30fc30fc30fc30fc,0xd050d050d050d050,0xdd550000dd550000,0x7272727272727272,0xd0c0d0c0d0c0d0c0,0xffffaa22ffffaa22,0x55dd000055dd0000,0xaaee00ccaaee00cc,0xbbbbbbaabbbbbbaa,0x88ff888888ff8888],[0xffaa5500ffaa5500,0xf8f88888f8f88888,0xd0d0f0f0d0d0f0f0,0x2030203020302030,0xe0eeeee0e0eeeee,0xb3a0b3a0b3a0b3a0,0xcc00eeaacc00eeaa,0xf3f03300f3f03300,0xee00eeeeee00eeee,0xee0eee0eee0eee0e,0xeeeeee00eeeeee00,0xffaacc88ffaacc88,0xaa20aa20aa20aa20,0xff33cc00ff33cc00,0xfcf0cc00fcf0cc00,0x88aa888888aa8888],[0x2202220222022202,0x2222220022222200,0xfefeeeeefefeeeee,0xccaaee00ccaaee,0x33ff00cc33ff00cc,0x4454445444544454,0xceceeeeececeeeee,0xeecceeeeeecceeee,0x44f444f444f444f4,0x5500ffaa5500ffaa,0xeeee4444eeee4444,0x40f040f040f040f0,0xeeaacc00eeaacc00,0xf4f44444f4f44444,0xfafafaf0fafafaf0,0x4444eeee4444eeee],[0x1010f0f01010f0f0,0x44ff000044ff0000,0xffbbff00ffbbff00,0xaa88bb88aa88bb88,0x88aabbaa88aabbaa,0xeeccfecceeccfecc,0x66cc66cc66cc66cc,0xfaf8fffcfaf8fffc,0xf8fa88aaf8fa88aa,0xee22ff22ee22ff22,0xdcf0dcf0dcf0dcf0,0xfcf0ccf0fcf0ccf0,0xd8f0d8f0d8f0d8f0,0x44cc55cc44cc55cc,0xf2fa22aaf2fa22aa,0x22aa33aa22aa33aa],[0x88cca8fc88cca8fc,0x88aac8fa88aac8fa,0x7766776677667766,0x7777666677776666,0x1133002211330022,0xbb33aa22bb33aa22,0xddffcceeddffccee,0x44cc54fc44cc54fc,0xfcff3030fcff3030,0x7744554477445544,0xbbaa88aabbaa88aa,0xbbaa33aabbaa33aa,0xcc003300cc003300,0x72f072f072f072f0,0x33bb22aa33bb22aa,0x55ccddcc55ccddcc],[0xddcc55ccddcc55cc,0x33aa22aa33aa22aa,0x5544774455447744,0xbb88aa88bb88aa88,0xbbaa3b0abbaa3b0a,0xddccfdccddccfdcc,0xdd88ff88dd88ff88,0x7722ff227722ff22,0xf0f02030f0f02030,0xddcc5d0cddcc5d0c,0xaa005500aa005500,0x22aa32fa22aa32fa,0xffff55aaffff55aa,0x32ba32ba32ba32ba,0xf8f800f8f8f800f8,0xd8f8d8f8d8f8d8f8],[0xf8f8fff8f8f8fff8,0x54fc000054fc,0x3322bbaa3322bbaa,0x5070003050700030,0x88ba88ba88ba88ba,0xb800b800b800b800,0xdd10dd10dd10dd10,0x33cc000033cc,0xaa550000aa550000,0x1030003010300030,0x9090909090909090,0x9999000099990000,0xbbaa3322bbaa3322,0xfcfc0000fcfc0000,0x33aa00aa33aa00aa,0x1144114411441144],[0x5544444455444444,0xf4f400f4f4f400f4,0xf4f4fff4f4f4fff4,0xddeeddeeddeeddee,0x1122112211221122,0xbbeebbeebbeebbee,0xc8fa88aac8fa88aa,0xff227722ff227722,0xff22ee22ff22ee22,0xff223322ff223322,0xbaff3030baff3030,0xfdccddccfdccddcc,0xff55ee44ff55ee44,0xaa33aa00aa33aa,0xaabbaa00aabbaa,0xff88dd88ff88dd88],[0xddff0022ddff0022,0x45cf000045cf0000,0xd0cddcc0d0cddcc,0x5d0cddcc5d0cddcc,0x1100ddcc1100ddcc,0xbb00fbf0bb00fbf0,0xffddeeccffddeecc,0xcc33cc00cc33cc,0xfefcfffcfefcfffc,0x55ffaa0055ffaa00,0xfc30ff30fc30ff30,0xccff3300ccff3300,0x32fa22aa32fa22aa,0xbbbbeeeebbbbeeee,0xdddddd88dddddd88,0x5454545454545454],[0x5454005454540054,0x5454445454544454,0x77ff22aa77ff22aa,0x2272227222722272,0xddff88aaddff88aa,0xdddd2222dddd2222,0x5500aa005500aa00,0x55aa000055aa0000,0x1111222211112222,0x7777554477775544,0xaabb8888aabb8888,0xddddeeeeddddeeee,0x55aa000055aa,0x74007400740074,0xffaadd88ffaadd88,0xa8a800a8a8a800a8],[0xa8a888a8a8a888a8,0xd0c0f0f0d0c0f0f0,0xff55ffaaff55ffaa,0xcc30cc30cc30cc30,0x7730773077307730,0xffeeddccffeeddcc,0xff33ffccff33ffcc,0x3333110033331100,0xddccffeeddccffee,0xfdfcddccfdfcddcc,0xdd00ff22dd00ff22,0x54fc000054fc0000,0x3333220033332200,0x5500aa005500aa,0x1100332211003322,0x5577444455774444],[0xdcccfcfcdcccfcfc,0xffff33ccffff33cc,0x3b0abbaa3b0abbaa,0xb000f0f0b000f0f0,0xbb8abb8abb8abb8a,0xbabb3030babb3030,0x6666556666665566,0xfcfd3030fcfd3030,0xdcfcccfcdcfcccfc,0xbaff0000baff0000,0xb0b000b0b0b000b0,0xdd44ff44dd44ff44,0x2288aa882288aa88,0xcc33dd22cc33dd22,0x1144554411445544,0xeeddcccceeddcccc],[0xbabaaaaababaaaaa,0xfaf00000faf00000,0xccdd3322ccdd3322,0x2233ddcc2233ddcc,0xbab80000bab80000,0xdcfc0000dcfc,0x99bb888899bb8888,0xbab80000bab8,0xff30ff00ff30ff00,0x8900890089008900,0x98b8000098b80000,0x98b8000098b8]]
def s18_P3 : List (List Nat) := []
def s18_D3 : List (List Nat) := decS s18_W 12 [0x90f2fd4130928d4,0x5e4008d6945d4069,0x27bd8ac5e402f5db,0x928d426945d190f4,0x426945d290f414a0,0x3d328d401fd692fd,0x33fd40aa6945d41c,507274]
set_option maxHeartbeats 0 in
theorem s18_I3 : LevelN true s18_T 3 s18_D3 := levelStep_fast (nl := 0) (nx := []) (decH s18_P3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_X3 := toC16 s18_D3
set_option maxHeartbeats 0 in
theorem s18_N3 : 12 = s18_D3.length := by decide +kernel
def s18_P4 : List (List Nat) := [[180,7,1,186,189,68,132,0,191,182,190,183,184,185,187,188],[181,67,2,91,4]]
def s18_D4x0 : List (List Nat) := decS s18_W 32 [0x20b69750e1d46975,0xc356d5214a328d50,0xb1ba50245cba5243,0x11b35020b3ba5020,0x51309d9d76d526bd,0x1c70f1a502135d1a,0xd74b50241d70f502,0x51ed413b1a506900,0x46966d5013b1ae5d,0x3fa5aa1e0d309502,0x402e70f3fa50279d,0x2b11b64e3521328d,0xaa6914a5026945d4,0x8a3502f70f306d50,0x5aa1d0d36521080f,0xa7c14a507b122d09,0x92fd407914bd350a,0x7ab50aa14ada5026,431693]
set_option maxHeartbeats 0 in
theorem s18_I4x0 : LevelN true s18_T 4 s18_D4x0 := levelStep_fast (nl := 12) (nx := s18_X3) (decH s18_P4 15 [0x9695949500610543,6295]) s18_cfg s18_I3 s18_N3 rfl (by decide +kernel)
def s18_D4x1 : List (List Nat) := decS s18_W 32 [0x4e1995aa1d0d3095,0x1a50aa4a685252de,0xa1d0dc3d3501913b,0x5e475026952d4a5a,0xa52b11b180f35021,0xed6380f504280f11,0x65850233d4ba504e,0xd13503617d8527d3,0x57918ae0d3502b6b,0x18ae0d35041480f3,0xd219350408d69752,0xa50e6d13b1a559c1,0xeed6580f50235d3f,0xd2469500bc917504,0x11d500bc912950a7,0x46964d7504680f3,0x1d0d8a3504697b75,0xd218a5021b0d8a52,0x21f7d550d2]
set_option maxHeartbeats 0 in
theorem s18_I4x1 : LevelN true s18_T 4 s18_D4x1 := levelStep_fast (nl := 12) (nx := s18_X3) (decH s18_P4 5 [0xa974990]) s18_cfg s18_I3 s18_N3 rfl (by decide +kernel)
def s18_D4x2 : List (List Nat) := decS s18_W 32 [0x3fd521780f8ae0d5,0x4e880f13518ae0d3,0xc90d5014bd36520,0x1b350d3d09655027,0x8ae0d39cd52b24e1,0x1d3655018a33fd52,0xa01d52b0b11b350c,0xd518ae0d36502694,0x4980f135014a090f,0x5bda0d507c7b7552,0x1d559c1d43650109,0x3b3fa55069ded30,0x1355e502f2d3ced5,0x7b755013b1a55079,0x80f502c7d4a85069,0x14fd9918d52413a,0xa0d521bedb80f995,0x23f8dced507b109,0x790d50ded19901d5,36201]
set_option maxHeartbeats 0 in
theorem s18_I4x2 : LevelN true s18_T 4 s18_D4x2 := levelStep_fast (nl := 12) (nx := s18_X3) (decH s18_P4 4 [37505]) s18_cfg s18_I3 s18_N3 rfl (by decide +kernel)
def s18_D4x3 : List (List Nat) := decS s18_W 32 [0x4ad0d0950266d655,0x18d502193c995aa1,0x7918a376d5014fd3,0x7ab5252d199c80f5,0x26945d90d50aad69,0xa7c755026922d550,0x80f50aa109a0d50a,0x5022d0965502469d,0xa69301d50aa22d36,0x45d50aa69790d50a,0x5502469b5e502469,0x502469cad50aa697,0xae0d3501fd109a0d,0xe5027bd8a3527bd8,0x29918d50273d175,0xa521bed99e80f559,0x9079332d504136d1,0xbd995597923d7d55,0x6d50285e47502192,1614695]
set_option maxHeartbeats 0 in
theorem s18_I4x3 : LevelN true s18_T 4 s18_D4x3 := levelStep_fast (nl := 12) (nx := s18_X3) (decH s18_P4 10 [0x78392919b9209193]) s18_cfg s18_I3 s18_N3 rfl (by decide +kernel)
def s18_D4x4 : List (List Nat) := decS s18_W 11 [0x1d76d5dad02f5d75,0xf80f18ae0d352130,0x3d3ba5014fd395e5,0xfd50aa122d095026,0x18ae0dc5e5018a30,0x952d355904a99952,0x2139a5e50aa6]
set_option maxHeartbeats 0 in
theorem s18_I4x4 : LevelN true s18_T 4 s18_D4x4 := levelStep_fast (nl := 12) (nx := s18_X3) (decH s18_P4 4 [3760681]) s18_cfg s18_I3 s18_N3 rfl (by decide +kernel)
def s18_D4 : List (List Nat) := ((s18_D4x0 ++ s18_D4x1) ++ (s18_D4x2 ++ (s18_D4x3 ++ s18_D4x4)))
theorem s18_I4 : LevelN true s18_T 4 s18_D4 := (LevelN_append (LevelN_append s18_I4x0 s18_I4x1) (LevelN_append s18_I4x2 (LevelN_append s18_I4x3 s18_I4x4)))
def s18_X4 := toC16 s18_D4
set_option maxHeartbeats 0 in
theorem s18_N4 : 139 = s18_D4.length := by decide +kernel
def s18_P5 : List (List Nat) := [[0,2,5,1,9,4,7,11,10,3,19,17,71,35,31,13],[94,27,67,6,59,61,12,36,14,18,68,202,210,73,234,278],[228,240,214,263,306,181,180,225,254,264,8,184,185,186,276,236],[16,224,248,223,192,253,261,187,243,272,277,216,207,212,259,266],[230,205,249,206,267,197,196,239,215,113,78,316,308,268,60,288],[303,285,294,313,289,295,312,286,304,69,159,273,250,81,258,231],[222,75,151,191,123,200,77,227,183,129,208,247,118,28,255,226],[280,242,260,217,257,241,52,282,211,269,275,262,110,218,84,189],[232,256,235,229,238,193,194,45,139,307,188,265,112,290,296,300],[291,284,309,299,302,314,305,317,318,156,246,108,173,96,195,102],[79,104,88,203,182,126,271,301,204,46,237,39,72,198,221,233],[244,315,297,251,310,245,220,209,34,103,213,281,219,279,199,274],[270,283,201,57,298,252,293,166,74,190,292,171,287,311,91,116],[165]]
def s18_D5x0 : List (List Nat) := decS s18_W 32 [0x6024b3d750246975,0x46976a602491d18b,0x246935024b976602,0x41350c9f4d135b1d,0x3608c0b1386b1d8c,0x24b92966033d4c91,0xd46913606b469350,0xe135020b691360e1,0x603ae6d13b360204,0x2d1ccd60219bdd13,0xfe602413afe6024f,0x275d412a602413b,0xb132a60e1d4132a6,0x13602ecd132a6020,0x7602473bd5024cfe,0x602413bd5024eb69,0x10905d60e1d41097,0xe135020b10976024,11653760]
set_option maxHeartbeats 0 in
theorem s18_I5x0 : LevelN true s18_T 5 s18_D5x0 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 35 [0x99d9f90ca3905d0,0x5d15d012ca1da202,0x269290a6936935d2,0x3cada1029]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x1 : List (List Nat) := decS s18_W 32 [0x109296033d41a936,0x602410912d60e1d4,0x243dfe5020b10929,0x219136b1d2ac1350,0x6593a24150d60add,0x33916d602135d339,0xf8d6010d41995241,0xefe1306d60229d13,0x41995b1d24199502,0x13607941300e606b,0x5024693bd502ffe4,0x6024692a502ac697,0x4c91b2d6024c914a,0x12d6024000f13602,0xb411b322e602b413,0xf13502b0b132962,0x6242ad1303e60210,0xb1362d6024b9314e,0x1362413f9d896020,36298541]
set_option maxHeartbeats 0 in
theorem s18_I5x1 : LevelN true s18_T 5 s18_D5x1 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 45 [0x94744a052031249,0x39009a94a029421d,0xdf91ea31d3514990,0x342121951d20fa41,10507]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x2 : List (List Nat) := decS s18_W 32 [0x60d13602191306d6,0x99502200f135020b,0x79e6d13b36024a0e,0x178602e6d1339d60,0xcd6020b37296020b,0x24eb1ba60b4d413a,0x495c760241ba6a60,0xa6a6020b49176024,0xc6020b493760243b,0x24166d660241d3d0,0x491296020b493860,0x8608c41340e6020b,0x20b129860245c29,0x4e13296020b32986,0xd602b413d6d602b2,0x4195d0c6024b9166,0x43fb502300f13502,0xcd5020b13fb6b1d2,0x2413400f6ec2439]
set_option maxHeartbeats 0 in
theorem s18_I5x2 : LevelN true s18_T 5 s18_D5x2 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 51 [0x71d5af961d027251,0x933b45d2b3b32b1b,0x3b2b1295b04b4b3d,0x431d41d81dea4b6b,0x920277b212020351,434]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x3 : List (List Nat) := decS s18_W 32 [0xc9d5603a219150d6,0x66024a5d11a60213,0x213e9d5602135d3,0x2191360794119d36,0xd6024f2d199607dd,0x999bb507929d1330,0x9a602500f4136021,0x20b139a60275d41,0xaf7d602413600f6,0x5d602436fcd60241,0x1ccd59d6024d0e11,0x73960241bae96024,0x6024195dda602469,0x4a9d1360241d3dda,0x7d860794a938608c,0x29601c4a93502131,0x13912d60100d094b,0x2d6020b139296024,0x43c31d360794109b,0x24134e9a602]
set_option maxHeartbeats 0 in
theorem s18_I5x3 : LevelN true s18_T 5 s18_D5x3 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 24 [0xd079091d03141c93,0x9b9c9a1da1d69291,0x1318bf91]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x4 : List (List Nat) := decS s18_W 32 [0x20e39602413700f6,0x35024109d3960241,0x2191340d60794b5d,0xa36021913d5d659,0x241f7d2a60272d1,0x44eba602413800f6,0xeba6024166d50241,0xc60243ba66024344,0x24a2d29860246970,0x154e8627d2135860,0xd860241900f86024,0x241a00f86024166,0x693dc6041309b7d6,0x4a602413b00f6024,0x60246910a6024691,0x691b0d6024691b2d,0x4b50241c00f36024,0x24d00f1360134dd,0x1b5d3602413e00f6,932]
set_option maxHeartbeats 0 in
theorem s18_I5x4 : LevelN true s18_T 5 s18_D5x4 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 24 [0x1930152b1d2b1d0a,0x1802903ab9b55d0,417025]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x5 : List (List Nat) := decS s18_W 32 [0x1d3dc6add2413896,0xcc6024b912a60243,0x7a24146d36024b91,0x199dc67a02191996,0xf8d60243c1996024,0x2f00f136602130ad,0x10a9a602414a9a60,0x2d60241b0d9a6024,0x606b411a5024199b,0xb0d41d602413010f,0x3602f4d10a360241,0x2413f7d6b1d2410a,0xb10a3606b410a360,0x3602df9410a36020,0xecd10a360241110f,0xf3602d24160e3602,0x310f316d60241210,0x660213e5d39d6241,0xe6026974b5024697,2365249]
set_option maxHeartbeats 0 in
theorem s18_I5x5 : LevelN true s18_T 5 s18_D5x5 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 26 [0x5d2091216a219a90,0x9682085d1901907,51098512]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x6 : List (List Nat) := decS s18_W 32 [0x413bd6602471e176,0xdc91360c9134b502,0x4b50c1d413660272,0x6024b3d1a9601a93,0x692966211b64e329,0xfb60246993d36024,0x41d93b7d602493d3,0x10f5041342eb7d60,0x3602469b93602134,0x24b93fb6024693c,0x1b0d0960243fbdc6,0xf606b413fa60794,0x2458d3dc60241351,0x4b913606b4b91360,0x3606dd4b9136b1d2,0x2413610f6020bb91,0x115d6024710f1360,0x7a021919a6024a5d,0x413bcd605dd41366,302]
set_option maxHeartbeats 0 in
theorem s18_I5x6 : LevelN true s18_T 5 s18_D5x6 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 34 [0xd67eb02dbcb02023,0x95d6280261b909c1,0x692192d1d2d1d219,57808]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x7 : List (List Nat) := decS s18_W 32 [0x41389624135b56d6,0xa602413810f67dd2,0x79447d13606b4131,0x10f3602413910f60,0xf360241f7d50241a,0x241374e60241b10,0x6978b6024c10f136,0x7e9602438bba6024,0x6024105d39602469,0x4d10f136020b1739,0xada60272d130c602,0x60241b2dda602414,0x24c93ba6024c91ba,0xd368602413e10f60,0x50100d34bfb60272,0x1091a4b501311d4b,0xb91360272db91360,0x279d1339602f10f,0x20f13602484e12a6,576]
set_option maxHeartbeats 0 in
theorem s18_I5x7 : LevelN true s18_T 5 s18_D5x7 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 30 [0xb90269fb20a90f1d,0x10276212167190da,0x3102d010]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x8 : List (List Nat) := decS s18_W 32 [0x5d40d6024115d396,0x413120fe3d602411,0x3ddd602191995b62,0x7d527d1365502191,0x602413220f601361,0x1b0d996024d93fcd,0x2d60794199d36024,0x60237fa560240a38,0xc9136567a04c915a,0x52d35027b13a0d60,0x3502130c90d60269,0x20f041311d60218a,0x37d56024a4d3fa63,0x2d602494e1360213,0x1e2193c367a04134,0xbd350792193c360d,0x560213420f560214,0x2411a50d6021351e,0x344d602410a50d60,8458]
set_option maxHeartbeats 0 in
theorem s18_I5x8 : LevelN true s18_T 5 s18_D5x8 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 37 [0x88b54ab515106a68,0xa09b2020c1932a90,0xd5976a36aa910597,142610]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x9 : List (List Nat) := decS s18_W 32 [0x1305d602410ac2d6,0x502520f13760213d,0x209765602122d09,0x13f6d5602620f135,0x3502720f1305d602,0x602a4e137602a4e1,0x191377d601c24935,0x3690d60269365602,0x60214a0901d60269,0x18a35021332d820f,0xf60d2d210956079,0x24b9323d60241392,0x3d5d6602413b4e60,0x6021306da20f6041,0xbda0d6aa214ad0d3,0xa5607b3765602135,0x5602b91356027c14,0x560a93585079c913,0x2135bd560c1d213]
set_option maxHeartbeats 0 in
theorem s18_I5x9 : LevelN true s18_T 5 s18_D5x9 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 52 [0x30832d42d32d293,0x52d1040292293213,0x2d1072d62d104924,0x5d1c1a5d0a0a9098,0x30303c92d8a1a2cb,831536]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x10 : List (List Nat) := decS s18_W 32 [0x6ad136607b1a9356,0xd66046ad1369d604,0x218ac3d3604133d,0x67d6560aa14a3096,0x95602b9131dd6013,0x60249923d50212a3,0x13b20f5602a5d135,0x9d356021bed99502,0x697502c913560219,0x5607b138b560213d,0x291d135602497b7,0x914a5601a935bd56,0x65026914a90d6026,0x7b18a309601332d,0x4a096560aa14a095,0xa0956010a0965601,0x66021b0d09560210,0x2b9d93560191367d,0x2b91344d60]
set_option maxHeartbeats 0 in
theorem s18_I5x10 : LevelN true s18_T 5 s18_D5x10 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 48 [0x10701c5d04c1591,0x903901e5dd5d04a1,0x22aa2d02a2935c63,0xc59b2d3a2a159020,0x1c2d031311]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x11 : List (List Nat) := decS s18_W 32 [0xbd330d67a04169a6,0x60aa14ac3d360214,0x213dcd560247d135,0xa3660241b4e1a60,0x56021a0d395c4d41,0x213577d6021c20f3,0xa3396592f9469360,0x560218a3d9d60218,0x21913f9d602b936,0x23c3656013b33956,0xb356021330dced60,0xc502697ab507913,0x1360217c1e560275,0xaa214a860c1d219,0x20f135621d0d3586,0x41360413677d602d,0x24138949d659c1d2,0x323dfa60213c4e56,0x3a6b19136024]
set_option maxHeartbeats 0 in
theorem s18_I5x11 : LevelN true s18_T 5 s18_D5x11 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 40 [0x5910403190102c17,0x96c421d0b7d2df5d,0xc5303193f2de2d03,0x61bdb7c06d39a3a7,1]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x12 : List (List Nat) := decS s18_W 32 [0xb3fa659242ad3fa6,0x63a6b4138965924c,0x462e1360219b93bb,0xd6592497d13633e2,0xd21913607926c38d,0x57d601330d65605d,0x5d6b19136021995b,0x36601c21936cd60c,0x601c3d36560aa14a,0x2d1a6041342de20f,0xc5d6b4138960241c,0x41ba60291d1ab396,0x6d4e0243ba6d4e02,0x2d3d36560273965,0xf94493607c7b1356,0xd602c914a565979,0x20f11d6008d69139,0x9560218a3660413f,0x3a13b356214ad0d0,0xa4d3604cdd165a60,9401]
set_option maxHeartbeats 0 in
theorem s18_I5x12 : LevelN true s18_T 5 s18_D5x12 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 29 [0x8c049a3a22d003d2,0x3d29905c9c103014,0xaa1c61416d011]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x13 : List (List Nat) := decS s18_W 32 [0xd13567910d413896,0x2f2d13030f602f2,0x1c2365607b132a56,0x94e11a6013b36560,0xa602135ad7ad6024,0x230fba60241130fb,0x95607b1097560243,0x1c21949360291d13,0x193860aa24914a60,0x56021987d13601c2,0x697b135607b10929,0x1350ded130901d60,0x241330f36252de4e,0x11a5602193fabb60,0x13602b914a5602b9,0x9a3d19136021997d,0x9136007d21913607,0x7910d19136025d21,0xb19350791330d560,0x294d430f1350796]
set_option maxHeartbeats 0 in
theorem s18_I5x13 : LevelN true s18_T 5 s18_D5x13 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 40 [0x3bc1ac5619412120,0x3d99bc10c326d3c5,0x12d36d0131cc2732,0x272733d233d3]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x14 : List (List Nat) := decS s18_W 32 [0x1e4176041334e8b6,0xd3604f4ec913602e,0x484ec913602c91d1,0x1a93604105ea9360,0x4b6db24199504a2d,0x60414a096602b913,0x3530f66592413c9d,0x51d6041337d66041,0x410ab5d3602b913,0x13e9d60792135d36,0xf60410a69a65924,0xc240a36041342d63,0xe4136041374e6601,0x9570da3e41350215,0xdb24b3d15db2b410,0x4392960410995d66,0x6218ae0d309601c2,0x297d1356043c365a,0x614e6041342d0c60,1043]
set_option maxHeartbeats 0 in
theorem s18_I5x14 : LevelN true s18_T 5 s18_D5x14 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 24 [0x32353d04954943d1,0x303026943d263d04,19911]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x15 : List (List Nat) := decS s18_W 32 [0x7394b60233d44976,0x9860a7d241396021,0x413625e60233d42,0xd3fa5603a2135d36,0x2e602cb3fa56022a,0x19d301e6241343ec,0x6007d241730f6041,0xa351d6025d2411a,0xd650410a342d6021,0x66088d41786043ee,0x1d1312d6041d3d09,0xd602830f13296026,0xad241396db2413d6,0x3502930f1312d604,0x26bd13296026bd1,0x30f604a30f1311d6,0x18ae0d35041311db,0x3c9d604109b2d662,0x604133937d602191,0x913e9d604b9a9d13,33]
set_option maxHeartbeats 0 in
theorem s18_I5x15 : LevelN true s18_T 5 s18_D5x15 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 51 [0x3dcc146d73d071d,0x9266d56d0269e1d6,0x63889248952929ca,0xb892ea29232953d5,0xda6d96d5986d76de,0xc9083d62d78c6db6,1]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x16 : List (List Nat) := decS s18_W 32 [0xf342d6284d13656,0x6604105e366041c3,0xa3682d60410a41d,0xd1760241d30f3604,0x100d0974b602487,0xd2410960410995d5,0x3560c1d2449360a7,0x5d6b4491627d2491,0x413602485d1ba60c,0x608c241ba608c6dd,0x24c0d38608c243ba,0x296024a1d3ba670d,0xc1d24329602487d1,0xd41360e30f241360,0x60f30f24136079c1,0x6b41860040f6b413,0x935035e1a9350c5d,0xd604b3d1a9500b1a,0xe1a93296041a9312,0xb1a93296035]
set_option maxHeartbeats 0 in
theorem s18_I5x16 : LevelN true s18_T 5 s18_D5x16 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 24 [0x49219d9593d0bb13,0x2109492154930492,2377]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x17 : List (List Nat) := decS s18_W 32 [0xb3929601c2409296,0x360408d691360413,0x60ac3fb6501c2469,0x279d13621e0d3095,0x6d603a21550d603a,0xa13b3e5d63a24131,0x136041367d24d603,0x1140f339602b9f4d,0xad60210d4109d602,0x330d0ad602f2d130,0x60273d1995b60791,0x2d2419a6047b132a,0x4136041364d2a60d,0x604c9176a602240f,0x10964d7604100d78,0x3ba6045e241ba604,0x602f946976045e24,0xa0246976047b1097,0x4c9135021ad41767,0x4c91296a6b1d]
set_option maxHeartbeats 0 in
theorem s18_I5x17 : LevelN true s18_T 5 s18_D5x17 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 29 [0x7a209020121a3dc9,0x3d15a32121cc0dc7,0x6b0ec4d993db]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x18 : List (List Nat) := decS s18_W 32 [0xbc913504c95c136,0x10929600bc913860,0x9604ad241096047b,0x100d39a6021ad412,0x10960410a625e604,0xe24130ed60340f24,0x3b3604136440f682,0x6007d24199604b91,0x9a03d6025d24109d,0xa360413b1a50413,0x604136540f60413b,0xf943ba60b4d243ba,0x73960a7d24493602,0x60640f241360413b,0x740f13602491317d,0xd386db24c9136024,0x2d1d368659219a1,0xc1a936214ad0d586,0xd60218a3840f6045,38507416]
set_option maxHeartbeats 0 in
theorem s18_I5x18 : LevelN true s18_T 5 s18_D5x18 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 23 [0x51d15a9926b5a990,0x3d61dc9c3d0d6dc9,0x7a492156cfcd]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x19 : List (List Nat) := decS s18_W 32 [0x93d2e602413940f6,0xa602413a40f6024b,0x265d19a67a079419,0xd365979f919357a0,0xb0e13e5d601c2460,0x9176045c199d3602,0x96024173ad604ebc,0x92449ba60417acd3,0x3d095079243ba607,0x3604109703d6041d,0x96b44936025d2449,0xe13502413b40f607,0x129604c9199504f4,0x241293ad604ebc9,0x2f919386db243686,0xfa936041a999559,0x41092903d6041c4,0x12d896025d243296,0x3604100d32a62413,0xd40f241]
set_option maxHeartbeats 0 in
theorem s18_I5x19 : LevelN true s18_T 5 s18_D5x19 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 22 [0xd00d10d000d0929,0xd07ca901902500d1,34736416]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x20 : List (List Nat) := decS s18_W 32 [0xd24691604697b136,0xa6069100d34b60d2,0x92413e3d60413b3f,0xe9a6210d19138967,0x241e2e9a60413f0,0x3b3e5d60413b31a6,0x6041342d24d60791,0x23658604136e40f,0x2a9358602f5d6975,0xf93658607b365860,0xe2ac1352411b9950,0x95cc60214a8a3672,0x67a0273d19960213,0xddd5602f40ff2d13,0x621d0d30dd560213,0x964d7ab60212a50c,0x37602191305d6010,0x27b122d360274d1,0x4d491360294d1376,39]
set_option maxHeartbeats 0 in
theorem s18_I5x20 : LevelN true s18_T 5 s18_D5x20 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 43 [0xd3d0aabb120201ec,0x9030d390e6d39014,0x48a59f3d0e3d0cb3,0x889f2d13fb8290b3,9004204]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x21 : List (List Nat) := decS s18_W 32 [0x4a5da60294d49136,0x38602191349d6021,0x60294d13860274d1,0x11b09502c0d35ad8,0x29602191312d62b4,0x294d132960274d13,0x3050f50252d3fb50,0xa3650218a35b6241,0x3b36021995b56018,0x60210a5da6079191,0xd10a3602150f13b3,0xe3624250f1352484,0xdd1315d624e2d131,0x86029dd1359d6029,0x602154e586023fa5,0x60210a5860211a58,0xd2d21586021b0d58,0x12d62b411b3d6d60,0x20b11b32962411b3]
set_option maxHeartbeats 0 in
theorem s18_I5x21 : LevelN true s18_T 5 s18_D5x21 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 55 [0x3e93030521243a67,0x20762142d8e924e9,0x1fc04d83d0201020,0x19388909f6d2f9fb,0x9fa7eb7b57c1d3]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x22 : List (List Nat) := decS s18_W 32 [0x589d6018a309d9d6,0xa6050e2191360213,0x9191330d6243c36e,0xd3656274d1389507,0xf60214a59a621d0,0x252d19950241335,0x6975241450f316d6,0x658602765da60219,0xa5860c93658608c3,0x2d6022a658602d94,0x411b36a62b411b31,0x8a09602f918a362b,0x603a1913b360214a,0x13959a62484db913,0x2d13602193c36602,0x6024cdd12a60219f,0x697fc601364d8bab,0x6975b60097655024,0x213a0dc4e6024]
set_option maxHeartbeats 0 in
theorem s18_I5x22 : LevelN true s18_T 5 s18_D5x22 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 47 [0x68468324df1d14d1,0x27d17d4a1007d8c,0x7d340d1911939039,0x1c9159159082dfa3,0xd50d39b9131534d,39942]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x23 : List (List Nat) := decS s18_W 32 [0x9c9136024550f176,0xf60269301d50791,0x91332d50252d1365,0xd13602191337d607,0x6021306d560219a5,0x3d3560274d13750f,0x94d13850f621d0dc,0xba550213f6dab602,0x30956023ba550249,0x962413e3d6621d0d,0x21355e524146d3e,0xa21d0d35021318d5,0x9901d502135e0e6a,0x3ab602c913ab6021,0x2413950f60291d1,0x2109a0d5027c755,0x417a50f6027650c6,0x4d86024b50f13602,0x23fb01d503a24a]
set_option maxHeartbeats 0 in
theorem s18_I5x23 : LevelN true s18_T 5 s18_D5x23 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 77 [0x8921023d44d452d0,0x241801070d203402,0x68a030389212c68a,0x7d404224d322924c,0x57d1a71a4c71a404,0xd034067d401a88c,0x95b0392d54d035c8,33]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x24 : List (List Nat) := decS s18_W 32 [0x309fa5501311d55,0x5d13d5d601091a55,0x8d6079413d5d6026,0x219918d502193c3e,0x3e66061e1c219360,0x592447d13607b13f,0x23abba502b913ab6,0x2697550269790d50,0x50f13507b135da60,0xba670d0241ba624c,0x6024a658670d0243,0x59f943686020a658,0xdd50f65924139cc6,0x602135e8d62413e3,0x84d199502c7d14a3,0x22d369b04c917624,0x69b04c912960aa21,0x91356d6590794a93,0x5902470c6021]
set_option maxHeartbeats 0 in
theorem s18_I5x24 : LevelN true s18_T 5 s18_D5x24 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 63 [0x534d730301030301,0xd301064d4077d404,0xb013d74d3997d087,0xb9a3063bc90d84d9,0x7d50440d560a0db5,0xde953b0d703a0d0a,1312]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x25 : List (List Nat) := decS s18_W 32 [0xa3658659024d3d36,0x76d5ec04134dd60a,0x218a30976d6218a3,0x96c3602d041367d6,0x1ed2411a89607921,0xcad39602416ed396,0xc524323d8e960241,0xec041311d602469b,0x1342d602b913f1d6,0xd6024697ab602d04,0x1739f1d602469754,0xd5860219c50c602,0xf6ec041091a6023a,0x3e6c36041311de50,0x413e3df50f607928,0x9ba60241060f1a62,0x6590243ba6590244,0x65ea9360241cad09,0x996024b971d36041,0x902470e36024175e,5]
set_option maxHeartbeats 0 in
theorem s18_I5x25 : LevelN true s18_T 5 s18_D5x25 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 28 [0x94df3d7a59ab9a45,0x14d5904d72dd2d59,0x39b3db9093c3d009,0xa4dc0d06903]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x26 : List (List Nat) := decS s18_W 32 [0xa135da60241bc0c6,0x693659024699960a,0x3a4136d365902ac,0x60f1a60218ae0d36,0xa60241bc1a602411,0xd0246976024180d1,0x49136590246976da,0x9602ead138602ead,0x249929659024692,0xd1a6024692bd3659,0x18ae0d3560410981,0xc7624260f13e3d62,0x5902449996590247,0x1d11d65902ac3fb6,0x41311d360f604138,0x3e3960794136d360,0xe7d0219199602419,0xd138ad604165e366,0xf60243ba2c60213,0xc919c560213a0d46,2]
set_option maxHeartbeats 0 in
theorem s18_I5x26 : LevelN true s18_T 5 s18_D5x26 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 34 [0x9b7d05907903a699,0xd30dd7d01414c7d5,0xd0e3d20d79c0d5e7,0xd0d30b4d80602]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x27 : List (List Nat) := decS s18_W 32 [0xfeda9356036582c6,0x1d36602135ed5601,0x6021911a89602197,0x1301d6024ed137ad,0xd6041311d896ec02,0x332d896021332d90,0xc56041091a896021,0x760409765602b919,0x243e3e860263e41,0x41396021301d90d6,0x74d13660f60560f2,0x560294d13760f602,0x41feda9360222d36,0xfad5602109a0d560,0x6ec021332d601309,0x860f136013090fd5,0x659792193ca602b9,0xd19926d602199895,0x6590273d19960273,0x9382de960246974b,580]
set_option maxHeartbeats 0 in
theorem s18_I5x27 : LevelN true s18_T 5 s18_D5x27 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 39 [0xf7d2435fc104958b,0xdb0d39932430b4d,0x4d310ce0d81d0906,0x97905f0d6091b2dc,131]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x28 : List (List Nat) := decS s18_W 32 [0xa381d602b411b096,0xa366018a36560218,0x6021931d38960418,0xd4176960f2413e3d,0x960792449bc6023e,0x19199896023ed412,0x21d62413c0ee9602,0x2420d69760241ba,0x30ee9602469781d6,0x860219c0d3862413,0x2b41096024edc0d3,0x3d1601a93f1d5db0,0x219135ed6db024b,0xf365602d3e1bc396,0x219926d57d601a60,0x353d60213b60f560,0x24491cce96021949,0x32953d62418cce96,0x560c60f241360219,0x9213d7d5023fa0ed,5]
set_option maxHeartbeats 0 in
theorem s18_I5x28 : LevelN true s18_T 5 s18_D5x28 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 24 [0x8050ba8791ba0252,0xf0d058aa169e91e9,5]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x29 : List (List Nat) := decS s18_W 32 [0x211a89560ead1365,0x7cde96013bad6560,0xd60f241316d62413,0x6cb9365902193fa6,0x1a60241bdb936024,0x411ae60f65902191,0x7396590219739602,0x24b92989602f0d4,0xbad66021381d32d6,0x43d02491d1601913,0x6c3fa659021332d6,0xfa6024f60f136024,0x2f0d4b93602471d3,0xc11a602070f41360,0x3560213d7d660246,0x2471d11a602146d,0xbd11a60242bd1996,0x960241bd73960241,0x24170f1360246c73,0x23cafa560]
set_option maxHeartbeats 0 in
theorem s18_I5x29 : LevelN true s18_T 5 s18_D5x29 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 18 [0x5140910170d06c4,0x173dd914d4d]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x30 : List (List Nat) := decS s18_W 32 [0xca1a56590219b936,0xba60212ed1a56021,0x2469790d6024354d,0x4697896024697560,0x19c602f0d4097602,0x36024c91bc6024c9,0x191a9369ad0191a9,0x365902f5d69369b0,0x285e413602f0d469,0x43ba6079213d7d60,0xed60247c75643d02,0x5024b3e750241096,0xb019c9136024c3e7,0xfa6021332d270f69,0x24b919c659243ca,0xb9180d6024b91bc6,0x1d659241ca1a6024,0x199370f659021934,0xe6592412ed1a6024,38180643]
set_option maxHeartbeats 0 in
theorem s18_I5x30 : LevelN true s18_T 5 s18_D5x30 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 33 [0xdb918dd908d163d3,0x8dba1c0decb939a3,0xf0d300aba1010792,0x38d032403b9]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x31 : List (List Nat) := decS s18_W 32 [0x470f6dad02f5d136,0x924146d362413e3d,0x9399659021919965,0x976021395e559021,0x243ba89643d0246,0x10bd365902190976,0xd659021969360219,0x7919309602ac13fd,0x99502413570f6590,0x50219146d360246c,0x199670f659021999,0xfa56590409766024,0x36021edd35602389,0xa3bad6e7d0273d1,0x1d6021a0d3956041,0x18ae0d360aa13090,0x89ea6029ed136624,0x624138956d62411a,0xa37ed60219926d5,0x96d02491d16021]
set_option maxHeartbeats 0 in
theorem s18_I5x31 : LevelN true s18_T 5 s18_D5x31 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 25 [0xd079579048d4030d,0x16010d79064d7970,0x609877b44daa]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x32 : List (List Nat) := decS s18_W 32 [0x1d1ea60217398ed6,0x3565904a93860249,0xaa691390d60aa691,0x91a65904309fa60,0x21389d8dd659041,0x32a56021919926d6,0xe7d0273d19960aa1,0x41d660219957d896,0x602410a73e659043,0x1097ab604c91721d,0xad60aa1097560aad,0xaa7c13560219138,0xd358604c912921d6,0x956021fed35602c0,0x9041311d60aa1092,0x38ed602191edd365,0x2770f1339602b91,0x1342d6029ed13396,0x410ae4d66870f04,0xd4937602413970f6,611]
set_option maxHeartbeats 0 in
theorem s18_I5x32 : LevelN true s18_T 5 s18_D5x32 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 30 [0xe4d2a490d292a519,0x50de2d140d4d174d,0xd293c50d90d1a0d,0xd0d681e0d658]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x33 : List (List Nat) := decS s18_W 32 [0x4938601fd213a0d6,0x50263d329860263d,0x411b09601a9a70f3,0x6026952d390d6db2,0x18a38960219136d3,0xbab602132a7ed602,0x9b0241ba60aad138,0x243ba60aa249756,0x913602122d09569b,0x602c7d358602aed4,0x61d1a93602aed138,0x69b061d1a9369ad0,0x13a0d60261d10bd3,0xe54ad2413e960aa2,0x273d1998960213a5,0xcce965904342d660,0x656ec02ac1764136,0x6c1d2413e960aa37,0x63d1a9350aa1a935,0xec02ac12960]
set_option maxHeartbeats 0 in
theorem s18_I5x33 : LevelN true s18_T 5 s18_D5x33 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 48 [0x2d095d0d8953054d,0x5c2d058d102e4d0a,0x4daca0d68d53080d,0x530e0d5640d460d8,0x50b0d25a4df4d089,0x78d50949]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5x34 : List (List Nat) := decS s18_W 16 [0x26c3560218a301d6,0x5ad641b5d3e95079,0xaa138b560253e13,0x29c6586ec0246976,0xa3096ec024b3d160,0x9602136d3560aa18,0x9180d39602191bc3,0xe9602180d3956021,0x21b70f3562497d13,0x43682de950]
set_option maxHeartbeats 0 in
theorem s18_I5x34 : LevelN true s18_T 5 s18_D5x34 := levelStep_fast (nl := 139) (nx := s18_X4) (decH s18_P5 26 [0x24924901d094d802,0xd01f4d0dcc4d1549,0x11d211d201d11d01]) s18_cfg s18_I4 s18_N4 rfl (by decide +kernel)
def s18_D5 : List (List Nat) := (((((s18_D5x0 ++ s18_D5x1) ++ (s18_D5x2 ++ s18_D5x3)) ++ ((s18_D5x4 ++ s18_D5x5) ++ (s18_D5x6 ++ s18_D5x7))) ++ (((s18_D5x8 ++ s18_D5x9) ++ (s18_D5x10 ++ s18_D5x11)) ++ ((s18_D5x12 ++ s18_D5x13) ++ (s18_D5x14 ++ (s18_D5x15 ++ s18_D5x16))))) ++ ((((s18_D5x17 ++ s18_D5x18) ++ (s18_D5x19 ++ s18_D5x20)) ++ ((s18_D5x21 ++ s18_D5x22) ++ (s18_D5x23 ++ (s18_D5x24 ++ s18_D5x25)))) ++ (((s18_D5x26 ++ s18_D5x27) ++ (s18_D5x28 ++ s18_D5x29)) ++ ((s18_D5x30 ++ s18_D5x31) ++ (s18_D5x32 ++ (s18_D5x33 ++ s18_D5x34))))))
theorem s18_I5 : LevelN true s18_T 5 s18_D5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_I5x0 s18_I5x1) (LevelN_append s18_I5x2 s18_I5x3)) (LevelN_append (LevelN_append s18_I5x4 s18_I5x5) (LevelN_append s18_I5x6 s18_I5x7))) (LevelN_append (LevelN_append (LevelN_append s18_I5x8 s18_I5x9) (LevelN_append s18_I5x10 s18_I5x11)) (LevelN_append (LevelN_append s18_I5x12 s18_I5x13) (LevelN_append s18_I5x14 (LevelN_append s18_I5x15 s18_I5x16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_I5x17 s18_I5x18) (LevelN_append s18_I5x19 s18_I5x20)) (LevelN_append (LevelN_append s18_I5x21 s18_I5x22) (LevelN_append s18_I5x23 (LevelN_append s18_I5x24 s18_I5x25)))) (LevelN_append (LevelN_append (LevelN_append s18_I5x26 s18_I5x27) (LevelN_append s18_I5x28 s18_I5x29)) (LevelN_append (LevelN_append s18_I5x30 s18_I5x31) (LevelN_append s18_I5x32 (LevelN_append s18_I5x33 s18_I5x34))))))
def s18_X5 := toC16 s18_D5
set_option maxHeartbeats 0 in
theorem s18_N5 : 1104 = s18_D5.length := by decide +kernel
def s18_P6 : List (List Nat) := [[0,1,5,2,4,3,10,7,8,9,6,11,14,12,19,17],[16,13,18,15,20,35,31,27,21,34,24,22,36,52,29,46],[45,26,28,73,38,37,57,61,40,39,25,72,104,53,74,60],[75,58,43,51,48,55,87,84,68,91,59,47,50,88,76,32],[54,44,86,78,85,56,30,81,103,69,92,82,109,65,79,49],[98,77,67,62,96,93,90,83,95,97,127,107,180,89,42,454],[108,114,832,495,514,118,71,102,110,41,112,115,124,64,80,33],[111,70,135,116,875,121,380,184,235,63,250,251,261,262,882,142],[552,979,123,839,1240,675,746,1237,181,369,295,1093,651,1076,858,1025],[190,122,971,805,808,1026,422,113,360,584,421,231,99,797,745,342],[545,423,119,386,392,335,472,448,836,968,377,332,480,137,299,885],[1218,974,661,977,117,66,962,950,450,600,616,913,532,853,486,23],[601,812,488,458,626,587,793,391,1056,1190,1210,1054,134,1044,1180,998],[1184,1118,1013,1012,136,1070,415,206,1088,417,750,183,207,895,1145,961],[1022,1146,700,912,752,914,1032,1102,186,185,754,1103,783,802,296,191],[208,213,210,215,656,887,908,741,1157,941,1031,728,1033,819,905,593],[823,888,625,637,647,772,362,230,1074,370,1273,1089,777,1011,1075,427],[902,679,725,918,1015,791,792,253,1087,294,1246,254,660,255,256,775],[1248,257,1041,258,929,801,320,1006,1179,1262,259,943,419,809,663,264],[265,755,266,967,1267,721,785,304,1014,618,548,730,433,867,550,687],[751,759,731,667,337,907,508,346,811,374,877,318,878,879,322,383],[501,333,305,221,1133,845,980,897,917,496,834,900,301,1120,330,567],[840,969,1130,311,371,372,474,1205,518,896,803,1223,976,298,990,815],[331,527,334,528,390,530,507,394,401,824,868,609,167,835,880,539],[543,1191,459,1141,143,503,478,1263,493,499,128,489,572,485,471,898],[904,1276,524,525,542,866,782,948,949,526,555,505,576,547,222,608],[946,610,452,606,612,621,624,825,563,509,125,1220,942,1226,1066,596],[566,449,347,461,818,654,285,212,931,439,497,1206,702,698,724,762],[1209,345,276,154,1216,1261,1283,804,1254,219,798,1227,1051,732,565,966],[1274,981,617,1168,899,1139,1175,1188,1085,1109,1182,1080,1176,1151,1113,1140],[1247,517,1161,312,1116,1048,1071,1007,1158,989,1163,1148,1149,1101,1224,1104],[1027,1165,1167,988,1166,1115,997,1280,1164,1278,1279,1091,1105,1199,172,1119],[1126,1129,986,153,1269,1154,1047,1137,1147,1083,1185,1235,1238,170,515,995],[551,1178,996,833,1144,960,321,1021,1171,581,211,188,378,720,1095,652],[270,653,216,193,272,217,274,863,192,273,909,597,223,348,440,202],[199,203,291,1111,227,309,310,209,1090,263,214,813,635,837,385,838],[947,195,733,886,284,739,696,365,375,237,268,271,241,932,281,243],[738,245,287,288,249,368,182,252,799,928,800,1005,959,774,416,1156],[1143,1203,607,297,676,585,260,629,418,847,469,850,704,852,187,807],[706,705,707,424,964,708,425,965,710,717,854,560,756,758,757,856],[1253,1275,303,859,817,677,723,719,883,861,196,403,828,771,248,829],[795,1086,436,292,873,293,874,146,936,747,927,963,631,381,382,388],[636,387,277,341,393,306,657,669,953,779,300,442,356,201,314,536],[373,232,376,233,634,862,428,569,703,323,441,351,357,358,361,363],[364,411,871,958,328,481,453,329,389,176,689,921,457,640,397,620],[546,431,343,339,922,510,665,220,643,279,444,359,870,872,200,513],[446,464,955,938,1123,939,781,302,641,313,571,350,672,352,447,535],[408,957,494,498,1195,864,1268,504,484,591,865,1243,903,531,402,1193],[841,740,556,688,638,691,280,644,692,1214,1072,1073,1259,468,1063,1225],[1265,500,619,1055,843,956,599,1100,1272,516,588,1043,1077,520,592,467],[1050,522,923,491,784,844,925,1099,1215,466,911,846,1078,534,935,930],[890,553,580,554,1207,613,1067,1121,523,529,487,595,622,623,1213,538],[131,1249,1222,586,559,1150,1065,242,575,577,662,650,985,734,506,460],[353,226,658,189,680,344,244,445,673,695,694,479,541,558,236,164],[664,645,994,830,1260,699,701,712,714,1264,711,611,760,822,336,130],[430,820,982,727,1281,1270,951,152,770,354,574,945,821,742,753,761],[776,881,816,1000,1028,239,666,564,767,794,940,780,810,1257,429,138],[992,1034,806,952,407,1152,1172,456,218,568,282,405,848,851,855,860],[765,340,570,1211,155,889,1219,920,1106,126,404,1038,1212,1142,857,1271],[603,150,573,709,1251,910,594,999,1124,1053,668,789,787,463,891,465],[579,1245,849,451,972,1201,827,562,1049,1221,1036,1228,1192,1174,1170,1138],[1277,1183,991,1187,1131,1019,1016,1231,993,1194,1233,1039,975,1256,1046,1097],[1122,1110,1023,1024,1255,1094,1079,1200,1020,1242,1108,1057,1159,1160,1114,1009],[1198,1128,987,1155,1217,1127,1186,1202,1181,1082,1084,1229,141,1153,1092,1002],[1132,1244,1037,1136,978,1040,168,1125,1096,1107,1204,1250,1252,1058,1266,157],[205,229,145,283,197,842,598,316,204,147,194,275,437,773,234,308],[549,892,289,246,225,973,120,604,748,317,582,749,319,583,605,475],[477,476,169,716,681,683,682,161,796,420,735,395,906,307,434,399],[737,324,325,326,327,764,435,315,412,269,398,400,278,443,697,366],[426,338,240,290,413,414,544,1017,686,983,786,470,937,174,884,655],[984,1059,482,1196,614,893,869,521,1241,1208,589,533,462,247,763,198],[649,814,639,659,410,678,267,100,628,633,718,722,642,537,766,406],[648,674,160,744,778,944,630,632,713,715,238,473,684,685,1001,455],[1035,590,768,670,769,671,693,646,1232,578,831,743,384,224,490,919],[615,1061,924,106,1062,926,627,876,954,901,379,1030,1003,970,1081,1173],[438,933,934,511,894,1112,367,826,144,178,179,915,1236,1042,492,502],[1052,1162,483,432,396,790,916,512,602,1045,519,726,349,1134,1018,1069],[690,1060,1008,729,1197,1177,1189,1064,561,788,1117,158,1258,1234,1135,149],[286,228,1004,736,409,355,1010,162,1169,1068,1230,1029,557,1098,540,1239],[1282]]
def s18_D6x0 : List (List Nat) := decS s18_W 32 [0x2417da602413da6,0x24132a6024097296,0x975a6024138be970,0x6917602469750244,0x976024097fb6024,0x6024eb1097707941,0x2431d3760246937,0x30d7702491d17397,0x3602413b6e602413,0x24491996024b3d1,0x246913607947c136,0x491cc60244912a60,0xda602f4d13da6024,0x24129da6b1d2413,0xc4eb138702469386,0xd38608c41386a708,0x60241330d8702431,0x2418cc6024136cd]
set_option maxHeartbeats 0 in
theorem s18_I6x0 : LevelN true s18_T 6 s18_D6x0 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 270 [0x90c2d0694ce04ce0,0x3d05931d0890a907,0x9190699906c1f19f,0x9579650390a97903,0x1001d1f3d026795f,0xe5ced1d8c1f7c1f0,0xe8ce0d8d1c07ce6c,0xc0ccebceaced1d9c,0x1de8dfceece0dce1,0xc19d09df8dd1d1cd,0xd049dd1d39d029d1,0x9d79d004d1c69d59,0xf909c1f5931d0198,0x1e8d091f90f9099d,0x4d1c0a9dd1d05c20,0x90de1009c9db9d01,0xa149398b291398b4,0x1f3d010a97901019,0xd01a979010691010,0x7a4b01b090309d9,0x21b401b01b0191b,0x69099205c208931d,0x1c39d0a95c02890,0x9920e9d6c0390602,0xe20ad029507f9d50,0x939d0a951ad2071d,0xe493905c20131d05,0xb398b0090090392d,0x79890699908a1398,0x2a0390602a089790,2806432]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x1 : List (List Nat) := decS s18_W 32 [0x4109296021d1d366,0x296024b3d129602b,0x794109296024691,0x92967024eb109297,0x60241395d6702413,0x69136a702469304d,0x9602f4d13096024,0x243fbda6b1d2413,0x14d096ec24136fd6,0x9602c6e130960241,0x2413d6e6010d4130,0x13e6e602413efd60,0xffd602413f6e6024,0xe606b41309602413,0xe1d4130960241307,0x13096024168d0960,0xa6010d4135a6020b,0x6024b936606b4135,0x2413e8d60243c36]
set_option maxHeartbeats 0 in
theorem s18_I6x1 : LevelN true s18_T 6 s18_D6x1 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 334 [0x3803ad8474030190,0xd24d01a031009104,0xef3d010154d44d34,0x31d016de5de4de3d,0x4ad1a0164dd2d089,0x9019f910911a01a0,0xde8897de5ad074df,0xb455a5020529de08,0x305725c8929dade5,0xad0303050303099,0x20205207cde2bde,0xde5dde020bde59de,0x99302020523020e,0x720720303050303,0x5030309930202075,0x2099205030309930,0x20a902020a952069,0x9920a90420692099,0xad02050795206920,0x752072072084d26,0x3030993020207c5,0x7ad5232fde320305,0x35d91505123238ad,0xd9ad535130eeade5,0xcc020d0353253aa,0xd020d0cc020d020d,0x92b9e2d2b9219220,0xdbad56519b92b92b,0x929925a2497954ca,0x594d25a526]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x2 : List (List Nat) := decS s18_W 32 [0x30df8d7024f2d136,0x60219135b6702413,0x8d21913502417e13,0x32a6a70b8d19135a,0x7024132acbd70241,0xbbd367024132a24d,0xd6024a2d13670241,0x7e2413bc7024137c,0x310e60241300e602,0xfd60241337e60241,0x6b4138cd606b413f,0x1347e6024138cd60,0x20e602457e136024,0xd602467e13602413,0x241092960241309,0x4199760b4d410976,0x976a70247c17602,0x7397024109760241,0x247c1296024b91]
set_option maxHeartbeats 0 in
theorem s18_I6x2 : LevelN true s18_T 6 s18_D6x2 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 295 [0xbc1f198919ac1f89,0x2cc1f695c2ee1ee2,0x4894289269dc1f99,0x3ee25a82d5a2925a,0x2098dad4745ee4ee,0x970970981531510,0xd492fa2097097098,0xee0d7eeead16eee0,0x59ee8679ec1f658e,0x398330d7930d3093,0x40d890692030d093,0x9b0309aee40d020,0xd9212425a21d929b,0x6920d92beed91d92,0x9151020897902890,0x84d207c6ad01056,0xd020207c50752072,0x20d039020d0cc020,0xd039020d089020d0,0x9363638fc1f39320,0x9890696060339363,0x6060398906060603,0x190391906999cee0,0x39890690990a90a9,0x1f01908904dee040,0x901f90f90f900d,0x931d07a4b0f90903,0xbd01c0bdfad31d0f,0x9d099ad6b49eee11,0x1010131d00900902,16]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x3 : List (List Nat) := decS s18_W 32 [0x7c13607924493bb7,0x2a860241330e6024,0x9137024199860241,0x2413840e7024b9c,0x99296024109296a7,0x4d60241099a60241,0x2469d93602ac130,0xc13fb6024eb69137,0xb6602ac138bd602a,0x60243099cd602134,0x460d1096077e2413,0x30970272d1309602,0x603a413b360245c1,0x5d1340d702487e13,0x367050e24136024a,0x941330d67a24e2d1,0xc3d36c4d21913507,0x36702414a3670241,0x79413cc602410a]
set_option maxHeartbeats 0 in
theorem s18_I6x3 : LevelN true s18_T 6 s18_D6x3 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 297 [0x6999015691510a4d,0x10fee6c06c079190,0xdb90090309009020,0x2b92b95907a4b0b4,0xfe390fe498a149dc,0x1a03009009aad11,0xfe7a03fe4b02fe1a,0x50530c4d1a01a04,0x52025055fe20205,0xbc069109109e8d2,0x71d0139009061dbc,0xbd3907febc0606fe,0x205229202bc03bd2,0x3232323252320120,0x2506dde502920620,0x5051584bd5ab20d1,0x29790301d1f3050,0x49741d2d1f5a2303,0xa40d9fe8fe203219,0x240d27bd6bd5bdb,0x1f039426929924a9,0xfe7aaba0d39a0d3d,0xe48b52bab2b392ba,0x8bd198b198bcfebf,0x68096860968429bd,0x5153151515809515,0x9abd31f91091d4d,0xd0bb0390398c5353,0x2d5a0bb05a0bb0e4,9]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x4 : List (List Nat) := decS s18_W 32 [0xa36702410a355d7,0x7024eb132a70f941,0x1b0d367024160e36,0x92d702497e136024,0x246909760241a7e3,0x13b3770241739670,0xe13602413b7e6024,0x70272d4913602470,0x7e7c1360244913b3,0xda602449382d602c,0x280e13da602412a,0x272d138602b41386,0x61d13502413b3870,0x9702b413296a7db2,0x1329d6d70241a93e,0x13602413b3297024,0x602490e136024d7e,0x241092a602ac6913,0x109cc602ac13da60,36]
set_option maxHeartbeats 0 in
theorem s18_I6x4 : LevelN true s18_T 6 s18_D6x4 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 276 [0xbdf4d39cbdbbd7ee,0xfe019391dfe4d1fd,0x5f9563cf93c5056e,0x5051569151051510,0x4d0cdfbd0ebdd1d0,0xd1a059d1d2cd1cd1,0xa29639ba5905d0e2,0x90699909a13cd39b,0x69994cd0a9790391,0x306080a979019890,0xb10139679015d30,0x3906015691039ba,0x920525d09905cd6c,0x4ec0b901061de506,0x790ffe308a0b9010,0xa395d1f6cd08a029,0xf2d4e941818a139b,0xdec39309000f14ec,0x14e925251a56967c,0x68cd39100f2964e9,0x903d39ba29639ba1,0x252321202e919cd2,0x9ebd052823232819,0x5b20bcd20acd5b00,0x5b671d02090695b0,0xf2020525d050530,0x202302506cde520,33706594]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x5 : List (List Nat) := decS s18_W 32 [0x1362d7024b913e97,0x241362d6a7024eb,0xa6e97024a2d13397,0x36024119d362413c,0xf2d1330d70241e7e,0xa70229d1330d6024,0x94139a602460d136,0xd9370265d139a607,0x41d968d370275d41,0x1d9370245cd93602,0xa6020b1d9360245c,0x413b339d7024199d,0x7e360245c13b3702,0x787024497860241f,0x70241786a7024eb1,0x24139a602437296a,0x7acd7024178b3970,0x1ba60241ba502413,0x7024eb4917702449,0x2449176a]
set_option maxHeartbeats 0 in
theorem s18_I6x5 : LevelN true s18_T 6 s18_D6x5 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 284 [0x927961691669669,0xa72300f1425a2692,0x9cee679636d1f655,0x9256400f09350931,0x2da2da29928da281,0x5269299202500fda,0x198b700f600f4202,0x3ee600f39128b292,0x9bfe7d1f16391691,0xb90800f101263913,0x109c0b90ccdb9040,0xdcd3909c06da039,0xd1f19536900f199c,0x2da235d279d1f158,0xda2da2da41dca2da,0x1f2323a00f800f24,0xb9030090232523ad,0xd1f7a0bd1f4b0b4d,0x1d4c00fb00f2fa0c,0x3394919395a29274,0x1cb0d03393636339,0x13ddd1f45d99001d,0x49849a923d155da9,0x950d493919496999,0xf49850d3949849a,0x969a14960d4989d0,0x1f108f00f39e00f2,0x41e1f0e1ffd1f0ed,0xdd40dd14fcd1ecd8,0xf0110f010f102dd1,0xdecd101010101210,0xdd5dd144ddb0d03d,41682]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x6 : List (List Nat) := decS s18_W 32 [0x702437ba60243ba5,0x2413ba602449376a,0x1d139602ac109760,0x670241739e970249,0x241760c70241d3d3,0x1305d60275d41760,0x3770241305d77024,0xa7020b13760245c1,0x491296a702449386,0x1360244910a67024,0x24495c13706b449,0xb4913602408e136,0xd1386024693da602,0xda6b1d24138602f4,0xd08c2413708c413,0x1ba86024c913e977,0x6a7024eb12987024,0x70243ba860241298,0x2432986a]
set_option maxHeartbeats 0 in
theorem s18_I6x6 : LevelN true s18_T 6 s18_D6x6 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 276 [0x1f4e1f3e1f2e1f01,0x9dd8dd7dd6dd15e,0x510f410f0310f101,0xd1010101710f610f,0x979039890108ddad,0xbdd101010101010a,0x9fddedddddcdd0,0x6b00ed106bebd009,0x9910f1810fb91591,0x8b10f8981eda10fb,0xc1ede2dd10f0c10f,0x9a14143143142ed1,0x3a193a493a1e10f4,0x3aa989a93a996e1f,0x1120f020ff10feee,0x3d9a14dd741d3c3a,0x1f7e1f9a3c23ddc1,0xddadd29dc292328e,0xf3ed9ad9a23d13d5,0xa943d1a933d1220,0x20cb00ba4d320f02,0xb00b100b104dd0b0,0x3d5ddadd0ba98900,0xf33ddc43d3c43d3,0x925d00b393390b42,0xf9d20303200ad509,0x520f22d07202970,0x620fb90305701ad2,0x20f22d0520f9e1f0,0x522d7922d2a792a7,0x820f102525b95696,0xd04b20fa20f920f0,0xd7ed16ed5ed4edec,0xd20fc20f0108ed2d,0xd9ed1491f20fe20f,141]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x7 : List (List Nat) := decS s18_W 32 [0x2458d3860243fb86,0xb4138602410a6870,0x49d870241349d606,0x870241359d602413,0x5020b13860245c13,0x61d11b35061d1a93,0x9296024b3d10962,0x602412960c702ac1,0x1312d2970241312d,0x2960245c13297024,0x2493d1367020b13,0x199602493d1369d7,0x7024eb13fb702469,0xac1309602413fb6a,0x8e6024a0e3096079,0x7024b911a6024131,0x2191367024b9136,0xcbcd702413dc677a,0x243c136702413d]
set_option maxHeartbeats 0 in
theorem s18_I6x7 : LevelN true s18_T 6 s18_D6x7 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 296 [0x984984932d249849,0x6aaed0d10f28490,0x86a030f06a02ae1f,0x30f6aa981da96a19,0x699907981d230f1,0xba14910a989a9089,0xa13d8a1496ed330f,0xf32de28a42d33d9,0x3d2942d29530f243,0x8a630f7ed9ed33d1,0x6861814730f2181,0xd1009010090830f1,0x197de074d89010be,0xda9e999be1fe94e9,0xf1fe1953de9419f2,0x9dbb30fe9a30f930,0x9153dcedf2dc30fe,0x9dedbae941d60d4e,0xd42d43de916ed5ae,0xf2de1fe9ce1f9a23,0xfe9e30f2d30f3000,0xed9ed43d23d29f30,0x313040feedaade97,0x31d0323297313398,0x4b01b030090fed1b,0x973929093909397a,0xd2720eebc2425a22,0xd009009032d25a32,0x29206200901090e4,0x692099202020520,0xb91b90fd15912052,0x2db965d19ea80dea,0x67b939b975d274de,0xa0a090a092140f72,0x2240f2a2c0a39092,0x1fddad4dc4589]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x8 : List (List Nat) := decS s18_W 32 [0x4eb139a70279d135,0xbd37024139a6a702,0x79413b36079241f,0x1380d702413b2d67,0x24b0e13b37028e24,0xd13b360241339d60,0x1360241338e602e6,0x60241358e602448e,0x241378e60241368e,0x13c0e60241388e60,0xe1360241398e6024,0xd70241315d6024a8,0xe5c1370245c1315,0x70245c1359d7024d,0x13b8e60245c13ccd,0x8b8702413e0e6024,0x60241364d7702413,0x24132a8b7024138b,0x978b70f94138b60,577]
set_option maxHeartbeats 0 in
theorem s18_I6x8 : LevelN true s18_T 6 s18_D6x8 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 289 [0x1298293fd2fd0298,0x2a00f9c2492fa39,0xf340fba019019019,0xd4fd4640f540f440,0x5471985d45f9425f,0x1495495496fd85f9,0x9208906920fa740f,0xee1f050d20a950da,0x941d398feb00f139,0x9540fda6da639093,0x919a979a9091963,0x90a97900908a098a,0x90a9790090690900,0x141849a979490900,0x8a18a14794398939,0x96398949684968a1,0x9894969994984984,0x6a840f2a8492a493,0x70d06a16a3989391,0xa97903970d069990,0x3a0398903a0993a0,0x41d1903a940f03a0,0xf3ab40f49a40f3a,0xf495aba0b1dc1a4,0xae941d496ad40fc4,0xe9c40f15ae9fe1fb,0x96a39e40f496a849,0x89491416a8e40f84,0x9f949f40f1479439,0xf839395d395d493,0x9993983949893905,0x943984939a979396,0x4942479244939498,0xd8df949f9424]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x9 : List (List Nat) := decS s18_W 32 [0x37f6d70241097e97,0xd7024eb173970241,0x247b137702413740,0xc938702413c8e770,0x702449c913702449,0x8e1387024491340d,0x9702413f0e87024d,0x1d13c8d602413dae,0x8d87021d1d38624a,0x70247b1387024137,0x929e970241a90929,0x24139296a702410,0xd130970247b13297,0x70246913e9702493,0xca09e97024b91309,0x570243c130972413,0x2431d13703a21cb3,0xa702413dc5a7e8e0,0x4b913da70243c135,0x33957024362d6602,8651]
set_option maxHeartbeats 0 in
theorem s18_I6x9 : LevelN true s18_T 6 s18_D6x9 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 210 [0xf1016b09d37adf9,0x19499b0f1f490915,0x3093934969b49296,0x460d69a69a87fd39,0x19019019593960d,0x4923149149394989,0x2a06796962b92696,0xf301081d290250f,0x3933ad0101297035,0x1a11a3de83393393,0x3909eed930f138ad,0xf08fd29739309393,0x103109009550f450,0xdfde1b6363139313,0x50fa5d5c6365c309,0x39010750f130306,0xbd4850f121717676,0x9fd12fd510291404,0xdba0baafd0950f10,0x4c50fb50fa50f5b5,0x9a5d65dbad140bfd,0x493f1f2f1f1f1f1b,0x50f03fd5851982b9,29]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x10 : List (List Nat) := decS s18_W 32 [0x412a3960241399a6,0x3970241314d39702,0x41abd33970245c13,0xc70241314d40d702,0x13dc01e70241d93d,0x37024119d3dc7024,0xd4137007d2a3d41,0x243c13e8d7025d21,0x1317d502413f8e60,0x4c7024a2d1d93702,0x4132ae970241b0d3,0x3dcd60272d136602,0x9767024136870241,0xc7024137fa702410,0x241395d6024137d,0x493687024a2d1377,0xe970244912a67024,0x4491309e70247c13,0x68708c24a1d13702,0x2134b86024329]
set_option maxHeartbeats 0 in
theorem s18_I6x10 : LevelN true s18_T 6 s18_D6x10 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 237 [0x5cfd252828924f1f,0x9ccdfd21965d5f1f,0x19940f5a7905a394,0x495325906f1f3932,0x38cefd198cda135d,0x219ab71e50f5e50f,0x9bb039bb7f1f2ab8,0x192f50f4dc2965a3,0xf43993528205280,0x637260f373160f06,0x90360f1909437963,0x96696063c296c5d1,0x560f0796696460ff,0x3806cd847940315d,0x202a92c2022c0894,0x19398919019660f,0xd5d04df91901a91d,0x95ad1710e5d13101,0x7948f96999698f93,0x69a63c4899df9084,0x901c190198149a3c,0x123121b236760f3,0xdc81da90fe81d019,0x3ad0ddd19dca981d,0xe20308a0ffdb9,9044631]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x11 : List (List Nat) := decS s18_W 32 [0x21351d8602414a86,0x2410a8602411a860,0x392d870f94136870,0xd860241b2d860241,0x24a2d13870241b0,0xb41a93502b1d1d35,0x4b2960241092967d,0x6024a2d132970213,0x241319e60241369d,0x91367041d93fc670,0xbfb60243fb660246,0xd6013094b6602134,0x1329e097024109b2,0x702431d1339e7024,0x1cb3397024ebb913,0x702417fd33975924,0x49e40d70241339cc,0x6602413bcd602413,0x241359e60a3d413]
set_option maxHeartbeats 0 in
theorem s18_I6x11 : LevelN true s18_T 6 s18_D6x11 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 304 [0x7860fd4d18a18f1f,0x9702308a18a18a10,0xea80deab919f1f02,0x3920eaf1f10e101,0x6df5d04960f30e1,0x14bf1f3952d3952d,0xe1451414a60f85d,0x950e6798a68a18a4,0x7b41813831318a14,0xd0d2d1a190f91814,0x907016d390303062,0xb60f3e969a101012,0x49992e94e950e6e9,0x3232a95279523232,0x3235230192323232,0x26d270e3260e3232,0x36d23d2d04d3930,0x282825028203932,0x2030346d062d2052,0x60f02290746d016d,0x16d246d20d60fbcc,0x949cf1f10502020,0x91d91d985d80e1d9,0xca5232366fd90ed,0xe60f396913909391,0xfa309639df1fa0e0,0x395a9b0292395a49,0xa20a20a22c249a9,0xa2ab20a20a2ab219,0x82052801920a2820,82]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x12 : List (List Nat) := decS s18_W 32 [0x11e6069e2471d137,0x660241379e602413,0x527d21355010d413,0x241369a7c4d2135,0x132a67021351d9a6,0x136602f4d1366024,0x702410a36a7b1d24,0xa324d702410a3cbd,0xd702412a0c602410,0x4132a67024132a55,0x5d60241389e670f9,0xdf94136602d24135,0x45c36606b4136602,0x4136602ecd136602,0xd670241321e6034d,0xe1d41366024135f,0x20b1366024abd366,0x9e6024137cd92d70,0x241a936024139]
set_option maxHeartbeats 0 in
theorem s18_I6x12 : LevelN true s18_T 6 s18_D6x12 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 303 [0x2c201928c08cb0e0,0x52801920a2020a2,0x20a20a2bb205282,0x43630a250a2020a2,0x170f3293070ff60f,0x39b9038329383829,0x30fc20b90270f390,0x39190fc20229fc02,0x32323523202370f0,0x20a22c20470f232,0x70f140d10a2020a2,0x770f1670f39e0d55,0xe21965d870fef1f2,0xe039039190670fc0,0xa2970f50a52c5ef,0xa50a50a252c5dbd,0x528282052820f4d5,0xa2ba20a2ba20a20a,0x52795238ee770f20,0x4792423232323229,0x9523232491924042,0xff1f032323232329,0x323523460f203039,0x570f282825823232,0x32322952795236ee,0x3635301905193232,0xb3963d3983919535,0x47b3963d39847]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x13 : List (List Nat) := decS s18_W 32 [0x4170c6024178bda7,0xd137702449376702,0x377024b917602493,0x36024171a6024b91,0x244913670241d3d,0x1392d70f94491367,0x137024b913602449,0x8c41368702449a2d,0x4c913602413fa870,0x1387024b91387079,0x702413dc870794c9,0x241a93870243c138,0x1d309602412a6870,0x936db2b24136021d,0x6db79241360f941a,0x241a9e36024b9129,0x69366041309fc670,0xdc702469130c7024,2364169]
set_option maxHeartbeats 0 in
theorem s18_I6x13 : LevelN true s18_T 6 s18_D6x13 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 260 [0x59120e59159d8df9,0x5983d1c73d159101,0x5919a019a1ddd019,0x1010a70f10e2d591,0x59f95931591f9159,0xed191af9591ea80d,0x869996984ad1a081,0x90190194d0e84794,0x39139a1d15915901,0xb190a979a93989,0x1e0e03900b60b60b,0xeb4db90b959b2d0,0x921db990d40201ef,0x101019089591015,0x6d11e019391a391a,0x303013021e19395,0x4deb181030303297,0xb4ebeceb4181eb13,0x1e427240194ebece,0x81eb13feeb042483,0xb7eb4eb1eb7eb8eb,0x74d59120e002f59e,0xf32323252321041e,0x21b225d020912b70,0x1bc70f21b2d2d1b5,0xf219dcea5d26d1b2,0xfe70f0151ec5dd70,466800]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x14 : List (List Nat) := decS s18_W 32 [0xb9136a70241337d6,0x970241362de97024,0x1339bb702191cb33,0xc60272d133960219,0x4133982d7024139c,0x9d60b9e246c13702,0x60241b5d36024138,0x413cadc6024a5d13,0x413c9e602135d352,0xda70241d9bbd3702,0x2410a32a702410a3,0x9e367024132a0c70,0x702413e9e670241d,0x13f9e67024131e36,0x13670245c1367024,0x24168d3670275d4,0x4d41370241314d67,0xc5d26b413700ae23,0x1341e6024199d360,0x2413fcd6024]
set_option maxHeartbeats 0 in
theorem s18_I6x14 : LevelN true s18_T 6 s18_D6x14 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 298 [0x69080f69ba790a90,0xf280f0180fba0ba,0x55a5080f480fba38,0x4696457589580f14,0xf4a01680f0796691,0x59061e2093fd2780,0x979290315d880f03,0x202592fa30930592,0x581e2bb71e25980f,0x9309593959102f52,0x309591e025939093,0x2025a7925a201950,0xa80f2019242066d,0x2f0528a1e2825282,0x80f20302f8908920,0x5a692692020c80fb,0x80fd80f0290105a0,0x90ff80f0299929e,0x4699948979429729,0x402f65404894a989,0xf1290f3609190f8,0x390390390f470f37,0x93393149139290f0,0x7491939039039193,0x390391939339490f,0xa2ba50a25a0aba50,0xf19536590f19ba50,0x9fa70fa535367502,0xcc50549205602f03,0xf690f252822c210,0x979a92892b1e1579,0x9893961928a1b1ea,0x9ee190f8a61963]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x15 : List (List Nat) := decS s18_W 32 [0x1c241370241351e6,0x13602471e136061e,0x76024c91387024c9,0x7024c91787024c91,0x24c91377024178e9,0x4de970241739870,0x8b70241739602413,0x2449378b70244913,0xd3770244917e970,0x6024109739702410,0x2491d17602413f6d,0x1d13602417396a70,0x9702491d13770249,0x24176da72413ca7e,0x378d702413703d70,0x24497b137024491,0x91296024491303d7,0xa7024c913297024c,0x4c912987024c9139,2]
set_option maxHeartbeats 0 in
theorem s18_I6x15 : LevelN true s18_T 6 s18_D6x15 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 194 [0x2a890f12a3989391,0x6ac1e1c1e2a990f4,0x939b9596a58956a5,0xc2d39b9b1dc2d39b,0x939b9c2d39a97939,0xd76d45d495949895,0x9194999493955d86,0x5939b9a90fc2d194,0x9179669679641949,0x9019059135914915,0x901d0ddb0d510f01,0x196b3933936b3933,0x896d15914db96b49,0xf59d1e1a979a9889,0x159f10f49b90fd00,0x1e1b9159159093ed,0x90f1a979a9b9f1ee,0x89100d717676010c,0x439302ea10f5904d,0x19012e49a69a149,0x5933942d01033901,0x2b98ed32e22e4ed0,0x90595d90f2b9350f,0xa20f24921]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x16 : List (List Nat) := decS s18_W 32 [0x9d1387024c932987,0x870241298e97024a,0x491d1387024100d3,0xd8702413f6d8702,0x2413ca8e97024134,0x31ae8702413803d7,0x29601a9d1d350241,0x2b41a936021d1d09,0x94b29607941a9360,0x70241340d2970210,0x32903d70241296da,0x702493d1d9370241,0x1339702493d90e13,0xb702134bda602469,0x413fbe970241339f,0xa09602414a09602,0x970241b0d0960241,0x4b9d936024a2d130,0x62d7024b91d93702,0x2413399a7024b913,0]
set_option maxHeartbeats 0 in
theorem s18_I6x16 : LevelN true s18_T 6 s18_D6x16 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 264 [0x2e3949894959d20f,0x93390dd450e39494,0x9194919591493933,0x767639a0d39702f4,0x9393dc339339152e,0x1030104c9481816,0x4ec41811a1811a01,0xa056d81a7b1a4181,0x8481a8191a192fe1,0xc91a421ac98a6d1a,0xd010e90f1010301a,0x299b39a0d29639a0,0x35add2d760f59019,0x62e6739363c10339,0xa5d2323133930313,0x2393219314d03930,0x229527500e205fe,0x50f59b5325935302,0xe300d67913636596,0xd3131497131d4d72,0x5150526d153131ab,0x51592e15151a82e1,0xd4915b2ea2e15149,0x194979e1d3802fe1,0xb9591e1d09e1d093,0xe2f90f11b59902f2,0x49f9d2e159c2]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x17 : List (List Nat) := decS s18_W 32 [0x413396024132a397,0x396024114d39606b,0xa02191d937020b13,0xc4c77a0219134c77,0x924135bea702413d,0x2ae1360243cd9367,0x4a3702481e136024,0x702413b9d60241d9,0x139ae9702460d136,0xd370241d90a37024,0x13aed9370241d9b0,0xae6702410ada6024,0x6024136cc7024134,0x2447d1360243682d,0x13a1e60241391e60,0xae606b4135ae6024,0x60213ab396024136,0x3754d6a70217ab39,0x3d86024914a56241,9266]
set_option maxHeartbeats 0 in
theorem s18_I6x17 : LevelN true s18_T 6 s18_D6x17 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 295 [0x4a259e2e2cc249b9,0x2cc254a2492594a2,0xf580f53254a2594a,0xeed3ed2957953300,0x10c0df2e15353235,0x711a0fda46da0a0f,0x8195645051903e2a,0x3259192323594242,0xd530900902a0f152,0x3232352190923103,0xd69650d601901932,0xf1232270f150d650,0x960b5d1904a0f3a0,0x70fa02f230d330d2,0xf235313e205026d8,0x5858bb39bb390b02,0xcb5cb5255a0f85cb,0x2492824921959525,0xa0f7a0f6a0f25919,0x1925a24a19525258,0x24a19424a24924a2,0x54a2492594a25919,0x2594a259e2e2cc2,0x35350c02f53254a2,0x1314a70f13153536,0x590de31591314b6d,0xb10b296794359149,0x8a10b18010b23e10,0xa4993d8490b9a0f1,0x52e2a8492]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x18 : List (List Nat) := decS s18_W 32 [0x30dd587021938bb6,0x3587027b13587021,0x956db21913502f91,0x217ae3096021392,0x70213fa560218a35,0x44d6021362d1dd39,0x7a041364c7021339,0x73d1399602131a56,0x9560213d1376a702,0x8702133958702173,0x792135870214a35,0x1e4138702b1e4136,0x133956211b35502b,0xc9d67a0413096702,0x970213d9d5602413,0x1340d56592f94133,0xb9d5602413e9d602,0xda7079f913560213,136037]
set_option maxHeartbeats 0 in
theorem s18_I6x18 : LevelN true s18_T 6 s18_D6x18 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 339 [0xf1d33e0f0d033e0,0x6d3108a101033e06,0xaa0f443e183d6dc,0xa0f71871f5d053e4,0x3015913591363e1b,0xd03030329703061d,0xca0fd9073e30d9a3,0xf3ea0f099da0fbc0,0x12fd9f02fe02fd02,0xf0b0ffa0f30112f0,0x133b0f2b0fd901b0,0x2d1e5d294c293010,0x91d2e83e4cafd30b,0x595594b0f5309355,0xd1315b0f47c93e35,0xe159293b131310a1,0x9013b1a3ee6d310,0xf009066b0f00903,0x4120fc1d098b0f7b,0x10f16c1db6d212f1,0xd59359073d591599,0x9b0f106a9a1d1e05,0xd10e0a1d3001e36a,0x96ab3e6a2a46a491,0x6a3989396ab3e6a1,0x2910108298298194,0x9315929710a1d138,0x1910d0fa19fac3e1,0xfa10dfa10d9910d0,0xdfabb0f950fab0f0,0x4a3189914a314a10,0xa8981e47471294a1,0xa66dc80f04a34a64,0x395aa0d80d294a04,0x5a05aa0dfb99fb5a,0xb5aeb0f0db0fcb0f,0xd0904a094a24a5af,0x343043434a04a002,0xaf6d36d10a02d434,0x2e013efb0f0]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x19 : List (List Nat) := decS s18_W 32 [0x21b0d3560210a356,0x73d199501c213560,0x97602413c2d6702,0x58702376560213d1,0x703a21358708c213,0x7021a93560213658,0x150d5a67a041365a,0x2d39702b91356024,0x7a041d936702413c,0x21931cd5023c1356,0x21365602135b6570,0xf91365607b136560,0xd21356021392d560,0x1e7592f9413670d2,0x213ab6602413c2da,0x2122d3502138b560,0xc91358702c913560,0x213095b5702]
set_option maxHeartbeats 0 in
theorem s18_I6x19 : LevelN true s18_T 6 s18_D6x19 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 345 [0x131882e30e151d13,0xe40e129171291318,0x913690f1714129a2,0xd4014d3e29642912,0xc0f009309047807,0xf2c0f0312f091c0f,0xf493917d49093c0,0x906b009009394c,0xe85c0f51d6b015ce,0x2ed102ec10ff3ee3,0x27dd5d08391d873d,0x1eb2de0eb1d0405d,0x98030ef6d313b2df,0xf7c0fc9104e6c0fc,0x8101011e810108c0,0x40d01954c9484c94,0x4e40d412f0390fa0,0x1599931ac0f9c0f1,0x5dc2e1030fd10159,0x949cc2972903b1d7,0x4129142924e037da,0x181494d31fd40401,0x81fd4794dbc0f618,0x84740301030934e3,0x30a2cc0f0a43091d,0xf3e0a03dc0fd6d0a,0xa40a30a40a3043e,0x10298294840f5d4,0x4e53e12912980298,0x8291317890f14294,0x94743010349ca8ca,0xfc0f21ec0f343030,0x8140474030300d0f,0xf1d0f43a481854e1,0xdc6d11d0911d22d0,0xd01e1a1d01015911,0x35911d2911d290f6,0x20dca0f64e10]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x20 : List (List Nat) := decS s18_W 32 [0x14a09560218a3096,0x44d604135b65a702,0x603a2137ab702136,0x6024913560249375,0x913096602130901d,0x956592f941309701,0x792135b570214a3,0xd0d356024136dbd7,0x7d5021341d56214a,0x2413650d7021995,0x4d7ab70213d17396,0x702491344d602136,0xa1d138708c219138,0x3524138986a75924,0x603a13095621911b,0xaa214a360130965,0x213c1e5621d0d355,0x48d3560260d13560,0x213b356021]
set_option maxHeartbeats 0 in
theorem s18_I6x20 : LevelN true s18_T 6 s18_D6x20 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 378 [0x74e3d0fd973e0d90,0x2f612f512f84e030,0x4e3d91d9074ed971,0x30d9147d4d0f3d99,0xadc3ea4e3d95d0f1,0x53506d0f5309350b,0x1010159150f15353,0x10101010101bdd0,0xda0f010101010801,0x9912f069812f61d,0x17feacd0b12fa12f,0x202082009067d0f0,0xe202048d0f208020,0x314a14a0474764b4,0x1594a319c0f4a14a,0x1c4e9d0f349bd313,0x9ad0f12912901010,0x1471295d0fbd0f12,0x30301fbdd0fcd0f,0x30c12f3093030297,0x3fd0faa03ed0faa0,0x59100e0f535057d5,0x95d1591091591491,0x2e0f1e0f395d349,0xfd4e079206753036,0x3068686165ba5230,0x2df4e3030e4e3030,0x82a4e1b0f03e0f6,0x23e327d040305e08,0xf0973094e25e15e,0xf7ad0f61da3d34e,0x291297373135e35e,0xfb6e0f9b0f145e0f,0x167d137e0ffb4291,0x1318e0f297131310,0x1010108010801010,0x2f29101030303010,0x6bd10102962909d1,0x77d5fd2907045e]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x21 : List (List Nat) := decS s18_W 32 [0xe241360241998ae6,0x491376b41389509a,0xd0219138702f919,0x191387024a4d3867,0x90d60269135602f9,0x2130990d6026913,0x130932d602130956,0x309560213efd5602,0x5a60231d135607b1,0x24133923d7019136,0x50d70241a4d33970,0x2a3d191360241339,0x30d560210d191360,0x2481e13dbd70213,0xb191360234d19136,0x99560214a39c6026,0xa560213650c70213,0x6024199aae602132,0x4d413655979f9413,12]
set_option maxHeartbeats 0 in
theorem s18_I6x21 : LevelN true s18_T 6 s18_D6x21 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 370 [0xaabbaa3aa09aa0aa,0x905aa0aa0aa55ebb,0x77c52c5699958501,0xe0178759e0f0707c,0x96a84912d4040165,0x140ae0f46a875e4,0x35b05b4d0f87d85e,0x369dce0fbe0f030,0x12f290c01300c36d,0xf022f5b95ef12f0e,0xcc70f03cce0122,0x361d03290c0d70f3,0x61d0303029703030,0x2092030297030303,0x20ee0fde0f212020,0xd90297030361d030,0xdce0f3d93d92fe0f,0x31313b5ea5ed91d6,0x4090f0f029703030,0x95955997d5090090,0x5919a7d591f0f530,0x71249fa193092f0f,0x20327c5e283f0f2,0x2e5e7d5e204f0f27,0x13291322f222f297,0x4e9bd12994d2ee83,0x2424642420103293,0x7d28282820f5e201,0x310301010730728b,0x4eaa03029aa03030,0x102edc0e175d030c,0x10dc0f5f0fe0d07,0x6e422fdfd029708,0x7a07a0a0d03fb009,0xe4d4ca04c7dfb7a0,0x4ca4ca434ca4d7d,0x387c309309056f0f,0x7c87c309]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x22 : List (List Nat) := decS s18_W 32 [0xab8602447d1350d7,0x560213d138b60213,0x7921949137021097,0x9449137027c13560,0x70219a1d1387592f,0xf941387079219138,0x929560191a935592,0x9560130939560210,0x2130944d6079130,0x1389624133989bb7,0x5079f919136210d4,0x1c21913601c2193,0x486d137021c3d356,0xae626b4138960792,0x602413cae602413b,0x2413eae602413dae,0xebd7602f94173970,0x37024c913fc70241,0x24132cd67a024c91,1805]
set_option maxHeartbeats 0 in
theorem s18_I6x22 : LevelN true s18_T 6 s18_D6x22 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 323 [0x4984951d49fa49fa,0x88a4b6d49a90f16e,0x487f0f8490949849,0x8f0f47f0f8494c1d,0x3030a5e26e6b54e0,0x10827dd5d05969d0,0x90090109a0f1010,0x10bdaf0f9f0f0707,0xd4e0107c7d042970,0x4bf0f1081010f0e3,0x4cf0f218106d87d0,0x6e136e0df0f18181,0x10156e01030b5e4,0x30303fa0f030301,0x5053036530e6d304,0x5e0575ef0fa0e050,0x9409047566e057e,0x6409409d7d409484,0xc26ff0f990f42ac2,0x640185e65e46ac2a,0xa0fd942ac4642ac4,0xd09813d93d9161de,0x90190001f3d91802,0x9758576e05751901,0x7949289496924984,0x98949699949849a9,0x699949849a979493,0x9849a97949398949,0x92a4939894969994,0x414f959101f82a84,0x92b92b9241494143,0xb95b9586e50d90d9,0xdc0201f22d070b95,9487]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x23 : List (List Nat) := decS s18_W 32 [0xa9d1d36024afd386,0xba935041a9366021,0xbb6db24109296411,0x70410a0966024693,0x1367d660413096e9,0xdc77a792413ca704,0x79243c1370792413,0xb2d70d1e243c1370,0x701c243660792413,0xe1e41360d2d24136,0x3602f0d413f1e702,0x704c91366024fae1,0xa1d1358704c91368,0xd350261d10929602,0x6041a93e96211bd1,0xb24135a6db241309,0xd36604100d369d6d,0xa7024130be604100,0x3655d5a70410a365,65]
set_option maxHeartbeats 0 in
theorem s18_I6x23 : LevelN true s18_T 6 s18_D6x23 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 286 [0x9484c94818106030,0x252820528201924c,0x4deb6de081818518,0xc6ad500c101b3d03,0x20522f21a5050c00,0x930d130de1d05e,0xf0f50401f301f309,0x935500f303e501f0,0xe50945a6e96eefd1,0x4bee3545601f1996,0xd19701f90e8622f3,0xca2ca2ca262ca2bb,0x321e10f056cc0cc5,0x523212328722f232,0x90699902a08a476c,0x249242d2a42d0398,0x5f6d2b9285952b9,0x100910764e08959,0xc92822fc91c98291,0xdc9121c91c94b60f,0x104701071010c900,0xe121010470101010,0x22952752321232b6,0x32b6e12323232323,0x323232323521232,0xd90d90190d9099d9,0xca922f19039]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x24 : List (List Nat) := decS s18_W 32 [0xf9d39702f94b9137,0x601c241339702413,0x24199bb60213651d,0x2e67041360c4c70,0x7021be4137702413,0x4132be60233d4137,0x3860233d44913702,0x7023be41387db241,0xb61d1350233d4138,0x29702f9413929702,0x213394b60233d413,0x3ca6702133951d60,0x12e2413dc77a241,0x550d6079219135b7,0x7079241b0d370213,0xc2413670410a364c,0x38b7024138bfc701,0x6088d413767a0241,0x243898d6088d4138,0x241377d60]
set_option maxHeartbeats 0 in
theorem s18_I6x24 : LevelN true s18_T 6 s18_D6x24 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 260 [0x9535d2c5980f19b9,0x62c02c50890b957b,0x3a0f23219deec6e,0x9aa0aa323235232,0xa801fcbaacbaa3aa,0xfaa0aacb0d6eaa0a,0xa09858b95901fa22,0x89a3dde99a09499,0xc6c0dc0398906999,0xb0100b00b1903ddd,0xffd01010dc0d90fe,0xeda01f098a0969dc,0x9809190988a19495,0xe9091ac6e59b01f0,0xe95ed29e9e6e099a,0x96d29720750f2320,0x950f90f530932321,0x3240ff6e0c01f355,0x48bd098a6e792a39,0xf30290107ed01f09,0x299fd02902906a0,0xf89790f19e01fb2e,0x1f011ff01f819b22,0x2407d242c46f0f11,0x95f9567e0d2f92f9,0x9729f99a1c3df95f,0x1c3df99a1f9c3d12,0xb98a1c3d29729b9,0x99969b9194b96037,0xb9311f211f42ab96,2769183]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x25 : List (List Nat) := decS s18_W 32 [0x3296a70241377d87,0xe7db2b41350261d1,0x94be3602b4132922,0x362415be3096041a,0x410a309670246be1,0x60c5a70247be1360,0xa367047b13660413,0x41d936e97041d90,0x9410a37041342d66,0x708be241350d702f,0xe413609be2413c2d,0x8702485d178702ab,0x3a24178708c2417,0x41304dfc7041a935,0x974b604138b5a602,0x7702f94109770210,0x41372dd77a024109,0x298708c244938702,0x8c241298702485d1,0x8c24329870]
set_option maxHeartbeats 0 in
theorem s18_I6x25 : LevelN true s18_T 6 s18_D6x25 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 193 [0xc22f14e9c30f8194,0x1834d1816e9209e9,0x9d22f14ecf2d4ec4,0x240194511fec7b30,0x1f050242424831e4,0x611f05050290661,0x11f019a979030993,0x9711f50690995057,0x232323523ead219b,0x930d892811f19323,0x309309901ff01f00,0xf848090a11f911f4,0xfbbd5e22f195b11,0x93949fa495491a5a,0xb0d4242992342491,0xb463d8195919591c,0xc39f99c63d863d47,0x6b00905f22f0699,0x6d0cd03030c11f6b,0x9d4b19d49d11f099,0x20f820f1c13a101b,0xc20f599]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x26 : List (List Nat) := decS s18_W 32 [0xd1387024a1d32987,0x36041a93869b24a1,0xc1d2413870c1d241,0x87d1360d2d241860,0xe3602487d1387024,0x41a9332e6041a9bb,0x2932e7041a936a60,0x41a93296a7041a93,0x4109297db2413660,0x604100d342e602f9,0x469309660269134b,0x9394b60ac1309660,0xa607913094b60130,0x413093dd7041309f,0x967a07941309702,0x413094dd6047b13,0x2413097041092a66,0x41360243fabb601c,0x3502497d13603a6b,269149]
set_option maxHeartbeats 0 in
theorem s18_I6x26 : LevelN true s18_T 6 s18_D6x26 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 327 [0x2f081d581d79f20f,0xe156d0157b010503,0x42ae11f37e027e17,0x960ff11faa0fae0f,0x99699969bf0f2a19,0x22d7922d79021f2a,0xe453e14391437e2a,0x56a221f56a121f47,0xc98e6ec91c97947e,0x90ded5c901c91c91,0x1c95c925132fc91c,0x1c90ded5c9a95c90,0xcedc95c925e30fc9,0x14ced5c92ec232f1,0x7eb0105c9289d30f,0x48eb80ffd8474871,0x67e12057e090321f,0xe023232352321232,0x421f5b03035b0295,0x90c02300c2030cd0,0xbd02050501505022,0x303050320250522,0x721f30621f0521f3,0x101077ef4e101030,0x232821f32198b1d9,0x932323238fd7fd53,0x20921f521f300908,0x2c22964a21f02020,0x1952d4c0219057e4,0xe204c04c52d4c34c,0x6ed0de7dcb0d0df5,0x1950501959d0d07,0x999e60fd50f680f5,0x920820332fb21f56,0x21f7c87c2a1e87cc,12]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x27 : List (List Nat) := decS s18_W 32 [0x93d5d7041340d4c6,0x367a02419960241d,0x41341d5b705dd241,0x50d60792193bb602,0x21913c2d6021913,0x11abb6041d9303d6,0x1d660241302e6024,0x24132acbe704134,0x6b41360241fbd367,0x601c24136cd70c5d,0x4109739604100d37,0x13da7027c1352e60,0xa704c9136a67a024,0x4a9d138604c91386,0xd38670d241389870,0x67a024185a704100,0x2469137021309dbe,0x4b602f94691377a0,0x100d3094b6021309,0x21309ebe60]
set_option maxHeartbeats 0 in
theorem s18_I6x27 : LevelN true s18_T 6 s18_D6x27 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 315 [0xfdafb40205a405a0,0xaa8baa7b0f24ed21,0x4abaaabefdaa087e,0xd05b0fabc0d1a0f0,0x21f8494abc0dabc0,0x8f1d8b7df1d8f1de,0xf1de21fd6ef1d0ac,0x6097e60602090604,0xe0702090a7e06060,0x21f434343a7e07a7,0xb593b19432f3b43f,0x1fcb3b093b33b093,0xa01903b590593b03,0xa805a85a69996985,0x5009011f0111f8c5,0x801901949579b7e0,0x131f202030f320f0,0xe0fd0de7d0cb0d0d,0x1d3dff0f46cd0d09,0x16b297299a139339,0x101019a19a19ad3d,0x1d231f6765202120,0x11da9511d330f491,0xd511d28ed55d530f,0x2e08955d430f4911,0x1d3d0402a2960394,0xa1d3d29729139339,0x99286e50d8a18a18,0x4bb9d02052020232,0x19d51e4b076e70f0,0x2b4e5a21f0331f89,0x202021252c502c57,0xf421f23232120205,0x23e90fc11f235d60,0x205202023299]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x28 : List (List Nat) := decS s18_W 32 [0x951d604130940d6,0x77a02431d1370213,0x92d5a6041365a24d,0x997024fbe1360413,0xa024132a77a02413,0xad60210d413cc77,0x2d241d937021330d,0x2a70ce024132a70d,0x60413b36602f9413,0x7043682d504136cc,0x38cd70234d41310e,0x7021ad4136026b41,0x4493770b4d244937,0x660241097fc702f9,0x2410975b7041097,0xd4137702a3d41377,0x37702418fd760210,0xa7d2413602e1d41,0x44913702f9449387,0x234d4491370210d]
set_option maxHeartbeats 0 in
theorem s18_I6x28 : LevelN true s18_T 6 s18_D6x28 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 228 [0x232120502020892,0x2f579a50f0205202,0xd0fa0401f309ba53,0x5910d40d00902040,0x8b08b76a979a931,0xf231229212492895,0x9292cfe1294ee700,0x632f1939296431f1,0x25a25acbd549cc50,0x732f77d25202025a,0xe7c07c020bb207c0,0x7c20dfe2832f8c7,0xcc419d7e7c932f2,0xf232323631f531f5,0xdd0190410f520a32,0xd6b36bf9019731f6,0x7d01f94ad0b10fa9,0x4971c9d7a08d27df,0x32f49721495ab5ab,0x1c32f4919572bb2b,0x6369a149b1e1099a,0x11f4731f7ad39363,0x946999449a9101fd,0x19e7e019037e4798,0x406c46c0190]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x29 : List (List Nat) := decS s18_W 32 [0x449137026b449137,0x2e1d449137021ce,0x91338d604c913da6,0x35a604c91309604c,0x24c9183d3704c91,0xe41387026dd41387,0x8702f9432987022c,0x10d4138702a3d413,0x138702483d368702,0x7026b413870234d4,0x1d1a93602e1d4138,0x30962b2411b36026,0x36041a935a6041a9,0x792411b3604eb1a9,0xd413297041092966,0x602e1d4132970210,0x6913fc7041d900d3,0xb6602469135b7024,0x7021d934b604309f,0x79413095b]
set_option maxHeartbeats 0 in
theorem s18_I6x29 : LevelN true s18_T 6 s18_D6x29 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 256 [0x95cb019019a4d019,0x3393019019e7e01,0xb4d01ad5f9d20992,0x2021d90d620fd32f,0xe32f02020500e201,0xd2010986e021d90d,0x5720f2a492a2b9b1,0x1f6dd4954989492a,0xf32f49195ab5abe1,0x449042f491d3495,0x92339630195cb5cb,0xb14f7e2824e92821,0x5831fdb41db154dd,0x6d10105018153ddb,0x57b010101050501,0xc91c98e6ec910101,0xb85a19db194fedb0,0xd08dedb6db29db8d,0x72bb2bb072011a99,0x39363636931f0195,0x2323267e128ad679,0x450f32325232123,0x6909a9d5b1b06909,0x67ac9d054bd0850f,0x3142f252bd202027,0x19ab20520202]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x30 : List (List Nat) := decS s18_W 32 [0x41091a504130966,0x24109604130992d6,0x70242ad13fa70d2d,0x40d5a602431d135b,0x39602413f9d60413,0x41d9340d60413b3,0x1cd667a0241d99a7,0x1d6041330d660243,0x41369a60260d135,0x24d93602f94139a7,0xd60410aa936701c,0x213b3e5d65924135,0x1304d77a02417870,0xb60413098b67a024,0x792449760410978,0x1374b60792449377,0x938724137896a702,0x60249134b6079244,0x944913702491351d,1951]
set_option maxHeartbeats 0 in
theorem s18_I6x30 : LevelN true s18_T 6 s18_D6x30 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 267 [0x189105020505015,0xd1b31fa31f0721f1,0x202062128d18d0e6,0x44e15151331f2050,0xfd31fcbc31f4cb50,0xa9bfd0c50f309e31,0x40d0902040d0fa0,0xa01904a194afb40d,0xf0f4a780f0594a04,0x2495f31f2fa2fa2e,0x924020645e9cd3cd,0x561985037dfcdcd1,0xb528b51956505858,0xd2038d2034e25858,0xf50892938d023038,0xf249cc37d0b90811,0x2024262041f49431,0x229604008e48a0f0,0xfec00f740f229299,0xd19292640f292379,0x2050895141f7650,0xc01c110f8010f905,0xd1c41cb0d31d1c01,0x242f09a0190cdd01,0x96d029702309a09a,0x101010190198763c,0x390907090101010,0xc7d04297]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x31 : List (List Nat) := decS s18_W 32 [0x913896a7047c1366,0x93602491352e6244,0x1c244913701c244,0x338d702485d13da7,0x4ebc9136024a1d1,0x43298704ebc91387,0xd6079f9413870792,0x24133ad87024133a,0x90929601c2413870,0x6a7db241a936041a,0x4ad2413624132989,0x32afc701c2432960,0xb7021304d4b60241,0xa13094b67a02413f,0x311d504b91309603,0x8d604130911d6041,0x4130903d60413097,0xcb3703a2191cb370,0x24158d37593a241,0x4b9135a67a]
set_option maxHeartbeats 0 in
theorem s18_I6x31 : LevelN true s18_T 6 s18_D6x31 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 256 [0x1010105020150505,0x4039640404101010,0x944919d3e65e406,0xd45d49241f7a2971,0x5d521290d2a01f4e,0x1f056d19cdd49894,0xa928a28a28a204f1,0x18e8a341f18e2792,0x101a4de085e4496c,0x7b418147b4181010,0x1f45ba7660db30f4,0x469994a919b01f32,0x94eb47919419441f,0x7e6431e394646c41,0xf20b6ef92494c6e5,0x4671976052020200,0x1f30303f70f4c5d7,0x2f0101030641f054,0xf642f542f1442f34,0x8e28e0e4e842f742,0xf0541f1010101013,0x503030303841f741,0x12e5242323232320,0x10d0d97e1323262e,0xe48ebb0f008eab0f,0x4b5d194197650d58,0x101010b50f]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x32 : List (List Nat) := decS s18_W 32 [0x9183d3703ce24136,0x97024b91cb37024b,0x2419a67a02460d1d,0x9377a024139a77a0,0x941d9377a0265d1d,0xd7079a3d41367a07,0x7d241367a0241341,0x3602a3d4134ce700,0xd4135ce7025d241,0x5b707910d4136021,0x24132a5b70241399,0xd137592f9191360,0xce024139a702f946,0x34d4136041342d56,0x24d70796b4136079,0x4132a7ce7041364c,0x4136241314d89602,0xb6024913ab6028ce,0xd024c9137024937a,0x2b19135023658670,0]
set_option maxHeartbeats 0 in
theorem s18_I6x32 : LevelN true s18_T 6 s18_D6x32 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 266 [0xca469994040794ca,0x4b0f1941f59a1d14,0xfcf2e4fc038d150d,0xdcd105fc5437dccd,0x1f093eccdd21f107,0x82bc5e19ab19aba4,0x942f89402bab35d2,0x2b3f0fa42f198919,0xfe7e52c722b892b2,0x42f89089b42f0931,0xc722b02b22b4f0fc,0xb202bd5e55ebb052,0x231f076ab2b066e2,0x4d7dac48474087d4,0x4019041f01947476,0x42fd42f050d49549,0x8052ff42f430938e,0x930938493e03093,0x8a4d4ca4ca4ca04,0xb8031fb41f801fcb,0x82b82bcb8cb8b7d2,0x5a11f309ba152f2b,0xd07040d49252ff92,0x5232323201905040,0x101010101010101,0x21d2a21d0101310f,0x3b2d02db93921d2a,0xe68e67d64e3e0e81,0x821e1aed43e88e78,0x80918109148df5d0,145]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x33 : List (List Nat) := decS s18_W 32 [0x13b7d62411b09296,0xd3702f5d69136024,0x21913bb703a241a4,0xce603a24150d603a,0x24b962e137024139,0x2413602b91339570,0x1350241306d607dd,0xd5021913b3602c7d,0x14a30dd570219382,0xcb99602f91365702,0xa72413c2d8960241,0x949136a702191376,0x137020cd49136021,0x191386a7024c985d,0xb3096020cd138602,0x6a72411b35a62411,0xe241309602191329,0x1d8bd60252d13572,0x82e02413fa724138,0x3a241389bb7]
set_option maxHeartbeats 0 in
theorem s18_I6x33 : LevelN true s18_T 6 s18_D6x33 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 300 [0xd39101054ddbb3d0,0x3b70f0a352f30ae0,0x9ace00a360e0ae0d,0xc41f20acd5b05b00,0xb6d41f02090695b0,0x57d19030975efa5,0x41f30f5e32fde41f,0x8e89fd97e598e0f,0xcb020d054914efa,0x4051f79ea20d020d,0x51f2bbbea0159101,0xb8b2bbb251f2b391,0x9452f695a395a8b4,0xfd01f5a8b69552f9,0x94da00985a8b9d0,0x3262075bd2012098,0x1d06868624fd2962,0x6acd0f106a10162f,0x300903807d47474,0x702a10d7a07a052d,0x9351f143a020f050,0x9080451f1013a6e,0x9190d129701b0907,0xf10130f12d90d12b,0xb90709012d209551,0x5291510505b90470,0xf10101040d01050,0x3a2093a651f13aa3,0xeb0d909b06fed906,0x723652f20d90d90,0x50ede5752f72723,0xe7d4ca94c751f025,0x851f076e48e89]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x34 : List (List Nat) := decS s18_W 32 [0x33965702135b55a7,0x9a6026c138dd6021,0x2191341d6021913,0x191314d606b19135,0x4d13502195c13602,0x24d62484d1366027,0x592413cc624e2d13,0x94d135029dd5c136,0x10976021097ab602,0xc602197c1360219,0x6a8d244913602135,0x411b3860b8d44913,0xd2413860214a5862,0x296a70b8d41386a8,0x2191092962411b3,0x23fa550791913096,0x1339570add241360,0xa707924323d602f9,0x24135b6e]
set_option maxHeartbeats 0 in
theorem s18_I6x34 : LevelN true s18_T 6 s18_D6x34 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 382 [0x5d0875ddfd1081d9,0x1f3029951f060290,0xc06702109c0290a5,0x909c09c0f2e209,0xd809a8e009009067,0x84db7d872131f084,0x720702090b51f07,0xd72827271010b51f,0xf551f451f351f741,0x7209952f2852f651,0x7a52f72c51f72092,0xf20255a50390f509,0x970f55a490f50fb0,0x604079050a25290a,0xf1b40f2960481e0,0xf741d72092727d4,0x2f040f630f420f22,0x727232723c52f2b5,0x32e0fd51f06bd52f,0x6e6b0090597ce030,0x58d06b0149d00903,0x229723212020206b,0x8d129710a1d17991,0x90709080173d596,0x701b07090804701b,0x6a02a015db0102a4,0xa1d0f47d19ae52f1,0xd0f0106a15e16a06,0xb90709068eb8e6ab,0x470b907090b90470,0x679f30f1553d1b90,0x100954e1057cd29,0x40090e51f090101,0x78d090090109009,0xcf51f3e5d1b2d309,0x314cc8ef4e3d31f4,0x190d0df41f19d0d0,0x29d0d0851fd0d190,0xe93d8371e1297297,0x5a06e93d0893d8a1,0x6e0161f5a93d061f,51935]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x35 : List (List Nat) := decS s18_W 32 [0x1910a36702191995,0x1a5521913896a602,0x6024d4d1392e7021,0x309ab602c0d135ad,0xda6c4d2449136021,0x602135b587021913,0x2b411b35c4d24138,0x91362411b329d6d7,0x60252d1309602196,0x4ace136021931d13,0xd39602486d15a602,0x362413e3d502131d,0x2191330d6024bdd1,0x9132a60219139960,0x3657021913cc6021,0x570210a36570214a,0x21ebd3560213655d,0x36e9702139957d60,0x241316d524e2d1]
set_option maxHeartbeats 0 in
theorem s18_I6x35 : LevelN true s18_T 6 s18_D6x35 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 371 [0x361f261f0f52f090,0xed6ee8ed8e009309,0xf6760767020209f8,0x590fd13137097c51,0x3b593461f3b1e6d3,0x64309a29a219309e,0x343761f661f561f4,0x10861f0861f09034,0x6c06c016e04b6d0,0x7207206206c53036,0x2a5303603a202060,0x62fdb41854d102a0,0x8cd162f1553d1810,0xb00949d05831f296,0x75b05b019e205b05,0xf95e025b29702090,0x297262d262d2c60,0x929e00902020202,0x10d010d990092970,0x2e1310501010d40d,0xf01315913129710d,0x562f462f1362f262,0xf6e03e07762f662f,0x40f890aa949a9491,0x26241ee2120a80a1,0x90628bd2916862f,0x7e0090670962f090,0xd2009039e0907e8,0x60e0d0206702090e,0x6060602060607090,0x62f102d147d35e31,0x3001f02d8a4e68ea,0x5eaed0113e0a7e0f,0x31477d07d0a08380,0x3293f40f14293141,0x3029aa030303090,0xb62f025792961faa,0xe078d62fc62f4704,0x787a0e48]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x36 : List (List Nat) := decS s18_W 32 [0xa2e136024bce1377,0x13670214a3757024,0x7024913657021949,0xc913bb702413fcda,0x8770d241382c7024,0x2d93586024a2e13,0x1344d86024368bb7,0x191a93602b135502,0xd1d9372411b36602,0x602130939570246a,0x29bd355021913fa,0x219b9136013655a6,0x3dc6241d93cae970,0x13602193c3502191,0x7024cce13602193c,0x213dce50249fd136,0xe139a70286d13560,0x24fce139a7024ec,0x24cdd1367]
set_option maxHeartbeats 0 in
theorem s18_I6x36 : LevelN true s18_T 6 s18_D6x36 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 246 [0x14398941414919a1,0xd8010101013a418a,0x25b92b9297e0d091,0x146aa61f495b9ffe,0x1db61f0b8e30c6d4,0x67530760cbb96cd9,0x2123831010383830,0x195449e28284728,0x39c3858505296585,0x768381373e23270e,0x38383198e59e316,0x30340501f383101,0x61e69e2a1d159159,0x1762761297292821,0x50f601f417172092,0x41dada6e4141461f,0x4699940487941423,0x383830090190195,0x9010290293834c0d,0x62fb949229010102,0x61f194950d4950de,0x8c5d61f8c58c5c]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x37 : List (List Nat) := decS s18_W 32 [0x94136602486d1367,0x3d759241392d659f,0x21358602413b2e5,0x3a2137570249755,0x213a0d5021917396,0x358602449a1d3870,0x86024130cbb70249,0xd02413da72484d13,0x3670d0241338d770,0x219c913870219c91,0x46ad136023295860,0x3dd602413b7d6702,0x957021332d502413,0x241cb3fa702f9130,0x13bb702413fabb70,0x24b913c2e7024b9,0x998d70241339d2e7,0x2191340d6024133,0x413ddd60241995b6,2]
set_option maxHeartbeats 0 in
theorem s18_I6x37 : LevelN true s18_T 6 s18_D6x37 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 314 [0xd4ca4848ca019019,0x4296804043484006,0xf0b1df62f08a0519,0xd1891d08a172f072,0xf889e79ea2d01a2,0xa2d073d1010bd001,0x1e5d59d1e14a2d41,0x1590963e15910159,0xf272f801e915988d,0x84e94572f472f372,0x481e9463e10136e0,0xd941f101018014e9,0xd029602a05951b15,0x41f2a7b3e5c03981,0xd2010201595494b2,0x35999e2297f0eb1,0x7e11e01e61fbdd01,0x39c70e39c39c39c1,0xe39c3a979a9672f,0x1d91d951ebfd8126,0xf692010d9c3e8bd9,0x2f2872f62d210772,0x51f0901010101097,0x2071ff61f08d0f2e,0x72972933b0f09209,0x8eafd309cb044e29,0x54c98ee7d30952d5,0x561e59e2eb9880f1,0x1f80db72fb9a72f1,0x90271f530959b517,0x590371f3095c72f5,0x29026202b80f0232,0x96e7aab7a6a9e02,0xf8b0f7a8b7a3097a,0x9549795c4e07e961,0xbc0f5ee569995a98]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x38 : List (List Nat) := decS s18_W 32 [0x41cb31a7021359a6,0x50d7024131abb702,0x92413c2d70792413,0x8bab602417fc8707,0xd602137ab3970213,0x27b13757024132d,0x97b135702417bfd6,0xda602f9491357024,0x24130de872484d13,0x13687024132dd870,0xb7027b1329570219,0x413fc9a702413fcf,0xe1372484d1309602,0x1362d3957024b91d,0x40d6021d93395702,0xa079219137592413,0x5b9a7024bdd13677,0xa67021911a502413,0xf91913660219132,0x2191392d6]
set_option maxHeartbeats 0 in
theorem s18_I6x38 : LevelN true s18_T 6 s18_D6x38 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 250 [0xfc0b1d090fc471f0,0xfccfd09c0571f29,0x90671f1959019a7d,0x771f19591997d030,0xd307a0f30b41f309,0xf0897d308671f0a7,0xd367dd3dc3d19771,0x91e0f871f851d351,0xc90f484947484934,0xa13a39893913a491,0x89e0d0f3138971f3,0x9c1ed72ff3e18a5e,0x3089e3a13a893a14,0x401d3e014af0f31,0x9190202920620795,0x91d0120910104914,0xe2978c0f04e3a71f,0xf2971929bc2909b5,0x67eb9492bc1a8550,0x9120505029206250,0xe01b1d00959a1d16,0x9e04a04a59cfd1c2,0xe3c5e187e4a504aa,0x50d141f8957931af,0x91c9eb9e59093149,0x4240424824202010,0x2828026280124248,6]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x39 : List (List Nat) := decS s18_W 32 [0x4a3570214ac3d357,0x2e370219955021d9,0x241cb1a60241d9e,0x2417870241cb0a37,0x9570219138b670d0,0xd02449387021373,0x35da607924913577,0x8770d02412987021,0x1a935570d024329,0x4a309572411ba936,0x23d7021309657021,0xa241350d703a2413,0x5a603a2413c2d703,0x602413d5d6013395,0x2132a657243c13ea,0x41341d702135cc60,0x241341d3de72de02,0x37ad702410a3bb70,0x9024138b7024c0d1,0x241097575]
set_option maxHeartbeats 0 in
theorem s18_I6x39 : LevelN true s18_T 6 s18_D6x39 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 246 [0xdd0f1314e0fd9a3d,0x10b8e571f1b71fd9,0xe72f3da4c6d0471f,0xaa03c71faa030309,0x3d190d71f193d9e,0x905919f72f592960,0xa5952d0959359095,0xd100e0f110dea59e,0x8023201d6d0f1057,0xd0f1e14282802672,0xd070990101010801,0x6d98d2047d2907b1,0x2fc901e20fb20f0d,0xe81010c918182f08,0x585154c9481c9017,0x1325e03a3d158151,0xe018030b0fd96e0f,0x80f3093d5d836d82,0x495e71f01917d30a,0xa90101030e4e109b,0x1fda0a0f0da39da4,0xc0e01cad01024ea4,0x902907302921e038,0xf149479402971e02,0x4d1a560f17d104c0,0x61ff71f48c1b0cbf,0xb59d37fdf9147477,63446]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x40 : List (List Nat) := decS s18_W 32 [0x13f2e60241097897,0xad602413f2e77024,0x60247c1357024138,0x913821d79b04c913,0x9579b04c9138704c,0x4109298970241092,0x8975902413929702,0xa2413ca707941309,0xe703a21913897593,0x41edd3602413fa03,0xe3602d041365a702,0x702414de36024113,0x4913895759024376,0x180d8602419c8602,0x1a9360241bc86024,0x979b041a9369ad04,0xa932979ad041a932,0x970246913579b041,0x691390d702469138,0x590243fa6024]
set_option maxHeartbeats 0 in
theorem s18_I6x40 : LevelN true s18_T 6 s18_D6x40 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 229 [0x9929a29a89d7ae9e,0x29a29a29a2792a92,0x81f53a53a499a29a,0xad21b269090153a0,0x11d532e86d16910f,0xd28976d4911d599e,0x6b21d521d8986d90,0xe80dbaf9e138fd1a,0x9b28db2e0181f0a,0x29281f3295bd31ae,0x19519fac31f4cba7,0xfa89fa6999691979,0x9b45301f381f281f,0x9909b49b4694994,0xb408940a9fb069fb,0x4010108d483dd0ef,0x50606072ae07070,0xcf0f5c9543ae0706,0x949e5c95c95c95c9,0x5c9730fecc95c95c,0xc95c9f7e891905c9,0x821f1b5b072e1905,0x5c092e35b05b359d,0x2e07607a89d055c0,0x4c5b3bce282f1b27,0x194c1ae77ecae31f,5032524]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x41 : List (List Nat) := decS s18_W 32 [0x3ca6702431d13897,0x702e2d1365759241,0x419926d6024132a5,0x11a6024139989702,0x75902410a3759024,0x2137ab7024132a89,0xd702449378970aad,0x24130c702413753,0xfd7024491353d759,0xc913c8d7024c913c,0x36870213582c7024,0x7590241a93759024,0x1323e7024132953d,0x219130981d702469,0x9fdd702130989570,0x70241bc096024130,0x24b91375902413fa,0x6733e024b9137590,0x24131a7021913ca,0x4c70241341d89759,47202614]
set_option maxHeartbeats 0 in
theorem s18_I6x41 : LevelN true s18_T 6 s18_D6x41 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 223 [0x82f481f29e0a9790,0xdf916916940a40a3,0x4b7ae0d69e0d69ea,0x8b7a3097a0482f7a,0x61f7a0ed0f1c0f7a,0x7a3c08b7a0c71f3,0xb18dca07607ae01f,0xb9e582f3b19581f3,0x94ca3bca3bea3b59,0x871f309053c4ca47,0x1d49d51f51d451d4,0x3cfdd0193a451d45,0x8d83d6763a091949,0x9092ae4ae019019a,0xf0311f4681f3ae4,0x5ca48d4705ae8a16,0xba6d47b47b406db9,0x5f9709190f947b47,0xce797ae092e6ae57,0xf0ee0f67029607af,0xd9a2e0781f292b0,0x9b981f0d90881fd9,0xe4c59e64c6d90090,0xd669e198ae80d58,0x5198ae80d580d198,0x242a81f4580d051f,0x18d480d480d4b81f,0xc5d019c81f80d9ae,0xb8d5911f360f04]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x42 : List (List Nat) := decS s18_W 32 [0xc0d1375902417397,0x759024c913702449,0x130989702b2411b3,0x6024b91343e703a4,0x13ca397021339f1d,0x759792413ca75924,0xd138970792191389,0x24148d389702460,0xc0d1370410a362c7,0x759024497602453e,0x4173957590244937,0x3757024173989702,0x759024493870aa21,0x24329870aa249135,0x329570219c586590,0x590246930970aa21,0xa413097590243fb6,0x9602133989575903,0x241bc39602419c3,0x4139a7024180d396,22786]
set_option maxHeartbeats 0 in
theorem s18_I6x42 : LevelN true s18_T 6 s18_D6x42 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 236 [0x1b91b9488daae83d,0x1d521d4a60f3ae0b,0xfdb41944d21d42,0x3c47cddb43c43c41,0xcaebae138e0d81f4,0xfea782fb9682f179,0x50f81f5e81f35171,0xeb0f4819cc51dae,0xe74744fdacc8d9ae,0x1901901974c9ef8,0x5291f191f091f019,0xd210f4661f1b948c,0x1d401d401d83d1b,0xae10190edd401d4,0x30fc0f3391f3cdf9,0xe8e0f026e79eec0f,0xe01901983a451de3,0x99f0f79e0b0923,0xf0d4edd0bf60f109,0x72d0f0707042a27e,0xf3491f78e08a08a,0x46e29e96c0f307c,0x2d46400cbcd8e941,0x28e32d432d432d43,0xe3eae129591f177e,0x131731fae3129745,0x4a0a8d8aecc882f3,0x54a0be094a691f19,0x1be50519565baefa,0x404747eae]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x43 : List (List Nat) := decS s18_W 32 [0xa3897590241341d7,0xd70413bad6602410,0x7ab39702415de353,0x60241754d3970241,0x949132c7024136de,0xc7590244934c7021,0x24d938702191382,0x369b0261d1329759,0x41a93ca65902b41,0x3929897041a93ea6,0x65902ac130970241,0x8a30957021309f1d,0x2413602418a36021,0x3603a213895707de,0x13fa0ed7590249bd,0xe96041395aea6024,0x191389ea6241323d,0x3c6d62413896ea72,0x5902460d13702191,0x148d37024131a897,364580]
set_option maxHeartbeats 0 in
theorem s18_I6x43 : LevelN true s18_T 6 s18_D6x43 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 264 [0xa60d1ab7ea8e4704,0x509091f560d5cbd1,0x509549891f791f50,0x69499449f00ff917,0xcd991f1014f94f94,0x1f12be04211f06c4,0x7e09e9f0d4cd47a9,0xca190b91fe946e9f,0x504ca4309401904,0x982f01505c91f151,0xa9cd1aaae1010105,0xf71d073bdbcd41ee,0x5030303603010881,0x3fe0f84e74e03030,0x9bc0d9bc3d9a82f1,0xd9a9d9b82f3d9bcd,0xd0d15d9d91f3d9bc,0x6bd3515d0d503be5,0xca72983e8381f329,0xf7bdca4ca4341904,0x10101010f51f4751,0xd2967900d296296,0x629652e00dc21f20,0x5e06060629061f29,0x9050e91f60606e,0x809709070c82f09,0x19ea60d190190819,0xd8340f09f91f19ea,0x1901904be28dea60,400]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x44 : List (List Nat) := decS s18_W 32 [0x50de9604132a62c7,0x1d6024138b572413,0x60241cad3602137f,0x91362c7024913f1d,0xa702449d4d137044,0x24c913575902413d,0xd1a9360413682c70,0x1375902469360420,0xd024691375902469,0x6d3602418a3097da,0x5902431d13702413,0xe339704e2d1365a7,0x21913e4d6024113,0x241399702ead135,0x97759024132a759,0x3602437657590241,0x90247c137028de41,0x1a9357029de13865,0x92970411ba936024,93332496]
set_option maxHeartbeats 0 in
theorem s18_I6x44 : LevelN true s18_T 6 s18_D6x44 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 286 [0x9600d229600d2960,0x72f92712629614e2,0xe045303036060271,0x9943c0aee9e43cda,0x103c4a943989469,0xb0900b1901010101,0x60f85d065c6765c0,0xd290d290d0922ae8,0x48c04411f90d0990,0xc064dfed5145148d,0x60c00c0c41f981f0,0xb64d79d0c39b4e0c,0xc00c60c19e80e04,0x7d41f580e04bece5,0x5bc82d52323bc350,0xe1d50790d81f50a9,0x1f781f0a1f5a9569,0x1f5a97905e1d5018,0x90603099b3090d6,0x91f4606060096060,0xa1f09696096a91f9,0xdd9d45c0765c0961,0xb47039e701f4b0c4,0x9108d58d79df9e4,0xe43a43a4493a4f7d,0xbe4398943a5be45b,0xc0765c1901bd3a45,0x1a20607053076045,0x1c91c92c91c921a2,0x64de9eca1581585]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x45 : List (List Nat) := decS s18_W 32 [0x1309759024309fb7,0x7024b91357590794,0x913ade7024b91389,0x59241b6d3397024b,0x138957021d93f1d6,0x9960213e4d560792,0x24138bea7590241,0x5cd7602420d17397,0xde60241c6d760241,0x96041a935602413b,0x2415cd296041a938,0xde3670241c6d2960,0x3a241389ea70241c,0x13ca7041339895a7,0x6024b913ea7024b9,0x1340de960213f1d6,0xea7024c913f3d724,0x21389587024c913,0x213ca570213a0d56,0x2420db913703a]
set_option maxHeartbeats 0 in
theorem s18_I6x45 : LevelN true s18_T 6 s18_D6x45 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 255 [0xe018d4046d3bd55c,0x1969169fae178d90,0x1ef31fb979579bae,0x9579169fae179ea4,0xfd30305030360301,0x3037409ed9e74745,0xfc4dfed029030290,0xed8ed82faa0aa2c0,0xaaacaaa7aaa0cae8,0x596be12a1f5f950f,0x901013a1f0897070,0x9010194a1f070900,0xc92e82fc91010398,0x1585015c91c91c91,0x10090710858505c9,0x180f50107009010,0xbe1f0f5a1f01938e,0xf0f6a1ff81f197d3,0x50153501a7d7be02,0xb6fb5353537a1f53,0xb2fb62fb00d2fb2f,0xfa4924909fb2fb2f,0x1040e4747049549,0xe91a71f491fe98e9,0xe61f8e904e3f82f8,0x4a3d80fba0fdf0f,0x8be4371f8a1f1c8e,0x794691092f]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x46 : List (List Nat) := decS s18_W 32 [0x21913670241dde36,0x1a602c0d135602d0,0x2ede41361ed0241,0x1e4d760241739ea7,0x296db0241a937024,0x263e41360241e4d,0x13ea707921913ca7,0x219138967079219,0x91380d6021913bc6,0x6d702413673e7021,0xb4d24137024136a,0xea70241a93ea743d,0x2138955a702413fa,0x213ca57026c13560,0x9ea70241ca996079,0x4e2d10a377924138,0x2de96f94136e9602,0x79b0219137724139,0x3f1d869b02194913,0x9b02191387021]
set_option maxHeartbeats 0 in
theorem s18_I6x46 : LevelN true s18_T 6 s18_D6x46 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 288 [0xf1d0579579069990,0x15ae43643434242,0xf3b13b13b1343434,0x53bbb192f3b599a1,0x595353292f354919,0x47b4010403060e1e,0x10603047b47b47b,0x51588be531512a1f,0xb0f094aa1f0989be,0x1f090d5e09c8d10c,0x4209474742b1015,0x2090392fabe0abe,0x209060abe70be07,0x8c58c56061be0606,0x44b015492f0ba1f5,0x7d051a51a544b44b,0x80f04ce41fca1f55,0xbe02960290297293,0x3f80f29066d3029b,0xda3e0db0f348bbe,0x300906eda1f07a0a,0x66efb7a07a0a0d0,0x58c5ba1f14be251f,0xd330d330dea1f18c,0x30d330d79230d330,0xd7e30d00d30d3c7e,0x10d6210daee210d6,0x94e910d210d210d2,0x601014ae010081fe,0x6799e3060705307,139767]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x47 : List (List Nat) := decS s18_W 32 [0x9132970213f1d296,0x21913895a79b021,0x41ca1a60213fad56,0xde9602412ed1a602,0x4d241354d7241382,0xde136024919c560b,0x297db02b4136024f,0x1094b29702411b09,0x6d37023ed4136024,0x2196c136024b91b,0x921936021971d136,0x6590792191375907,0x21380d560191362c,0x739702420d139a70,0x60240ee1360241ca,0x2b411b360241ee13,0xbfb702420d691370,0xc021913097024134,0x219137021099c56e,0x2ee241365903a]
set_option maxHeartbeats 0 in
theorem s18_I6x47 : LevelN true s18_T 6 s18_D6x47 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 344 [0x740c91f50303060,0x3a463a49e33a1064,0x90280f6ae410fa1f,0x4a34a14a297829e2,0x356e4a34a89914a1,0x31ea15991eea1ea1,0xa1ea9aea3e1a0dea,0xea159592fea1ea1e,0x581f461f1a0dea31,0xd296296a0dea1ea,0x5cd7900d296840f0,0xd7e200d29629600d,0xd460d4e00f09629,0x68d08070160d47a6,0xa919019790699907,0x4d4ec4ec414124d4,0x51b1f0b1f109b3d4,0x8cbe5d972dd953d9,0xcae1572d572d5d95,0x42b1f19b49b4271f,0x342964649be6049b,0xf702307dbe070642,0x8de8e39eac78d692,0xacd7d2bac3b1f2bc,0xd8e2b62bac2bac2b,0x40791f4747484b9e,0x2900940941a1f09,0x2f29eae0290660f3,0xfc49900f5fc54979,0xae159ebe9bf21fb9,0x9902a979206920d,0x2ddb41444d145069,0x1f3f8d511fdb414f,0xc50c10c0cbe0c04b,0x2dbc229722922920,0x3030303290de0f7,0x194ca474759e4073,0x4ca46999479]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x48 : List (List Nat) := decS s18_W 32 [0x33ee560219c0d136,0xd9a702c7d1356021,0x4ee241360241351,0xd132a7025ee4136,0x7024edc0d1360242,0x13898702420d1097,0x7db0241092970219,0x81d2979b2411b329,0x420d109297024109,0xd329702410bd3602,0x283e6c13602410b,0x91353d6024146d36,0xa7024133cd9a7021,0x13cce96024e2d132,0x54d70241097ab724,0x2413f1e60241097,0x41a936024137ad6,0x9e970241389fa7db,0x46c1389d7241cb33,0xa896590219136702,9233]
set_option maxHeartbeats 0 in
theorem s18_I6x48 : LevelN true s18_T 6 s18_D6x48 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 313 [0x3094094094012be4,0x30361d030094094,0xa0dab71f03029703,0x90b61f8da09da09d,0xa29da09da809da10,0x580501952292292d,0x34da449194856999,0x92f3499434399434,0xb1f449590f795498,0x9430943094f71f15,0x9fbe00b1ff8d0940,0xf0d01474706b12ef,0xb29679b3d24d5de4,0x1b1f38b1905db5d,0x5195e95e95162e1a,0xb91fe95e9fa1f519,0x1f290419e95e951a,0x501956420942946b,0x85699950895c01f0,0xf481f507b1fa81f5,0x96ae4ae709010400,0x1f503d503d070970,0xd49c61f58c58c0d7,0xd692d692d8b1fe0,0x692d62ade9d92d60,0xe6b3050ff9c7e92d,0x9890799909ce7a6c,0x9790699909907903,0xb47b4140a9407903,0x7bdcaa979caa9147,0x1f205a156b21f83e,0x9992fea4747ac0a5,0xabaea309ea80dea1,0x1f28dbaea440fbae,0xbaea5909ec9eea9a]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x49 : List (List Nat) := decS s18_W 32 [0x1393e602f0d41367,0x602f0d41321e7024,0x24138b7024136ee,0x9c602491352c743d,0x2410980d6024109,0x339570241bd13397,0x246c13397021b6d,0x36ea702471d13397,0x70792413bc702191,0x3d1377079241380d,0x43d024173979b021,0x4919c6024d4d1377,0x80d6024491bc6024,0x7024137ee6024491,0x4138ee6024d4d138,0x367024d4d1329702,0x21913397024dfd1,0xd13670246c136759,0x2471d1311e702471,0x1367024139926d70,93474349]
set_option maxHeartbeats 0 in
theorem s18_I6x49 : LevelN true s18_T 6 s18_D6x49 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 234 [0x6909904548347363,0x73639b1f04039890,0xf906909904543234,0xb060f47470f9040,0x307303030304014,0x4caee1d056050509,0x2f30919ab1f9b59b,0xbe053be05a1f17a9,0x7be06a1f309199be,0x8dbe2bb1f0195019,0x92f70d030970d209,0xf0c92f3c81f00ceb,0x149cb1f09416ef91,0x9a49199a091ab90f,0x1d07a8d0ce010108,0x7920992069205060,0x9492098a28a20a90,0x50a95069099088a1,0xe9209e9099a05079,0x7469e0830e901929,0xd570d10be88d474,0xdbe0398905309057,0x296497a4b494b02c,4553033]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x50 : List (List Nat) := decS s18_W 32 [0x1392e6241cb36e97,0x6029eef0d4137024,0x493754d702413b2e,0xcd70241378ad7024,0x2413c8d708c24132,0x65870a3e4138608c,0x97db02b241370243,0x2413bc70242bd130,0xa703a241380d703a,0x2413fad604138965,0xaee602f0d4133970,0x219e2d136702413,0x261d136024135da7,0x3702f0d413097db0,0x2471d13703a246c1,0x39702413bc39703a,0x246c34c60241380d,0xcb9d759021934c60,0x2413bc91e7024139,0x49377024138bab70,4444196]
set_option maxHeartbeats 0 in
theorem s18_I6x50 : LevelN true s18_T 6 s18_D6x50 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 224 [0x890690992020952c,0xb12a0b4020a97902,0x5890699900b412a0,0x93a710f019050579,0x42e30970dcb1f3a4,0x2a0530360549681f,0xc4ec424d1090201f,0x640797ae4ec4ec4e,0xf5499b309019029,0x1a979a9313135048,0x4748be53648a1f13,0xc0d0093199b1f6be,0x4c0d089c0d0c0d89,0x29729992999040a2,0x94e9414142b90d4d,0x4cbe53db1f4b1f4e,0xf053db1f3190fbe7,0xa1f01ce090309eb1,0xd449fa0309cc589c,0xc4daa8e470d46470,0x4c0d4c0d4c0d464a,0xa24a89493c0d4c0d,0xf71739f91717044,102497]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x51 : List (List Nat) := decS s18_W 32 [0x2471d3760246c376,0x9491375902193760,0x3860246c38659021,0x759021938602471d,0xb309e97590219138,0x65702413fdd6241c,0x96013652c60213ca,0x24b3e1360241998,0x2410977024c3e136,0x37602f0d437643d0,0x2f0d449137024c0d,0xd4386024d935870,0x38602f0d4138702f,0x24c0d1387024c0d,0x4135ed602b413896,0x6c137079246c3602,0x1370213d7d507924,0x2413bee60792471d,0xe7d02419960]
set_option maxHeartbeats 0 in
theorem s18_I6x51 : LevelN true s18_T 6 s18_D6x51 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 323 [0xd40704ebe04070d0,0x3a88d58d4ace94f0,0xf0d1083a43a43a4,0x701906070d60101,0x12d1d4e12dacf0d8,0xf0d112d112d0f0d1,0x760108101612d87d,0xd46999482d452762,0x43090f82d482d482,0x891f260f366d7b1f,0xd92f7a48d434340,0xf7aba7a3097a4b7a,0x7ad9ef8e0fd0f3c0,0x9020693a1f0ba7a0,0x94a1f0a979028906,0x1979198906909907,0x194343a42a48ce4b,0x3ae92f43a6befbe4,0x94f9414f94b943a4,0xa410910b2a0b2a4f,0x2a41942a6a36a196,0x6a2a6af0d6af0d6a,0x2a6af0d46a196a2a,0x1f2ab92a194f0d6a,0x2a561f5b1f4194a6,0x15ae2be48c4491b9,0xba4ba4309401948a,0x519795a9195ba404,0xd0591ffb1f56999,0xd0951f6b1fda1f7,0xbe91e0470d670d07,0x66965090309bbe9,0x6b81faa1f0616101,0x1943989b0e00c1f,0xc0fba404ba469994,0xa0aa261f7aaa0aa0,0xaaabf92fa]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x52 : List (List Nat) := decS s18_W 32 [0xcee70241380ddcd7,0x24dee136024d4d13,0x449756024eee1360,0x38987024136ed602,0x7024329898702449,0x1353d87241cb38e9,0x9702130981d57024,0x1309657590219130,0x957590219135a704,0x133989ea70213ca3,0x359a7024139c6724,0x9702413899a70241,0x413bc67e7d024139,0x38970241380d6702,0x491cb3e970219491,0x3fee659041a93624,0x2460d1351d70241,0x67ed602d02410a37,0xb702417821d70213,0x91721d702413f3d8,580]
set_option maxHeartbeats 0 in
theorem s18_I6x52 : LevelN true s18_T 6 s18_D6x52 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 237 [0x901e9289e9249589,0xa91903989069190a,0x19890699906c06c0,0xd1801d1cb0d16c0,0xb0d1b0dfad1b0d1b,0x99460d41b0d1b0d1,0xef9e460d43989469,0x901981960d460daa,0x56a17642ddc0fdd1,0x3d0f6a491956a509,0x470f61f6419e0729,0xabd2d91f78d1058d,0xfac4747ac2f7d10,0x91a019fad0d3e8,0x9c02a0f79c709031,0x6b0f04a0f575b5d0,0x391a7a4b497a497,0x10105051a0309a8d,0x47b47b27e4761dc0,0x92e947b47b47ba6d,0xe92e92e92e91212e,0x7957956920269202,0xea1f53093f4ddbd5,0x18e57c5353538b1f,0xb0d49094976d9949,0xb0dfcd01]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x53 : List (List Nat) := decS s18_W 32 [0x821d7024109781d7,0x3a2418ea7024129,0x9397024691381d7,0x94130981d7590413,0x365a7024130fe607,0xd702411aea659041,0x4364c602460d133c,0x9743d0213d136590,0x41fe13696d024173,0x9703a4130981d702,0xa130956021913098,0x95a759041309670a,0x213398ed65904133,0x4b7021ad413a6d70,0x792449370241097,0x2fe604c91321d659,0x41a9321d6041a93,0x134b759079243297,0x702413cafa702469,0x3fe13696d024b913,0x241356d6024]
set_option maxHeartbeats 0 in
theorem s18_I6x53 : LevelN true s18_T 6 s18_D6x53 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 239 [0x22efcd0341f2cd7a,0x57907aee1e75efa,0xa907a296057a2cd,0x14ab31f621fe4d19,0xfa4a1fa4a1ce7be8,0xb3b59b0e3b13b44a,0x90194be3b13b13bb,0xb8d47cb7eb11f401,0xc1d4c1d4b8d4b8d4,0xc1d4c1d4c1d4c1d4,0x98946914141810f4,0xa1f0841f641f143,0xe84ed90071f60106,0xe0f3d93d90994e25,0x46e26ed90a2f98db,0x8e6fd008d4362d13,0x1f542b1f51a2f352,0x6bfbd36b3493511c,0x6cc7d70d5c0ced9d,0xd222e76db92b92b9,0xc92c9290d290d290,0x2c92c92c92c92c92,0x92c92c92c92c92c9,0xc4d5ad0ea6d3b1fc,0xd05b323fbd5b2024,0x309e71feb1f1ce17,0x54057575191aec8e,0xa8901905469499,0x91fbb1f161f0a00a,14]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x54 : List (List Nat) := decS s18_W 32 [0x4cd0a37021389657,0xd602d3e13bc60241,0x263d137602417a6,0x138e970263d49136,0x360263d138624a1d,0x24129a6d6024fe41,0xd1329602413e3e60,0x62d70218a3560263,0x139c395796d02413,0x6d675921913ca602,0x2139cb9d57024135,0xd1370213f3e6570,0xd0265d136d8d0246,0x372979b0241787d8,0x79b024491779b024,0x24493879b0244937,0x879b0244912979b0,0x24329879b024129,0x13fb70aa2135879b,0xec03a413097ec024]
set_option maxHeartbeats 0 in
theorem s18_I6x54 : LevelN true s18_T 6 s18_D6x54 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 248 [0x23232477d347474,0x7407691f07020907,0x9464b9403531f030,0x2cef94f92ce4f946,0xb0b2c1fe3db9e3d4,0x3d4296796291b0b1,0x3d42a6a51b56a1be,0x146a2a6a3c1f3cee,0xe941439894e91414,0xa1906403031631f0,0x4191a41a46949941,0x74641b41a4c1f419,0xe464745c1f1a41a4,0xcd90a3dd91a41a3c,0x3d9099bc03d93d9b,0x13e0f3d929d92a2f,0x4a9e0c1f60315757,0xf093030374c8d70,0xda519019019083cc,0x5da5da5da5da5da5,0x949a947e4986d5da,0xa907dd190a2d1dd1,0xdd121f032e1dd190,0xa2f0900998d6a097,0xa070f67d088e15e3,0x741f5057575772d6,0]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x55 : List (List Nat) := decS s18_W 32 [0xed1350213fad3957,0x39a7024199ea6029,0x414cd32a7d8d0241,0x135025fe13c6d602,0xc7024497ea602aed,0x241097702449372,0x2c70241b6d7397ec,0x24136fe60244938,0xa932c602432982c7,0x9297db2411b36041,0xec02ac136ec02410,0x9aea6ec079413097,0x4d660aa136560241,0x5604138b2c60413e,0xf94137e9702122d3,0x13e970249137fe62,0x2f94138e972f9449,0xb413ea602b413ca6,0x3297041a938fe602,0x9fe2411b]
set_option maxHeartbeats 0 in
theorem s18_I6x55 : LevelN true s18_T 6 s18_D6x55 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 290 [0x76e81f306056e31,0xaa0aabb0aa67a1f3,0xa0aa0aa55ebbaabb,0x26926926950575a,0xc1f2c1f475050507,0x1c1009609760963,0xd4b9dd2ce1010101,0x1c1f159ab1f0ed1c,0x1039890104e3d10,0x450159dd3ce4c1f1,0xd4145455c1fc9512,0x3c4148cdeb4141b3,0xbed0edbedab830f4,0x7d0f72d571d571d5,0x71d571d571d571d5,0xa90fca31f40921f5,0x90afc0fc0fc50fc,0xf98d0a30a090a35e,0x88ee3e0a4a2f35f0,0x91f0291f170f0a30,0x13a4549505050091,0xf81971f391f3a13a,0x93a135a2f13a18f0,0xd636365c0f83a2,0xde9d101010101023,0xad6021f7fee6765c,0x101010a0d0310102,0x51010101010bb010,0x5456a2fc95124501,0x1905db5db296eb4]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6x56 : List (List Nat) := decS s18_W 7 [0x691372f941329e97,0x2191339897ec024,0x60d1ea60219c3956,0x32a702139c657024,2949697]
set_option maxHeartbeats 0 in
theorem s18_I6x56 : LevelN true s18_T 6 s18_D6x56 := levelStep_fast (nl := 1104) (nx := s18_X5) (decH s18_P6 54 [0xcd00d236441f3636,0xf2954b0772d504b1,0x3132972091be1fb1,0x10503597068dac0f,0x2d868d002d7a2f10,0x575778e00]) s18_cfg s18_I5 s18_N5 rfl (by decide +kernel)
def s18_D6 : List (List Nat) := (((((s18_D6x0 ++ (s18_D6x1 ++ s18_D6x2)) ++ ((s18_D6x3 ++ s18_D6x4) ++ (s18_D6x5 ++ s18_D6x6))) ++ ((s18_D6x7 ++ (s18_D6x8 ++ s18_D6x9)) ++ ((s18_D6x10 ++ s18_D6x11) ++ (s18_D6x12 ++ s18_D6x13)))) ++ (((s18_D6x14 ++ (s18_D6x15 ++ s18_D6x16)) ++ ((s18_D6x17 ++ s18_D6x18) ++ (s18_D6x19 ++ s18_D6x20))) ++ ((s18_D6x21 ++ (s18_D6x22 ++ s18_D6x23)) ++ ((s18_D6x24 ++ s18_D6x25) ++ (s18_D6x26 ++ s18_D6x27))))) ++ ((((s18_D6x28 ++ (s18_D6x29 ++ s18_D6x30)) ++ ((s18_D6x31 ++ s18_D6x32) ++ (s18_D6x33 ++ s18_D6x34))) ++ ((s18_D6x35 ++ (s18_D6x36 ++ s18_D6x37)) ++ ((s18_D6x38 ++ s18_D6x39) ++ (s18_D6x40 ++ s18_D6x41)))) ++ (((s18_D6x42 ++ (s18_D6x43 ++ s18_D6x44)) ++ ((s18_D6x45 ++ s18_D6x46) ++ (s18_D6x47 ++ s18_D6x48))) ++ (((s18_D6x49 ++ s18_D6x50) ++ (s18_D6x51 ++ s18_D6x52)) ++ ((s18_D6x53 ++ s18_D6x54) ++ (s18_D6x55 ++ s18_D6x56))))))
theorem s18_I6 : LevelN true s18_T 6 s18_D6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_I6x0 (LevelN_append s18_I6x1 s18_I6x2)) (LevelN_append (LevelN_append s18_I6x3 s18_I6x4) (LevelN_append s18_I6x5 s18_I6x6))) (LevelN_append (LevelN_append s18_I6x7 (LevelN_append s18_I6x8 s18_I6x9)) (LevelN_append (LevelN_append s18_I6x10 s18_I6x11) (LevelN_append s18_I6x12 s18_I6x13)))) (LevelN_append (LevelN_append (LevelN_append s18_I6x14 (LevelN_append s18_I6x15 s18_I6x16)) (LevelN_append (LevelN_append s18_I6x17 s18_I6x18) (LevelN_append s18_I6x19 s18_I6x20))) (LevelN_append (LevelN_append s18_I6x21 (LevelN_append s18_I6x22 s18_I6x23)) (LevelN_append (LevelN_append s18_I6x24 s18_I6x25) (LevelN_append s18_I6x26 s18_I6x27))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s18_I6x28 (LevelN_append s18_I6x29 s18_I6x30)) (LevelN_append (LevelN_append s18_I6x31 s18_I6x32) (LevelN_append s18_I6x33 s18_I6x34))) (LevelN_append (LevelN_append s18_I6x35 (LevelN_append s18_I6x36 s18_I6x37)) (LevelN_append (LevelN_append s18_I6x38 s18_I6x39) (LevelN_append s18_I6x40 s18_I6x41)))) (LevelN_append (LevelN_append (LevelN_append s18_I6x42 (LevelN_append s18_I6x43 s18_I6x44)) (LevelN_append (LevelN_append s18_I6x45 s18_I6x46) (LevelN_append s18_I6x47 s18_I6x48))) (LevelN_append (LevelN_append (LevelN_append s18_I6x49 s18_I6x50) (LevelN_append s18_I6x51 s18_I6x52)) (LevelN_append (LevelN_append s18_I6x53 s18_I6x54) (LevelN_append s18_I6x55 s18_I6x56))))))
def s18_X6 := toC16 s18_D6
set_option maxHeartbeats 0 in
theorem s18_N6 : 1799 = s18_D6.length := by decide +kernel
def s18_P7 : List (List Nat) := [[0,1,8,3,2,7,4,10,13,9,5,15,6,11,20,23],[39,34,21,22,27,14,31,16,25,12,24,28,46,36,42,29],[33,26,18,32,17,57,41,52,37,30,38,40,51,48,72,55],[82,54,62,65,93,66,58,90,80,49,44,180,63,70,50,43],[64,19,69,268,671,101,60,74,106,105,85,47,181,83,100,361],[277,183,199,663,273,1140,862,464,365,604,519,595,1001,1368,120,826],[607,807,778,182,676,1061,1127,270,918,992,86,362,1873,667,1929,363],[1401,1000,669,1160,1930,364,119,1105,1933,386,1951,1374,1168,525,1543,1850],[1934,387,584,68,610,612,614,615,1348,896,92,803,548,1880,324,393],[1111,204,1337,1063,1308,1799,1439,1596,479,1073,572,664,722,645,704,148],[1002,1161,670,597,306,1285,1504,1375,133,877,56,1955,1162,1097,1006,1099],[275,1113,205,285,215,712,549,625,714,226,228,272,283,208,243,1200],[631,280,284,279,337,973,930,1089,210,339,1283,1459,887,189,520,1098],[1612,1460,190,1724,468,1005,185,1172,1069,213,484,1186,1293,1468,895,216],[543,1131,1619,1469,217,1729,485,1026,1128,1141,1035,1139,1294,897,1621,1471],[490,1195,274,731,1299,1226,276,1049,991,739,946,923,344,1780,1678,1564],[1831,1341,1566,861,1076,431,241,316,218,1269,737,570,1154,1201,557,429],[998,999,666,665,1434,668,885,462,1848,1369,1164,1538,370,1875,674,1931],[371,1947,1096,1932,374,1948,825,1165,598,1539,1502,470,679,1254,1167,1008],[474,1437,1373,475,1255,1173,400,1877,694,1935,401,1118,1936,403,1953,1381],[1181,530,1545,1851,410,1258,842,486,1262,1188,844,1550,1528,1240,1267,378],[1744,1211,651,585,601,1706,1657,1436,761,1470,1571,963,491,1820,682,699],[1353,229,230,990,235,588,935,1121,1412,797,1789,1234,1509,1342,536,1598],[965,1445,1419,969,246,951,602,587,605,1426,809,1365,231,1613,794,1479],[1335,1336,1594,705,599,546,521,600,728,1421,729,432,522,561,366,1371],[1540,771,1524,1541,1631,911,1964,1867,1966,772,1852,1967,1972,637,925,756],[632,864,781,1408,759,1386,1297,786,1251,1370,796,1650,493,1577,831,845],[1351,1822,806,1908,1823,1449,1858,499,1551,1334,1438,774,1674,1627,1480,1753],[1714,1473,1302,819,1514,855,858,901,1221,888,892,1662,1663,1702,1701,1533],[890,893,829,782,882,812,233,779,799,967,767,1878,1031,822,867,1883],[1794,1171,1182,624,828,1856,1893,1580,1894,1641,565,232,899,1898,1902,1886],[1807,1814,1680,1815,1866,1681,1563,1819,1818,1725,1683,1565,1685,175,1855,1891],[1857,1686,1309,1268,1648,1508,1774,1974,1520,1760,1746,1664,1703,1672,1493,1531],[1483,1859,1923,1582,1481,1482,1816,1817,1472,1532,1583,1740,1769,177,1676,1741],[1640,1771,163,1306,191,1166,404,531,196,618,941,1260,544,220,286,1192],[187,186,424,1135,1071,1136,1313,1488,859,287,1601,1600,921,1489,288,1710],[489,1072,221,224,289,1711,551,1938,188,1137,1620,290,1265,1138,294,1077],[237,296,238,426,192,1078,1145,1315,866,1605,1492,194,209,1321,873,302],[1152,1050,1427,197,1675,1082,1046,1942,1219,1394,1322,878,1610,1497,465,200],[1191,724,501,1083,1220,1323,1495,880,1611,1500,310,1722,516,1088,250,308],[579,582,947,1327,589,1084,201,211,559,634,1324,1453,307,744,1090,1279],[1737,793,1738,1282,269,467,1163,1827,1739,315,376,1897,1004,1949,1876,1003],[195,1169,271,1284,1464,889,198,1615,527,1177,396,1377,1112,1378,1178,405],[1114,938,703,1726,920,1695,1236,416,1696,706,1956,1728,942,1261,427,1032],[1958,1881,425,1905,1698,1244,1319,1451,1300,1430,1252,1629,952,1824,439,1400],[853,1398,1053,644,742,576,1909,1871,577,1677,388,406,987,922,1301,1326],[972,309,1536,253,254,590,1330,318,1170,319,1256,1286,1307,99,533,1259],[1290,1310,326,1968,1969,1235,1344,1568,1836,962,541,1694,982,1709,1311,336],[1903,1028,1973,1879,1029,1548,338,713,1957,1030,1572,225,1350,1578,498,341],[630,342,1976,849,1585,1534,1222,349,1150,351,1719,571,1943,1735,437,353],[355,354,356,438,850,1587,1535,1158,1366,1331,320,327,295,633,517,317],[321,328,333,297,1148,359,1248,851,440,558,323,635,1249,745,1091,1690],[368,372,1232,1095,673,1811,1784,375,1231,672,956,384,385,770,753,958],[390,392,1009,1010,691,688,1440,1011,692,1441,1012,689,481,616,1014,959],[1288,206,1180,1179,961,411,412,207,1065,1064,1129,964,420,421,981,330],[1024,1022,1292,1414,1193,550,1549,715,1194,1196,1939,1890,1033,1448,1041,1388],[1040,1202,343,340,1207,1870,1153,1927,1885,690,1415,723,500,1209,1208,1959],[1423,1271,1861,1396,350,1555,1862,1705,738,1155,1210,1928,1224,1213,1048,1272],[834,1055,1556,1522,646,578,380,417,989,879,953,389,407,1273,854,381],[352,652,653,505,502,726,1274,654,1229,503,1275,504,591,727,592,1874],[974,975,1630,1435,1590,815,1458,184,466,1962,680,1403,751,212,917,702],[939,622,719,236,556,1581,1645,685,482,1198,472,686,483,487,1036,684],[687,700,709,1199,1052,643,609,936,535,617,291,717,1921,1418,721,720],[966,1356,1355,805,532,716,735,305,430,1424,1303,1432,1498,1747,788,1433],[1499,1456,1557,994,575,251,1944,1978,252,1736,526,1038,1425,1452,580,1588],[1278,1079,1227,583,606,537,1142,1080,810,1679,539,718,789,740,971,515],[312,524,608,540,545,514,603,683,814,1670,1345,1617,798,1510,1901,331],[620,1485,1954,1125,1659,1187,1443,1487,523,708,1025,1346,488,710,422,1904],[1671,1349,764,1295,1387,1517,1491,1743,1203,1642,1643,1205,1352,1622,801,1206],[1518,1389,1623,281,1651,948,629,1354,871,627,495,640,506,926,730,433],[492,496,804,732,927,435,242,534,1688,1884,768,1397,1521,1586,538,553],[929,441,886,1810,1402,1752,1888,1950,837,1560,752,1764,1561,1103,1110,1646],[913,914,1647,1115,1379,1597,817,611,1526,1338,1899,398,1465,1506,1257,1233],[1507,1380,818,613,1466,1467,677,1124,1914,1133,940,675,695,1134,944,471],[476,698,707,1146,1393,783,1149,1044,1420,787,1212,857,1239,869,1051,436],[249,876,1405,1407,758,1413,865,808,811,790,1325,1977,1960,1494,1887,1763],[830,1922,1975,1757,846,754,773,1289,1444,821,1429,816,1542,1692,1544,1372],[1547,1442,777,905,1399,1054,1247,1713,1892,1854,1447,1241,903,902,755,1446],[868,1298,832,800,870,970,836,1589,802,792,1253,950,912,1328,1057,957],[839,760,621,329,619,542,301,562,413,1800,414,1567,976,977,931,978],[1392,1060,824,1333,1786,397,1787,529,840,795,480,891,937,841,1013,1569],[1570,894,1635,1868,1636,1599,1742,1618,919,1017,1143,1086,1068,552,1384,1039],[293,1476,1606,1360,1669,1691,1176,1175,1185,1190,1100,1119,1101,1106,1120,1132],[239,872,1218,567,900,1107,1122,875,1225,1108,1123,234,240,725,906,1102],[1404,1790,1527,1126,1130,1156,883,1523,934,1287,1291,1359,248,303,856,843],[898,102,1317,1358,1364,916,1343,1712,1513,1151,569,766,823,1546,1937,1653],[1798,1406,915,1067,1339,1592,1766,1768,1849,1754,1755,1779,1864,1625,1804,1553],[1720,1767,1552,1805,1554,1673,1699,1700,1842,1516,1860,1796,1882,1759,1668,1748],[1776,1704,1591,1593,1682,1684,1573,1530,1626,1644,1584,1734,1911,1828,1830,1833],[1832,1917,1813,1952,1889,1801,1727,1666,1608,1716,1865,1792,1665,1761,1793,1762],[1765,1595,1770,1772,1628,1654,1773,1812,1802,1758,1839,1838,1806,1775,1803,1841],[1829,1525,1835,1834,1503,1505,1853,1511,1632,1637,1576,1658,1660,1961,1912,1913],[1915,1919,1633,1638,1174,325,202,203,1409,1070,1238,1490,860,626,1602,1512],[762,1263,985,227,494,555,347,244,245,348,1085,769,1329,1863,1778,1228],[1087,1056,311,581,264,750,266,322,1062,394,395,1376,214,415,1037,357],[791,835,881,1843,852,1496,1157,743,983,222,223,1416,827,428,292,1075],[443,358,444,445,1159,451,594,452,369,373,955,383,382,391,399,402],[960,409,408,419,418,1197,1296,1361,1223,1362,1454,1455,260,1058,261,749],[447,449,450,932,453,454,456,455,457,458,459,1280,460,1281,131,681],[554,659,263,1264,765,1318,304,1655,1689,647,648,649,650,586,314,593],[255,657,265,360,379,219,711,335,423,1579,1266,1474,1144,1417,1624,497],[1243,1519,1390,1529,434,968,507,508,345,733,928,511,741,257,596,193],[377,678,473,697,701,299,639,560,573,574,1277,300,566,1246,1926,1940],[1687,1250,1428,904,833,847,1963,1649,1718,1574,1920,820,763,780,623,638],[1043,874,734,995,884,746,996,813,748,461,563,259,1422,1320,446,448],[140,908,1230,1332,469,478,282,696,1020,1900,984,1484,1021,1970,1486,1023],[660,1027,943,1347,1382,1314,1074,1034,924,1357,1104,278,1016,1015,1189,1045],[1450,1047,509,1214,1215,510,1216,1217,655,1092,258,656,1093,262,658,1007],[1340,993,267,661,1059,1501,838,986,988,1316,247,1276,313,1971,1312,910],[547,1383,1237,863,1385,945,1242,512,1395,907,909,1081,1042,949,1147,757],[1410,1411,954,662,1116,642,1603,1575,1604,1607,1477,1795,1837,641,1840,477],[1616,1788,693,1066,1117,1515,1821,1204,1661,1656,1924,1907,1363,1667,1872,1941],[1721,1614,1634,776,775,1916,1925,785,1697,332,1906,1652,1797,1609,1808,736],[1910,256,1809,747,442,1844,518,1304,1781,1845,463,367,628,513,334,1732],[1270,298,636,1745,346,564,1777,1749,1782,933,997,1750,1751,1537,1457,1723],[1305,1475,1559,1367,1783,1639,1791,1715,1733,1462,1461,1965,528,1707,1184,1183],[1869,1431,784,1245,1846,1896,1094,1847,1946,1785,1463,1109,1708,1019,1018,1731],[1730,1717,848,568,1562,1693,980,979,1918,1756,1391,1895,1558,1825,1826,1945],[1478]]
def s18_D7x0 : List (List Nat) := decS s18_W 32 [0x497c137024130977,0xa60244913d5e7024,0x702413098702413d,0x30904d7024130929,0x9fb7024691360241,0x241309e5e7024130,0x309702413098bd70,0x2413096a70241d9,0x2431d13602413096,0x91cb360241330d60,0x132a602413996021,0xfd602413655d7024,0x7602413cc6024135,0x70241375a7024109,0x49135a7024491309,0x38da70247c136024,0xa702413838d70241,0x241092960241385,0x2413295a7]
set_option maxHeartbeats 0 in
theorem s18_I7x0 : LevelN true s18_T 7 s18_D7x0 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 1171 [0xe407adc2c0808020,0xbde034c36d3080ad,0x390cde2a05adc02,0x99046ddca1d060c,0xd0dc66d56dc1db1d,0xaa7c0b73f1010876,0x7c0170d010101010,0xd54d010101010aa,0xac73f19ba90d64d8,0x4d19bad73f199a09,0xe90e9e73f329a0d7,0x1984d30d029f73f3,0xd1903a4d0195994d,0xe4d01959d4dc4db4,0x591959f4d193193,0x8041b0d0208082c,0x91dde96d034c86d3,0x90a90b010ede8a06,0x80ee107a1fde0105,0x2ee301ee4c0d1d30,0x1a1d065c03ee1010,0x19a6d2c010101010,0xee0336d083f1907a,0x19036ee5ee19024,0xd96d8ee7eebde019,0xd390f903909ee8b6,0xe0c6df90aeeec0b6,0xedeeec64d2cceebe,0x6dd6df90fe0feeee,0xba4fe3fe2fe1fe0e,0xf283fec09a183fec,0x9483ff970d0ba383,0x83fe90e9583f2903,0xe6feecf9ec5fe296,0x1a90d09fef98fe7f,0xa0783f407a10dac0,0x883f4c0d1dc9081,0xfe10dafe020983f3,0x6efef6ddfecfe0b,0x100f000fc901affe,0x30105d4009010d0,0x3293403030407a4,0x7da83f1937a1907d,0xf3535200f19031,0x22c70d020190303,0x400f190cb19020fe,0x7a19019a6d500f03,0xd91903c0d600f190,0x700f393293d93293,0x7ad9303800f07d03,0xf9fe383900fd93,0x7d293d93d93fcd9a,0x93d938d9193837d2,0x5d7a22c90d02083d,0xd02934c290398ba0,0x7a394c03987aacb0,0xf087a34c0c0d8d0d,0x392c03980d47db00,0x8d00fc00f084090,0x10f08f00f4e00f09,0x83f29084094110f0,0x94829c83fe90e9b,0x3f2c9db398c98094,0x2f83f57dc9e83fd8,0x193f4979a093f749,0x49310f39210f29ba,0x7492939db39c9397,0xfdbc9510f49410f,0x74974929710fc961,0xd67d072810f71729,0x72910f7097572777,0x94022c90d020872,0xba393f40909a293f,0x93fe90e9493f2908,0x7d87da10fe1d0295,0xfc10fb10f0840949,0x9020ff10fe10fd10,0x320f08220f4120f0,0x54d080940948420f,0x40dba0209908022c,0xd520f9920ba693f,0x93fe90e9793f290e,0xf40da7d620f0298,0x920f820f99b7d072,0xc20f40db20fa20f0,0xf015d990e20fd20f,0x9940d130f030ff20,0x9430f330f230f40d,0x93f993f3e93530f9,0x30f3e7d19d7dc7da,0xa830f31936a730f6,0x9736a30f19930f36,0x93f747ba72b93f7e,0x30f40ba7140ba70c,0x4902f7dd93f0207b,0x29e9c30f4be90497,0x8d0497e30fd30f0,0xf7029040ff30f4b,0xf340f4b0240f4914,0x749640f29540f440,0x908e1d0740f29749,0x840fdcaca1d30d09,0xfb40f990a40f940f,0xf40fe40f0d40fc40,0xffe30d8ee7ee050f,0x1d350f250f150fdc,0xc550f450f0bcc1db,0x48d99038d28d18dd,0x98d88d78d068d58d,0x9c8db8da8ddc99dc,0xb0d0209980d027d9,0x60c9902a102b00f,0x650f99099040091,0x199099d8d0ab50d,0xaa7c0850f101750f,0xe010101010101ac0,0x101d8d0aa7c01fd,0x876d950f01010101,0x8010101010108010,0x50fa50f12c0890d0,0x8d19d50ff90c50fb,0x9ae93f1ba3e50f0e,0x932901baf93f1910,0xf13119119293e90e,0x96da7d0590319f50,0xf0b25d00a3f8a069,0x1930d02a3fa901a3,0x4d190160f590060f,0x47d87d2c03260f07,0x904090a90b5908a1,0x60f460f0360f5905,0xf47d2c059f0d0595,0x410a90b5908a1660,0xab50d0760f590590,0xf3a3f01590f8d590,0xf860f1b0da1d4a3,0x9d19d1a1809d1a96,0xfc60fb60fa60f12,0xfe60f184db6d0d6,0x1270f170f0070ff6,0xd69d1a059d49d39d,0x1b9da9d99d089d79,0x7d1ae9dd9dc9d11a,0x91065c01ac750f03,0xd0f9d1a01a04100,0x1010470fab0370f5]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x1 : List (List Nat) := decS s18_W 32 [0xeb13097079413096,0xea6024b913397024,0xbb7024199524135b,0x2410a3670792413,0x491d937024136e97,0x38702449134c7024,0x60241384c70241d9,0x602b413502413f5e,0x4691309702b41329,0x30960241309da702,0x2413096fd702ac1,0x41362d602419bd36,0xd13602413396702,0x370241d939a70246,0x41d936a7024eb1d9,0x1d936024148d3602,0xd13559241cb36024,0xfd3602413b360272,9239]
set_option maxHeartbeats 0 in
theorem s18_I7x1 : LevelN true s18_T 7 s18_D7x1 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 953 [0x70f4570f09020208,0xf0770f6a05a3f86,0x1840969d48d06a87,0x3ad092ad1ad00ad8,0x86ad5ad0c0d84ad4,0x970f5fe380940941,0x8d34093093430934,0x409309309309b9d9,0x235d35d130931093,0xdb70fa70f8ad7ad1,0x13c70f159bc9ad9a,0x15d70f15136c3593,0xd1badaad05e70f15,0xf09497d6a3f9eee1,0xa3f9a3f88a3f47a3,0xf70f094ca3fba3fa,0xf280f180f8080f4,0xf5b8094094480f38,0xb45b095b2680f580,0xf6b5bcad6b5b6b5,0xf380f6b02dad5b78,0x6b2ead5b2980f880,0xf195b6b5b25b6b2,0x45d15d45d1b80fa8,0xadd80f1c80f1a80d,0xf80fe80f630f0bdf,0xf290f190f19090f,0x94281a21bd490f39,0x1bd1af1d19da3f41,0xd690f590f31c3198,0x990f890f790f1afa,0xfa90f47347ea3f4,0x1cc90f4842b90fb3,0xc402dda4330f1f4d,0xc3bd2bd4da7d90f1,0x41c41c4bd02d4da1,0xf7901e90f05bd1c,0x90f90aa7901d0f9,0x9010a0f033c3f904,0xa02a0f79f901a0f7,0x906bdf90203a0fa,0x90a0f064a0f0f904,0xf8a069033c309040,0xd7bd0a90b11d05a0,0xa069e90f9bd0598b,0x907a0f0b5906a0f8,0xa0f059040908a0fa,0x1d1ba19a12159064,0x23c9121291e931d2,0x9aa0f840949a0f39,0xa0f4ca0f094ba0f3,0x40948fa0fea0f28d,0x5d1b0f0b0f121809,0x4b0f3b0f2b0f31d5,0x3f1a61209d125b0f,0xb0fec0264d4ee0fa,0xb0fc6d8b0f7b0f06,0xf9ac08050fab0f9,0x7aec0cb0fbb0fc9,0xc34c039c9080abd4,0x3f1907a19b7d020e,0xd02b3f1b3f386d0b,0x3eb0fdb0f19afe64,0x6b0f5ee009019030,0x13ba05d7abfedb0f,0x50f07200ffb0f370,0x1013091097ae60f1,0x3570f0903b3f7a30,0x3e937a301c0f0c0f,0x7a195b3f4b3f08d0,0x371903bbd6b3f193,0x21903072c0f34919,0x9084094239269239,0x282ba42690923903,0xf2823c0f42292e9,0x269212809409484c,0x2e9e0d2992ba2691,0xf210101010121229,0xc0f1619916c0f5c0,0xce0d33938c0f9967,0x8920f820f3393392,0xc0f2dbdcbd383193,0x98fbdebd3c0d1935,0xc0f500f121380cd1,0x1cdf92ac0f169129,0x1f970d1cc0fbc0f2,0xec0ff9dc0f1e9129,0x33c019404190390,0xf12d0fc0f190202,0xcd2cd2d0f1d0f00d,0xf130594d0f3d0f3,0x93430930930935d,0x4093093409309343,0x3ca306d0f3093093,0xd0f7d0f3293ca329,0x39d0fca3cbca3208,0xfcca3838ad0fec0f,0xa38ca19293ca3ca3,0x816912181213ca3c,0xd0f28bd0f1e91291,0x94f0d239281dd0fc,0xba429a09233c3840,0xc09482822923c282,0xcd4cd05ed0f28093,0xf2520e0f5fd0f255,0xf43e0fba2e0f1e0,0x5e0f42ba9abae94e,0x97b3f6cdc9e9bae9,0xe0f39c99b3f8b3f3,0x7499e0f8e0f7e0f6,0xbe0fc9ae0f1bc949,0xbe9c9e9ce0f8c929,0xf4979aab3f749c91,0x49de0f74929babb3,0x7dc9fe0f1bc9ee0f,0xf7397297497c929e,0x9a7270f0f4072cb3,0x7272db3f747ba7]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x2 : List (List Nat) := decS s18_W 32 [0x2413860241382d6,0x6024137870241786,0x6024372960241329,0x24491760241304d,0x2449137702449376,0x1376a7024eb13770,0x9138702449386024,0x1370244912960244,0x2449136a7024eb49,0x244913602413760,0x243298602412986,0x4eb1387024132987,0x132970241386a702,0x602413296a7024eb,0x3a41309602413fb,0x158d3603a2413bb7,0x9370241339e97024,38145309]
set_option maxHeartbeats 0 in
theorem s18_I7x2 : LevelN true s18_T 7 s18_D7x2 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 971 [0xba4929a7eb3f2392,0x491f0f2292e926b2,0xf72292f0f6b0497,0x749295f0f4f0f23f,0xa693926f0f2976b,0xa90ba9a0d25d592c,0xa93959390a692392,0x211d59241d69390b,0x2692590ba969a90b,0xa7cd51d0a60d269,0x6bcdacd9cd8cd30d,0x2d51d632d51d22d2,0xd0a3920a62d52d64,0x60c0accd990a2a51,0x8a0a6951d0a3920a,0xa90b0aecd590adcd,0xa72d51d0a60d20a,0x5d23926a2d92d82d,0x21d39839ba65d396,0x392392939e95c31d,0xa2165c665d265dac,0xc2db2d6a1d121219,0xe0d2ba29ad2df0d2,0xa75dd2d0a2292e9,0xd2dc92685d0ac999,0x99c995dd2d6d2d99,0x60d7f0ffb3f299c9,0xf012dd1dd0ddfcd,0xd3dd1010a5d10195,0xd17dd6dd65dd164d,0xf29f0f8f0f0c3f60,0x1df0fcf0fbf0faf0,0xdbddadd9dd8ddd8d,0x90ff0f101ef0f0cd,0x160d0aa7c0001ff,0xd0ddd10101010101,0x101011ed0edfdded,0x1c3f2a16922d1010,0x9c92a5a2a092a609,0xa22d3dd149549c90,0x101f2ed98d2a0a12,0x2a60c2a5a2a5a2a6,0x3f2c3f4a2a5a2a5a,0x201f4a0a394a263c,0x2d4a6301f4a5a4a6,0xfc401f4a5cc2d0b6,0x29501f4ac999c94a,0xd27dc2d62d7ddbdd,0xd14a995ed4a4ed3e,0x7ed6ed0a16916960,0x3df2de2d19ed8ed,0x7c0aedf90102013d,0x23d10102160d0aa,0x10163d53d43d33d,0x6d121219a1210101,0x91693dd183d73d67,0x9791791792601f7,0x791791791091c979,0xf079179079701f01,0x79aa801f791794c3,0x3d5c83d03d7ddbdd,0xc9ced79bed03d0b8,0x5a269279f979c9f9,0x2920ce0d282ba5a2,0x90a39b0d0a5a2392,0x60c65a2390c0abc3,0x201df9261d169121,0x7c1aa1f970d1aa7c,0xf5c3f2f97cf9aa1,0x1f84d0901f1017f,0xd26d01fc01fb01fa,0xd0fd6fed16eed1de,0xf0a128f0f6c3f11f,0x1111f011ff01fe01,0xf0f05fd4fd3fd2fd,0x91065c0211f1a01e,0x1f09a0f59311f106,0xfa90611f0b511f41,0x101010101020711,0xfd9fd8fd7fd06fd1,0xa097c3f8a15a22da,0xf09811fc98a098a0,0x2d49549a11fc9911,0xb11f8a0a18aded12,0x8aa90b8a18a698a2,0x3f8c3f3a8a698a69,0x11f3a0a39bfd0a9c,0x3aa9d11f3a693a2c,0x1fc93a7c03d0c62d,0xa021fc9f11f859e1,0xcfd1fd4fd03d62d3,0x9b91b95a13a59dfd,0xfc91091b9091b910,0x9dded149b91b9121,0xb91b91b92221fb9b,0x1b91bc3fac3fb91,0x421fb91b96b9321f,0xfb90cc2d7c83db96,0x81a621fc9b9fc521,0x921fb9821fc9721f,0x7d1fd4fd83dc2d29,0xb91a00eb9ffdefd3,0xa2ba29a10d282392,0xde2292e931d21d21,0xf6d1a0a21f10d0d,0xfd21fc21f26b21f,0x1f10d610d1a10d97,0xff21f10a00f1a6e2,0x231f131f0031fcc3,0x130e20e0331f10e1,0x9eb2beb431f39eb,0xb531f6beb6beb4eb,0x6b0ebdc3f6beb6be,0xf6b26b0eb40e6b6c,0xeb6b50eeb731f631,0x84094660ff0d2392,0x2ba429a0926831f0,0x948282292e92828,0xf931f41471418094,0x17147c0fa31f10f0,0xe414160e76c16c14,0x1f19010204146c70,0xd31fc31f01f0d0b3,0x190f9f31fe31f1cd,0x33c019f904]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x3 : List (List Nat) := decS s18_W 32 [0x65d1d936024139a6,0x341d607941d93602,0x1350241360c70241,0x6e60241306e606b4,0x60275d4136024131,0x241314d6024168d3,0x41abd360245c1360,0x24138b6020b13502,0x1d1d350241373970,0x9296021d1d329602,0x970241326e602413,0x4eb133970241309e,0x378d62413cae9602,0x3d60247b1360241,0x870241bbd3602413,0x96702134b5024136,0x241362d397024130,0x241d933970]
set_option maxHeartbeats 0 in
theorem s18_I7x3 : LevelN true s18_T 7 s18_D7x3 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 875 [0x12dba02069039020,0xd041f592c0baec3f,0x3fe90e9fc3f290a0,0x141f12d02020290d,0xf0341f241f59a6d0,0xd741f641f541f441,0x90a41f941f841f12,0xc41f03cd2cdb41f5,0x41f12d595d0fd41f,0x2ad0f59051ff41fe,0x151f3093cb0d0f21,0x7251f2da2bacb230,0x4094b41f23cb2092,0x26a2351f82680e08,0x390208094094828,0xd3f2908409402069,0x2020292d3fe90e91,0x9551f451f084090,0xf0851f8751f4651f,0x380940948a51f951,0xe8d19dbdcbdb5d2c,0x93f9c51fb51f3393,0x19f51fe51fd51f31,0x1f261f23161f061f,0xf5d3f4d3f3d3f536,0xf593dcad2461f6d3,0x9050927d3f09561,0xd3f0939095095095,0x50925095099a0958,0x51514661f1509509,0x861f4761f9d3f121,0x15129514ad3f1515,0xb129bd3f1215700f,0x5961fdb6d0f5151d,0xb29052bfdcd3f020,0x9b07d050529a61f9,0x9b0d61f5c61fb61f,0x1f201ff61f5e61f,0xd3fdd3f321fc11f7,0x3fbfd0e3f39fd3fe,0x1f5071f1b800f51e,0xe90e1b8d0f7d0f17,0x29ce0f59a2e3f5a0,0xb053e3f239256a1b,0x92fb259a525271ff,0x301f525371f25252,0x900f421fd11f801f,0xd0f4e3fbae9471f4,0x2c19e9bae9571f49,0x921980d520f81999,0x95e3f19ba1928199,0x919e932919219ba1,0x671fecd001f2293e,0x9650f9936d771f19,0x71f192971f871f31,0x2192992c71fb71fa,0x1fe71f193193d71f,0xe3f1081f991999f7,0x60c10a16b0e181f6,0x3993381f281f192d,0xe99c1db1d92d136c,0x311f392e0ed0e1c0,0x481f4259a53940ee,0x581f11b0f4219a15,0x21781f4915b9681f,0xc1816b96212960f1,0xa8cf0eac881f11ab,0x21e111e01e8cfbd1,0x41414141414efd1a,0x81f01470477e3f45,0x95d44ca81f484049,0x19147ae21ff4d7fe,0xe147ad9db8d4c74c,0x44c41e2bd47a4c31,0x16c0fb81f344c47a,0x2ed3409309343093,0x9340930930930931,0x9ac81f7575730930,0x1e5761e151ed81f7,0x3bda3d71e571a3d3,0x254da4243981e475,0xda5091f4f81fe81f,0x391f291f191f5424,0x5591f43991e4491f,0x454545a1e4cb4cb4,0x691f5c1e42439b1e,0x91f4991f891f791f,0x1e91545b91f4fc5a,0xa1e9149e3f8e3f12,0xe91e9a90f4c91fb,0x43d2131598b3d2c3,0xf859d91f3409401d,0x1290f031cd1e3e91,0x8a59a7d00a1ff91f,0xfd43d2a90ba928a1,0x2e12e02ef1ee1e08,0xe52e42e32e592592,0xde850fcdeae3f562,0x400f572e405d3eee,0x233921d2c351a1f4,0x9383b7d032a1f393,0x3c21f2e6dd6d3831,0xd58d31a1f193da19,0x5d1383882e193879,0x8c63a1f1035d71d3,0xc3993ce3fbe3fbc1,0x13834a1f19918c36,0x6a1f5a1f3231a0d3,0x41f3241f13131932,0x7a1f1931193838c3,0x383892e193]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x4 : List (List Nat) := decS s18_W 32 [0x2414a360219135b6,0x241366021351d50,0x702410a3602411a5,0x4136cbd7024132a6,0x136602413624d702,0x2d60241366a70f94,0x60241b0d36024139,0x2413767024a2d13,0x24130c6024491367,0x1a932970241a9360,0xd136024132967024,0x13602413fa602493,0xc67a0219136024b9,0x970243c13602413d,0x24131a60241d93e,0x413b2d6024eb1367,0x173960241378b702,36]
set_option maxHeartbeats 0 in
theorem s18_I7x4 : LevelN true s18_T 7 s18_D7x4 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 1090 [0x7aa1f29a1f8a1f17,0x2ea2e6571410f709,0xa1215ca1fba1f17b,0x15129514de3f1519,0x59a515ea1f4da1f5,0x1f4600f5a0ff90f2,0xb5d2cc95c2e4257a,0x8da880d15d39c939,0xda11d01d28b1c8b2,0x881dda8b1c8bc0d8,0x3988b8da8b1c8b82,0x390ad8409d2efa1f,0x40b1f094fe3fee3f,0x80f3b1f2b1f81b1f,0x91f180940944b1f9,0xa31d21d18122a1ff,0xa0bd5b1f1e912911,0x8b1f7b1f6b1fb5d1,0xdbb1f1aab1f19b1f,0x345d54d033945db5,0xdcb1f99c51fb51f,0x1feb1f730f0db1f4,0x440d428230c1ffb,0x1c1f31c389909923,0x3c1f302c1f300a1f,0x1f5c1f9909904c1f,0x91f3f0f3f3da36c,0x34cb1fc80f3a1e43,0x3293434da4343da4,0x89a0e90e3f3f2f3f,0x80fe2e34f3f893da,0xf389389320dfb1ff,0x9c1f389198c1f7c1,0x8b93d1985c1f890f,0x952ef2e6ac1f8be9,0xe1989540f8b89198,0x5f0f8b28b13e8903,0x38932938935bd23e,0xe90ee61f961f329,0x1f893da893371f2a,0x38530fbb1f38b357,0x8389198329389389,0x9395f3f33e389389,0xc9fb27f3f6f3f39c,0xbc1f22949749c928,0xbdc1fc949749cc1f,0x9910f7229c9ec1ff,0xd0f29c92fb2fc1f4,0x1f10d1f297fb7c9f,0x3f1e9121292d1f1d,0x1f3d1f129129188f,0x297d1f6d1f5d1f4d,0xfad1f9d1f8d1f291,0x81fba7399f3f7bd1,0xcd1fba7e97931f49,0xaf3f79a7e97b90f4,0xf2bf3fe97ba7e974,0xd51f130d0ed1fdd1,0x60c622a12a990a5d,0x2992fd1f42da11d2,0xd68d58d02fdd31c3,0x663e29953e43e2eb,0x9620f01c1f1190f0,0x917980813f92c03f,0x43d2fddaa79aa07,0x90f983e73e43d11d,0x8f90f9e8d304094f,0xd71d193ef2e31c3,0xf93c5da5d1291e97,0x1211a1831e5dd5d3,0x31f9d1a1d1d3411f,0x1ba32831a230e1f1,0x93e93e932931ba19,0x33e1f2e1f1e1f122,0x24e1ff1d32a3e1a2,0xf1315e1f1a1121f3,0x821f8e1f7e1f36e1,0x1fae1f1211a19e1f,0xce1fbe1f155d1a58,0x19d12ac19d1de1f3,0xe1f612165c61229d,0x1ffe1f2cf3f721fe,0xb91a0e51f184d00f,0x42da01d26b962b91,0x1c2f1d3281a2481f,0xd08fd22f1f321f1f,0xb3e621a2fbd89d79,0xf695692b3e396939,0xf44f1f56953943f1,0x4ef3fdf3f56955f1,0x69b3d5695c3eff3f,0x4f8409482d3e39,0x304f204fe9104f29,0x909394b3d39d3e29,0x7f1f396f1f331f83,0xaf1f9f1f48f1f094,0x31fdf1fcf1fbf1f8,0x8094094ef1f731f6,0xe881fc3d1e3eb0e,0xfa1f169c3d1e3e2b,0xf1ff1f598ad7ad18,0xf302f202f102f002,0x96a1f5a1f502f402,0xf702f602fdbdcbd5,0x4f1ba404f902f802,0x4f59a0da02fba50,0xfe9804f29704f2c6,0x591b81f29a04f904,0xf59c02fa31fb02f1,0x14e04ef3e5151d02,0x9f02f5e02f1224e,0x4f5234e3969d3d51,0x4fd04f8c04f44eb0,0x5d3d3934e5f04fe0,0xf212f5112f39012f,0xf512f412f312fe02,0xe3d3926e3d396612,0x12f712f397493969,0x1f8a1f749e70f298,0x12fa12f6912f499a,0x4974929d12fc12fb,0x214f868114f014f6,0x1f4297497492957d,0x1f479c47314f40c9,0xbf41f195d3c49ccd,0x9c02d4cb43c71e4c,0x3c49c02d4cb3c73c,0x291e918181271d14,0x12f10ad8e12fd2e1,0x2f222f8122f022ff,0xf1381422f880f32,0x3093430934309313,0x4093093093093409,0xf181212913093093,0x5622f522f1515414,0xf9951822f722f651,0xbc154e9930d0a514,0xcd260c622a12a20a,0xb22fa22f2922f19e,0xf0a2bf0f3c22f299,0x614f6254ed40fc40,0xde3e9ad1814f714f,0x2fb0dc1db1d18ca5,0x32ff22f18ce22fd2,0x2f8c54e998c132f0,0x84e74e64e1332f23,0xda4e94e8cebd998c,0x9c4e60eb4e19912e,16089]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x5 : List (List Nat) := decS s18_W 32 [0x4913e97024137e97,0x91387024c9136024,0xe97024133987024c,0x241329e97024138,0x2413396024100d36,0x396a702413093970,0x670241340d602413,0x24136da70241d93,0x1a4d367a07924137,0x1356021913bb6024,0x135602f91356027b,0x5607924135b703a2,0x560213d137602136,0x560214a356021339,0x3560213756079213,0xb370213295602491,0x3a219136079241c,35492694]
set_option maxHeartbeats 0 in
theorem s18_I7x5 : LevelN true s18_T 7 s18_D7x5 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 1114 [0xa12a79c2a7914f2a,0x32f992a9c8d1f2a0,0xa5a2a16942d0c2a4,0xc70c9ce71f495d2,0xeb8d2a5a42d5dd1,0x5a2a9c2a5a0c51e6,0x9d1f79179d4e0c2a,0x532ff97971791792,0x71e4e791695dd179,0x9179779141f50f79,0x25daedacdccdf4e7,0x41f59219c01f211f,0x2f19632f3919f0d0,0x2f319760f5986d73,0x5971da02f2932f83,0x2fb32f19a32f3919,0x1e19e32f59d32fc3,0x9a19ba042ff32f3d,0x92c74d19ba199a19,0x11f19293e919e932,0x2f59242f193142fa,0xccd9cd59021f1934,0xf19442faed7edacd,0x590a5974d190a542,0x9cd742f642f3360f,0xa590ab01ff01f7ed,0x42f842f1c3d20a10,0xa8a18ae91fa42f9,0x2fb42f911fa90ba9,0xdd42f1a14ff11fc4,0x2c3d136c3593bc92,0xe159192da90b10a1,0xb70a0b7b14f0b05,0xb690b2ad1f0b0a1,0x6915a42d0be42f59,0xf42f0b242f4f4d8a,0xb61e8a69fed142d7,0xb698a0b15e8a690,0xb91b971b90b25e69,0x1b9052f1ab96bd1f,0xf6e1f141b971b95a,0xd9dfed17b91b9152,0x47a435eb91b99cb9,0x47a4352f39252f7a,0x52f47a5c3e424539,0x271d1547a45552f4,0x91d18bc12916c181,0x131307ad38136c38,0xd372e131f6dc6d38,0xea31383f3d1831b1,0xfb61f31313ea3293,0xa31ea271f071fc61,0x8c0fd02f383471fe,0x83efd3ed293ea3ea,0x9be93ea3ea83ea19,0xc14f2c9e9a61f8c9,0xc92e14f45ec9d14f,0xf752f652f2949749,0xbdc949749952f852,0x2f74929c9a52f9bb,0x9bd52fc9c52f49b5,0xb7c9f52f29c9e52f,0x38300bd3d81f2979,0xa1938382cd1cd319,0x193832193c2e193d,0xa19e6dd6d15d3393,0x24f3d1ef14f193d,0x54d0b80fa80f124f,0xf1fed1f3193593,0x10f3b1ad30062f19,0x5b55e393b39d10fc,0x3b1c3b80e04e5bdb,0xf5b3b5b3b412f5b2,0xb224f5b3b5b3b162,0x5262f22923925b3,0x8259a525462f362f,0x2f515252525324f2,0x62f095662ff5d256,0x5d65e2461f862f57,0x5d5ead2575e40e0f,0x2fa62f962f54cb5f,0x62f95e85e4c62fb6,0x4975e62f4cb4245d,0x40ff62f49b5ea5e6,0x92072f49d5e4c5e2,0x954913ef5ee5e464,0x6e106e4144954954,0x241eb26e91d10e41,0x36eaf1f9f1f3c0f4,0x3b6a4eb449446eeb,0xdb6a4096a2b12f6a,0xdb6adb6a610fdb6a,0xff10fdb2ad6a424f,0x2eaad6a39db39020,0x6adb7db53db656ea,0x2f89da899a524f89,0xf372f489da272f17,0x690fd4d062f89e62,0xf4c1fc5d061f5b1f,0x72f8949a30f24e20,0x22e02e83e53e2494,0x86e0cd76e466e82e,0xea6e892424296e89,0xa5a2692b6e413ef5,0x127572f922f2092b,0x22f10a1840f0a5a2,0xf672f65a210a10af,0x5e1724f624fea401,0x972f872f772f1ea9,0x2fc70f2141ea4ea,0x4df3d24a1fc5d15,0xe49a72fea491d0d,0x4df3df0e05e184ee,0xd492e1ead6ec6e40,0xd54d5ef6eeae6e0c,0xf107eb72f5106d06,0xff72fe72fd72fc72,0xa1207e5772f14082,0x1a24f924f21824f9,0x2fc24fb24f595e14,0x17e240945172f418,0xf080f220f4ad427e,0x456e5b37e1b1f122,0x9e5e447e5b281d42,0x4a282fd24f245b44,0x62f382f4a5a2007e,0x4924ac71f2441d29,0xe06e38d00ddddd2,0x964a653e264a84ee,0xa1791482f0c72f17,0xa62f582f799a0799,0x10223d00dd2ddd0,0xe17e23d41d017901,0x4041c50f057e7983,0x9a5e49179490c5d1,0x1b9682fe24f267e7,0x1d2c62f782fb9120,0x9882f3e1f2da0f46,0x9d06fd2982f4925b,0x6b9621b90f0e1015,0x80ffb0b82fa82f6a,0x6a0926a2b1f222f1,0x26ac82ffb6afb6a4,0x4d6a7fb56a2fb2fb,0x1f1209410916afb1,0x987e40e77e67d8f,0xf24f20182fca1517,0xac0f2ca4cacbd82f,0x6ca092e408bda41f,0x4ca6242492ca81d2]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x6 : List (List Nat) := decS s18_W 32 [0x21309562413896a6,0x1913603a241cb370,0x336e60213ab502f9,0xbd60241323d60241,0x607921913602413d,0x92f941360241350d,0x41339702413c2d65,0xe360241ebd3602f9,0x70241fbd36024146,0x91cb3702449183d3,0x13296db241350244,0x1367a0241367db24,0x60233d41360256e4,0x88d41350261d1329,0x1398d602f9413670,0x1377024137fc7024,0x870241375b703a24,0x8c24138702485d13,0]
set_option maxHeartbeats 0 in
theorem s18_I7x6 : LevelN true s18_T 7 s18_D7x6 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 870 [0xb2952952f61f5295,0x500edfdced5ed291,0xfd9531b397e531b3,0xd334f234f134f034,0x82ff72f85e0baab,0xf82f4d97ae82f0d9,0x4dfee02040d9d62f,0xd949091d04df3d2d,0xe459d38d049092f,0xd40a7ed9004df3d1,0x5eb7ed9066e82e4a,0x2b192f392b392b4c,0x92b16d2b3fb0292f,0xfb2bfb2bfb2b42b0,0xffb036e67d2b434f,0x4d2b7fb52b4cdbf1,0xf717d7ec7e62bfb1,0x392f757190919140,0x7e09193f0f72492f,0x570975f7e703e19e,0xf4adedcdff0f259a,0x9a1515fd1f425381,0x2512515534f14151,0x82ba4929a72e9239,0x592f229734f634f2,0x229792f692f04970,0x1f2974974929892f,0x4f481e0a691695c8,0xa52169125934f83,0x8e25992f42569514,0x70f120f3ad0918e0,0x8e04e28e0b1f091f,0xe209da092094a2e3,0xe7e0968eead58e48,0x6903902029095097,0xa34f33e049749020,0x2029c34fb34f808,0x2f292f192f049702,0x49810f7029b92fa9,0xf29d92fb82f0c92f,0x6e92f29749749ed0,0x98e640f29588e78e,0xa629229f7e5a8efa,0x29529523ec8eb8ef,0x520690390205fa5,0x4fe34f808d34fd8e,0x92f431f0520205f3,0x50a2f680f0562f5f,0x91936c02f3831a2f,0xec4e735373393533,0x40f3f30f39339321,0x82f0f2a2fd5e1980,0x183a2f138319a8e3,0x2f12918044f12129,0x926923922912984a,0x2569525390390523,0x1215121525144f28,0x80f251518244f169,0x61d106902055a2f5,0x1010aa7c0e81ff90,0x9016a2f010101010,0xaa0bc1ff907a2f7,0x2e4eaa3fb07970aa,0x370f391ee5611f39,0x151f1f9a2f28a2f5,0x3b0fba2f15aa2f12,0x1212926dca2fce1f,0xf39a4d65c612b60f,0x2f893c24d893ba20,0x4f344f44e89329da,0x924e309ef8ee8e44,0x612f89219e3b24d8,0x91898893bea2f893,0x1509544f12151510,0x11f601f101f50915,0x50939644f09221fb,0x5095099a09509509,0xe1f10b0f091ba121,0x2f7aa2f0b2ffa2fa,0x2b2f612860f1211b,0x854b2f393b2f521f,0x30fab1f3585744f5,0x7353735353719384,0xf5e1938440f5b2f3,0xc8e84f0f32d7dc7d,0x5844f23928383193,0x6b2f25944f24259a,0xf152425257b2f405,0xb2f9916b3e169a44,0x72d60c8b2f252f13,0x49549771f475d2a1,0xd2a12a12a46d72d1,0x2fb44f9949b2f182,0x19982d12b16d2bd4,0xc1699d3e1606ebc,0x6210f99161ab2f61,0x6166d6163db65161,0xf4060f698a12a7cd,0x901f17cd49549542,0x598a698a698a698a,0x698a69a90b8ac44f,0x4094f96ed998cd8a,0x2fa0d25d160f590a,0xcdeb2fdb2fcb2fbb,0x590aa01fe01f6ed8,0x2d91f590c2ffb2f1,0x591598a811fb3d59,0x590b59a9e11f]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x7 : List (List Nat) := decS s18_W 32 [0x241387024a1d1387,0xa93296041a93503a,0x41367a2413ca6041,0xfc704100d350d2d2,0x213094b60241d93,0x2413097041309396,0x5a702f94130977a0,0x7041365a67a02413,0x21cb3560241d935b,0xd241377041d93660,0x913702f9413770b4,0x702f94138702f944,0x413096602f941329,0x41d9370413395a60,0x367a024134c77a02,0x210d413602a3d41,0x4d4136021d9351d6,0x89bb6026b4136023,9235]
set_option maxHeartbeats 0 in
theorem s18_I7x7 : LevelN true s18_T 7 s18_D7x7 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 956 [0x2f3497490baa9ed6,0x1c2fa90aa9560feb,0xa90a0ba9111f9ed6,0xf2c2fa90be3da90a,0x4f59a98a14c2f3c2,0x182d5c2ff42fa9d4,0xb16d2b181fe44f59,0x1216e29e159182d2,0x9dd1d10b1a959b3d,0x27c2f6c2f511f12f,0xf054f1f44ff1da3e,0x2454f354f254f154,0x2f2882f9c2f8c2f1,0xd152f1cc2fbc2fac,0x2f681ffa2f121855,0x9dfc2fec2fca2fdc,0x21654f554f612122,0x55e05d70f1291291,0x1d2f0d2f212f109e,0xb2f3b2d2ff62f129,0x3b1e9129754f1215,0xd2f398b2f7a47a29,0x7a57a954f4854f53,0x1f2b54fa54f4cb45,0x5d33c452f484244f,0x4d4cb4cb4141f397,0x94cb34d4cb495493,0xf19d919d919d97a1,0x19d97a19abdd9c54,0xb0f06ee194d9d54f,0x72e39e19dfeeb0f8,0x70f350f0493d949,0xf43d9039e19f21f4,0x1813d904d2f19670,0xdc1d13039e1088ad,0xbee85d3b1344d004,0xfd91d91d9b21fa4d,0xd913b156d5d2fe54,0x12fd90e8e1add91,0x9368fe383d93bd93,0x5373535373519371,0x1d2f3393e9dc8d73,0x6d2fc5e193808d30,0xf3b13b31998e3830,0x7b3b7b17b831fc00,0x7b17b13bf8d17d2f,0x7b3b112f7b0f8e3b,0x1bd08b82c0df54f8,0x930f409480f51f39,0x40909d2f8c1f8d2f,0x76e459e0949ef8e0,0x3c309409479e69e0,0xa12f63237064f373,0x6303741f39340932,0xf492662f49363537,0x9e6e36e02c92fad2,0xad19492fc1f49424,0x4d1903cd2319820f,0x2d19328b23024d33,0xd992992420925920,0xaaf0fcd2fbd2f2e0,0x91e1d990ab40f990,0xc996991992a2bc9,0x64f6a965676a9699,0x56f71fc9686a9621,0x4ec8d60a169dda96,0xdd69960cd4e62a1c,0x30faa01aa1aae2d9,0x2faaa5ec7ee2da9d,0x89e1f0faa0ed2fdd,0xaa1aa7977978ef2e,0xaac9f9c9264faa01,0xaaf9aa79f4eaa791,0xf364fa9575aae2d6,0xc959c9f7da90a464,0x2fa91a92fde2d6a9,0xb5ed7ee30fa90a0d,0x88e52e99ea92fd2f,0xa959a90b25ea98a1,0x64f6aa65b9676aa6,0x567e1fc9686aa615,0x21ee9d6012fd6aa6,0x6b935e6b91620e2f,0x23131dd1df1d361a,0xc1f0131490f390f3,0x238031913119382,0xc0f1932000fbb0f,0x89d68d08b38b4d2f,0x9e19030e8e3a9e19,0xd1930d9e366ec9eb,0xf1f1818031f1812b,0xd10aef9e0c6ee9ef,0x1ffc0f441fb31f85,0xa1151fca3b6ca054,0x4fca2ca6ca1c24dc,0x4d3b80ef3e764f66,0xca3bcac9312fca62,0xb3bbb3c3b451f13b,0x3b29bb3bbb3bbb1b,0x4e6bb0864fbb3bbb,0xb512fbb019e3bbb1,0xc952e2f391e2fbb3,0x5393b39c9393b398,0xfa64f964f2c9f02f,0xc9162f3b44ec9b64,0xe2f4e2f3e2f5ea2f,0x9c30f4b29c96e2f5,0x97e2f4b17dc98c92,0x64fc64f2c98e2f5c,0x9e2f4b1aec9e64fd,0xa19cabe2f5ae2fc9,0x31f2ca19ca2cb19c,0xe23ca3194192d0fd,0x64ca19242492cac2,0x64f2ae65de2fce2f,0xc9396174f074f39f,0xa629686ee2f5c9fa,0xe2ec9fe2ffa6296f,0xd8ec951f2f0f2f25,0xc9474f374f39274f,0x2f531f6b2f2fc939,0x6b2862f54f2fc93f,0x93dc92cad6b28c92,0x1a2f50e0f295f2f5,0x29529561f5f2f529,0x5253ae50e052]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x8 : List (List Nat) := decS s18_W 32 [0xe1d413602418fd36,0x413777a024137702,0x8707924491370792,0x792413877a02413,0x41329702b2413297,0xb70241309fc70792,0xf941d93702413095,0x364c6079f9413602,0x37ab601c24136041,0xbb70244913bb7021,0x602191d936024138,0x21913760219134c,0x2191386021949136,0x3d30970219132960,0x70241cb309702418,0x49fd1360241cb35a,0xcd1350219136a602,0x1b3502486d136020,577]
set_option maxHeartbeats 0 in
theorem s18_I7x8 : LevelN true s18_T 7 s18_D7x8 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 945 [0x518574f12186f2f1,0xe42f532f432f5851,0x747a81f47474052f,0x4a1a2d747c90f474,0xf674f4a871f3b85d,0x64a14a56da2d17f2,0x5924a991e2f34e4a,0x2fe1f99299242092,0xd9901dd2edd6a20d,0x92d2e991e1d99048,0xc996991992a9929,0xff9033d1dd2edd99,0xe08e33d591f91a10,0x94dad4ae01df9217,0x190df90d50ff9040,0x91f9796a20d6a1f9,0x1a2df979f9aa89ef,0xf774f3a832f3ba4d,0x23a13af8d1a2dab2,0x3d23a592e2fd3d3a,0x32fa42f594094f93,0xd6a71dc3d2c590e,0x87d5907fd33d26a2,0x59227e18ee12f591,0x9a999e591598a11d,0xd1a14109121590b5,0xa2f8f2f121d1a155,0x9d1a12af2f9f2fb,0x6621f1a6121ac1a1,0x1a42092f921a5c1a,0xd2dd1f1a2a3e1a2,0x7fd2bf2f6a29a2f2,0x11a197d1a069d1a0,0xa11ab925ae1a21a2,0x3f1f40941ab91a61,0xee75d434c47a4840,0x5493947aa21f94da,0xa9e47a3943946d49,0x712f17d2f347a47a,0x3513136cee313130,0x132ada7e1313166d,0x9602d2f051fdc0f6,0x9676565676519671,0x1962cf2f676568b1,0x9499e89e6196196,0xe7e0946a8340f6a4,0xe6a88b86a26ae5e4,0x874f26a86a46a8b8,0xf0df2f8b851f351f,0xf64094092161f790,0x19e0409429c1fef2,0xdd2f60940946ae26,0x97490e2ffd2fed2f,0x974f62a2ffa6d2f4,0x396f7db74f39a74f,0x2f49492f392f7629,0x9d7dc7dfacf2f607,0x9674974967497492,0x4a5a229fa620dfae,0x74fc74f4a20a4a5a,0x4924ab22f24dcd2d,0xf9b2fa40f0a9f0f2,0x64a6264a132f281,0xf91e0f790179ff2f,0x79261f0f2f0003f,0x790e5d6b079dad02,0x2e0f3a0693a6a2f0,0xa361f1f2f0103f59,0xa03a0042f6b03a03,0x41f2123a42e065e3,0xcb26f3e019090cb8,0x92cb27252da2203f,0xf09109190919cb20,0x9303f5d82f092651,0x9614e0092403f70,0x2692097ae2092092,0x25a71f2092682f5a,0x64e10118d05a2127,0xae65a8ae25a21010,0x8e261d1691214ed9,0x9a50f1baeaae73e0,0xebedcaec7e151710,0xfb2fb4d0691020da,0xf70b32f842f09009,0x2102072c2f505503,0x41d691010101069,0xe65efaeeaef1e18e,0x2becfd1bed7e690b,0x1f1ca0f09282f121,0x3f718a2f58c2f1e,0xd3be6121239d1216,0xa40481ee74f040ff,0xd0d4040495040409,0x70404034c091f408,0x5305070733ef74f0,0x30703f407a030730,0x1e3803f30dc1f308,0xe0ab0fb084f0fb04,0x92f903f0abfb054b,0xb0fb040094be0fba,0x4befbab0ab0ec1ff,0x2516916912114dab,0x51514184f15a03f4,0xffc5fc52171fd61f,0xdcfdbed4ed575284,0x909195190919fcff,0x1a0f25095fc97e51,0xf1215859a5856a0f,0x2ad2f16912129903,0x8384f129b03fa82f,0x749711f392291291,0x74929470f392ee49,0xfbf2f2982f49603f,0x7497492f1]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x9 : List (List Nat) := decS s18_W 32 [0x8d241352411b3296,0x41afd360b8d4135a,0xb387024183d38702,0x670241366e60241c,0x2191309602413fc,0x9135a60241309bb7,0xcd6024135abb7021,0x6702135b56024131,0x6c4d24135024135b,0x24186e36024176e3,0xd3397024135b5a70,0x241cb3397024183,0x1354c60241339bb7,0x213586021344d502,0x213550219133960,0x4135b8702413fc87,0x1366024183d36702,0x241cb3670219]
set_option maxHeartbeats 0 in
theorem s18_I7x9 : LevelN true s18_T 7 s18_D7x9 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 870 [0x81f1b2f121e926d1,0xc2fde1f5b0faf2f7,0x4f484f612d60f12f,0x857a0f2a0f212158,0x103f003f258303f5,0x84f239258762f585,0xa7229849749c03f6,0x2822928282ba4929,0xa32f406901029829,0x81f59041d6904950,0xf2fe1e0690a90b0f,0xf8a0690a93fb057f,0xa90a90cc1f590d03,0x256952569239215e,0x390523925784f24,0x84f884f895252539,0x20f3994dc3e89c99,0x89da89434d89da47,0x552f489848925f1f,0x434d89da4a9eda89,0xa2b4ddee02009089,0xe03f701b84fa84f7,0xa39d18d07f03f505,0x90d0d7a101010917,0x6be5be0b9e193ad0,0x4f0d90091909197a,0xfd907ad9d8e0d9c8,0xd902f2f3086b3e0,0x6c0d90f5dd9023fe,0x9d906b029d90d90,0x7095092e00f097a,0x9e09409101009109,0x4f07b0098be7be05,0x47b0097b06b07bd8,0x7b07b03f2f6b06b0,0x923927b06b07b6b0,0x84f282ba49269726,0x903903970239229e,0x29013f2aa1f72293,0x4954914929749749,0x16510f494492912f,0x56e6549abea7e9be,0x757df84f3734996e,0x353573db3b20f393,0x3f2d12fc12f31c37,0x49e710f383409301,0x3a0f23696eb2ebad,0x403f722984748a0f,0x229829df2f8113f4,0x259a52585094f239,0x5194f23925825258,0x1db58258259a5258,0xb16d00fdb1db5d2f,0x1db10812f1350dd,0x149edbabe150d1db,0x4140202f141294f4,0xc91d41418c144951,0x1394f32b32b34136,0x2f135730602f32b3,0x13f43136c3038cb9,0xea70e5cde6e77d32,0x92f1ea13594f494f,0x86b4e0fea1ea3eaf,0x802f06bea4f2f3ea,0x6b06b08cea0eae5d,0xd0f203f43aeea75e,0x13f4945bb42751fb,0x5424246bb0424241,0x703fd03f7a2f259a,0xf3a5313f425213f4,0x23d0203a6909a694,0x42f4040c2fd4d61d,0x493c2f3a490d32f9,0x9413f0e72fd72f3a,0x3d020b62f513f3a6,0xbe3a05e16e026fd2,0x3a22e02e27e8bd09,0x12302f1cbeb5ebbe,0x91d10964e171517a,0xe75edbe77d190919,0x259a5091909191eb,0x42591d4d0d41d61d,0xa172d5a1794f581d,0x149549732f494d18,0x352f14b2f5912169,0xa18a172da90b3d2f,0x3167f2f1894f8a18,0xf5912e3d160b3db,0x109be10b160a131,0x992fa03f46562409,0x4231c81d4240e1e2,0x1191590fb4d19642,0x7192da09c20f3c1f,0x3e27713f5195613f,0x59e09b9e19daf1e7,0xdab2e0ce24efbe19,0x2ce1ce209209281d,0x3ce09190903e19da,0x35732780f306b1f3,0xf43da230d92fb03f,0x4bd323232323313]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x10 : List (List Nat) := decS s18_W 32 [0x413bfd6024136bb7,0x55a670d024138702,0x57024135b4c70213,0x7024137897024137,0x4491389702449135,0x2989702413295702,0x9702413095702413,0x9024136702413098,0xd935759024133975,0x770241d938970241,0x9024491375902413,0x4132975902413875,0x8970241339575902,0x60213ca560241339,0x21913ea6021913ca,0x134c7590241d9370,0x7024138cfd759024,0x138c8d70241382cd,0x5902413097024]
set_option maxHeartbeats 0 in
theorem s18_I7x10 : LevelN true s18_T 7 s18_D7x10 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 1049 [0x2f5a2fc82f994f89,0x86b5e0f89da8920a,0xe5d8b1f08993d389,0x26b2042e2892896b,0x13f151812a94f189,0x8ed0cbcd58515188,0x460fcb2f260f3a7c,0xcda9913f3a0a642f,0x3a0ad01f011f8edb,0x3aa9a13f3a503fa9,0x43a59b94fb13fd3d,0x944947b42f00fd0d,0x6e4abe7b0c6e4040,0xc94f6db644ce7b07,0x65676551f39676db,0xdb640963b67656db,0x2a5a12a122adb606,0xa269260c2a191f99,0x14952b71f422a5a2,0x74e28d2a5a2afcd2,0xa2a5a2a43e25a2a2,0x1c13f65a2a5a2a5,0x76a966e0f9962a16,0x8d1ed6262631b656,0xf1791795ed60a4e8,0xff97969179179d13,0x791691fcd2179291,0x1b50f79691691791,0xaa1aa7917917914,0x90aa79aa79aae13f,0xaa7e0ff9aa791aae,0xe63da90aa63d21ed,0x379779aa2aa57eba,0x9cedaae9aa0aa31b,0x9491f1ab91b95a1b,0x1f141b9215ab921b,0x92149b91b99c2f2e,0xb91b91b91b949d1b,0xf1a6b91601f13f6,0xfa0f1b65676aa69e,0x9dafd67656bc2f36,0x4fd94f400e6011ea,0x3f04ca1f1491e0e9,0x434c591f4847a402,0x9549147a4c4deee2,0x47a4147a449d28d4,0xb37a47a47a47ac9e,0x1f396cd3abf94f3a,0x340934c3123f032d,0x53ab3537324fe3ab,0x7e6be030ea9d88d3,0xfe4d3803f3036adb,0x9289faf20fd5d7b1,0x98892989329223f8,0xe69ed9e32e63e298,0x21ce822f323f895c,0x8e8938926aefa2fa,0x9889fae2e89323ec,0x44dead5d702f2fa8,0xa39ea329423fea4c,0xd01e94e1a4f0a4fe,0x523fea6cef9efa44,0xdeadbe39ea39623f,0x4eafaea3a8eea35c,0xf1233c409240da1f,0x4cb424cb47bd2941,0xcb424cb424495242,0x9723f604d1f6cb4,0x56760d41fcc0f364,0xc4a60b6363626236,0x4a626d71ffa64a6c,0x4e78d2dd0edf13f6,0x63e68ae4a64a64a9,0xd2dd0ed64a64a64a,0xb397939823f79053,0x26bd4ae79aae53d0,0xd5dfae50f79aa79,0x9397929790792979,0x79f9ce2f78e79397,0x32ffae4d3a7c53d2,0xe3d3aa9294c2f3af,0x97ce3a09fd53d229,0x9bdfaeeae522f3a3,0xe2f88e3aa93a232e,0xfa656cc67c63a59d,0x65cac2f4e1f6ea0f,0x1e99d9fdc13f629,0xc65c65c5ae65c65c,0x23f14142a4f14165,0x9a1412402f136c49,0x4174e495141419a1,0x132b3a4f31314141,0x4136cb23fa23f313,0x32902f32bbe0f383,0xae311ea4e2b35357,0xf493aef6eebe8ce0,0x92c23f49549754a4,0x9d6e26e0c52f4944,0x4954986e37e04954,0x5a4f79a72d23f757,0x57101070b52f709,0x2e23f59ce7fbe28e,0xd08e2f509500d5,0xe50ce38e05151010,0xdc41fbc0f6500dac,0x61c656cc63c63c9b,0xc63c6faf23f63c62,0xcbb951fcd0f63c63,0x3f6296bb6fa6bb6c,0x7aebb6bb6bb6bd72,0x6bb6bb6bb66aefa6,0x4f5906901bce0690,0x404690690a90b06a,0xecce0e904950442f,0x4f5907a4f8a069dc,0x970a9aa4f9a4f08a,0x90913fa903bb2f04,0xba4f593aece7ce02,0xa742fdb2f03a03a0,0xcb0f2fa01c2f3a03,0x21f100fe4d2fe1fe,0x6c44dd9cc1c0fd9d,0xa4f2aed90d929d90,0xfa20e99d78dda4fc,0x2fd939033fd9044d,0x93d90d9e5ad5be62,0xd9fad9398ed]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x11 : List (List Nat) := decS s18_W 32 [0x413ca659024135a7,0x1339702413657592,0x241339ea702420d,0x136ea702420d1367,0xd136702138956024,0x7db02413297024e2,0x309ea70241309f3d,0xd5024135aea70241,0x79b02191360213f1,0xd137702420d1d93,0x702420d491370242,0xd1329702420d138,0x7ea702139c560242,0x70244913ca702413,0x4138ea70244913ea,0x30970241329ea702,0x2411b329702420d1,0x3ca70241d93f3d70,0x241d93ea70241d9,0x24134cea7]
set_option maxHeartbeats 0 in
theorem s18_I7x11 : LevelN true s18_T 7 s18_D7x11 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 1006 [0xbfa7b2010ffa4cfa,0xf7bfa7bfa297bfa7,0x7be397b0f9efaea4,0xfa7bab7b069efa7b,0x505f52f2952297b,0xde09ce53956cefce,0xda89da8952955ce0,0x8489da133fea1f89,0xd20f1c4d89a1e489,0xda12e43e89289da4,0x2f138942da4c9e89,0x13ea31fa4f3136b0,0x1b4e293ea3ea139a,0xa3ea17b2f233f313,0xea1ea333f1ea313e,0x2f1ea34b462f433f,0xe4b1d0eea01ea010,0x230f138ceea1eae9,0xa89389c1e0b4f343,0x3f861f8b3893893d,0x9da32633f8934353,0xf8938b3893893438,0x33f891ae32b4f1b4,0x89ae2f38984b8927,0xad890890894b0390,0x91de894b04b00ceb,0x4495833f3d1f4974,0xb7ebbe57e2ee0f49,0x47e2549f6e4ce46e,0x1f090f3549549a6e,0xf38b34973e936a0c,0xf9d2f4b4f3b4f7c1,0x36472f713f328da2,0xb35b4f43da19223f,0x161638bd90f38b38,0x1f2b0f8f2f650b2f,0x6162926d61dc2fbe,0x4065c65c6161a60f,0x1010101010104010,0x101049501041010,0x4bd90290d90290d9,0xdd90d9017d308,0x4b029d90d90390d9,0x7b02907b0d90d90,0xb07e2f4b04b7b04b,0xb0297b07b4b07b07,0x4f57b07b0e9e4b07,0x3fb33fa33f933f6b,0xf33f5e33f4d33fc3,0xe1becae9ae5043f4,0x5095091143f5093b,0x41f135095243f092,0xf3ca63ca30761f3e,0x3ca39aca3ca327b4,0xb91f383ca36ca329,0x628b4f64a66963ca,0x2963464a65a4a64a,0x3f60a661f61614a6,0x2443f64ab4ea8d34,0xa64a5a6691f994a6,0x792543f791691614,0x139b4f79179aa791,0x79791ff979aa7914,0xfab4f3a1679aa791,0x93a3432de3a0abb4,0xf3aa93a0a13a616a,0x696b2f3a2743f643,0x693a891f593aa93a,0x1cb4f616163aa93a,0xf3646b9169a16b96,0x3f61616296b96cc2,0x6991f1a6161c9d84,0x55a06d06d5b96b91,0xf485e0205a09a020,0x13f482f05eb4fdb4,0x5972f872f4e82f4,0x4a02904a05272f4,0xe2f994a02943f029,0x4b04a000d4a04a03,0x8dd0294a04a0971f,0xa43f04a04ad0e04a,0x10752ff90a33f101,0x43f0101010101010,0x18dd0104e2ff901b,0x3a0101010101010,0x262fece02903a029,0xb03a03a05e2f593a,0x9e0293a03a0932f4,0xf1a01a43f03a03a2,0x4b051000d10106e2,0x9057c2f0e1f0ba0f,0x66fe343101010102,0xd93d9b1efb4f3d93,0x9da8dd93293d937a,0x7a30c43fd934301c,0x3d9a91f383d934d9,0x16716e96163d937a,0xec2f34b0f9f2f649,0x6161c60f6126d616,0x21fd43f6160c4f1a,0x4033c40104010409,0x704049504040140,0xf33f40cb02071c4f,0x507030d52f30830,0xca071e303073053,0xa034bca020ca2c4f,0xdca0ca641f9c0f0c,0x29ca0ca01c0ca000,0xbb3c4f0bb0ca04b0,0xdbb0bb04bbb04b0,0xb029bb0bb4b0bb00,0xbb04b0b]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x12 : List (List Nat) := decS s18_W 32 [0x19132c6021913896,0x138967024139c602,0x380d602413bc6024,0xab7024d4d1360241,0x2413754d7024137,0x1352c602413895a7,0xd13643d024137702,0x1360246c136024df,0x759021913602471d,0x1cb3e96079241389,0x413602413894c724,0x87024c0d13602f0d,0x7024138987024135,0x41353d603a241389,0x81d702413f3d6702,0x903a241370241309,0x9351d702413ca675,0x702d02413670241d,0x2413721d]
set_option maxHeartbeats 0 in
theorem s18_I7x12 : LevelN true s18_T 7 s18_D7x12 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 1071 [0xde0f70975e43f717,0xbe87e6be70bebae2,0x72ce68e25aceebe8,0x2053ff43f7197e72,0xedae67094c4f79a7,0x70973ce09570972b,0x4f491e055a5105a5,0xced13f05a56c4f5c,0x923f14023f055a5b,0x536a35133f4055a5,0x6a030f9b1f36a353,0x53f7d1f36a353573,0x79ee7d38340931c1,0x38b3232a6e2ce1de,0x7c4f520290290205,0x4f8088c4f2ae059a,0x57ce823f05ac4f9c,0x23f523f253f033f0,0x5323f453f0353f56,0x749020e90e902029,0xc4f808bc4f6cd049,0x7ccee13f029dc4fc,0xfa23f553f123f049,0x33f49e43f7029b23,0x974929153f653f08,0x953f853f753f2974,0x3919fc4fec4fa53f,0x85da5390d4f3de19,0xa5a58585da585da5,0xc2a1d4f992a25a2,0x952a22f425a28a26,0x32f940f2a5a2a214,0x5a2a5a2a5a2a25a0,0x62a160a16e965a2a,0xf649676a962d4f99,0xf40fdf0f26263cd2,0x1bab501f60a6332f,0xf1b31bab1b3d4fab,0xb5ab1b54de1b2110,0xb44deab50dab039a,0x8be0ab0ae1bab1ba,0xe1bab0ab79e1b4ce,0xa2f454d4f41bab4d,0x6474942c53fb53f4,0x449b6e4494cbe67e,0xd2f6572f4a60b649,0xf6cf0f2962c22fb,0xa64a64a64a232fe4,0x5d53f40515164a64,0xe53f05145d4f19a1,0x70390e90390e9dce,0xf7029063ff53f049,0x3f163f0c23f49d23,0x749029463f363f26,0xba7d4f49709a6d4f,0xad4f8089d4f8d4f0,0x3f0297497492945e,0x39029039029ece94,0xe23f5433f563f05,0x4fbd4f05733f663f,0xae251aedd4f808cd,0xe5beccfaeeaeaae8,0x353f9ce5dbe7be77,0x51ce7ae58e48e251,0x6a509ee2ff7e5cc7,0x4096a20d653f5d1f,0x6a1b6afe0f1b6a1b,0xf420f1b6ad6a51b,0xe5de6a4b1f422f48,0xb56a26a31b247e68,0xb56a1b6a1b6a1b71,0x15ee4e9ce92f7571,0x9a75770e14d41e57,0x754bd14d9c50d1f7,0x567a51fdd0ff23f6,0x9606d1f676561b6,0x43f61b61b6061b64,0xf65743f643f543f4,0x2de0e4f39fd4fed4,0x5295233f4c43f396,0x5cc5295633f465cc,0xc1e2e4f41e4f65cc,0x863f763f65295295,0x4e4f3e4fa63f963f,0x84743966de5e4f39,0x298c53f4053f7429,0xba7e4f479a6e4f74,0xa128a698a8298298,0x549c32f4c4d8a698,0xabce08aba1f18a49,0x90b8a391f598a698,0xe7bd698a698a212a,0x8a698a698a698a12,0xd2a95a905d3da969,0x9a13f31b3575aa63,0x9cce0a91d1f1a95a,0x8e0f59a98a1a90ba,0xe0be0a9afd63d2a9,0x3f392bdfda92a9bb,0x1b2b4092b16d2b55,0x1b2b1b2bae0f1b2b,0xde2b31b30e2b8e4f,0x2bef1f1b246e87e7,0x52b1b2b1b71b550e,0xf393399e4f8de32b,0x3fb63f585be4fae4,0x243f58e63fd63fc6,0x189c91ce4f895858,0x53f89da890401089,0x89da089da894892d,0x3de4f0393e938940,0x36ab0f3ab349de30,0xf300f349349379de,0xf03f0231f270f550,0xe39de03870f092f,0x253febfcefa6cfa2,0x1f4c0ffa2eb77e39,0xaeb2beb4cddf1fcf,0xaee4febfaeb29ebf,0x8b45efe4f38b3ebf,0x3f31c35739b30393,0x38b3043f43da3246,0x3086efbe309e038b,0x94cb1941943bd5ce,0xfc31f1941941941,0x449519cb1941941d,0xe80f319419419419,0x9830f389320deb1f,0xf3893898d2f32938,0x389389ef2f389613,0x4f2a3893dac1f389,0x2a6f2f12a21f4f0f,0xa2a2753f2af63f0a,0x5a2a16932d60c2a5,0x32d4dd149549992a,0x5a2a5a2a5a992a5a]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x13 : List (List Nat) := decS s18_W 32 [0x321d70244996e137,0x2413821d7024491,0x13ca7024132921d7,0x703a2413ea703a24,0x3094b70241d933cd,0x796d024133970241,0x2413ca702413ca39,0x1370792413ea7079,0x2414cd3675907924,0x41d937241389ea60,0x9602413a6d6d8d02,0x2413e4d62f9413e,0xb02413770263d135,0x91370244913a6e79,0x79b02413879b0244,0x13ca0979b0241329,0x35602413ca5a7024,0x702413f3d770aa21,0x241372c702413ca7,0x2449132c70]
set_option maxHeartbeats 0 in
theorem s18_I7x13 : LevelN true s18_T 7 s18_D7x13 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 945 [0x4ff902f4f1010e90,0x853f79101010103f,0x791794f4f1791792,0xf979691791694dd1,0xa6f4f5f4f5979179,0x592953f590a13de0,0x6915a32da90b5969,0x9549142fb42f598a,0x8a698a69eed132d4,0x1b97f4f1b9698a59,0xb92a53fb9073f1b9,0x1a1b95a1b95a1b91,0xd149b91b95e1f1a1,0xf2b12bb91b911aee,0x9b2b412b1692ff53,0x26e12b19b333f12b,0x2b9b12bfce6f1f10,0xf1eb4b362f563feb,0x10eb1eb14b29e173,0x4f3eb4b7deeb7f1f,0x31f3419323e9308f,0x38b349372304d0ff,0x1941947a19323232,0x941941947a194194,0x5197a194cfe7b0f1,0x194194f60f250f49,0x41947a197a194194,0x93133a1fa70f1319,0x313ea3ea131d22f2,0xf313130002f1173f,0xe3e33f131792f063,0xa136ced6e13131c0,0x2f2263f163f6a4b6,0xb6a9b6a46a096a89,0xf9b06a9f4f9b6a9,0xe6a55ef12f9b39b1,0xb56a0de39b037e28,0x63f5b6a9ba3d6a79,0x5b9e2f4b5b4b5b26,0xf4b05baf4f4b5b4b,0xaad5b022f4b39e10,0xb5de5b4b1c4b038e,0xffa5ad5ae4ae5b4,0xde3b1f322f280f32,0x8e48e722f453f5b0,0xa5b6a5b2fa1cfa25,0xfafe2f5bfab8e5bf,0xfa5b295bfa5b295b,0x19dadb1fd80f195b,0x19419449519da194,0x4194194194194194,0xbe2f525295419419,0xe7de050295293929,0xf351de5de0ace58c,0xca23ca3ca3d0fe31,0xca3ca3229323251f,0x22debf4f02053ca3,0x5df4fcf4f4b1e05,0xd51405843f343f,0xed4e47475533f405,0x4740f74735e25ef4,0x47475bd46f0f747,0x98474026deef4f02,0x29847373f273f02,0x9473f8b53f4f43f7,0x773f673f573f2982,0x2d858ff4f585873f,0x9672f4a5cb2d595,0x5f4a24a64a994a,0xb2d52d6ddadd105f,0x3f4a39973f4a0a99,0x4a99b63f4a69ae81,0x205ff90102904a99,0x6ddadd1010101010,0x3979073d5c73df2d,0x63f79079caef2d59,0x7939305f79079f9c,0x952d79f979f97939,0x2fc42f593af9f2d9,0xde3a0a295c2f3a34,0xdf2d52d505f405f8,0x3a1be393a0a0fd3f,0xd3a593a59d63f3a2,0x92b2fb999b2df973,0xfb98e1fee1f1ab90,0x5fb939b93929d43,0xfd3fd73db2d705f6,0x39b939a73fb901a0,0xb91ae63fb96b93be,0x71070505070b91a,0x33f407a107305305,0x3103030bbd30830d,0x10ab09b0509b031e,0x400910ab05ab9b05,0x9b0ab0a52f9b09b0,0x72f4a3dab19b0ab0,0x13f582f382f5409b,0x5f805ff82f4782f5,0xf5459a42372f4590,0x4041010401040a05,0x101010104950671f,0x7050507010101010,0x53f0705039b05070,0x990933f2a05a102e,0x9951e6c0e010652f,0x3a2f3962699b05f6,0x5a62763f6273f0a6,0x676596996573f2a6,0x9cdd6081f9969965,0xf9863f01f969969,0x9f91f9c05f0f91f9,0x13d6cddaaf9673f7,0x93ef967edae13d59,0xaaf9aaf979779]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7x14 : List (List Nat) := decS s18_W 11 [0x13ca8702413f3d87,0xa2970241382c7024,0x2413292c702413c,0x362c60241b6d3397,0xc6d6024135cd6041,0x7ec0241309702413,0x2413ca4c]
set_option maxHeartbeats 0 in
theorem s18_I7x14 : LevelN true s18_T 7 s18_D7x14 := levelStep_fast (nl := 1799) (nx := s18_X6) (decH s18_P7 346 [0x32f4051010501050,0x101010101049506,0x510a905050a90101,0xfdce0a905a9039b0,0x590b33f8a0691592,0x61ea90a90a90852f,0xa396de0ae05fd05f,0xc03f2a63f963f590,0xa959773f8a596959,0x13fa959575f913d6,0xbe2be5fd13d6a95b,0x71b43f0a962e59c,0x6c2f30aa0f9b051,0x1a0c33f101076056,0x5f61a6101010952f,0x16373f0616161af0,0x5b9676f96873fb96,0xd676569e1f1a61a6,0xf3e931361a61a5f,0x313e22f1313136b7,0x3215f131115f015f,0x5f8b313423fa72f1,0x1f990f38b2473f31,0x2e93e68b4094096c,0x6e43ce0948b40946,0x523de415f02058bb,0xa5073ff63f05857a,0x515f0205857a5857,0xf05859a615f528de,0x58143f585a73f973,0xfd9efe9b0f350d3,0x450f293d92c0f3fb,0xf3d93d93131f170f,0x3d93d93770fd9e03,0x709b715f09b03d9,0x363f0760569b0507,0xe52f9b09b0400902,0xa3d609b6060]) s18_cfg s18_I6 s18_N6 rfl (by decide +kernel)
def s18_D7 : List (List Nat) := (((s18_D7x0 ++ (s18_D7x1 ++ s18_D7x2)) ++ ((s18_D7x3 ++ s18_D7x4) ++ (s18_D7x5 ++ s18_D7x6))) ++ (((s18_D7x7 ++ s18_D7x8) ++ (s18_D7x9 ++ s18_D7x10)) ++ ((s18_D7x11 ++ s18_D7x12) ++ (s18_D7x13 ++ s18_D7x14))))
theorem s18_I7 : LevelN true s18_T 7 s18_D7 := (LevelN_append (LevelN_append (LevelN_append s18_I7x0 (LevelN_append s18_I7x1 s18_I7x2)) (LevelN_append (LevelN_append s18_I7x3 s18_I7x4) (LevelN_append s18_I7x5 s18_I7x6))) (LevelN_append (LevelN_append (LevelN_append s18_I7x7 s18_I7x8) (LevelN_append s18_I7x9 s18_I7x10)) (LevelN_append (LevelN_append s18_I7x11 s18_I7x12) (LevelN_append s18_I7x13 s18_I7x14))))
def s18_X7 := toC16 s18_D7
set_option maxHeartbeats 0 in
theorem s18_N7 : 459 = s18_D7.length := by decide +kernel
def s18_P8 : List (List Nat) := [[7,13,15,18,2,1,17,8,10,16,9,6,33,140,66,42],[349,413,352,420,247,246,249,257,256,258,41,250,183,224,324,348],[180,202,204,184,185,210,542,445,271,621,414,543,446,460,476,511],[373,191,212,305,426,461,531,477,512,213,558,296,415,192,193,203],[205,209,211,427,622,416,544,486,478,503,417,462,532,479,573,220],[222,560,411,307,561,428,562,418,311,454,515,371,278,526,516,236],[547,334,447,237,239,221,223,638,429,563,504,455,490,449,527,582],[245,248,253,252,251,624,399,400,291,339,625,438,553,401,456,505],[366,439,322,517,506,254,595,548,340,422,616,255,626,554,555,388],[457,507,367,440,323,389,518,452,508,259,597,549,341,423,618,260],[627,261,262,23,265,264,263,628,495,405,344,629,441,556,496,472],[458,585,492,442,303,473,519,453,586,266,598,550,345,424,619,267],[630,294,631,557,459,509,368,444,327,520,510,268,599,551,346,425],[620,269,632,297,336,350,464,318,372,274,298,219,581,613,589,475],[233,592,392,538,482,497,498,534,361,499,513,500,567,537,397,317],[634,605,536,487,493,521,363,488,514,489,522,535,384,600,601,370],[359,374,591,272,587,356,217,435,375,358,448,382,215,308,481,360],[524,331,525,494,380,196,579,564,546,565,523,365,419,539,574,369],[240,408,354,606,607,608,580,533,610,186,227,187,228,188,270,189],[229,603,412,304,230,637,190,590,194,273,275,234,235,276,277,593],[432,310,611,602,238,279,465,469,483,362,571,451,376,421,338,290],[575,572,181,206,182,596,617,528,402,207,403,208,343,342,529,502],[530,404,395,293,292,443,226,225,326,407,325,406,541,391,390,559],[468,467,393,282,394,283,285,286,287,288,289,302,200,321,243,437],[353,218,313,280,314,198,315,609,199,594,316,540,214,330,306,232],[604,633,231,329,387,383,241,470,434,281,409,201,450,244,328,474],[396,347,410,333,480,195,364,552,623,357,463,379,299,466,381,491],[319,386,332,430,197,216,335,312,385,614,584,471,615,568,337,433],[436,635,570,484,576,377,295,577,378,545,351,578,355,431,284,612],[583,398,301,636,501,485,588,309,566,300,320,569,242]]
def s18_D8x0 : List (List Nat) := decS s18_W 32 [0x24135a602413096,0x24134c60241d936,0x6024491360241376,0x3602413296024138,0x96024136a6024eb1,0x396024136602413e,0xbb603a2413602413,0xfc602f9413602413,0x135024135b602413,0x183d360213550219,0x241360241cb36024,0x132c6079241367a0,0x321d659024136024,0xca602413f3d60241,0x13602413ea602413,0x9b02413602420d]
set_option maxHeartbeats 0 in
theorem s18_I8x0 : LevelN true s18_T 8 s18_D8x0 := levelStep_fast (nl := 459) (nx := s18_X7) (decH s18_P8 1221 [0xa3ed2ed1ed2a0ed1,0x7ed3966ed5ed4ed3,0x979aed69ed8ed393,0xdded09ced2bed6a8,0xacabaaa9a8a7a2ee,0x1b0b8979fa1ea39d,0x8b7b6b5b394b3b2b,0xcfbebdbcbbbab9b1,0xc4c13c2c1c391390,0x2109161490fdfed5,0xcac144949c8c7c6c,0xd4fc494ecdcccb,0x50d40d30d20d10d1,0xd1fd2a7149449449,0x70d60d4a4fd3fd2f,0xda0d18b90d5980d,0xfd5967e0dd0dc0db,0x98fd67fd6fd59735,0x97099fd27f0da99,0x21d11d01d5972afd,0xd51d41d7a99931d1,0xd191d81d71d59161,0xfd613b1dcfdbfda1,0xc1d7ffd21efd091d,0x2df1de1d14194d1d,0xd132d422d19412d0,0x194194162d52d742,0x9682dd9772dc9b91,0xe620e10e69300e6,0x60e50e17140e2a73,0x2d280e0970970e27,0x2dd97c9b9b2da2d9,0xd6ce2d8a7ad2d69c,0x3d33d23d13d03df2,0x3d773d63d53d6974,0xd69c3db3da3d93d8,0x4d14d04df3de3dd3,0x9e9b2da2d92d34d2,0x44d7c9a0a82d0a5f,0x74d64df972de954d,0xdc1da4d60d94d84d,0x56f4de4dd4dc4db4,0xb0e15a0e90e65353,0xd25d0e0952c0e5a5,0xd45d35d25d15d505,0x985dc9b975d65d55,0xf0ea5d6e0e95df9e,0x31e21e111e3a01e6,0xe71e0961e251e41e,0x5db5df9e9c9b9281,0xdaaf5da5de5dd5dc,0x46d36d26d16d8c06,0xd96d86d76d66d56d,0x6dc6db6dd1da6d70,0x27d17d07df6de6dd,0x577d67d57d47d37d,0x91e5685dd9795d0a,0x1e4a5b1e6a1e5353,0x2ef1e15e1e1d1ec,0x942e32e2522e12e,0x82e272e62e09552e,0xad5dc5db5d0a5d97,0x57a7d97d87d9ccab,0xf7de7d7d7dc7db7d,0x48d38d528d18d08d,0xd98d88d78d68d58d,0xe92e028d07d05dc3,0x3c2eb2e0a8d10ca2,0xd2e03030b8d161d0,0x213e0303ef2ee2e,0xd14c88d67d65d24d,0x8d0e8d1a1dd8d0c8,0x153e43e33e23e01f,0xd37d35df3d0963e6,0x19d0909d42c63658,0x639d0929d481d636,0xe83e3a73e49d0963,0x3e1c3eb3e5aa3e93,0xeb1da9996e3e1a6d,0xd224e14e0904e2f3,0x1a59df7db6db4d93,0x9d79d10d1bbab69d,0xd1ac9db9da9d99d8,0x42d1a999f9de9dd9,0xab8d3ad2ad1ad0ad,0x8d16ad5ad29d4ad1,0xe5a44e34e4a57ade,0x8979653535664e54,0x284e0950974e255c,0x97987d16d503df2d,0xadaad9ad58adac18,0xad79d1a0ddadcadb,0xbd5a8d1bd0bdfade,0x29e2dc8d13bd09d2,0x94bd6afa1419406d,0xe17bd46bd1945bd2,0xbdabd9bd8bda4e94,0x109121194194316b,0xe1d4e0302c4eb4e0,0xe6de4d705ef4e0e4,0x7cbd0bd40dabdeb0,0x45d04debd02addbd,0xc25e15e20868d47d,0x20cd0fbd8023bd13,0x5ad1cd191d45e35e,0x2808020232cd26ad,0x65e55e030212049d,0x29d2d95e85e075e1,0xd03029429ea30f5d,0xb5ea5e203069d490,0x6d2943dc5e212023,0x803cd2ec293b0805,0x12d6cde0d5cd04cd,0xd74d53d280802b9d,0xbadfc6bd5b3b7d76,0xdacd4cd9cd8cd7cd,0xcdccdd9d22dbcd01,0xd8dfcdfbdecdcbdd,0xef5e03e5ed5e00dd,0x7bd7d96d94d73d06,0xd5cd1dddad00d7bd,0xdd3ddf9d32d2dd21,0x4d726e16e5dd0cd4,0xcd030aad44b066d6,0xe20c9d470336e01a,0xb080c6dc4d756e46,0x23202ead20d8bdc,0xd0ccd8076e21266e,0x807dd20ad6dd73d,0x1b036d2923d39d28,0xc0d8cd028dd0cc29,0xe96e86e99df1d9dd,0xe7da6da4d83d01a6,0xd6ec6eb6e9b14194,0x46cdbdd9ddadde6e,0xf0d31d12dd4bcd19,0x4316ddddbdcdd6dd,0x6e109121cd119419,0x37e02327e17e07ef,0x8098d77d75d34d2,0x27ad15dd00dd8021,0x8dd6dd4da3d2121,0xeeddfad30d9bddb0,0x2dcdd41ddcd57e47,0x167e2cd027dd1ad5,0xd01a7e97e87e77e0,0x3010338d17d15dd3,0xe01c7eb7e0301010,0x545da03e5d5c2dd7,0xee7e2059d480d030,0x3d18e21208e023f7,0xd0b08097d26d44d1,0x7cd8028dd8adbc4b,0x89de1daddb0d1dd0,0x28e019d28080edd2,0x6d54d33d48e0138e,0xcd9addc5bd2ba7d4,0xa9d02dbddd0d9cd3,0xe48d27d25de3dfdd,0x8e0202bd41c68e58,0x204ad471d0388e7,0xd55d14d020398e01,0xfcdb8ea8e0178d57,0x101d8ec8e01]) s18_cfg s18_I7 s18_N7 rfl (by decide +kernel)
def s18_D8x1 : List (List Nat) := decS s18_W 2 [0x24138960241356]
set_option maxHeartbeats 0 in
theorem s18_I8x1 : LevelN true s18_T 8 s18_D8x1 := levelStep_fast (nl := 459) (nx := s18_X7) (decH s18_P8 69 [0x3d09e0103f8ee8e0,0xd46b03c7d86d84d6,0x3030e9d411d30ca,0xe2120232029e19e2,0x8018df6df4db3d39,0xfdd21bd50dbbdfb0,0xdddd51d4dd0ecd80,0x8d28080ebd23ad62,15]) s18_cfg s18_I7 s18_N7 rfl (by decide +kernel)
def s18_D8 : List (List Nat) := (s18_D8x0 ++ s18_D8x1)
theorem s18_I8 : LevelN true s18_T 8 s18_D8 := (LevelN_append s18_I8x0 s18_I8x1)
def s18_X8 := toC16 s18_D8
set_option maxHeartbeats 0 in
theorem s18_N8 : 34 = s18_D8.length := by decide +kernel
def s18_P9 : List (List Nat) := [[184,185,186,187,207,18,196,180,193,181,192,208,202,209,197,200],[198,212,199,182,203,183,191,201,205,194,213,188,206,210,190,195],[211,189,204]]
def s18_D9 : List (List Nat) := decS s18_W 1 [147765]
set_option maxHeartbeats 0 in
theorem s18_I9 : LevelN true s18_T 9 s18_D9 := levelStep_fast (nl := 34) (nx := s18_X8) (decH s18_P9 35 [0x9291909876543210,0x9a99989796959493,0xa2a1a0af9e9d9c9b,0x9a8a7a6a5a4a3]) s18_cfg s18_I8 s18_N8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 10 := lowSearch s18_B s18_I9 (by decide +kernel)
def stop_T : Nat := 0xcce1302000a5f0a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,33,35),(2,1,5),(3,0,8),(4,8,24),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccc,10,[4,5,0,3,2],false)]
set_option maxHeartbeats 0 in
theorem stop_y0 : SliceProp true stop_R stop_T (0xcccccccccccccccc,10,[4,5,0,3,2],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
theorem stop_Y : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_y0,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,8,9,10,11,12,14,17,19,33,40,41,44,49,50,51,54,55,58,59],[0,2,4,5,6,7,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,36,37,38,39,42,43,45,46,47,48,52,53,56,57,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Y (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,256,512,1024,2048,4096,16384,131072,524288,0x200000000,0x10000000000,0x20000000000,0x100000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000]
def stop_QM : List Nat := [1,4,16,32,64,128,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 0x7ffffffffff 21 43 0x80000000000 0x100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff stop_PM stop_QM (toC16 stop_t.cuts) (toC16 (stop_t.kws.map mkKwM)) := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]]
def stop_P10 : List (List Nat) := [[0]]
def stop_D10 : List (List Nat) := decS stop_W 1 [88285446]
set_option maxHeartbeats 0 in
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep_fast (nl := 0) (nx := []) (decH stop_P10 1 [0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

def T_raw : Nat := 17524048200740479221
def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 35) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130105__k13
theorem PEqualNP.Outside.V_meta_130105__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524048200740479221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524048200740479221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := ⟨PEqualNP.Outside.V_meta_130105__k13.upper, PEqualNP.Outside.V_meta_130105__k13.lower⟩
